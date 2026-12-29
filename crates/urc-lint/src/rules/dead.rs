//! Items, variants and fields that nothing uses: what can't be reached from what other crates see, `main` and
//! the tests. The rules are those of rustc's `rustc_passes::dead`.

use crate::Inputs;
use crate::attrs;
use crate::cx::Cx;
use crate::diag::Finding;
use crate::lint::levels::SetId;
use crate::lint::*;
use crate::tree;
use rayon::prelude::*;
use urc_hir::*;
use urc_resolve::{CtorOf, Ns};
use urc_span::session::CrateType;
use urc_span::{FxHashMap, FxHashSet, Span, Symbol, SyntaxContext};
use urc_ty::ty::Predicate;
use urc_ty::typeck::TypeckResults;
use urc_ty::{Ty as Type, TyKind as Kind};

/// A field, by the struct or variant that it's in.
type Field = (DefId, usize);

/// What a definition uses.
#[derive(Default)]
struct Uses {
    defs: Vec<DefId>,
    fields: Vec<Field>,
}

pub fn check(cx: &Cx<'_>) {
    if !cx.wants(DEAD_CODE) {
        return;
    }
    let hir = cx.hir;
    let own: Vec<DefId> = (0..hir.items.len() as u32)
        .map(DefId)
        .filter(|&def| {
            hir.def_krates[def.0 as usize] == cx.inputs.krate.0 && hir.get_item(def).is_some()
        })
        .collect();
    let mut bodies: FxHashMap<DefId, Vec<BodyId>> = FxHashMap::default();
    for (index, body) in hir.bodies.iter().enumerate() {
        if hir.def_krates[body.owner.0 as usize] == cx.inputs.krate.0 {
            bodies
                .entry(body.owner)
                .or_default()
                .push(BodyId(index as u32));
        }
    }
    let is_unknown = |id: &BodyId| cx.tcx.typeck(*id).tainted_by_errors;
    if bodies.values().flatten().any(is_unknown) {
        return;
    }
    let uses: Vec<(DefId, Uses)> = (own.par_iter())
        .map(|&def| {
            let mut collector = Collector {
                inputs: cx.inputs,
                uses: Uses::default(),
                matched: Vec::new(),
            };
            collector.item(def, bodies.get(&def).map_or(&[], Vec::as_slice));
            (def, collector.uses)
        })
        .collect();
    let uses = uses.into_iter().collect();
    let mut marker = Marker::new(cx, &own);
    marker.run(&uses);
    let mut reporter = Reporter {
        cx,
        live: &marker.live,
        fields: &marker.fields,
    };
    own.iter().for_each(|&def| reporter.item(def));
}

// -------------------------------------------------------------------------------------------
// What uses what

struct Collector<'a> {
    inputs: &'a Inputs<'a>,
    uses: Uses,
    /// The variants that the arms around are for: an arm that makes one of those again isn't what makes them.
    matched: Vec<DefId>,
}

impl Collector<'_> {
    fn item(&mut self, def: DefId, bodies: &[BodyId]) {
        let Some(item) = self.inputs.tcx.hir.get_item(def) else {
            return;
        };
        match &item.kind {
            ItemKind::Fn(f) => {
                self.generics(&f.generics);
                f.sig
                    .inputs
                    .iter()
                    .chain(&f.sig.output)
                    .for_each(|ty| self.ty(ty));
                if let Some(container) = f.container {
                    self.container(container);
                }
            }
            ItemKind::Const { ty, generics, .. } => {
                self.generics(generics);
                self.ty(ty);
                self.uses_container(def);
            }
            ItemKind::Static { ty, .. } => self.ty(ty),
            ItemKind::Struct { data, generics } | ItemKind::Union { data, generics } => {
                self.generics(generics);
                data.fields.iter().for_each(|field| self.ty(&field.ty));
                let is_laid_out =
                    item.attrs.repr.c || item.attrs.repr.transparent || item.attrs.repr.simd;
                if is_laid_out {
                    self.uses
                        .fields
                        .extend((0..data.fields.len()).map(|field| (def, field)));
                }
            }
            ItemKind::Enum { variants, generics } => {
                self.generics(generics);
                for variant in variants {
                    variant
                        .data
                        .fields
                        .iter()
                        .for_each(|field| self.ty(&field.ty));
                    variant
                        .discr
                        .iter()
                        .for_each(|&body| self.body(body, false));
                }
            }
            ItemKind::TyAlias {
                ty,
                generics,
                bounds,
            } => {
                self.generics(generics);
                ty.iter().for_each(|ty| self.ty(ty));
                self.bounds(bounds);
                self.uses_container(def);
            }
            ItemKind::Trait(t) => {
                self.generics(&t.generics);
                self.bounds(&t.supertraits);
                let is_type =
                    |def: &&DefId| matches!(self.inputs.tcx.hir.def_kind(**def), DefKind::AssocTy);
                let types: Vec<DefId> = t.items.iter().filter(is_type).copied().collect();
                self.uses.defs.extend(types);
            }
            ItemKind::TraitAlias { generics, bounds } => {
                self.generics(generics);
                self.bounds(bounds);
            }
            ItemKind::Impl(i) => {
                self.generics(&i.generics);
                i.of_trait.iter().for_each(|of| self.path(&of.path));
                self.ty(&i.self_ty);
            }
            ItemKind::ForeignTy | ItemKind::GlobalAsm(_) | ItemKind::Other => {}
        }
        let is_trivial = self.is_trivial(def);
        bodies.iter().for_each(|&body| self.body(body, is_trivial));
    }

    fn uses_container(&mut self, def: DefId) {
        if let Some(parent) = self.inputs.tcx.hir.parent(def)
            && matches!(
                self.inputs.tcx.hir.def_kind(parent),
                DefKind::Impl { .. } | DefKind::Trait
            )
        {
            self.container(parent);
        }
    }

    /// An associated item uses its trait, or the type that it's of.
    fn container(&mut self, container: DefId) {
        let hir = self.inputs.tcx.hir;
        match hir.def_kind(container) {
            DefKind::Trait => self.uses.defs.push(container),
            DefKind::Impl { of_trait: false } => match self.inputs.tcx.type_of(container).kind() {
                Kind::Adt(def, _) | Kind::Foreign(def) => self.uses.defs.push(*def),
                Kind::Dynamic(preds) => {
                    self.uses.defs.extend(preds.principal().map(|(def, _)| def))
                }
                _ => {}
            },
            _ => {}
        }
    }

    /// Whether it's a `Clone` or `Debug` that was derived: they read all fields, which says nothing.
    fn is_trivial(&self, def: DefId) -> bool {
        let hir = self.inputs.tcx.hir;
        let Some(item) = hir.parent(def).and_then(|parent| hir.get_item(parent)) else {
            return false;
        };
        let ItemKind::Impl(ImplItem {
            of_trait: Some(of), ..
        }) = &item.kind
        else {
            return false;
        };
        item.attrs.automatically_derived
            && of
                .path
                .segments
                .last()
                .is_some_and(|segment| matches!(segment.ident.as_str(), "Clone" | "Debug"))
    }

    fn generics(&mut self, generics: &Generics) {
        for param in &generics.params {
            match &param.kind {
                GenericParamKind::Type { default } => default.iter().for_each(|ty| self.ty(ty)),
                GenericParamKind::Const { ty, default } => {
                    self.ty(ty);
                    default.iter().for_each(|&body| self.body(body, false));
                }
            }
        }
        for predicate in &generics.predicates {
            match predicate {
                WherePredicate::Bound { ty, bounds } => {
                    self.ty(ty);
                    self.bounds(bounds);
                }
                WherePredicate::Eq { lhs, rhs } => {
                    self.ty(lhs);
                    self.ty(rhs);
                }
            }
        }
    }

    fn bounds(&mut self, bounds: &[GenericBound]) {
        for bound in bounds {
            if let GenericBound::Trait { trait_ref, .. } = bound {
                self.path(&trait_ref.path);
            }
        }
    }

    fn res(&mut self, res: Res) {
        match res {
            Res::Def(DefKind::Ctor(CtorOf::Variant, _) | DefKind::Variant, def) => {
                self.uses.defs.extend(self.inputs.tcx.hir.parent(def));
                if !self.matched.contains(&def) {
                    self.uses.defs.push(def);
                }
            }
            Res::Def(_, def) => self.uses.defs.push(def),
            Res::SelfTyParam { trait_: def } | Res::SelfTyAlias { alias_to: def } => {
                self.uses.defs.push(def)
            }
            _ => {}
        }
    }

    fn path(&mut self, path: &Path) {
        self.res(path.res);
        path.segments
            .iter()
            .for_each(|segment| self.segment(segment));
    }

    fn segment(&mut self, segment: &PathSegment) {
        if let Some(args) = &segment.args {
            self.args(args);
        }
    }

    fn args(&mut self, args: &GenericArgs) {
        for arg in &args.args {
            match arg {
                GenericArg::Type(ty) => self.ty(ty),
                GenericArg::Const(arg) => self.const_arg(arg),
                GenericArg::Infer => {}
            }
        }
        for constraint in &args.constraints {
            constraint.args.iter().for_each(|args| self.args(args));
            match &constraint.kind {
                AssocConstraintKind::Equality(ty) => self.ty(ty),
                AssocConstraintKind::EqualityConst(arg) => self.const_arg(arg),
                AssocConstraintKind::Bound(bounds) => self.bounds(bounds),
            }
        }
    }

    fn const_arg(&mut self, arg: &ConstArg) {
        if let ConstArg::Body(body) = arg {
            self.body(*body, false);
        }
    }

    fn qpath(&mut self, path: &QPath, resolved: Option<DefId>) {
        match path {
            QPath::Resolved(ty, path) => {
                ty.iter().for_each(|ty| self.ty(ty));
                self.path(path);
            }
            QPath::TypeRelative(ty, segment) => {
                self.ty(ty);
                self.segment(segment);
                if let Some(def) = resolved {
                    let kind = self.inputs.tcx.hir.def_kind(def);
                    self.res(Res::Def(kind, def));
                }
            }
            QPath::LangItem(..) => {}
        }
    }

    fn ty(&mut self, ty: &Ty) {
        match &ty.kind {
            TyKind::Path(path) => {
                self.qpath(path, None);
            }
            TyKind::Ref(_, _, ty) | TyKind::Ptr(_, ty) | TyKind::Slice(ty) | TyKind::Pat(ty, _) => {
                self.ty(ty)
            }
            TyKind::Array(ty, len) => {
                self.ty(ty);
                self.const_arg(len);
            }
            TyKind::Tup(types) => types.iter().for_each(|ty| self.ty(ty)),
            TyKind::FnPtr(f) => f.inputs.iter().chain(&f.output).for_each(|ty| self.ty(ty)),
            TyKind::TraitObject(bounds) | TyKind::Opaque { bounds, .. } => self.bounds(bounds),
            TyKind::Never | TyKind::Infer | TyKind::ImplicitSelf | TyKind::Err => {}
        }
    }

    fn body(&mut self, id: BodyId, is_trivial: bool) {
        let body = self.inputs.tcx.hir.body(id);
        let types = self.inputs.tcx.typeck(id);
        let before = self.uses.fields.len();
        for pat in &body.params {
            self.pat(body, &types, *pat);
        }
        self.expr(body, &types, body.value);
        for closure in &body.closures {
            closure
                .params
                .iter()
                .filter_map(|(_, ty)| ty.as_ref())
                .chain(&closure.ret)
                .for_each(|ty| self.ty(ty));
        }
        if is_trivial {
            self.uses.fields.truncate(before);
        }
    }

    fn block(&mut self, body: &Body, types: &TypeckResults, block: &Block) {
        for stmt in &block.stmts {
            if let StmtKind::Let { pat, ty, els, .. } = &stmt.kind {
                self.pat(body, types, *pat);
                ty.iter().for_each(|ty| self.ty(ty));
                if let Some(els) = els {
                    self.block(body, types, els);
                }
            }
        }
    }

    fn expr(&mut self, body: &Body, types: &TypeckResults, e: ExprId) {
        let resolved = types.type_dependent.get(&e).map(|callee| callee.def);
        match &body.expr(e).kind {
            ExprKind::Path(path) => self.qpath(path, resolved),
            ExprKind::MethodCall { segment, .. } => {
                self.uses.defs.extend(resolved);
                self.segment(segment);
            }
            ExprKind::Field(base, _) => {
                if let Kind::Adt(def, _) = types.expr_ty_adjusted(*base).kind()
                    && let Some(&index) = types.field_indices.get(&e)
                {
                    self.uses.fields.push((*def, index));
                }
            }
            ExprKind::Struct { path, .. } => {
                self.qpath(path, None);
                if let Kind::Adt(adt, _) = types.expr_ty(e).kind() {
                    let adt = self.inputs.tcx.adt_def(*adt);
                    if let Some((variant, _)) = types.variant_of_expr(e)
                        && adt.is_enum()
                    {
                        self.res(Res::Def(DefKind::Variant, variant));
                    }
                    if adt.is_union() {
                        let fields = types.struct_fields.get(&e).into_iter().flatten();
                        self.uses
                            .fields
                            .extend(fields.map(|&field| (adt.def, field)));
                    }
                }
            }
            ExprKind::Cast(_, ty) | ExprKind::Type(_, ty) => self.ty(ty),
            ExprKind::OffsetOf(ty, _) => {
                self.ty(ty);
                let (container, steps) = match types.offset_of.get(&e) {
                    Some((container, steps)) => (*container, steps.as_slice()),
                    None => return,
                };
                let mut at = container;
                for &(variant, field, ty) in steps {
                    if let Kind::Adt(def, _) = at.kind() {
                        let of = &self.inputs.tcx.adt_def(*def).variants[variant as usize];
                        self.uses.fields.push((of.def, field as usize));
                    }
                    at = ty;
                }
            }
            ExprKind::Repeat(_, len) => self.const_arg(len),
            ExprKind::Block(block, _) | ExprKind::Loop { body: block, .. } => {
                self.block(body, types, block)
            }
            ExprKind::Let { pat, .. } => self.pat(body, types, *pat),
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.expr(body, types, *scrutinee);
                for arm in arms {
                    self.pat(body, types, arm.pat);
                    let before = self.matched.len();
                    self.variants(body, types, arm.pat);
                    arm.guard
                        .iter()
                        .for_each(|&guard| self.expr(body, types, guard));
                    self.expr(body, types, arm.body);
                    self.matched.truncate(before);
                    tree::pattern_exprs(body, arm.pat, &mut |e| self.expr(body, types, e));
                }
                return;
            }
            ExprKind::Closure(id) => {
                for &(pat, _) in &body.closures[id.index()].params {
                    self.pat(body, types, pat);
                }
            }
            _ => {}
        }
        // Operators, which can be of traits here.
        self.uses
            .defs
            .extend(types.overloaded.get(&e).map(|callee| callee.def));
        tree::children(body, e, &mut |child, _| self.expr(body, types, child));
    }

    /// The variants that a value must be of for a pattern.
    fn variants(&mut self, body: &Body, types: &TypeckResults, pat: PatId) {
        let kind = &body.pat(pat).kind;
        if let PatKind::Or(pats) = kind
            && pats.len() > 1
        {
            return;
        }
        if let PatKind::Path(_) | PatKind::TupleStruct { .. } | PatKind::Struct { .. } = kind
            && let Some((variant, _)) = types.variant_of_pat(pat)
        {
            self.matched.push(variant);
        }
        body.pat_children(pat)
            .into_iter()
            .for_each(|pat| self.variants(body, types, pat));
    }

    fn pat(&mut self, body: &Body, types: &TypeckResults, pat: PatId) {
        let is_wild = |pat: PatId| matches!(body.pat(pat).kind, PatKind::Wild);
        let kind = &body.pat(pat).kind;
        let variant = types.variant_of_pat(pat).map(|(variant, _)| variant);
        match kind {
            PatKind::Struct { path, fields, .. } => {
                self.pattern_path(path);
                let indices = types.pat_fields.get(&pat).into_iter().flatten();
                if let Some(variant) = variant {
                    let named = fields
                        .iter()
                        .zip(indices)
                        .filter(|(field, _)| !is_wild(field.pat));
                    self.uses
                        .fields
                        .extend(named.map(|(_, &index)| (variant, index)));
                }
            }
            PatKind::TupleStruct { path, pats, rest } => {
                self.pattern_path(path);
                if let Some(variant) = variant {
                    let left_out = self
                        .field_count(types.pat_ty(pat), variant)
                        .saturating_sub(pats.len());
                    for (index, &pat) in pats.iter().enumerate() {
                        if !is_wild(pat) {
                            let is_after = rest.is_some_and(|rest| index >= rest);
                            self.uses
                                .fields
                                .push((variant, if is_after { index + left_out } else { index }));
                        }
                    }
                }
            }
            PatKind::Path(path) => {
                self.pattern_path(path);
                self.uses
                    .defs
                    .extend(types.pat_consts.get(&pat).map(|&(def, _)| def));
            }
            _ => {}
        }
        if let Kind::Adt(def, _) = types.pat_ty(pat).kind()
            && !matches!(kind, PatKind::Wild | PatKind::Binding { .. })
        {
            self.uses.defs.push(*def);
        }
        body.pat_children(pat)
            .into_iter()
            .for_each(|child| self.pat(body, types, child));
    }

    fn field_count(&self, ty: Type, variant: DefId) -> usize {
        let Kind::Adt(def, _) = ty.kind() else {
            return 0;
        };
        let adt = self.inputs.tcx.adt_def(*def);
        adt.variants
            .iter()
            .find(|of| of.def == variant)
            .map_or(0, |variant| variant.fields.len())
    }

    /// Looking for a variant doesn't make one.
    fn pattern_path(&mut self, path: &QPath) {
        match path {
            QPath::Resolved(_, path) => match path.res {
                Res::Def(
                    DefKind::Const | DefKind::AssocConst | DefKind::AssocTy | DefKind::TyAlias,
                    def,
                ) => {
                    self.uses.defs.push(def);
                }
                _ => {}
            },
            QPath::TypeRelative(ty, _) => self.ty(ty),
            QPath::LangItem(..) => {}
        }
    }
}

// -------------------------------------------------------------------------------------------
// What is used

struct Marker<'a> {
    cx: &'a Cx<'a>,
    live: FxHashSet<DefId>,
    fields: FxHashSet<Field>,
    left: Vec<DefId>,
    /// The impls of traits and their items, which need the trait or its item, and the type.
    waiting: Vec<(DefId, Option<DefId>, Option<DefId>)>,
}

impl<'a> Marker<'a> {
    fn new(cx: &'a Cx<'a>, own: &[DefId]) -> Marker<'a> {
        let mut marker = Marker {
            cx,
            live: FxHashSet::default(),
            fields: FxHashSet::default(),
            left: Vec::new(),
            waiting: Vec::new(),
        };
        let public = Public::new(cx, own);
        for &def in own {
            let Some(item) = cx.hir.get_item(def) else {
                continue;
            };
            if public.defs.contains(&def) || marker.is_root(def, item) {
                marker.left.push(def);
            }
            if let ItemKind::Impl(ImplItem {
                of_trait: Some(of),
                items,
                ..
            }) = &item.kind
            {
                let trait_ = of.path.res.def_id();
                let local = |def: DefId| cx.is_local(def).then_some(def);
                let ty = match cx.tcx.type_of(def).kind() {
                    Kind::Adt(adt, _) => local(*adt),
                    _ => None,
                };
                // One of a trait that may be unused is for that.
                if trait_
                    .and_then(local)
                    .is_some_and(|def| !marker.is_linted(def))
                {
                    marker.left.push(def);
                    marker.left.extend(items);
                    continue;
                }
                marker.waiting.push((def, trait_.and_then(local), ty));
                for &item in items {
                    let of = trait_.and_then(|trait_| {
                        let name = cx.hir.name(item);
                        let is_type = matches!(cx.hir.def_kind(item), DefKind::AssocTy);
                        cx.tcx.assoc_item(trait_, name, !is_type).or(Some(trait_))
                    });
                    marker.waiting.push((item, of.and_then(local), ty));
                }
            }
        }
        marker.fields = public.fields;
        marker.left.extend(public.defs);
        if let Some(main) = main(cx) {
            marker.left.push(main);
        }
        marker
    }

    /// Whether something that isn't Rust code uses it, or it doesn't matter if something does.
    fn is_root(&self, def: DefId, item: &Item) -> bool {
        let given = &item.attrs;
        let is_known = given.no_mangle
            || given.export_name.is_some()
            || given.used
            || given.lang.is_some()
            || given.global_allocator
            || !given.rustc.is_empty();
        let attributes = self.cx.inputs.attributes_of(def);
        let has = |name: &str| attrs::has(attributes, name);
        let is_marked = || {
            [
                "test",
                "bench",
                "test_case",
                "panic_handler",
                "proc_macro",
                "proc_macro_derive",
                "proc_macro_attribute",
                "rustc_test_marker",
                "linkage",
            ]
            .into_iter()
            .any(has)
        };
        is_known
            || matches!(item.kind, ItemKind::GlobalAsm(_))
            || item.name.as_str() == "_"
            || !self.is_linted(def)
            || !attributes.is_empty() && is_marked()
    }

    fn is_linted(&self, def: DefId) -> bool {
        let level = self.cx.levels.of_def(def).unwrap_or(self.cx.set);
        self.cx.levels.level(level, DEAD_CODE) > Level::Expect
    }

    fn run(&mut self, uses: &FxHashMap<DefId, Uses>) {
        loop {
            while let Some(def) = self.left.pop() {
                if !self.live.insert(def) {
                    continue;
                }
                if let Some(uses) = uses.get(&def) {
                    self.fields.extend(&uses.fields);
                    self.left
                        .extend(uses.defs.iter().filter(|def| !self.live.contains(*def)));
                }
            }
            let live = &self.live;
            let is_live = |def: &Option<DefId>| def.is_none_or(|def| live.contains(&def));
            self.waiting.retain(|(item, of, ty)| {
                let is_used = is_live(of) && is_live(ty);
                if is_used {
                    self.left.push(*item);
                }
                !is_used
            });
            if self.left.is_empty() {
                break;
            }
        }
    }
}

fn main(cx: &Cx<'_>) -> Option<DefId> {
    let kinds = &cx.inputs.resolver.sess.opts.crate_types;
    if !kinds.is_empty() && !kinds.contains(&CrateType::Bin) && !cx.inputs.is_test {
        return None;
    }
    let module = cx.inputs.resolver.modules.get(&cx.inputs.root)?;
    let binding =
        module
            .resolutions
            .get(&(Symbol::intern("main"), Ns::Value, SyntaxContext::ROOT))?;
    binding.res.def_id()
}

/// What other crates can reach: what they can name, and what that gives them.
struct Public<'a> {
    cx: &'a Cx<'a>,
    defs: FxHashSet<DefId>,
    fields: FxHashSet<Field>,
    left: Vec<DefId>,
}

impl<'a> Public<'a> {
    fn new(cx: &'a Cx<'a>, own: &[DefId]) -> Public<'a> {
        let mut impls: FxHashMap<DefId, Vec<DefId>> = FxHashMap::default();
        for &def in own {
            if matches!(cx.hir.def_kind(def), DefKind::Impl { .. })
                && let Kind::Adt(adt, _) = cx.tcx.type_of(def).kind()
            {
                impls.entry(*adt).or_default().push(def);
            }
        }
        let is_of_known = |def: &DefId| match cx.hir.get_item(*def).map(|item| &item.kind) {
            Some(ItemKind::Impl(i)) => i.of_trait.is_none(),
            // Whether they are used depends on more.
            _ => !cx.hir.parent(*def).is_some_and(|parent| {
                matches!(cx.hir.def_kind(parent), DefKind::Impl { of_trait: true })
            }),
        };
        let exported = cx.inputs.exported().iter().copied();
        let mut public = Public {
            cx,
            defs: FxHashSet::default(),
            fields: FxHashSet::default(),
            left: exported.collect(),
        };
        while let Some(def) = public.left.pop() {
            if cx.is_local(def) && public.defs.insert(def) {
                public.visit(def, &impls);
            }
        }
        public.defs.retain(is_of_known);
        public
    }

    fn visit(&mut self, def: DefId, impls: &FxHashMap<DefId, Vec<DefId>>) {
        let Some(item) = self.cx.hir.get_item(def) else {
            return;
        };
        let tcx = self.cx.tcx;
        match &item.kind {
            ItemKind::Fn(_) => {
                let sig = tcx.fn_sig(def);
                sig.inputs().iter().for_each(|&ty| self.ty(ty));
                self.ty(sig.output());
            }
            ItemKind::Const { .. } | ItemKind::Static { .. } => self.ty(tcx.type_of(def)),
            ItemKind::TyAlias { ty, .. } => {
                if ty.is_some() {
                    self.ty(tcx.type_of(def));
                }
            }
            ItemKind::Struct { .. } | ItemKind::Union { .. } | ItemKind::Enum { .. } => {
                let adt = tcx.adt_def(def);
                for variant in &adt.variants {
                    if adt.is_enum() {
                        self.defs.insert(variant.def);
                    }
                    let fields: &[FieldDef] = match &item.kind {
                        ItemKind::Struct { data, .. } | ItemKind::Union { data, .. } => {
                            &data.fields
                        }
                        _ => &[],
                    };
                    for (index, field) in variant.fields.iter().enumerate() {
                        if adt.is_enum()
                            || fields
                                .get(index)
                                .is_some_and(|field| field.vis == Vis::Public)
                        {
                            self.fields.insert((variant.def, index));
                            self.ty(field.ty);
                        }
                    }
                }
                for &def in impls.get(&def).into_iter().flatten() {
                    self.left.push(def);
                }
            }
            ItemKind::Trait(t) => self.left.extend(&t.items),
            ItemKind::Impl(i) => {
                let is_public = |def: &&DefId| {
                    i.of_trait.is_some()
                        || self
                            .cx
                            .hir
                            .get_item(**def)
                            .is_some_and(|item| item.vis == Vis::Public)
                };
                self.left.extend(i.items.iter().filter(is_public));
            }
            _ => {}
        }
        for predicate in tcx.predicates_of(def).iter() {
            if let Predicate::Trait(bound) = predicate {
                self.left.push(bound.def);
                bound
                    .args
                    .as_slice()
                    .iter()
                    .filter_map(|arg| arg.as_ty())
                    .for_each(|ty| self.ty(ty));
            }
        }
    }

    fn ty(&mut self, ty: Type) {
        let tcx = self.cx.tcx;
        let left = &mut self.left;
        ty.walk(&mut |ty| match ty.kind() {
            Kind::Adt(def, _) => left.push(*def),
            Kind::Dynamic(preds) => {
                if let Some((def, _)) = preds.principal() {
                    left.push(def);
                }
            }
            Kind::Alias(urc_ty::AliasKind::Opaque, alias) => {
                for bound in tcx.opaque_bounds(alias.def, alias.index).iter() {
                    if let Predicate::Trait(bound) = bound {
                        left.push(bound.def);
                    }
                }
            }
            _ => {}
        });
    }
}

// -------------------------------------------------------------------------------------------
// What isn't

struct Reporter<'a> {
    cx: &'a Cx<'a>,
    live: &'a FxHashSet<DefId>,
    fields: &'a FxHashSet<Field>,
}

struct Dead {
    name: String,
    span: Span,
    what: &'static str,
    set: SetId,
}

impl Reporter<'_> {
    fn is_live(&self, def: DefId) -> bool {
        self.live.contains(&def) || self.cx.hir.name(def).as_str().starts_with('_')
    }

    fn dead(&self, item: &Item) -> Dead {
        let what = match &item.kind {
            ItemKind::Fn(FnItem {
                container: Some(_),
                sig,
                ..
            }) if sig.has_self => "method",
            ItemKind::Fn(FnItem {
                container: Some(_), ..
            }) => "associated function",
            _ => match self.cx.hir.def_kind(item.def) {
                DefKind::AssocConst => "associated constant",
                DefKind::AssocTy => "associated type",
                kind => kind.descr(),
            },
        };
        Dead {
            name: item.name.to_string(),
            span: item.name_span,
            what,
            set: self.cx.levels.of_def(item.def).unwrap_or(self.cx.set),
        }
    }

    fn item(&mut self, def: DefId) {
        let hir = self.cx.hir;
        let Some(item) = hir.get_item(def) else {
            return;
        };
        let items = match &item.kind {
            ItemKind::Impl(i) if i.of_trait.is_none() => i.items.as_slice(),
            ItemKind::Trait(t) if self.live.contains(&def) => t.items.as_slice(),
            _ => &[],
        };
        let dead = items
            .iter()
            .filter(|&&item| !self.is_live(item))
            .filter_map(|&item| hir.get_item(item));
        let parent = (
            matches!(item.kind, ItemKind::Trait(_)).then_some(item.name_span),
            "used",
        );
        self.report(dead.map(|item| self.dead(item)).collect(), parent);

        let is_free = !hir.parent(def).is_some_and(|parent| {
            matches!(hir.def_kind(parent), DefKind::Impl { .. } | DefKind::Trait)
        });
        if !self.is_live(def) {
            // The items of an unused function are no more than that.
            let is_inside = self
                .around(def)
                .is_some_and(|around| !self.live.contains(&around));
            let is_linted = matches!(
                item.kind,
                ItemKind::Fn(_)
                    | ItemKind::Const { .. }
                    | ItemKind::Static { .. }
                    | ItemKind::Struct { .. }
                    | ItemKind::Union { .. }
                    | ItemKind::Enum { .. }
                    | ItemKind::TyAlias { .. }
                    | ItemKind::ForeignTy
                    | ItemKind::Trait(_)
            );
            if is_free && is_linted && !is_inside {
                let how = if matches!(item.kind, ItemKind::Struct { .. }) {
                    "constructed"
                } else {
                    "used"
                };
                self.report(vec![self.dead(item)], (None, how));
            }
            return;
        }
        match &item.kind {
            ItemKind::Struct { data, .. } | ItemKind::Union { data, .. } => {
                self.of_fields(def, def, data, item.name_span)
            }
            ItemKind::Enum { variants, .. } => {
                let mut dead = Vec::new();
                for variant in variants {
                    if self.live.contains(&variant.def) {
                        self.of_fields(def, variant.def, &variant.data, variant.span);
                    } else {
                        dead.push(Dead {
                            name: variant.name.to_string(),
                            span: name_span(variant.span, variant.name.as_str()),
                            what: "variant",
                            set: self.set(def, variant.span),
                        });
                    }
                }
                self.report(dead, (Some(item.name_span), "constructed"));
            }
            _ => {}
        }
    }

    /// The function or other body that an item is in.
    fn around(&self, def: DefId) -> Option<DefId> {
        let mut at = self.cx.hir.parent(def)?;
        while matches!(
            self.cx.hir.def_kind(at),
            DefKind::Block | DefKind::ForeignMod
        ) {
            at = self.cx.hir.parent(at)?;
        }
        (!matches!(self.cx.hir.def_kind(at), DefKind::Mod)).then_some(at)
    }

    fn set(&self, def: DefId, span: Span) -> SetId {
        (self.cx.levels.of_node(span))
            .or_else(|| self.cx.levels.of_def(def))
            .unwrap_or(self.cx.set)
    }

    fn of_fields(&self, def: DefId, variant: DefId, data: &VariantData, parent: Span) {
        let adt = self.cx.tcx.adt_def(def);
        let Some(types) = adt
            .variants
            .iter()
            .find(|of| of.def == variant || adt.variants.len() == 1)
        else {
            return;
        };
        let mut dead = Vec::new();
        for (index, field) in data.fields.iter().enumerate() {
            let ty = types.fields[index].ty;
            let is_plain = data.kind == CtorShape::Tuple;
            let is_marker =
                matches!(ty.kind(), Kind::Adt(def, _) if self.cx.tcx.adt_def(*def).is_phantom_data);
            // `()` can be the point of one without a name; whether a generic one is empty isn't known.
            let is_empty = is_plain && self.cx.size_of(ty).is_none_or(|size| size == 0);
            if self.fields.contains(&(variant, index)) || is_marker || is_empty {
                continue;
            }
            dead.push(Dead {
                name: field.name.to_string(),
                span: if is_plain {
                    self.cx.trimmed(field.span)
                } else {
                    name_span(field.span, field.name.as_str())
                },
                what: "field",
                set: self.set(def, field.span),
            });
        }
        self.report(dead, (Some(parent), "read"));
    }

    /// Reports those with the same level as one.
    fn report(&self, dead: Vec<Dead>, (parent, how): (Option<Span>, &str)) {
        let mut groups: Vec<Vec<Dead>> = Vec::new();
        let level = |dead: &Dead| self.cx.levels.level(dead.set, DEAD_CODE);
        for one in dead.into_iter().filter(|dead| !dead.name.starts_with('_')) {
            match groups.iter_mut().find(|group| {
                group[0].set == one.set
                    || level(&one) != Level::Expect && level(&group[0]) == level(&one)
            }) {
                Some(group) => group.push(one),
                None => groups.push(vec![one]),
            }
        }
        for group in groups {
            let first = &group[0];
            let what = if group.iter().all(|dead| dead.what == first.what) {
                first.what
            } else {
                "associated item"
            };
            let names: Vec<String> = group
                .iter()
                .map(|dead| format!("`{}`", dead.name))
                .collect();
            let message = match names.as_slice() {
                [name] => format!("{what} {name} is never {how}"),
                [a, b] => format!("{what}s {a} and {b} are never {how}"),
                [rest @ .., last] if names.len() <= 6 => {
                    format!("{what}s {}, and {last} are never {how}", rest.join(", "))
                }
                _ => format!("multiple {what}s are never {how}"),
            };
            let mut finding = Finding::new(DEAD_CODE, first.span, message);
            for dead in &group[1..] {
                finding = finding.also(dead.span, "");
            }
            if let Some(parent) = parent {
                finding = finding.also(
                    parent,
                    format!(
                        "{what}{} in this item",
                        if group.len() > 1 { "s" } else { "" }
                    ),
                );
            }
            self.cx.emit_at(first.set, finding);
        }
    }
}

/// Where the name is in a variant or field.
fn name_span(span: Span, name: &str) -> Span {
    let text = urc_span::source_map().snippet(span).unwrap_or_default();
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    let at = text.match_indices(name).find(|(at, _)| {
        !text[..*at].ends_with(is_word) && !text[at + name.len()..].starts_with(is_word)
    });
    match at {
        Some((at, _)) => Span {
            lo: span.lo + at as u32,
            hi: span.lo + (at + name.len()) as u32,
            ..span
        },
        None => span,
    }
}
