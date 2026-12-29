//! What rules on the HIR can ask: types, traits, names of the standard library, source text.

use crate::Inputs;
use crate::diag::{Applicability, Finding, Report};
use crate::lint::LintId;
use crate::lint::levels::{Levels, Msrv, SetId};
use crate::tree::{self, Links, Role, SpanExt};
use std::cell::RefCell;
use std::sync::Arc;
use urc_hir::*;
use urc_span::{Span, Symbol, source_map};
use urc_syntax::token::LitKind;
use urc_ty::infer::InferCtxt;
use urc_ty::traits::{Eval, NoClosures, ParamEnv, Solver};
use urc_ty::typeck::TypeckResults;
use urc_ty::{Args, Predicate, TraitRef, Ty as Type, TyCtxt, TyKind as Kind};

/// For the rules about one definition.
pub struct Cx<'a> {
    pub inputs: &'a Inputs<'a>,
    pub tcx: &'a TyCtxt<'a>,
    pub hir: &'a Crate,
    pub levels: &'a Levels,
    pub def: DefId,
    /// The levels at the definition.
    pub set: SetId,
    pub reports: RefCell<Vec<Report>>,
}

impl<'a> Cx<'a> {
    pub fn new(inputs: &'a Inputs<'a>, levels: &'a Levels, def: DefId) -> Cx<'a> {
        let mut at = Some(def);
        let set = std::iter::from_fn(|| {
            let def = at?;
            at = inputs.tcx.hir.parent(def);
            Some(levels.of_def(def))
        })
        .flatten()
        .next();
        Cx {
            inputs,
            tcx: inputs.tcx,
            hir: inputs.tcx.hir,
            levels,
            def,
            set: set.unwrap_or(Levels::ROOT),
            reports: RefCell::default(),
        }
    }

    /// Whether findings of a lint can be shown anywhere in the crate.
    pub fn wants(&self, lint: LintId) -> bool {
        !self.levels.is_silent(lint)
    }

    pub fn emit_at(&self, set: SetId, finding: Finding) {
        if self.levels.is_mixed(finding.span) {
            return;
        }
        if !self.wants(finding.lint) || !crate::is_reportable(self.inputs, finding.span) {
            return;
        }
        if let Some(level) = self.levels.report(set, finding.lint) {
            self.reports.borrow_mut().push(Report { finding, level });
        }
    }

    /// Reports something about the definition itself.
    pub fn emit(&self, finding: Finding) {
        self.emit_at(self.set, finding);
    }

    /// Whether the crate wants to compile with nothing older than this version, or doesn't say.
    /// The levels at some place in the source.
    pub fn set_around(&self, span: Span) -> SetId {
        let is_around = |around: &Span| around.lo <= span.lo && span.hi <= around.hi;
        let items = (self.hir.items.iter().flatten())
            .filter(|item| self.is_local(item.def) && is_around(&item.span))
            .filter_map(|item| Some((item.span, self.levels.of_def(item.def)?)));
        let nodes = self.levels.nodes().filter(|(span, _)| is_around(span));
        items
            .chain(nodes)
            .min_by_key(|(span, _)| span.hi - span.lo)
            .map_or(Levels::ROOT, |(_, set)| set)
    }

    pub fn msrv(&self, major: u32, minor: u32) -> bool {
        self.levels
            .msrv(self.set)
            .is_none_or(|msrv| msrv >= Msrv(major, minor))
    }

    pub fn is_local(&self, def: DefId) -> bool {
        self.hir.def_krates[def.0 as usize] == self.inputs.krate.0
    }

    pub fn is_exported(&self, def: DefId) -> bool {
        self.inputs.exported().contains(&def)
    }

    pub fn is_test(&self) -> bool {
        std::iter::successors(Some(self.def), |&def| self.hir.parent(def))
            .any(|def| self.levels.is_test(def))
    }

    // ---------------------------------------------------------------------------------------
    // The standard library

    /// What a definition of the standard library is called: its name after that of what it's
    /// in (`Option::map`, `mem::replace`, `str::len`, `Iterator::next`).
    pub fn std_name(&self, def: DefId) -> Option<&'static str> {
        self.inputs.std_names.get(self.tcx, def)
    }

    /// The name of a type of the standard library (`Vec`, `HashMap`).
    pub fn std_ty(&self, ty: Type) -> Option<&'static str> {
        match *ty.kind() {
            Kind::Adt(def, _) => self.inputs.std_names.ty(self.tcx, def),
            _ => None,
        }
    }

    pub fn is(&self, ty: Type, name: &str) -> bool {
        self.std_ty(ty) == Some(name)
    }

    /// A trait of the standard library.
    pub fn std_trait(&self, name: &str) -> Option<DefId> {
        self.inputs.std_traits.get(&Symbol::intern(name)).copied()
    }

    // ---------------------------------------------------------------------------------------
    // Types

    pub fn holds(&self, trait_: DefId, ty: Type, rest: &[Type]) -> bool {
        if ty.has_errors() || ty.has_infer() {
            return false;
        }
        let env = ParamEnv::for_item(self.tcx, self.def);
        let infcx = InferCtxt::new(self.tcx);
        let solver = Solver::new(self.tcx, &infcx, &env, &NoClosures);
        let types: Vec<Type> = std::iter::once(ty).chain(rest.iter().copied()).collect();
        let goal = TraitRef::new(trait_, Args::from_tys(&types));
        solver.evaluate(Predicate::Trait(goal)) == Eval::Holds
    }

    /// Whether something without parameters to find holds here, for certain.
    pub fn satisfies(&self, predicate: Predicate) -> bool {
        let env = ParamEnv::for_item(self.tcx, self.def);
        let infcx = InferCtxt::new(self.tcx);
        Solver::new(self.tcx, &infcx, &env, &NoClosures).evaluate(predicate) == Eval::Holds
    }

    /// Whether a type has a trait of the standard library, for certain.
    pub fn implements(&self, ty: Type, trait_: &str) -> bool {
        let lang = match trait_ {
            "Copy" => self.tcx.common_lang.copy,
            "Clone" => self.tcx.common_lang.clone,
            "Sized" => self.tcx.common_lang.sized,
            _ => None,
        };
        (lang.or_else(|| self.std_trait(trait_))).is_some_and(|trait_| self.holds(trait_, ty, &[]))
    }

    pub fn is_copy(&self, ty: Type) -> bool {
        match *ty.kind() {
            Kind::Bool | Kind::Char | Kind::Int(_) | Kind::Uint(_) | Kind::Float(_) => true,
            Kind::Never | Kind::RawPtr(..) | Kind::FnDef(..) | Kind::FnPtr(_) => true,
            Kind::Ref(_, mutability) => mutability == Mutability::Not,
            Kind::Str | Kind::Slice(_) | Kind::Dynamic(_) => false,
            _ => self.implements(ty, "Copy"),
        }
    }

    /// With the aliases in it replaced by what they are here.
    pub fn normalize(&self, ty: Type) -> Type {
        urc_mir::normalize_in(self.tcx, self.def, ty)
    }

    /// `<ty as Iterator>::Item`
    pub fn item_ty(&self, ty: Type) -> Option<Type> {
        self.projection("Iterator", "Item", ty)
    }

    pub fn projection(&self, trait_: &str, name: &str, ty: Type) -> Option<Type> {
        let trait_ = self.std_trait(trait_)?;
        if !self.holds(trait_, ty, &[]) {
            return None;
        }
        let def = self.tcx.assoc_item(trait_, Symbol::intern(name), false)?;
        let alias = urc_ty::AliasTy {
            def,
            args: Args::from_tys(&[ty]),
            index: 0,
        };
        let alias = Type::new(Kind::Alias(urc_ty::AliasKind::Projection, alias));
        let ty = self.normalize(alias);
        (ty != alias && !ty.has_infer()).then_some(ty)
    }

    /// A type's own function with this name.
    pub fn inherent_method(&self, ty: Type, name: &str) -> Option<DefId> {
        let name = Symbol::intern(name);
        let shape = urc_ty::collect::simplify(ty)?;
        let found = self.tcx.inherent_impls(shape, name).next()?;
        self.tcx.assoc_item(found, name, true)
    }

    /// A trait and those that it requires.
    pub fn traits_above(&self, def: DefId) -> Vec<DefId> {
        let mut found = vec![def];
        let mut at = 0;
        while let Some(&def) = found.get(at) {
            at += 1;
            let Some(ItemKind::Trait(item)) = self.hir.get_item(def).map(|item| &item.kind) else {
                continue;
            };
            for bound in &item.supertraits {
                if let GenericBound::Trait {
                    trait_ref,
                    maybe: false,
                    ..
                } = bound
                    && let Res::Def(_, def) = trait_ref.path.res
                    && !found.contains(&def)
                {
                    found.push(def);
                }
            }
        }
        found
    }

    /// Size in bytes, for types without parameters.
    pub fn size_of(&self, ty: Type) -> Option<u64> {
        self.layout(ty).map(|(size, _)| size)
    }

    pub fn align_of(&self, ty: Type) -> Option<u64> {
        self.layout(ty).map(|(_, align)| align)
    }

    pub fn is_sized(&self, ty: Type) -> bool {
        match ty.kind() {
            Kind::Slice(_) | Kind::Str | Kind::Dynamic(_) => false,
            Kind::Adt(..) | Kind::Param(..) | Kind::Alias(..) => self.implements(ty, "Sized"),
            _ => true,
        }
    }

    /// Whether some bits aren't a value of the type.
    pub fn has_niche(&self, ty: Type) -> bool {
        if ty.has_params() || ty.has_errors() || ty.has_infer() {
            return false;
        }
        let ty = urc_mir::normalize_erasing(self.tcx, ty);
        let layouts = urc_mir::layout::LayoutCx::new(self.tcx);
        layouts
            .layout_of(ty)
            .is_ok_and(|layout| layout.niche.is_some())
    }

    fn layout(&self, ty: Type) -> Option<(u64, u64)> {
        if ty.has_params()
            || ty.has_errors()
            || ty.has_infer()
            || matches!(ty.kind(), Kind::Foreign(..))
        {
            return None;
        }
        let ty = urc_mir::normalize_erasing(self.tcx, ty);
        let layouts = urc_mir::layout::LayoutCx::new(self.tcx);
        layouts
            .layout_of(ty)
            .ok()
            .map(|layout| (layout.size, layout.align))
    }

    /// The type that a written one means here.
    pub fn tcx_ty(&self, ty: &Ty) -> Type {
        urc_ty::lower_ty::TyLowerer::new(self.tcx, self.def).lower(ty)
    }

    /// The crate to name in suggestions for what `core` has too.
    pub fn std(&self) -> &'static str {
        if self.inputs.is_no_std() {
            "core"
        } else {
            "std"
        }
    }

    /// The size, or for types that don't have one yet what their parts have at least.
    pub fn approximate_size(&self, ty: Type) -> u64 {
        if let Some(size) = self.size_of(ty) {
            return size;
        }
        match *ty.kind() {
            Kind::Tuple(types) => types
                .as_slice()
                .iter()
                .map(|&ty| self.approximate_size(ty))
                .sum(),
            Kind::Array(ty, len) => len
                .try_to_usize()
                .unwrap_or(0)
                .saturating_mul(self.approximate_size(ty)),
            Kind::Adt(def, args) => {
                let adt = self.tcx.adt_def(def);
                let sizes = adt.variants.iter().map(|variant| {
                    let fields = variant.fields.iter().filter(|field| field.ty != ty);
                    let sizes = fields.map(|field| self.approximate_size(field.ty.subst(args)));
                    (sizes.collect::<Vec<_>>(), adt.is_union())
                });
                sizes
                    .map(|(sizes, is_union)| match is_union {
                        true => sizes.into_iter().max().unwrap_or(0),
                        false => sizes.into_iter().sum(),
                    })
                    .max()
                    .unwrap_or(0)
            }
            _ => 0,
        }
    }

    /// Whether values of the type have to be used.
    pub fn is_must_use(&self, ty: Type) -> bool {
        let marked = |def| {
            self.hir
                .get_item(def)
                .is_some_and(|item| item.attrs.must_use)
        };
        match *ty.kind() {
            Kind::Adt(def, args) => {
                marked(def)
                    || matches!(self.std_ty(ty), Some("Box" | "Pin"))
                        && args.as_slice()[0]
                            .as_ty()
                            .is_some_and(|ty| self.is_must_use(ty))
            }
            Kind::Tuple(types) => types.as_slice().iter().any(|&ty| self.is_must_use(ty)),
            Kind::Array(ty, _) => self.is_must_use(ty),
            Kind::Alias(urc_ty::AliasKind::Opaque, alias) => {
                (self.tcx.opaque_bounds(alias.def, alias.index).iter())
                    .any(|bound| matches!(bound, Predicate::Trait(bound) if marked(bound.def)))
            }
            Kind::Dynamic(preds) => preds.principal().is_some_and(|(def, _)| marked(def)),
            _ => false,
        }
    }

    /// Whether nothing in it changes behind a shared reference.
    pub fn is_freeze(&self, ty: Type) -> bool {
        match *ty.kind() {
            Kind::Adt(def, args) => {
                if self.std_ty(ty) == Some("UnsafeCell") {
                    return false;
                }
                let adt = self.tcx.adt_def(def);
                adt.is_phantom_data
                    || adt.variants.iter().all(|variant| {
                        let mut fields = variant.fields.iter();
                        fields.all(|field| field.ty == ty || self.is_freeze(field.ty.subst(args)))
                    })
            }
            Kind::Tuple(types) => types.as_slice().iter().all(|&ty| self.is_freeze(ty)),
            Kind::Array(ty, _) | Kind::Slice(ty) | Kind::Pat(ty, _) => self.is_freeze(ty),
            Kind::Alias(..) | Kind::Param(..) | Kind::Dynamic(_) | Kind::Error => false,
            _ => true,
        }
    }

    pub fn needs_drop(&self, ty: Type) -> bool {
        !self.is_copy(ty) && urc_mir::layout::LayoutCx::new(self.tcx).needs_drop(ty)
    }

    /// Whether it's a type with a `Drop` of its own.
    pub fn needs_drop_itself(&self, ty: Type) -> bool {
        matches!(*ty.kind(), Kind::Adt(def, _) if self.tcx.has_drop_impl(def))
    }

    /// Whether dropping it does something people wait for (locks, files), not only free memory.
    pub fn has_significant_drop(&self, ty: Type) -> bool {
        match *ty.kind() {
            Kind::Adt(def, args) => {
                if self.std_ty(ty).is_some_and(|name| {
                    matches!(
                        name,
                        "MutexGuard"
                            | "RwLockReadGuard"
                            | "RwLockWriteGuard"
                            | "Ref"
                            | "RefMut"
                            | "MappedMutexGuard"
                            | "ReentrantLockGuard"
                            | "PeekMut"
                    )
                }) {
                    return true;
                }
                let is_std = self.std_ty(ty).is_some();
                if !is_std && self.tcx.has_drop_impl(def) {
                    return true;
                }
                (args.as_slice().iter())
                    .any(|arg| arg.as_ty().is_some_and(|ty| self.has_significant_drop(ty)))
                    || (!is_std
                        && self.tcx.adt_def(def).variants.iter().any(|variant| {
                            variant
                                .fields
                                .iter()
                                .any(|field| field.ty != ty && self.drop_of_field(field.ty))
                        }))
            }
            Kind::Tuple(types) => types
                .as_slice()
                .iter()
                .any(|&ty| self.has_significant_drop(ty)),
            Kind::Array(ty, _) | Kind::Slice(ty) => self.has_significant_drop(ty),
            _ => false,
        }
    }

    fn drop_of_field(&self, ty: Type) -> bool {
        matches!(*ty.kind(), Kind::Adt(def, _) if self.std_ty(ty).is_none() && self.tcx.has_drop_impl(def))
    }

    /// Whether a value of the type may hold a reference. Types here are without lifetimes, so
    /// a struct may if its definition has a lifetime.
    pub fn may_borrow(&self, ty: Type) -> bool {
        match *ty.kind() {
            Kind::Ref(..) | Kind::Dynamic(_) | Kind::Closure(..) | Kind::Coroutine(..) => true,
            Kind::Alias(..) | Kind::Param(..) => true,
            Kind::Adt(def, args) => {
                let has_lifetime = self.hir.get_item(def).is_none_or(|item| {
                    let (ItemKind::Struct { generics, .. }
                    | ItemKind::Union { generics, .. }
                    | ItemKind::Enum { generics, .. }) = &item.kind
                    else {
                        return true;
                    };
                    !generics.lifetimes.is_empty()
                });
                has_lifetime
                    || (args.as_slice().iter())
                        .any(|arg| arg.as_ty().is_some_and(|ty| self.may_borrow(ty)))
            }
            Kind::Tuple(types) => types.as_slice().iter().any(|&ty| self.may_borrow(ty)),
            Kind::Array(ty, _) | Kind::Slice(ty) => self.may_borrow(ty),
            _ => false,
        }
    }

    pub fn peel_refs(&self, mut ty: Type) -> Type {
        while let Kind::Ref(inner, _) = *ty.kind() {
            ty = inner;
        }
        ty
    }

    // ---------------------------------------------------------------------------------------
    // Source text

    pub fn snippet(&self, span: Span) -> &'static str {
        source_map().snippet(span).unwrap_or("..")
    }

    /// The spaces in front of what starts a line.
    pub fn indent(&self, span: Span) -> String {
        let Some(file) = source_map().file_of(span.lo) else {
            return String::new();
        };
        let before = self.snippet(Span {
            lo: file.start,
            hi: span.lo,
            ..span
        });
        let line = &before[before.rfind('\n').map_or(0, |at| at + 1)..];
        line.chars().take_while(|c| c.is_whitespace()).collect()
    }

    /// Without the spaces at its end.
    pub fn trimmed(&self, span: Span) -> Span {
        let text = self.snippet(span);
        Span {
            hi: span.lo + text.trim_end().len() as u32,
            ..span
        }
    }

    /// Whether there's a comment in the text.
    pub fn has_comment(&self, span: Span) -> bool {
        has_comment(self.snippet(span))
    }
}

/// Whether a segment has arguments, none of them `_`.
fn has_all_args(segment: &PathSegment) -> bool {
    fn is_whole(ty: &Ty) -> bool {
        match &ty.kind {
            TyKind::Infer => false,
            TyKind::Path(QPath::Resolved(_, path)) => {
                (path.segments.iter().filter_map(|s| s.args.as_ref())).all(|args| args_whole(args))
            }
            TyKind::Ref(_, _, ty) | TyKind::Ptr(_, ty) | TyKind::Slice(ty) => is_whole(ty),
            TyKind::Array(ty, _) => is_whole(ty),
            TyKind::Tup(types) => types.iter().all(is_whole),
            _ => true,
        }
    }
    fn args_whole(args: &GenericArgs) -> bool {
        args.args.iter().all(|arg| match arg {
            GenericArg::Type(ty) => is_whole(ty),
            GenericArg::Const(ConstArg::Infer) | GenericArg::Infer => false,
            GenericArg::Const(_) => true,
        })
    }
    segment
        .args
        .as_ref()
        .is_some_and(|args| !args.args.is_empty() && args_whole(args))
}

pub fn has_comment(text: &str) -> bool {
    !comments(text).is_empty()
}

/// The comments in source text.
pub fn comments(text: &str) -> Vec<&str> {
    let mut found = Vec::new();
    if !text.contains("//") && !text.contains("/*") {
        return found;
    }
    let bytes = text.as_bytes();
    let mut at = 0;
    while at < bytes.len() {
        match bytes[at] {
            b'"' => {
                // Raw strings end where as many `#` follow the quote as came before it.
                let hashes = bytes[..at].iter().rev().take_while(|b| **b == b'#').count();
                let is_raw = at > hashes && bytes[at - hashes - 1] == b'r';
                at += 1;
                while at < bytes.len() {
                    if bytes[at] == b'\\' && !is_raw {
                        at += 1;
                    } else if bytes[at] == b'"'
                        && (!is_raw
                            || bytes[at + 1..].iter().take_while(|b| **b == b'#').count() >= hashes)
                    {
                        break;
                    }
                    at += 1;
                }
            }
            b'\'' if bytes.get(at + 1) == Some(&b'\\') => at += 2,
            b'\'' if bytes.get(at + 2) == Some(&b'\'') => at += 2,
            b'/' if bytes.get(at + 1) == Some(&b'/') => {
                let end = text[at..]
                    .find('\n')
                    .map_or(text.len(), |length| at + length);
                found.push(text[at..end].trim_end());
                at = end;
            }
            b'/' if bytes.get(at + 1) == Some(&b'*') => {
                let end = text[at..]
                    .find("*/")
                    .map_or(text.len(), |length| at + length + 2);
                found.push(&text[at..end]);
                at = end - 1;
            }
            _ => {}
        }
        at += 1;
    }
    found
}

/// For the rules about a body.
pub struct BodyCx<'a> {
    pub cx: Cx<'a>,
    pub id: BodyId,
    pub body: &'a Body,
    pub types: Arc<TypeckResults>,
    pub links: Links,
}

impl<'a> std::ops::Deref for BodyCx<'a> {
    type Target = Cx<'a>;
    fn deref(&self) -> &Cx<'a> {
        &self.cx
    }
}

/// A method call.
#[derive(Clone, Copy)]
pub struct Method<'b> {
    pub name: &'static str,
    pub name_span: Span,
    pub receiver: ExprId,
    pub args: &'b [ExprId],
}

pub struct ForLoop {
    pub pat: PatId,
    pub iter: ExprId,
    pub body: ExprId,
    pub id: LoopId,
}

pub struct Range {
    pub start: Option<ExprId>,
    pub end: Option<ExprId>,
    pub closed: bool,
}

impl<'a> BodyCx<'a> {
    pub fn new(cx: Cx<'a>, id: BodyId) -> BodyCx<'a> {
        let body = cx.hir.body(id);
        BodyCx {
            types: cx.tcx.typeck(id),
            links: tree::links(body),
            id,
            body,
            cx,
        }
    }

    pub fn kind(&self, e: ExprId) -> &'a ExprKind {
        &self.body.expr(e).kind
    }

    pub fn span(&self, e: ExprId) -> Span {
        self.body.expr(e).span
    }

    /// Whether a macro wrote it, or put it together.
    pub fn is_macro(&self, e: ExprId) -> bool {
        self.span(e).from_expansion() || self.levels.is_mixed(self.span(e))
    }

    pub fn pat(&self, p: PatId) -> &'a PatKind {
        &self.body.pat(p).kind
    }

    pub fn pat_span(&self, p: PatId) -> Span {
        self.body.pat(p).span
    }

    /// Whether desugaring made it up.
    pub fn is_made_up(&self, e: ExprId) -> bool {
        self.links.made_up[e.index()]
    }

    /// The type as the expression is written.
    pub fn ty(&self, e: ExprId) -> Type {
        self.types.expr_ty(e)
    }

    /// The type that what's around it sees.
    pub fn ty_adjusted(&self, e: ExprId) -> Type {
        self.types.expr_ty_adjusted(e)
    }

    pub fn is_adjusted(&self, e: ExprId) -> bool {
        self.types
            .adjustments
            .get(&e)
            .is_some_and(|steps| !steps.is_empty())
    }

    pub fn parent(&self, e: ExprId) -> Option<ExprId> {
        self.links.of[e.index()].parent
    }

    pub fn role(&self, e: ExprId) -> Role {
        self.links.of[e.index()].role
    }

    /// The expressions around it, innermost first.
    pub fn around(&self, e: ExprId) -> impl Iterator<Item = ExprId> {
        std::iter::successors(self.parent(e), |&e| self.parent(e))
    }

    /// The nearest expression around it that somebody wrote.
    pub fn real_parent(&self, e: ExprId) -> Option<ExprId> {
        self.around(e).find(|&e| !self.is_made_up(e))
    }

    fn set_of(&self, e: ExprId) -> SetId {
        if !self.levels.has_nodes() {
            return self.set;
        }
        std::iter::once(e)
            .chain(self.around(e))
            .find_map(|e| self.levels.of_node(self.span(e)))
            .unwrap_or(self.set)
    }

    /// Reports something about an expression.
    pub fn lint(&self, e: ExprId, finding: Finding) {
        // A statement's attributes hold for all of it.
        let own = self.levels.of_node(finding.span);
        self.emit_at(own.unwrap_or_else(|| self.set_of(e)), finding);
    }

    /// Reports something about a pattern (or another part of the body with that span).
    pub fn lint_pat(&self, p: PatId, finding: Finding) {
        let set = self.levels.of_node(self.pat_span(p)).unwrap_or(self.set);
        self.emit_at(set, finding);
    }

    /// Reports that an expression should be written another way.
    pub fn replace(&self, lint: LintId, e: ExprId, message: &str, help: &str, text: String) {
        if self.wants(lint) {
            let span = self.span(e);
            let finding = Finding::new(lint, span, message);
            self.lint(e, finding.suggest(help, span, text, Applicability::Exact));
        }
    }

    /// The same, for a fix that may need a second look.
    pub fn replace_maybe(&self, lint: LintId, e: ExprId, message: &str, help: &str, text: String) {
        if self.wants(lint) {
            let span = self.span(e);
            let finding = Finding::new(lint, span, message);
            self.lint(e, finding.suggest(help, span, text, Applicability::Maybe));
        }
    }

    /// From the name of a method to the end of the call.
    /// What a method call adds to its receiver: `.name(…)`.
    pub fn tail_span(&self, e: ExprId, method: &Method<'_>) -> Span {
        let start = self.span(method.receiver).hi;
        let gap = self.snippet(self.span(e).with_lo(start).with_hi(method.name_span.lo));
        self.span(e)
            .with_lo(start + gap.rfind('.').unwrap_or_default() as u32)
    }

    pub fn call_span(&self, e: ExprId, method: &Method<'_>) -> Span {
        Span {
            lo: method.name_span.lo,
            ..self.span(e)
        }
    }

    /// Reports that the last call can go: `help` says so.
    pub fn drop_call(&self, lint: LintId, e: ExprId, m: &Method<'_>, message: &str, help: &str) {
        if self.wants(lint) {
            let span = Span {
                lo: self.span(m.receiver).hi,
                ..self.span(e)
            };
            let finding = Finding::new(lint, span, message);
            self.lint(e, finding.suggest(help, span, "", Applicability::Exact));
        }
    }

    /// Reports that a call and the one before it can be a single call.
    pub fn merge_calls(
        &self,
        lint: LintId,
        e: ExprId,
        first: &Method<'_>,
        message: &str,
        help: &str,
        text: String,
    ) {
        if self.wants(lint) {
            let span = self.call_span(e, first);
            let finding = Finding::new(lint, span, message);
            self.lint(e, finding.suggest(help, span, text, Applicability::Exact));
        }
    }

    /// The name of the standard library's function that a path means.
    pub fn std_path(&self, e: ExprId) -> Option<&'static str> {
        self.std_name(self.path_def(e)?)
    }

    pub fn is_on(&self, e: ExprId, lint: LintId) -> bool {
        self.wants(lint) && self.levels.is_on(self.set_of(e), lint)
    }

    /// Whether the code has to be `const`.
    pub fn in_const(&self, e: ExprId) -> bool {
        let is_const = match self.body.kind {
            BodyKind::Fn => matches!(&self.hir.get_item(self.def).map(|item| &item.kind),
                Some(ItemKind::Fn(f)) if f.sig.is_const),
            _ => true,
        };
        is_const
            || self
                .around(e)
                .any(|e| matches!(self.kind(e), ExprKind::ConstBlock(_)))
    }

    // ---------------------------------------------------------------------------------------
    // Shapes

    /// Without the blocks that hold nothing but it.
    pub fn peel_blocks(&self, mut e: ExprId) -> ExprId {
        while let ExprKind::Block(block, None) = self.kind(e)
            && block.stmts.is_empty()
            && !block.unsafe_
            && block.scope.is_none()
            && let Some(tail) = block.tail
        {
            e = tail;
        }
        e
    }

    /// The same, also for `unsafe` ones.
    pub fn peel_unsafe(&self, mut e: ExprId) -> ExprId {
        while let ExprKind::Block(block, None) = self.kind(e)
            && block.stmts.is_empty()
            && let Some(tail) = block.tail
        {
            e = tail;
        }
        e
    }

    /// The same, also for a block with one statement.
    pub fn peel_stmt_block(&self, e: ExprId) -> ExprId {
        let e = self.peel_blocks(e);
        if let ExprKind::Block(block, None) = self.kind(e)
            && !block.unsafe_
            && block.scope.is_none()
            && block.tail.is_none()
            && let [stmt] = block.stmts.as_slice()
            && let StmtKind::Expr(e) = stmt.kind
        {
            return self.peel_stmt_block(e);
        }
        e
    }

    pub fn peel_refs_of(&self, mut e: ExprId) -> ExprId {
        while let ExprKind::AddrOf(BorrowKind::Ref, _, inner) = self.kind(e) {
            e = *inner;
        }
        e
    }

    pub fn method(&self, e: ExprId) -> Option<Method<'a>> {
        match self.kind(e) {
            ExprKind::MethodCall {
                receiver,
                segment,
                args,
            } => Some(Method {
                name: segment.ident.as_str(),
                name_span: segment.ident.span,
                receiver: *receiver,
                args,
            }),
            _ => None,
        }
    }

    /// What a method call or a call of a function by its name calls.
    pub fn callee(&self, e: ExprId) -> Option<DefId> {
        match self.kind(e) {
            ExprKind::MethodCall { .. } => Some(self.types.type_dependent.get(&e)?.def),
            ExprKind::Call(f, _) => self.path_def(*f),
            _ => None,
        }
    }

    /// The definition that a path expression means.
    pub fn path_def(&self, e: ExprId) -> Option<DefId> {
        match self.kind(e) {
            ExprKind::Path(QPath::Resolved(_, path)) => match path.res {
                Res::Def(_, def) => Some(def),
                _ => None,
            },
            ExprKind::Path(QPath::TypeRelative(..)) => Some(self.types.type_dependent.get(&e)?.def),
            ExprKind::Path(QPath::LangItem(name, _)) => self.hir.lang_items.get(name).copied(),
            _ => None,
        }
    }

    pub fn path_res(&self, e: ExprId) -> Option<Res> {
        match self.kind(e) {
            ExprKind::Path(QPath::Resolved(_, path)) => Some(path.res),
            _ => None,
        }
    }

    /// The name of what's called, if it's of the standard library (see [`Cx::std_name`]).
    pub fn std_call(&self, e: ExprId) -> Option<&'static str> {
        self.std_name(self.callee(e)?)
    }

    /// A call of the standard library's method with this name.
    pub fn std_method(&self, e: ExprId, name: &str) -> Option<Method<'a>> {
        let method = self.method(e)?;
        // The name of the method first: it's cheaper to compare.
        (name.ends_with(method.name) && self.std_call(e) == Some(name)).then_some(method)
    }

    pub fn local(&self, e: ExprId) -> Option<LocalId> {
        match self.path_res(e)? {
            Res::Local(local) => Some(LocalId(local)),
            _ => None,
        }
    }

    /// The local that a pattern binds, if that's all it does.
    pub fn pat_local(&self, p: PatId) -> Option<LocalId> {
        match self.pat(p) {
            PatKind::Binding {
                local, sub: None, ..
            } => Some(*local),
            _ => None,
        }
    }

    /// The name of a variant or constructor of the standard library that a pattern or path
    /// means (`Some`, `None`, `Ok`, `Err`).
    pub fn variant(&self, path: &QPath) -> Option<&'static str> {
        let def = match path {
            QPath::LangItem(name, _) => return Some(name.as_str()),
            QPath::Resolved(_, path) => match path.res {
                Res::Def(DefKind::Variant | DefKind::Ctor(..), def) => def,
                _ => return None,
            },
            QPath::TypeRelative(..) => return None,
        };
        let name = self.hir.name(def).as_str();
        let parent = self.hir.parent(def)?;
        let is_std = self.inputs.std_names.is_std(self.tcx, parent);
        (is_std && matches!(self.hir.name(parent).as_str(), "Option" | "Result")).then_some(name)
    }

    /// `Some(x)` and the like: the name and what's in it.
    pub fn wrapped(&self, e: ExprId) -> Option<(&'static str, ExprId)> {
        match self.kind(e) {
            ExprKind::Call(f, args) if args.len() == 1 => match self.kind(*f) {
                ExprKind::Path(path) => Some((self.variant(path)?, args[0])),
                _ => None,
            },
            _ => None,
        }
    }

    pub fn is_none(&self, e: ExprId) -> bool {
        matches!(self.kind(e), ExprKind::Path(path) if self.variant(path) == Some("None"))
    }

    /// `Some(p)` as a pattern.
    pub fn wrapped_pat(&self, p: PatId) -> Option<(&'static str, PatId)> {
        match self.pat(p) {
            PatKind::TupleStruct { path, pats, .. } if pats.len() == 1 => {
                Some((self.variant(path)?, pats[0]))
            }
            _ => None,
        }
    }

    /// The locals that a pattern binds.
    pub fn bindings(&self, p: PatId) -> Vec<LocalId> {
        let mut found = Vec::new();
        let mut left = vec![p];
        while let Some(p) = left.pop() {
            if let PatKind::Binding { local, .. } = self.pat(p) {
                found.push(*local);
            }
            left.extend(self.body.pat_children(p));
        }
        found
    }

    /// Whether a pattern doesn't fit every value of its type. Names of constants and of
    /// variants count.
    pub fn is_refutable(&self, p: PatId) -> bool {
        match self.pat(p) {
            PatKind::Lit(_) | PatKind::Range { .. } => true,
            PatKind::Path(path) => !self.is_struct(path),
            PatKind::TupleStruct { path, .. } | PatKind::Struct { path, .. }
                if !self.is_struct(path) =>
            {
                true
            }
            PatKind::Slice {
                before,
                after,
                has_rest,
                ..
            } => {
                let len = before.len() + after.len();
                let fits = match self.peel_refs(self.types.pat_tys[p.index()]).kind() {
                    Kind::Array(_, size) => size
                        .try_to_usize()
                        .is_some_and(|size| *has_rest || size == len as u64),
                    _ => *has_rest && len == 0,
                };
                !fits
                    || self
                        .body
                        .pat_children(p)
                        .into_iter()
                        .any(|p| self.is_refutable(p))
            }
            _ => self
                .body
                .pat_children(p)
                .into_iter()
                .any(|p| self.is_refutable(p)),
        }
    }

    fn is_struct(&self, path: &QPath) -> bool {
        let QPath::Resolved(_, path) = path else {
            return false;
        };
        match path.res {
            Res::Def(DefKind::Struct | DefKind::Ctor(CtorOf::Struct, _), _) => true,
            Res::SelfCtor(_) | Res::SelfTyAlias { .. } => true,
            _ => false,
        }
    }

    pub fn unit_pat(&self, p: PatId) -> Option<&'static str> {
        match self.pat(p) {
            PatKind::Path(path) => self.variant(path),
            _ => None,
        }
    }

    pub fn for_loop(&self, e: ExprId) -> Option<ForLoop> {
        if self.is_made_up(e) {
            return None;
        }
        let ExprKind::Match {
            scrutinee,
            arms,
            source: MatchSource::ForLoop,
        } = self.kind(e)
        else {
            return None;
        };
        let ExprKind::Call(_, args) = self.kind(*scrutinee) else {
            return None;
        };
        let ExprKind::Loop { body, id, .. } = self.kind(arms[0].body) else {
            return None;
        };
        let StmtKind::Expr(next) = body.stmts.first()?.kind else {
            return None;
        };
        let ExprKind::Match { arms, .. } = self.kind(next) else {
            return None;
        };
        let PatKind::TupleStruct { pats, .. } = self.pat(arms[1].pat) else {
            return None;
        };
        Some(ForLoop {
            pat: pats[0],
            iter: args[0],
            body: arms[1].body,
            id: *id,
        })
    }

    /// The condition and body of a `while` loop.
    pub fn while_loop(&self, e: ExprId) -> Option<(ExprId, ExprId)> {
        let ExprKind::Loop {
            body,
            source: LoopSource::While,
            ..
        } = self.kind(e)
        else {
            return None;
        };
        match self.kind(body.tail?) {
            ExprKind::If { cond, then, .. } => Some((*cond, *then)),
            _ => None,
        }
    }

    /// What `?` is written after.
    pub fn tried(&self, e: ExprId) -> Option<ExprId> {
        match self.kind(e) {
            ExprKind::Match {
                scrutinee,
                source: MatchSource::Try,
                ..
            } => match self.kind(*scrutinee) {
                ExprKind::Call(_, args) => args.first().copied(),
                _ => None,
            },
            _ => None,
        }
    }

    pub fn range(&self, e: ExprId) -> Option<Range> {
        match self.kind(e) {
            ExprKind::Struct {
                path: QPath::LangItem(name, _),
                fields,
                ..
            } => {
                let field = |wanted: &str| {
                    let is_it = |field: &&ExprField| field.name.as_str() == wanted;
                    fields.iter().find(is_it).map(|field| field.expr)
                };
                Some(Range {
                    start: field("start"),
                    end: field("end"),
                    closed: name.as_str() == "RangeToInclusive",
                })
            }
            ExprKind::Path(QPath::LangItem(name, _)) if name.as_str() == "RangeFull" => {
                Some(Range {
                    start: None,
                    end: None,
                    closed: false,
                })
            }
            ExprKind::Call(f, args) if args.len() == 2 => match self.kind(*f) {
                ExprKind::Path(QPath::LangItem(name, _))
                    if name.as_str() == "range_inclusive_new" =>
                {
                    Some(Range {
                        start: Some(args[0]),
                        end: Some(args[1]),
                        closed: true,
                    })
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub fn is_unit(&self, e: ExprId) -> bool {
        match self.kind(e) {
            ExprKind::Tuple(es) => es.is_empty(),
            ExprKind::Block(block, None) => block.stmts.is_empty() && block.tail.is_none(),
            _ => false,
        }
    }

    /// The parameter and body of a closure with one of each.
    pub fn closure1(&self, e: ExprId) -> Option<(PatId, ExprId)> {
        match self.kind(e) {
            ExprKind::Closure(id) => {
                let closure = &self.body.closures[id.index()];
                match (closure.kind, closure.params.as_slice()) {
                    (ClosureKind::Closure, [(pat, _)]) => Some((*pat, closure.body)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Whether it's `|x| x` or `identity`.
    pub fn is_identity(&self, f: ExprId) -> bool {
        if let Some(def) = self.path_def(f) {
            return self.std_name(def) == Some("convert::identity");
        }
        self.closure1(f).is_some_and(|(pat, body)| {
            let body = self.peel_blocks(body);
            !self.is_adjusted(body) && self.mirrors(pat, body)
        })
    }

    /// Whether an expression builds again what a pattern took apart.
    pub fn mirrors(&self, pat: PatId, e: ExprId) -> bool {
        if self
            .types
            .pat_adjustments
            .get(&pat)
            .is_some_and(|refs| !refs.is_empty())
        {
            return false;
        }
        match (self.pat(pat), self.kind(e)) {
            (
                PatKind::Binding {
                    mode: BindingMode::Value { .. },
                    local,
                    sub: None,
                },
                _,
            ) => self.local(e) == Some(*local),
            (PatKind::Tuple { pats, rest: None }, ExprKind::Tuple(es)) => {
                pats.len() == es.len() && pats.iter().zip(es).all(|(&pat, &e)| self.mirrors(pat, e))
            }
            _ => false,
        }
    }

    /// The pattern of the `let` that an expression is the initializer of, with its type.
    pub fn let_of(&self, e: ExprId) -> Option<(PatId, Option<&'a Ty>)> {
        if self.role(e) != Role::Init {
            return None;
        }
        let (ExprKind::Block(block, _) | ExprKind::Loop { body: block, .. }) =
            self.kind(self.parent(e)?)
        else {
            return None;
        };
        block.stmts.iter().find_map(|stmt| match &stmt.kind {
            StmtKind::Let { pat, ty, init, .. } if *init == Some(e) => Some((*pat, ty.as_ref())),
            _ => None,
        })
    }

    /// Whether the type of an expression doesn't hang on what's done with it. After clippy's
    /// `expr_type_is_certain`.
    pub fn is_certain(&self, e: ExprId) -> bool {
        match self.kind(e) {
            ExprKind::Lit(lit) => {
                !matches!(lit.kind, LitKind::Integer | LitKind::Float)
                    || !lit.suffix.as_str().is_empty()
            }
            ExprKind::Path(QPath::Resolved(_, path)) => match path.res {
                Res::Local(local) => self.is_local_certain(LocalId(local)),
                Res::Def(DefKind::Const | DefKind::Static { .. } | DefKind::AssocConst, _) => true,
                Res::ConstParam { .. } => true,
                Res::Def(_, def) => {
                    self.tcx.generics_of(def).count() == 0
                        || path.segments.iter().any(|segment| has_all_args(segment))
                }
                _ => false,
            },
            ExprKind::Path(QPath::TypeRelative(ty, segment)) => {
                let is_generic = self
                    .path_def(e)
                    .is_none_or(|def| self.tcx.generics_of(def).own_count() != 0);
                (!is_generic || has_all_args(segment)) && self.is_ty_certain(ty)
            }
            ExprKind::Call(f, args) => {
                self.is_certain(*f)
                    || matches!(self.path_res(*f), Some(Res::Def(DefKind::Ctor(..), _)))
                        && !args.is_empty()
                        && args.iter().all(|&arg| self.is_certain(arg))
                        && self.wrapped(e).is_none_or(|(name, _)| name == "Some")
            }
            ExprKind::MethodCall {
                receiver, segment, ..
            } => {
                let is_generic = self.callee(e).is_none_or(|def| {
                    let of_trait = self
                        .hir
                        .parent(def)
                        .filter(|&of| self.hir.def_kind(of) == DefKind::Trait);
                    self.tcx.generics_of(def).own_count() != 0
                        || of_trait.is_some_and(|of| self.tcx.generics_of(of).count() > 1)
                });
                (!is_generic || has_all_args(segment)) && self.is_certain(*receiver)
            }
            ExprKind::Field(base, _) => self.is_certain(*base),
            ExprKind::Index(base, _, _) => self.is_certain(*base),
            ExprKind::AddrOf(_, _, inner) | ExprKind::Unary(_, inner) => self.is_certain(*inner),
            ExprKind::Tuple(es) => es.iter().all(|&e| self.is_certain(e)),
            ExprKind::Array(es) => es.iter().any(|&e| self.is_certain(e)),
            ExprKind::Cast(_, ty) => self.is_ty_certain(ty),
            ExprKind::Struct { .. } => match self.ty(e).kind() {
                Kind::Adt(_, args) => args.is_empty(),
                _ => false,
            },
            ExprKind::Block(block, _) => block.tail.is_some_and(|tail| self.is_certain(tail)),
            ExprKind::If { then, els, .. } => {
                self.is_certain(*then) || els.is_some_and(|els| self.is_certain(els))
            }
            ExprKind::Match { arms, .. } => match self.tried(e) {
                Some(e) => self.is_certain(e),
                None => arms.iter().any(|arm| self.is_certain(arm.body)),
            },
            _ => false,
        }
    }

    /// Whether something generic is called in it that may only be told by its use what to give.
    pub fn hangs_on_use(&self, e: ExprId) -> bool {
        !self.is_certain(e)
            && tree::any(self.body, e, &mut |e| {
                self.callee(e).is_some_and(|def| {
                    !matches!(self.hir.def_kind(def), DefKind::Ctor(..))
                        && self.tcx.generics_of(def).own_count() != 0
                        && !matches!(self.kind(e), ExprKind::MethodCall { segment, .. } if segment.args.is_some())
                })
            })
    }

    pub fn is_local_certain(&self, local: LocalId) -> bool {
        let pat = self.body.local(local).pat;
        if self.body.kind == BodyKind::Fn && self.body.params.contains(&pat) {
            return true;
        }
        if let Some((init, ty)) = self.let_with(pat) {
            return match ty {
                Some(ty) => self.is_ty_certain(ty),
                None => init.is_some_and(|init| self.is_certain(init)),
            };
        }
        false
    }

    /// The span of the `let` that an expression is the initializer of.
    pub fn stmt_of(&self, e: ExprId) -> Option<Span> {
        let (ExprKind::Block(block, _) | ExprKind::Loop { body: block, .. }) =
            self.kind(self.parent(e)?)
        else {
            return None;
        };
        block.stmts.iter().find_map(|stmt| match stmt.kind {
            StmtKind::Let { init, .. } if init == Some(e) => Some(stmt.span),
            StmtKind::Expr(own) if own == e => Some(stmt.span),
            _ => None,
        })
    }

    /// Whether a pattern in `whole` is written as a field's name alone.
    pub fn is_short_field(&self, whole: PatId, p: PatId) -> bool {
        if let PatKind::Struct { fields, .. } = self.pat(whole)
            && let Some(field) = fields.iter().find(|field| field.pat == p)
        {
            return field.name.span.lo == self.pat_span(p).lo;
        }
        self.body
            .pat_children(whole)
            .into_iter()
            .any(|child| self.is_short_field(child, p))
    }

    /// Whether a local is changed, or borrowed to be.
    pub fn uses_mutably(&self, e: ExprId, local: LocalId) -> bool {
        tree::any(self.body, e, &mut |e| {
            if self.local(e) != Some(local) {
                return false;
            }
            let steps = self.types.adjustments.get(&e).into_iter().flatten();
            let is_borrowed = steps
                .into_iter()
                .any(|step| matches!(step.kind, urc_ty::typeck::Adjust::Borrow(Mutability::Mut)));
            // A part of it is changed.
            let mut e = e;
            while let Some(parent) = self.parent(e)
                && let ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Unary(UnOp::Deref, _) =
                    self.kind(parent)
                && !matches!(self.role(e), Role::Right | Role::Arg(_))
            {
                e = parent;
            }
            let steps = self.types.adjustments.get(&e).into_iter().flatten();
            let is_borrowed = is_borrowed
                || steps.into_iter().any(|step| {
                    matches!(step.kind, urc_ty::typeck::Adjust::Borrow(Mutability::Mut))
                });
            is_borrowed
                || match (self.parent(e).map(|parent| self.kind(parent)), self.role(e)) {
                    (Some(ExprKind::Assign(..) | ExprKind::AssignOp(..)), Role::Left) => true,
                    (Some(ExprKind::AddrOf(_, Mutability::Mut, _)), _) => true,
                    _ => false,
                }
        })
    }

    pub fn in_closure(&self, e: ExprId) -> bool {
        self.around(e)
            .any(|up| matches!(self.kind(up), ExprKind::Closure(_)))
    }

    /// Whether a variable, or a part of it, is given away somewhere.
    pub fn is_moved(&self, local: LocalId) -> bool {
        (0..self.body.exprs.len() as u32)
            .map(ExprId)
            .filter(|&e| self.local(e) == Some(local))
            .any(|mut e| {
                loop {
                    if self.is_adjusted(e) {
                        return false;
                    }
                    let Some(parent) = self.parent(e) else {
                        return true;
                    };
                    match self.kind(parent) {
                        ExprKind::Field(..) => e = parent,
                        ExprKind::AddrOf(..)
                        | ExprKind::Unary(UnOp::Deref, _)
                        | ExprKind::Let { .. }
                        | ExprKind::FormatArgs(_) => return false,
                        ExprKind::Match {
                            scrutinee,
                            source: MatchSource::Normal,
                            ..
                        } if *scrutinee == e => return false,
                        ExprKind::Index(..) if self.role(e) == Role::Receiver => return false,
                        ExprKind::Assign(..) | ExprKind::AssignOp(..)
                            if self.role(e) == Role::Left =>
                        {
                            return false;
                        }
                        _ => return !self.is_copy(self.ty(e)),
                    }
                }
            })
    }

    pub fn is_unsafe_fn(&self, f: ExprId) -> bool {
        match *self.ty(f).kind() {
            Kind::FnDef(def, _) => self.tcx.fn_sig(def).unsafe_,
            Kind::FnPtr(sig) => sig.unsafe_,
            _ => false,
        }
    }

    /// The initializer and type of the `let` whose pattern this is.
    pub fn let_with(&self, pat: PatId) -> Option<(Option<ExprId>, Option<&'a Ty>)> {
        self.body.exprs.iter().find_map(|e| {
            let (ExprKind::Block(block, _) | ExprKind::Loop { body: block, .. }) = &e.kind else {
                return None;
            };
            block.stmts.iter().find_map(|stmt| match &stmt.kind {
                StmtKind::Let {
                    pat: p, ty, init, ..
                } if *p == pat => Some((*init, ty.as_ref())),
                _ => None,
            })
        })
    }

    /// What a variable that never changes was set to, or the expression itself.
    pub fn initializer(&self, mut e: ExprId) -> ExprId {
        while let Some(local) = self.local(e)
            && let pat = self.body.local(local).pat
            && matches!(
                self.pat(pat),
                PatKind::Binding {
                    mode: BindingMode::Value { mutable: false },
                    ..
                }
            )
            && let Some((Some(init), _)) = self.let_with(pat)
        {
            e = init;
        }
        e
    }

    fn is_ty_certain(&self, ty: &Ty) -> bool {
        match &ty.kind {
            TyKind::Path(QPath::Resolved(_, path)) => {
                let Some(segment) = path.segments.last() else {
                    return false;
                };
                match path.res {
                    Res::Def(DefKind::Struct | DefKind::Enum | DefKind::Union, def) => {
                        self.tcx.generics_of(def).count() == 0 || has_all_args(segment)
                    }
                    Res::Def(DefKind::Trait, _) => false,
                    _ => true,
                }
            }
            TyKind::Path(_) => false,
            TyKind::Ref(_, _, ty)
            | TyKind::Ptr(_, ty)
            | TyKind::Slice(ty)
            | TyKind::Array(ty, _) => self.is_ty_certain(ty),
            TyKind::Tup(types) => types.iter().all(|ty| self.is_ty_certain(ty)),
            TyKind::Infer => false,
            _ => true,
        }
    }

    pub fn lit(&self, e: ExprId) -> Option<&'a Lit> {
        match self.kind(e) {
            ExprKind::Lit(lit) => Some(lit),
            _ => None,
        }
    }

    /// The value of an integer literal.
    pub fn int_lit(&self, e: ExprId) -> Option<u128> {
        let lit = self.lit(e)?;
        match lit.kind {
            LitKind::Integer => urc_ty::consteval::parse_int_lit(lit.symbol.as_str()),
            _ => None,
        }
    }

    pub fn is_lit(&self, e: ExprId, value: u128) -> bool {
        self.int_lit(e) == Some(value)
    }

    pub fn bool_lit(&self, e: ExprId) -> Option<bool> {
        match self.lit(e)? {
            lit if lit.kind == LitKind::Bool => Some(lit.symbol.as_str() == "true"),
            _ => None,
        }
    }

    /// The body of `|| …`.
    pub fn closure0(&self, e: ExprId) -> Option<ExprId> {
        match self.kind(e) {
            ExprKind::Closure(id) => {
                let closure = &self.body.closures[id.index()];
                (closure.kind == ClosureKind::Closure && closure.params.is_empty())
                    .then_some(closure.body)
            }
            _ => None,
        }
    }

    // ---------------------------------------------------------------------------------------
    // Uses

    pub fn uses(&self, e: ExprId, local: LocalId) -> bool {
        tree::any(self.body, e, &mut |e| self.local(e) == Some(local))
    }

    pub fn count_uses(&self, e: ExprId, local: LocalId) -> usize {
        let mut count = 0;
        tree::any(self.body, e, &mut |e| {
            count += (self.local(e) == Some(local)) as usize;
            false
        });
        count
    }

    /// Whether running it can leave the body or a loop around it.
    pub fn can_leave(&self, e: ExprId) -> bool {
        tree::any_here(self.body, e, &mut |e| {
            matches!(
                self.kind(e),
                ExprKind::Return(_)
                    | ExprKind::Break { .. }
                    | ExprKind::Continue { .. }
                    | ExprKind::Become(_)
                    | ExprKind::Yield(_)
                    | ExprKind::Await(_)
            )
        })
    }

    /// Whether the locals of a pattern, `ref` and all, are left as they are.
    pub fn binding(&self, p: PatId) -> Option<(LocalId, BindingMode)> {
        match self.pat(p) {
            PatKind::Binding {
                mode,
                local,
                sub: None,
            } => Some((*local, *mode)),
            _ => None,
        }
    }

    /// Whether a value in it that isn't moved on, dropped at the end of the statement, may
    /// borrow from a local: as the last expression of a block it could outlive that.
    pub fn leaves_temporary(&self, e: ExprId) -> bool {
        tree::any_here(self.body, e, &mut |e| {
            let is_new = matches!(
                self.kind(e),
                ExprKind::Call(..) | ExprKind::MethodCall { .. } | ExprKind::Struct { .. }
            );
            let is_kept = match self.role(e) {
                Role::Receiver => {
                    let steps = self.types.adjustments.get(&e);
                    steps.is_some_and(|steps| !steps.is_empty())
                        || self
                            .parent(e)
                            .is_some_and(|p| matches!(self.kind(p), ExprKind::Index(..)))
                }
                Role::Operand | Role::Scrutinee => true,
                _ => false,
            };
            is_new && is_kept && self.needs_drop(self.ty(e)) && self.may_borrow(self.ty(e))
        })
    }

    /// Whether its value is known when compiling: literals, constants and operators on them.
    pub fn is_constant(&self, e: ExprId) -> bool {
        !tree::any(self.body, e, &mut |e| match self.kind(e) {
            ExprKind::Lit(_) | ExprKind::Tuple(_) | ExprKind::Array(_) => false,
            ExprKind::Binary(..) | ExprKind::Unary(..) => self.types.overloaded.contains_key(&e),
            ExprKind::Cast(..) | ExprKind::AddrOf(..) => false,
            ExprKind::Block(block, None) => !block.stmts.is_empty(),
            ExprKind::Path(_) => !matches!(
                self.path_res(e),
                Some(Res::Def(
                    DefKind::Const | DefKind::AssocConst | DefKind::Ctor(..),
                    _
                ))
            ),
            ExprKind::Call(f, _) => {
                !matches!(self.path_res(*f), Some(Res::Def(DefKind::Ctor(..), _)))
            }
            _ => true,
        })
    }

    /// Whether the value would be converted to another type if it didn't have to be this one.
    pub fn has_coercion(&self, value: ExprId) -> bool {
        tree::any(self.body, value, &mut |e| {
            let is_told = e == value
                || match self.role(e) {
                    Role::Part | Role::Arm | Role::Tail | Role::Then | Role::Else => true,
                    Role::Operand => matches!(
                        self.parent(e).map(|p| self.kind(p)),
                        Some(ExprKind::AddrOf(..))
                    ),
                    Role::Arg(_) => self.parent(e).is_some_and(|call| match self.kind(call) {
                        ExprKind::Call(f, _) => match *self.ty(*f).kind() {
                            Kind::FnDef(def, _) => {
                                self.tcx.generics_of(def).count() != 0
                                    || matches!(
                                        self.path_res(*f),
                                        Some(Res::Def(DefKind::Ctor(..), _))
                                    )
                            }
                            _ => true,
                        },
                        _ => false,
                    }),
                    _ => false,
                };
            is_told && self.is_adjusted(e)
        })
    }

    /// Whether two pieces of code are written the same but for spaces and comments. Only
    /// that says whether macros in them that expand to nothing are the same.
    pub fn same_macros(&self, a: ExprId, b: ExprId) -> bool {
        let (a, b) = (self.text(a), self.text(b));
        let plain = |text: &str| {
            let mut plain = text.to_owned();
            for comment in comments(text) {
                plain = plain.replacen(comment, "", 1);
            }
            plain.retain(|c| !c.is_whitespace() && c != ';' && c != '{' && c != '}');
            plain
        };
        !a.contains('!') && !b.contains('!') || plain(a) == plain(b)
    }

    /// Whether an expression has no effects and always gives the same (or can't fail).
    pub fn is_pure(&self, e: ExprId) -> bool {
        !tree::any(self.body, e, &mut |e| match self.kind(e) {
            ExprKind::Lit(_)
            | ExprKind::Path(_)
            | ExprKind::Tuple(_)
            | ExprKind::Array(_)
            | ExprKind::Repeat(..)
            | ExprKind::Struct { .. }
            | ExprKind::Cast(..)
            | ExprKind::AddrOf(..)
            | ExprKind::Field(..)
            | ExprKind::Closure(_)
            | ExprKind::If { .. } => false,
            ExprKind::Block(block, None) => !block.stmts.is_empty(),
            ExprKind::Binary(..) | ExprKind::Unary(..) => self.types.overloaded.contains_key(&e),
            ExprKind::Index(..) => self.types.overloaded.contains_key(&e),
            ExprKind::Call(f, _) => !matches!(
                self.path_res(*f),
                Some(Res::Def(DefKind::Ctor(..), _) | Res::SelfCtor(_))
            ),
            ExprKind::MethodCall { .. } => !matches!(
                self.std_call(e),
                Some(
                    "slice::len"
                        | "str::len"
                        | "Vec::len"
                        | "String::len"
                        | "slice::is_empty"
                        | "str::is_empty"
                        | "Vec::is_empty"
                        | "String::is_empty"
                        | "Option::is_some"
                        | "Option::is_none"
                        | "Result::is_ok"
                        | "Result::is_err"
                        | "Option::as_ref"
                        | "Option::as_deref"
                        | "Vec::as_slice"
                        | "String::as_str"
                        | "str::as_bytes"
                )
            ),
            _ => true,
        })
    }

    // ---------------------------------------------------------------------------------------
    // Source text

    /// The text of an expression as somebody reading `ctxt`'s code sees it: the macro call it
    /// comes from, if it isn't written there.
    pub fn text_in(&self, e: ExprId, outer: Span) -> &'static str {
        self.snippet(self.span_in(e, outer))
    }

    /// Where that is.
    pub fn span_in(&self, e: ExprId, outer: Span) -> Span {
        let mut span = self.span(e);
        while span.ctxt != outer.ctxt {
            let origin = span.ctxt.outer_expn().data().call_site;
            if origin.is_dummy() || span.ctxt == urc_span::SyntaxContext::ROOT {
                break;
            }
            span = origin;
        }
        span
    }

    pub fn text(&self, e: ExprId) -> &'static str {
        self.snippet(self.span(e))
    }

    /// The text of an expression, in parentheses if what's put around it binds stronger.
    pub fn text_at(&self, e: ExprId, around: Prec, outer: Span) -> String {
        let text = self.text_in(e, outer);
        let is_macro = self.span(e).ctxt != outer.ctxt;
        match self.precedence(e) < around && !is_macro {
            true => format!("({text})"),
            false => text.to_owned(),
        }
    }

    pub fn precedence(&self, e: ExprId) -> Prec {
        if self.for_loop(e).is_none() && self.range(e).is_some() {
            return Prec::Range;
        }
        match self.kind(e) {
            ExprKind::Closure(_)
            | ExprKind::Return(_)
            | ExprKind::Break { .. }
            | ExprKind::Yield(_) => Prec::Jump,
            ExprKind::Assign(..) | ExprKind::AssignOp(..) => Prec::Assign,
            ExprKind::Binary(op, ..) => Prec::of(*op),
            ExprKind::Let { .. } => Prec::And,
            ExprKind::Cast(..) => Prec::Cast,
            ExprKind::Unary(..) | ExprKind::AddrOf(..) => Prec::Prefix,
            _ => Prec::Postfix,
        }
    }

    /// The negation of a condition, as text.
    pub fn negated(&self, e: ExprId, outer: Span) -> String {
        match self.kind(e) {
            ExprKind::Unary(UnOp::Not, inner) if self.ty(*inner) == Type::BOOL => {
                self.text_in(*inner, outer).to_owned()
            }
            ExprKind::Binary(op, a, b) if op.is_comparison() => {
                let is_total = !self.cx.peel_refs(self.ty(*a)).is_float()
                    && (matches!(op, BinOpKind::Eq | BinOpKind::Ne)
                        || self.implements(self.cx.peel_refs(self.ty(*a)), "Ord"));
                let op = match op {
                    BinOpKind::Eq => "!=",
                    BinOpKind::Ne => "==",
                    BinOpKind::Lt => ">=",
                    BinOpKind::Le => ">",
                    BinOpKind::Gt => "<=",
                    _ => "<",
                };
                if !is_total {
                    return format!("!({})", self.text_in(e, outer));
                }
                let prec = Prec::BitOr;
                format!(
                    "{} {op} {}",
                    self.text_at(*a, prec, outer),
                    self.text_at(*b, prec, outer)
                )
            }
            _ => format!("!{}", self.text_at(e, Prec::Prefix, outer)),
        }
    }

    /// Whether two expressions are written the same and mean the same.
    pub fn same(&self, a: ExprId, b: ExprId) -> bool {
        crate::same::Same::new(self).exprs(a, b)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Prec {
    Jump,
    Assign,
    Range,
    Or,
    And,
    Compare,
    BitOr,
    BitXor,
    BitAnd,
    Shift,
    Sum,
    Product,
    Cast,
    Prefix,
    Postfix,
}

impl Prec {
    pub fn of(op: BinOpKind) -> Prec {
        use BinOpKind::*;
        match op {
            Or => Prec::Or,
            And => Prec::And,
            Eq | Ne | Lt | Le | Gt | Ge => Prec::Compare,
            BitOr => Prec::BitOr,
            BitXor => Prec::BitXor,
            BitAnd => Prec::BitAnd,
            Shl | Shr => Prec::Shift,
            Add | Sub => Prec::Sum,
            Mul | Div | Rem => Prec::Product,
        }
    }
}
