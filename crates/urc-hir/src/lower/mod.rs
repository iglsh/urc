//! AST → HIR: items and their signatures, generics, types and paths.

mod asm;
mod bindings;
mod body;
mod format;
mod lifetimes;

use crate::hir::*;
use lifetimes::{Found, Rib};
use std::sync::atomic::{AtomicU32, Ordering};
use urc_resolve::cfg::{attr_item, attr_str_value};
use urc_resolve::{ItemNode, Ns, PathResult, Resolver};
use urc_span::{Diag, FxHashMap, Ident, Span, Symbol, SyntaxContext, kw};
use urc_syntax::ast;

/// Lowers every item of a resolved crate. `base` is what lowering the standard library alone
/// gave, for a resolver that goes on from there.
pub fn lower_crate(r: &Resolver<'_>, base: Option<Crate>) -> Crate {
    use rayon::prelude::*;
    let mut out = base.unwrap_or_default();
    let from = out.items.len();
    let n = r.defs.len();
    let next_body = AtomicU32::new(out.bodies.len() as u32);
    type Lowered = (Option<Item>, Vec<(BodyId, Body)>, Vec<(DefId, Span)>);
    let lowered: Vec<Lowered> = (from..n)
        .into_par_iter()
        // Path/hygiene lookups share read-mostly tables. Tiny parallel
        // partitions made ten workers slower than four through contention.
        // Bound this stage to four chunks without creating another pool.
        .with_min_len((n - from).div_ceil(4).max(128))
        .map(|i| {
            let def = DefId(i as u32);
            let mut cx = LowerCtx::new(r, def, &next_body, &out.items);
            let item = cx.lower_def(def);
            (item, cx.bodies, cx.library_uses)
        })
        .collect();
    out.library_uses = r.library_imports();
    let first_body = out.bodies.len();
    let mut bodies: Vec<Option<Body>> = Vec::new();
    bodies.resize_with(
        next_body.load(Ordering::Relaxed) as usize - first_body,
        || None,
    );
    for (index, (item, bs, uses)) in lowered.into_iter().enumerate() {
        let owner = DefId((from + index) as u32);
        let uses = uses.into_iter().map(|(def, span)| (owner, def, span));
        out.library_uses.extend(uses);
        if let Some(item) = &item {
            out.special.add(item);
        }
        out.items.push(item);
        for (id, b) in bs {
            bodies[id.index() - first_body] = Some(b);
        }
    }
    out.bodies.extend(
        bodies
            .into_iter()
            .map(|b| b.expect("every body id is used")),
    );

    let defs = &r.defs[from..];
    out.def_kinds.extend(defs.iter().map(|d| d.kind));
    out.def_parents.extend(defs.iter().map(|d| d.parent));
    out.def_names.extend(defs.iter().map(|d| d.name));
    out.def_spans.extend(defs.iter().map(|d| d.span));
    out.def_krates.extend(defs.iter().map(|d| d.krate.0));
    out.def_names[r.root.0 as usize] = r.defs[r.root.0 as usize].name;
    out.def_spans[r.root.0 as usize] = r.defs[r.root.0 as usize].span;
    let known = out.impls.len();
    out.impls.extend_from_slice(&r.impls[known..]);
    out.lang_items.clone_from(&r.lang_items);

    let krate_of = |root: &DefId| r.defs[root.0 as usize].krate;
    let entry_of = |root: &DefId| {
        r.test_harnesses.get(root).copied().or_else(|| {
            let main = (urc_span::sym::main, Ns::Value, SyntaxContext::ROOT);
            match r.modules.get(root)?.resolutions.get(&main)?.res {
                Res::Def(DefKind::Fn, d) => Some(d),
                _ => None,
            }
        })
    };
    fn each<T>(r: &Resolver<'_>, f: impl FnMut(&DefId) -> T) -> Vec<T> {
        r.crate_roots.iter().map(f).collect()
    }
    out.crate_features = each(r, |root| {
        let features = r.crate_features.get(&krate_of(root));
        features.cloned().unwrap_or_default()
    });
    out.source_crates = r
        .source_crates()
        .map(|(path, krate)| (path.to_owned(), krate))
        .collect();
    out.crate_entries = each(r, entry_of);
    out.crate_no_main = each(r, |root| r.crate_no_main.contains(&krate_of(root)));
    out.crate_editions = each(r, |&root| r.edition_of(root));
    let interface_cfg = |root: &DefId, name| {
        let krate = krate_of(root);
        let cfgs = r.crate_cfgs.get(&krate)?;
        (krate != urc_resolve::CrateNum::LOCAL && r.interface_crates.contains(&krate))
            .then(|| cfgs.contains(&(Symbol::intern(name), None)))
    };
    out.crate_overflow_checks = each(r, |root| interface_cfg(root, "overflow_checks"));
    out.crate_ub_checks = each(r, |root| interface_cfg(root, "ub_checks"));
    out.checked_crates = each(r, |root| r.checked_crates.contains(&krate_of(root)));
    out.interface_crates = each(r, |root| r.interface_crates.contains(&krate_of(root)));
    // The root, and what the base doesn't have.
    let new_scopes: Vec<DefId> = std::iter::once(r.root)
        .chain((from..n).map(|index| DefId(index as u32)))
        .filter(|def| r.modules.contains_key(def))
        .collect();
    crate_dependencies(r, &new_scopes, &mut out);
    traits_in_scope(r, &new_scopes, &mut out.traits_in_scope);
    native_library_tables(r, from, &mut out.native_libs_by_crate);
    out.native_libs.clear();
    for library in out.native_libs_by_crate.iter().flatten() {
        if !out.native_libs.contains(library) {
            out.native_libs.push(library.clone());
        }
    }
    out.root = r.root;
    out.crate_name = r.crate_name;
    out.no_std = r.no_std;
    out.no_main = r.no_main;
    out.recursion_limit = r.recursion_limit;
    out.entry = entry_of(&r.root);
    out.features.clone_from(&r.features);
    out
}

fn native_library_tables(r: &Resolver<'_>, from: usize, by_crate: &mut Vec<Vec<(String, String)>>) {
    use urc_syntax::token::TokenKind;
    by_crate.resize(r.crate_roots.len(), Vec::new());
    for (index, node) in r.nodes.iter().enumerate().skip(from) {
        let ItemNode::Item(item) = node else { continue };
        if !matches!(item.kind, ast::ItemKind::ForeignMod(_)) {
            continue;
        }
        let libraries = &mut by_crate[r.defs[index].krate.0 as usize];
        for attr in &item.attrs {
            if !attr.has_name(Symbol::intern("link")) {
                continue;
            }
            let Some(item) = attr_item(attr) else {
                continue;
            };
            let ast::AttrArgs::Delimited(args) = &item.args else {
                continue;
            };
            let mut name = None;
            let mut kind = "dylib".to_string();
            for part in urc_resolve::cfg::split_commas(args.tokens.tokens()) {
                if let [key, eq, value] = part
                    && eq.kind == TokenKind::Eq
                {
                    let Some(value) = urc_resolve::macros::builtin::literal_value(value) else {
                        continue;
                    };
                    match key.sym.as_str() {
                        "name" => name = Some(value),
                        "kind" => kind = value,
                        _ => {}
                    }
                }
            }
            if let Some(name) = name {
                let library = (kind, name);
                if !libraries.contains(&library) {
                    libraries.push(library);
                }
            }
        }
    }
}

/// For each crate, those it depends on; and those the crate being compiled makes use of.
fn crate_dependencies(r: &Resolver<'_>, new_scopes: &[DefId], out: &mut Crate) {
    let count = r.crate_roots.len();
    // Implicit std/core and source-level extern declarations aren't repeated in
    // --extern metadata. Resolved bindings retain these edges, including ones
    // declared inside private modules.
    let edges = &mut out.crate_edges;
    for scope in new_scopes {
        let from = r.defs[scope.0 as usize].krate.0;
        for binding in r.modules[scope].resolutions.values() {
            if let Res::Def(_, definition) = binding.res {
                edges.insert((from, r.defs[definition.0 as usize].krate.0));
            }
        }
    }
    let mut reachable = vec![vec![false; count]; count];
    let mut used = vec![false; count];
    used[0] = true;
    for name in ["core", "alloc", "std"] {
        if let Some(root) = r.extern_prelude.get(&Symbol::intern(name)) {
            used[r.defs[root.0 as usize].krate.0 as usize] = true;
        }
    }
    let used_externs = r.used_externs.read().unwrap();
    for (_, root) in used_externs.iter().filter(|(from, _)| from.0 == 0) {
        used[r.defs[root.0 as usize].krate.0 as usize] = true;
    }
    for (index, &root) in r.crate_roots.iter().enumerate() {
        let krate = r.defs[root.0 as usize].krate;
        let aliases = r.crate_extern_preludes.get(&krate);
        let sysroot = r.interface_crates.contains(&krate)
            && matches!(
                r.defs[root.0 as usize].name.as_str(),
                "core" | "alloc" | "std" | "proc_macro"
            );
        // Raw-source externs have no declared dependency graph. Retain discovery
        // compatibility for them rather than assuming an incomplete graph.
        // Host proc-macro stubs contain no target implementations or runtime
        // dependencies; treating them as raw source would expose every sibling
        // producer (and every binary's global allocator) to macro consumers.
        if index == 0
            || (aliases.is_none() && !sysroot && !r.proc_macro_crates.contains_key(&krate))
        {
            reachable[index].fill(true);
            continue;
        }
        reachable[index][index] = true;
        if let Some(aliases) = aliases {
            // A crate has no impls of dependencies it was only passed. What other crates
            // name was settled when they were compiled.
            let checked = r.checked_crates.contains(&krate);
            for dependency in aliases.values() {
                if checked && !used_externs.contains(&(krate, *dependency)) {
                    continue;
                }
                reachable[index][r.defs[dependency.0 as usize].krate.0 as usize] = true;
            }
        }
    }
    for &(from, to) in edges.iter() {
        reachable[from as usize][to as usize] = true;
        used[to as usize] |= from == 0;
    }
    for through in 0..count {
        let dependencies = reachable[through].clone();
        for row in &mut reachable {
            if row[through] {
                for (visible, dependency) in row.iter_mut().zip(&dependencies) {
                    *visible |= dependency;
                }
            }
        }
    }
    for krate in 1..count {
        if used[krate] {
            for (visible, dependency) in used.iter_mut().zip(&reachable[krate]) {
                *visible |= dependency;
            }
        }
    }
    out.crate_dependencies = reachable;
    out.used_crates = used;
}

/// For each module and block: the traits whose methods can be called there.
fn traits_in_scope(r: &Resolver<'_>, new_scopes: &[DefId], out: &mut FxHashMap<DefId, Vec<DefId>>) {
    for &id in new_scopes {
        let m = &r.modules[&id];
        if !matches!(r.def_kind(id), DefKind::Mod | DefKind::Block) {
            continue;
        }
        let mut traits: Vec<DefId> = m
            .resolutions
            .iter()
            .filter(|((_, ns, _), _)| *ns == Ns::Type)
            .filter_map(|(_, b)| match b.res {
                Res::Def(DefKind::Trait | DefKind::TraitAlias, t) => Some(t),
                _ => None,
            })
            .collect();
        traits.extend(m.anon_traits.iter().copied());
        if !m.no_implicit_prelude {
            if let Some(prelude) = r.prelude_of(id).and_then(|p| r.modules.get(&p)) {
                traits.extend(prelude.resolutions.values().filter_map(|b| match b.res {
                    Res::Def(DefKind::Trait | DefKind::TraitAlias, t) => Some(t),
                    _ => None,
                }));
            }
        }
        traits.sort();
        traits.dedup();
        out.insert(id, traits);
    }
    // A block sees the traits of the blocks and the module around it too.
    let blocks: Vec<DefId> = new_scopes
        .iter()
        .copied()
        .filter(|&id| r.def_kind(id) == DefKind::Block)
        .collect();
    for b in blocks {
        let mut extra = Vec::new();
        let mut cur = r.modules[&b].parent;
        while let Some(p) = cur {
            if let Some(t) = out.get(&p) {
                extra.extend(t.iter().copied());
            }
            if r.def_kind(p) != DefKind::Block {
                break;
            }
            cur = r.modules[&p].parent;
        }
        if !extra.is_empty() {
            let list = out.get_mut(&b).unwrap();
            list.extend(extra);
            list.sort();
            list.dedup();
        }
    }
}

/// Generic parameters in scope, innermost last.
#[derive(Clone)]
pub(crate) struct GenericScope {
    pub owner: DefId,
    /// Type and const parameters by name: (name, absolute index, is_const).
    pub params: Vec<(Symbol, u32, bool)>,
    /// What `Self` means here, if anything.
    pub self_res: Option<Res>,
    /// `Self` as a constructor (in impls of tuple and unit structs).
    pub self_ctor: Option<DefId>,
}

pub(crate) struct LowerCtx<'a, 's> {
    pub r: &'a Resolver<'s>,
    pub owner: DefId,
    pub generics: Vec<GenericScope>,
    pub bodies: Vec<(BodyId, Body)>,
    next_body: &'a AtomicU32,
    /// `impl Trait` in return position: how many so far in this signature.
    opaque_count: u32,
    /// Collected synthetic parameters for `impl Trait` in argument position.
    synthetic: Option<Vec<(GenericParam, Vec<GenericBound>)>>,
    synthetic_base: u32,
    /// Bodies being lowered (an array length inside a function body nests).
    pub(crate) body_stack: Vec<body::BodyBuilder>,
    library_uses: Vec<(DefId, Span)>,
    /// Whether to look for mistakes that make no difference to later stages.
    pub(crate) validate: bool,
    lifetimes: lifetimes::Lifetimes,
    /// The items that were lowered before.
    known: &'a [Option<Item>],
}

/// The types of constants and statics.
const IN_STATIC: Rib = Rib::Elided {
    lifetime: Found::Static,
    strict: false,
};

pub(crate) fn err(span: Span, msg: impl Into<String>) -> Diag {
    Diag::error(msg).span(span, "")
}

impl<'a, 's> LowerCtx<'a, 's> {
    fn new(
        r: &'a Resolver<'s>,
        owner: DefId,
        next_body: &'a AtomicU32,
        known: &'a [Option<Item>],
    ) -> Self {
        LowerCtx {
            r,
            owner,
            generics: Vec::new(),
            bodies: Vec::new(),
            next_body,
            opaque_count: 0,
            synthetic: None,
            synthetic_base: 0,
            body_stack: Vec::new(),
            library_uses: Vec::new(),
            validate: r.validate && r.checked_crates.contains(&r.def(owner).krate),
            lifetimes: lifetimes::Lifetimes::default(),
            known,
        }
    }

    pub(crate) fn emit(&self, d: Diag) {
        self.r.sess.dcx.emit(d);
    }

    pub(crate) fn new_body_id(&self) -> BodyId {
        BodyId(self.next_body.fetch_add(1, Ordering::Relaxed))
    }

    /// The module or block scope paths in this item resolve in.
    pub(crate) fn scope(&self) -> DefId {
        self.r.scope_of(self.owner)
    }

    // ---------------------------------------------------------------------------------------
    // Items

    fn lower_def(&mut self, def: DefId) -> Option<Item> {
        let data = self.r.def(def);
        let (attrs_src, kind, start, name_span) = match &self.r.nodes[def.0 as usize] {
            ItemNode::Item(item) => {
                self.push_parent_generics(def);
                let kind = self.lower_item_kind(def, item);
                (&item.attrs, kind, item.start, item.ident.span)
            }
            ItemNode::Assoc(item) => {
                self.push_parent_generics(def);
                let kind = self.lower_assoc_item(def, item);
                (&item.attrs, kind, item.start, item.ident.span)
            }
            ItemNode::Foreign(item) => {
                let kind = self.lower_foreign_item(def, item);
                (&item.attrs, kind, item.start, item.ident.span)
            }
            ItemNode::None | ItemNode::DeriveInput(_) => return None,
        };
        let mut attrs = self.lower_attrs(attrs_src);
        if matches!(kind, ItemKind::Fn(_)) {
            attrs.define_opaque.extend(self.impl_opaques(data.parent));
        }
        Some(Item {
            def,
            name: data.name,
            span: if start.ctxt == data.span.ctxt && data.span.lo <= start.lo {
                Span {
                    lo: start.lo,
                    ..data.span
                }
            } else {
                data.span
            },
            name_span,
            vis: data.vis,
            attrs,
            kind,
        })
    }

    /// The associated types of the impl `container` that are `impl Trait` somewhere: its
    /// functions define them.
    fn impl_opaques(&self, container: Option<DefId>) -> Vec<DefId> {
        let Some(container) = container else {
            return Vec::new();
        };
        let ItemNode::Item(item) = &self.r.nodes[container.0 as usize] else {
            return Vec::new();
        };
        if !matches!(&item.kind, ast::ItemKind::Impl(_)) {
            return Vec::new();
        }
        let is_opaque = |&def: &DefId| {
            matches!(&self.r.nodes[def.0 as usize], ItemNode::Assoc(item)
                if matches!(&item.kind, ast::AssocItemKind::Type(alias)
                    if alias.ty.as_ref().is_some_and(|ty| ty.contains_impl_trait())))
        };
        let children = self.r.children(container).iter();
        children.copied().filter(is_opaque).collect()
    }

    /// The generic scopes of an associated item's container (trait or impl).
    fn push_parent_generics(&mut self, def: DefId) {
        let Some(parent) = self.r.def(def).parent else {
            return;
        };
        match self.r.def_kind(parent) {
            DefKind::Trait | DefKind::Impl { .. } => {
                if let ItemNode::Item(item) = &self.r.nodes[parent.0 as usize] {
                    let scope = self.generic_scope_of(parent, item);
                    self.generics.push(scope);
                    self.declare_around(parent, item);
                }
            }
            _ => {}
        }
    }

    fn impl_around(&self, scope: DefId) -> Option<DefId> {
        let mut around = std::iter::successors(Some(scope), |&def| self.r.def(def).parent);
        around.find(|&def| matches!(self.r.def_kind(def), DefKind::Impl { .. }))
    }

    /// The parameters an item declares, as a scope.
    fn generic_scope_of(&self, def: DefId, item: &ast::Item) -> GenericScope {
        let (generics, has_self, self_res, self_ctor) = match &item.kind {
            ast::ItemKind::Trait(t) => (
                Some(&t.generics),
                true,
                Some(Res::SelfTyParam { trait_: def }),
                None,
            ),
            ast::ItemKind::TraitAlias(g, _) => {
                (Some(g), true, Some(Res::SelfTyParam { trait_: def }), None)
            }
            // The type checker decides whether the impl's self type is
            // constructible after aliases and projections have been resolved.
            ast::ItemKind::Impl(imp) => (
                Some(&imp.generics),
                false,
                Some(Res::SelfTyAlias { alias_to: def }),
                Some(def),
            ),
            ast::ItemKind::Struct(_, g)
            | ast::ItemKind::Union(_, g)
            | ast::ItemKind::Enum(_, g) => (
                Some(g),
                false,
                Some(Res::SelfTyAlias { alias_to: def }),
                None,
            ),
            ast::ItemKind::Fn(f) => (Some(&f.generics), false, None, None),
            ast::ItemKind::TyAlias(t) => (Some(&t.generics), false, None, None),
            ast::ItemKind::Const(c) => (Some(&c.generics), false, None, None),
            _ => (None, false, None, None),
        };
        let mut params = Vec::new();
        let mut index = has_self as u32;
        if let Some(g) = generics {
            for p in &g.params {
                match &p.kind {
                    ast::GenericParamKind::Lifetime => {}
                    ast::GenericParamKind::Type { .. } => {
                        params.push((p.ident.name, index, false));
                        index += 1;
                    }
                    ast::GenericParamKind::Const { .. } => {
                        params.push((p.ident.name, index, true));
                        index += 1;
                    }
                }
            }
        }
        GenericScope {
            owner: def,
            params,
            self_res,
            self_ctor,
        }
    }

    fn parent_count(&self) -> u32 {
        self.generics.last().map_or(0, |g| {
            let has_self = matches!(g.self_res, Some(Res::SelfTyParam { .. }));
            g.params.len() as u32 + has_self as u32
        })
    }

    /// Lowers an item's own generics (its scope must already be pushed).
    fn lower_generics(
        &mut self,
        g: &ast::Generics,
        has_self: bool,
        parent: Option<DefId>,
        parent_count: u32,
    ) -> Generics {
        let mut out = Generics {
            parent,
            parent_count,
            has_self,
            span: g.span,
            ..Generics::default()
        };
        self.declare(&g.params, Some(self.owner_of_lifetimes()));
        self.push_rib_of_lifetimes(Rib::Refused);
        let mut index = parent_count + has_self as u32;
        for p in &g.params {
            let may_dangle = Symbol::intern("may_dangle");
            if p.attrs.iter().any(|attr| attr.has_name(may_dangle)) {
                out.may_dangle.push(p.ident.name);
            }
            let kind = match &p.kind {
                ast::GenericParamKind::Lifetime => {
                    out.lifetimes.push(p.ident.name);
                    let owner = self.owner_of_lifetimes();
                    let longer = Lifetime::Param(owner, p.ident.name);
                    self.lower_outlives(longer, &p.bounds, &mut out.outlives);
                    continue;
                }
                ast::GenericParamKind::Type { default } => GenericParamKind::Type {
                    default: default.as_ref().map(|t| self.lower_ty(t)),
                },
                ast::GenericParamKind::Const { ty, default } => GenericParamKind::Const {
                    ty: self.lower_ty(ty),
                    default: default.as_ref().map(|d| self.lower_anon_const(&d.value)),
                },
            };
            let bounds = self.lower_bounds(&p.bounds);
            if !bounds.is_empty() {
                let ty = Ty {
                    kind: TyKind::Path(self.param_path(p.ident, index)),
                    span: p.ident.span,
                };
                out.predicates.push(WherePredicate::Bound { ty, bounds });
            }
            out.params.push(GenericParam {
                name: p.ident.name,
                span: p.span,
                index,
                kind,
                synthetic: false,
            });
            index += 1;
        }
        for pred in &g.where_clause.predicates {
            match &pred.kind {
                ast::WherePredicateKind::Bound {
                    bound_generic_params,
                    bounded_ty,
                    bounds,
                } => {
                    let predicate = self.in_binder(bound_generic_params, |cx| {
                        let ty = cx.lower_ty(bounded_ty);
                        let bounds = cx.lower_bounds(bounds);
                        WherePredicate::Bound { ty, bounds }
                    });
                    out.predicates.push(predicate);
                }
                ast::WherePredicateKind::Region { lifetime, bounds } => {
                    let longer = self.check_lifetime(lifetime);
                    self.lower_outlives(longer, bounds, &mut out.outlives);
                }
                ast::WherePredicateKind::Eq { lhs_ty, rhs_ty } => {
                    let lhs = self.lower_ty(lhs_ty);
                    let rhs = self.lower_ty(rhs_ty);
                    out.predicates.push(WherePredicate::Eq { lhs, rhs });
                }
            }
        }
        self.pop_rib_of_lifetimes();
        out
    }

    fn lower_outlives(
        &mut self,
        longer: Lifetime,
        bounds: &[ast::GenericBound],
        out: &mut Vec<(Lifetime, Lifetime)>,
    ) {
        for bound in self.lower_bounds(bounds) {
            if let GenericBound::Outlives(shorter) = bound {
                out.push((longer, shorter));
            }
        }
    }

    fn param_path(&self, ident: Ident, index: u32) -> QPath {
        let res = Res::TyParam {
            owner: self.generics.last().map_or(self.owner, |g| g.owner),
            index,
        };
        QPath::Resolved(
            None,
            Path {
                res,
                segments: vec![PathSegment {
                    ident,
                    res,
                    args: None,
                }],
                left_out: None,
                span: ident.span,
            },
        )
    }

    fn lower_item_kind(&mut self, def: DefId, item: &ast::Item) -> ItemKind {
        use ast::ItemKind as K;
        match &item.kind {
            K::Fn(f) => {
                let scope = self.generic_scope_of(def, item);
                self.generics.push(scope);
                ItemKind::Fn(self.lower_fn(def, f, &item.vis, None, false))
            }
            K::Const(c) => {
                let scope = self.generic_scope_of(def, item);
                self.generics.push(scope);
                let generics = self.lower_generics(&c.generics, false, None, 0);
                let ty = self.in_rib(IN_STATIC, |cx| cx.lower_ty(&c.ty));
                let body = c
                    .expr
                    .as_ref()
                    .map(|e| self.lower_body_expr(e, BodyKind::Const));
                ItemKind::Const { ty, generics, body }
            }
            K::Static(s) => {
                let ty = self.in_rib(IN_STATIC, |cx| cx.lower_ty(&s.ty));
                let body = s
                    .expr
                    .as_ref()
                    .map(|e| self.lower_body_expr(e, BodyKind::Static));
                ItemKind::Static {
                    ty,
                    mutable: s.mutability == Mutability::Mut,
                    body,
                    foreign: false,
                    foreign_safe: false,
                }
            }
            K::Struct(data, g) | K::Union(data, g) => {
                let scope = self.generic_scope_of(def, item);
                self.generics.push(scope);
                let generics = self.lower_generics(g, false, None, 0);
                let data = self.lower_variant_data(data, 0);
                if matches!(item.kind, K::Struct(..)) {
                    ItemKind::Struct { data, generics }
                } else {
                    ItemKind::Union { data, generics }
                }
            }
            K::Enum(e, g) => {
                let scope = self.generic_scope_of(def, item);
                self.generics.push(scope);
                let generics = self.lower_generics(g, false, None, 0);
                let variant_defs: Vec<DefId> = self
                    .r
                    .children(def)
                    .iter()
                    .copied()
                    .filter(|&c| self.r.def_kind(c) == DefKind::Variant)
                    .collect();
                let variants = e
                    .variants
                    .iter()
                    .zip(variant_defs)
                    .enumerate()
                    .map(|(i, (v, vdef))| Variant {
                        def: vdef,
                        name: v.ident.name,
                        span: v.span,
                        data: self.lower_variant_data(&v.data, i as u32),
                        discr: v
                            .disr_expr
                            .as_ref()
                            .map(|d| self.lower_anon_const(&d.value)),
                    })
                    .collect();
                ItemKind::Enum { variants, generics }
            }
            K::TyAlias(t) => {
                let scope = self.generic_scope_of(def, item);
                self.generics.push(scope);
                let generics = self.lower_generics(&t.generics, false, None, 0);
                let ty = t.ty.as_ref().map(|ty| self.lower_ty(ty));
                let bounds = self.lower_bounds(&t.bounds);
                ItemKind::TyAlias {
                    ty,
                    generics,
                    bounds,
                }
            }
            K::Trait(t) => {
                let scope = self.generic_scope_of(def, item);
                self.generics.push(scope);
                let generics = self.lower_generics(&t.generics, true, None, 0);
                let supertraits = self.lower_bounds(&t.bounds);
                let items = self.r.children(def).to_vec();
                ItemKind::Trait(TraitItem {
                    generics,
                    supertraits,
                    items,
                    is_auto: t.is_auto,
                    is_unsafe: matches!(t.safety, ast::Safety::Unsafe(_)),
                    is_const: matches!(t.constness, ast::Constness::Yes(_)),
                })
            }
            K::TraitAlias(g, bounds) => {
                let scope = self.generic_scope_of(def, item);
                self.generics.push(scope);
                let generics = self.lower_generics(g, true, None, 0);
                let bounds = self.lower_bounds(bounds);
                ItemKind::TraitAlias { generics, bounds }
            }
            K::Impl(imp) => {
                let scope = self.generic_scope_of(def, item);
                self.generics.push(scope);
                let generics = self.lower_generics(&imp.generics, false, None, 0);
                self.push_rib_of_lifetimes(Rib::Fresh {
                    strict: true,
                    bound: false,
                });
                let of_trait = imp.of_trait.as_ref().map(|t| TraitRef {
                    path: self.lower_trait_path(&t.path),
                    span: t.path.span,
                });
                let self_ty = self.lower_ty(&imp.self_ty);
                let items = self.r.children(def).to_vec();
                ItemKind::Impl(ImplItem {
                    generics,
                    of_trait,
                    self_ty,
                    items,
                    negative: matches!(imp.polarity, ast::ImplPolarity::Negative(_)),
                    is_unsafe: matches!(imp.safety, ast::Safety::Unsafe(_)),
                    is_const: matches!(imp.constness, ast::Constness::Yes(_)),
                    default: matches!(imp.defaultness, ast::Defaultness::Default(_)),
                })
            }
            K::Mod(..)
            | K::Use(_)
            | K::ExternCrate(_)
            | K::ForeignMod(_)
            | K::MacCall(_)
            | K::MacroDef(_) => ItemKind::Other,
            K::GlobalAsm(asm) => {
                let expr = ast::Expr {
                    id: ast::NodeId::DUMMY,
                    kind: ast::ExprKind::InlineAsm(asm.clone()),
                    span: asm.span,
                    attrs: Vec::new(),
                };
                ItemKind::GlobalAsm(self.lower_body_expr(&expr, BodyKind::Const))
            }
        }
    }

    fn lower_assoc_item(&mut self, def: DefId, item: &ast::AssocItem) -> ItemKind {
        let parent = self.r.def(def).parent;
        let parent_count = self.parent_count();
        match &item.kind {
            ast::AssocItemKind::Fn(f) => {
                let scope = self.fn_scope(def, &f.generics, parent_count);
                self.generics.push(scope);
                ItemKind::Fn(self.lower_fn(def, f, &item.vis, parent, false))
            }
            ast::AssocItemKind::Const(c) => {
                let scope = self.fn_scope(def, &c.generics, parent_count);
                self.generics.push(scope);
                let generics = self.lower_generics(&c.generics, false, parent, parent_count);
                let around = Rib::Elided {
                    lifetime: Found::Static,
                    strict: true,
                };
                let ty = self.in_rib(around, |cx| cx.lower_ty(&c.ty));
                let body = c
                    .expr
                    .as_ref()
                    .map(|e| self.lower_body_expr(e, BodyKind::Const));
                ItemKind::Const { ty, generics, body }
            }
            ast::AssocItemKind::Type(t) => {
                let scope = self.fn_scope(def, &t.generics, parent_count);
                self.generics.push(scope);
                let generics = self.lower_generics(&t.generics, false, parent, parent_count);
                self.push_rib_of_lifetimes(Rib::Refused);
                self.plain_associated_type(
                    t.generics.params.is_empty()
                        && parent.is_some_and(|def| {
                            matches!(self.r.def_kind(def), DefKind::Impl { .. })
                        }),
                );
                let ty = t.ty.as_ref().map(|ty| self.lower_ty(ty));
                let bounds = self.lower_bounds(&t.bounds);
                ItemKind::TyAlias {
                    ty,
                    generics,
                    bounds,
                }
            }
            ast::AssocItemKind::MacCall(_) => ItemKind::Other,
        }
    }

    /// A scope for an item's own parameters, numbered after `parent_count`.
    fn fn_scope(&self, def: DefId, g: &ast::Generics, parent_count: u32) -> GenericScope {
        let mut params = Vec::new();
        let mut index = parent_count;
        for p in &g.params {
            match &p.kind {
                ast::GenericParamKind::Lifetime => {}
                ast::GenericParamKind::Type { .. } => {
                    params.push((p.ident.name, index, false));
                    index += 1;
                }
                ast::GenericParamKind::Const { .. } => {
                    params.push((p.ident.name, index, true));
                    index += 1;
                }
            }
        }
        // `Self` and the `Self` constructor carry over from the container.
        let (self_res, self_ctor) = self
            .generics
            .last()
            .map_or((None, None), |g| (g.self_res, g.self_ctor));
        GenericScope {
            owner: def,
            params,
            self_res,
            self_ctor,
        }
    }

    fn lower_foreign_item(&mut self, def: DefId, item: &ast::ForeignItem) -> ItemKind {
        match &item.kind {
            ast::ForeignItemKind::Fn(f) => {
                let scope = self.fn_scope(def, &f.generics, 0);
                self.generics.push(scope);
                let mut f = self.lower_fn(def, f, &item.vis, None, true);
                f.foreign = true;
                // Foreign fns take the block's ABI.
                if let Some(parent) = self.r.def(def).parent
                    && let ItemNode::Item(fm) = &self.r.nodes[parent.0 as usize]
                    && let ast::ItemKind::ForeignMod(m) = &fm.kind
                {
                    f.sig.abi = lower_abi(m.abi.map(|a| a.symbol));
                    // Items of `extern` blocks are unsafe to call unless marked `safe`.
                    f.sig.safety_unsafe = true;
                }
                if let ast::ForeignItemKind::Fn(af) = &item.kind
                    && matches!(af.sig.header.safety, ast::Safety::Safe(_))
                {
                    f.sig.safety_unsafe = false;
                }
                ItemKind::Fn(f)
            }
            ast::ForeignItemKind::Static(s) => {
                let ty = self.lower_ty(&s.ty);
                ItemKind::Static {
                    ty,
                    mutable: s.mutability == Mutability::Mut,
                    body: None,
                    foreign: true,
                    foreign_safe: matches!(s.safety, ast::Safety::Safe(_)),
                }
            }
            ast::ForeignItemKind::TyAlias(_) => ItemKind::ForeignTy,
            ast::ForeignItemKind::MacCall(_) => ItemKind::Other,
        }
    }

    fn lower_fn(
        &mut self,
        def: DefId,
        f: &ast::Fn,
        visibility: &ast::Visibility,
        container: Option<DefId>,
        foreign: bool,
    ) -> FnItem {
        let parent_count = if container.is_some() {
            self.generics.iter().rev().nth(1).map_or(0, |g| {
                let has_self = matches!(g.self_res, Some(Res::SelfTyParam { .. }));
                g.params.len() as u32 + has_self as u32
            })
        } else {
            0
        };
        // `impl Trait` in arguments and in the declared parameters' bounds
        // (`I: Iterator<Item = impl AsRef<str>>`) becomes an extra parameter after those.
        let declared = (f.generics.params.iter())
            .filter(|p| !matches!(p.kind, ast::GenericParamKind::Lifetime))
            .count();
        self.synthetic = Some(Vec::new());
        self.synthetic_base = parent_count + declared as u32;
        let mut generics = self.lower_generics(&f.generics, false, container, parent_count);
        self.opaque_count = 0;
        let mut inputs = Vec::with_capacity(f.sig.decl.inputs.len());
        let mut names = Vec::new();
        let is_async = f.sig.header.coroutine_kind.is_some() && f.body.is_some();
        let mut signature = self.start_signature(is_async, false);
        for p in &f.sig.decl.inputs {
            if matches!(p.ty.kind, ast::TyKind::CVarArgs) {
                continue;
            }
            self.start_input(inputs.is_empty() && f.sig.decl.has_self());
            inputs.push(self.lower_ty(&p.ty));
            self.end_input(&mut signature);
            names.push(match &p.pat.kind {
                ast::PatKind::Ident(_, ident, _) => *ident,
                _ => Ident::new(kw::Underscore, p.pat.span),
            });
        }
        let synthetic = self.synthetic.take().unwrap_or_default();
        for (param, bounds) in synthetic {
            let ty = Ty {
                kind: TyKind::Path(
                    self.param_path(Ident::new(param.name, param.span), param.index),
                ),
                span: param.span,
            };
            generics
                .predicates
                .push(WherePredicate::Bound { ty, bounds });
            generics.params.push(param);
        }
        self.start_output(&signature);
        let output = match &f.sig.decl.output {
            ast::FnRetTy::Default(_) => None,
            ast::FnRetTy::Ty(t) => Some(self.lower_ret_ty(def, t)),
        };
        self.end_signature(signature);
        let header = &f.sig.header;
        // Methods of a const impl are const even without a `const fn` header.
        // Retain this before deciding whether a dependency body may be omitted.
        let const_impl = container.is_some_and(|parent| {
            matches!(&self.r.nodes[parent.0 as usize], ItemNode::Item(item)
                if matches!(&item.kind, ast::ItemKind::Impl(imp)
                    if matches!(imp.constness, ast::Constness::Yes(_))))
        });
        let sig = FnSig {
            inputs,
            output,
            c_variadic: f.sig.decl.c_variadic(),
            safety_unsafe: matches!(header.safety, ast::Safety::Unsafe(_)),
            is_const: matches!(header.constness, ast::Constness::Yes(_)) || const_impl,
            is_async: matches!(
                header.coroutine_kind,
                Some(ast::CoroutineKind::Async { .. })
            ),
            abi: match header.ext {
                ast::Extern::None => Abi::Rust,
                ast::Extern::Implicit(_) => Abi::C,
                ast::Extern::Explicit(abi, _) => lower_abi(Some(abi.symbol)),
            },
            has_self: f.sig.decl.has_self(),
            param_names: names,
        };
        // Metadata checking consumes dependency signatures, not ordinary
        // dependency bodies. Keep bodies whose evaluation/inference can affect
        // a signature. Native compilation still lowers every required body.
        let signatures_only = !self.r.sess.opts.needs_dependency_bodies();
        let omit_dependency_body = signatures_only
            && !self
                .r
                .checked_crates
                .contains(&self.r.defs[def.0 as usize].krate)
            && !sig.is_const
            && !sig.is_async
            && self.opaque_count == 0
            && self.impl_opaques(container).is_empty();
        let body = if foreign || omit_dependency_body {
            None
        } else {
            f.body.as_ref().map(|b| self.lower_fn_body(&f.sig.decl, b))
        };
        FnItem {
            sig_span: if matches!(visibility.kind, ast::VisibilityKind::Inherited) {
                f.sig.span
            } else {
                visibility.span.to(f.sig.span)
            },
            sig,
            generics,
            body,
            provided: f.body.is_some(),
            container,
            foreign,
            defaultness_default: matches!(f.defaultness, ast::Defaultness::Default(_)),
        }
    }

    /// Return types: `impl Trait` there is an opaque type of this function.
    fn lower_ret_ty(&mut self, def: DefId, t: &ast::Ty) -> Ty {
        if let ast::TyKind::ImplTrait(_, bounds) = &t.kind {
            let index = self.opaque_count;
            self.opaque_count += 1;
            let bounds = self.lower_bounds(bounds);
            return Ty {
                kind: TyKind::Opaque {
                    owner: def,
                    index,
                    bounds,
                },
                span: t.span,
            };
        }
        self.lower_ty(t)
    }

    fn lower_variant_data(&mut self, data: &ast::VariantData, variant: u32) -> VariantData {
        let (kind, fields) = match data {
            ast::VariantData::Struct { fields } => (CtorShape::Struct, &fields[..]),
            ast::VariantData::Tuple(fields, _) => (CtorShape::Tuple, &fields[..]),
            ast::VariantData::Unit(_) => (CtorShape::Unit, &[][..]),
        };
        let module = self.r.parent_module(self.scope());
        let fields = fields
            .iter()
            .enumerate()
            .map(|(i, f)| FieldDef {
                name: f
                    .ident
                    .map_or_else(|| Symbol::intern(&i.to_string()), |i| i.name),
                span: f.span,
                vis: self.r.resolve_vis(&f.vis, module),
                ty: self.lower_ty(&f.ty),
                default: f.default.as_ref().map(|default| {
                    let field = i as u32;
                    self.lower_body_expr(&default.value, BodyKind::FieldDefault { variant, field })
                }),
            })
            .collect();
        VariantData { kind, fields }
    }

    fn lower_attrs(&self, attrs: &[ast::Attribute]) -> ItemAttrs {
        let mut out = ItemAttrs::default();
        for a in attrs {
            let Some(item) = attr_item(a) else { continue };
            let name = match item.path.segments.as_slice() {
                [seg] => seg.ident.as_str(),
                _ => continue,
            };
            let list: Vec<String> = match &item.args {
                ast::AttrArgs::Delimited(args) => {
                    urc_resolve::cfg::split_commas(args.tokens.tokens())
                        .iter()
                        .map(|part| {
                            part.iter()
                                .map(urc_syntax::token::token_text)
                                .collect::<Vec<_>>()
                                .join("")
                        })
                        .collect()
                }
                _ => Vec::new(),
            };
            let value = |name: &str| {
                list.iter().find_map(|arg| {
                    let value = arg.strip_prefix(name)?.trim_start().strip_prefix('=')?;
                    let value = value.trim().strip_prefix('"')?.strip_suffix('"')?;
                    Some(Symbol::intern(value))
                })
            };
            match name {
                "define_opaque" => {
                    if let ast::AttrArgs::Delimited(args) = &item.args {
                        for tokens in urc_resolve::cfg::split_commas(args.tokens.tokens()) {
                            let mut parser = urc_syntax::parser::Parser::new(
                                &tokens,
                                self.r.edition_of(self.owner),
                                &self.r.sess.dcx,
                            );
                            if let Ok(path) = parser.parse_path(urc_syntax::parser::PathStyle::Type)
                            {
                                let segments: Vec<_> =
                                    path.segments.iter().map(|s| s.ident).collect();
                                if let PathResult::NonModule {
                                    res: Res::Def(DefKind::TyAlias, def),
                                    unresolved: 0,
                                } = self.r.resolve_path(
                                    &segments,
                                    Ns::Type,
                                    self.r.scope_of(self.owner),
                                    false,
                                ) {
                                    out.define_opaque.push(def);
                                }
                            }
                        }
                    }
                }
                "unstable" => {
                    out.unstable_feature = value("feature");
                    out.unstable_implied_by = value("implied_by");
                }
                "stable" => out.stable = true,
                "no_mangle" => out.no_mangle = true,
                "global_allocator" => out.global_allocator = true,
                "panic_handler" => {
                    out.no_mangle = true;
                    out.export_name = Some(Symbol::intern("panic_impl"));
                }
                "export_name" => out.export_name = attr_str_value(a),
                "link_name" => out.link_name = attr_str_value(a),
                "link_section" => out.link_section = attr_str_value(a),
                "lang" => out.lang = attr_str_value(a),
                "inline" => {
                    out.inline = Some(match list.first().map(String::as_str) {
                        Some("always") => InlineAttr::Always,
                        Some("never") => InlineAttr::Never,
                        _ => InlineAttr::Hint,
                    })
                }
                "cold" => out.cold = true,
                "track_caller" => out.track_caller = true,
                "used" => out.used = true,
                "naked" => out.naked = true,
                "thread_local" => out.thread_local = true,
                "rustc_intrinsic" => out.rustc_intrinsic = true,
                "automatically_derived" => out.automatically_derived = true,
                "rustc_legacy_const_generics" => {
                    let indices: Vec<usize> =
                        list.iter().filter_map(|s| s.trim().parse().ok()).collect();
                    if !indices.is_empty() {
                        out.legacy_const_generics = Some(indices);
                    }
                }
                "must_use" => out.must_use = true,
                "deprecated" => {
                    out.deprecated = Some(Deprecated {
                        since: value("since"),
                        note: value("note").or_else(|| attr_str_value(a)),
                    });
                }
                "non_exhaustive" => out.non_exhaustive = true,
                "target_feature" => {
                    for l in &list {
                        if let Some(v) = l.strip_prefix("enable=") {
                            out.target_features
                                .extend(v.trim_matches('"').split(',').map(Symbol::intern));
                        }
                    }
                }
                "repr" => {
                    for l in &list {
                        let l = l.trim_start_matches("r#");
                        match l {
                            "C" => out.repr.c = true,
                            "transparent" => out.repr.transparent = true,
                            "simd" => out.repr.simd = true,
                            "packed" => out.repr.packed = Some(1),
                            // The largest of several counts, and the tightest packing.
                            _ if l.starts_with("align(") => {
                                let align = repr_count(&l[6..l.len() - 1]);
                                out.repr.align = out.repr.align.max(align);
                            }
                            _ if l.starts_with("packed(") => {
                                let packed = repr_count(&l[7..l.len() - 1]);
                                out.repr.packed =
                                    [out.repr.packed, packed].into_iter().flatten().min();
                            }
                            other => {
                                if let Some(p) = PrimTy::from_name(Symbol::intern(other)) {
                                    out.repr.int = Some(p);
                                }
                            }
                        }
                    }
                }
                "doc" => {
                    if list.iter().any(|l| l == "hidden") {
                        out.doc_hidden = true;
                    }
                }
                n if n.starts_with("rustc_") || n == "marker" || n == "fundamental" => {
                    out.rustc.push(Symbol::intern(n))
                }
                _ => {}
            }
        }
        out
    }

    // ---------------------------------------------------------------------------------------
    // Bounds

    fn lower_bounds(&mut self, bounds: &[ast::GenericBound]) -> Vec<GenericBound> {
        bounds
            .iter()
            .filter_map(|b| match b {
                ast::GenericBound::Trait(p) => Some(GenericBound::Trait {
                    trait_ref: TraitRef {
                        path: self.in_binder(&p.bound_generic_params, |cx| {
                            cx.lower_trait_path(&p.trait_ref.path)
                        }),
                        span: p.span,
                    },
                    maybe: matches!(p.modifiers.polarity, ast::BoundPolarity::Maybe(_)),
                    negative: matches!(p.modifiers.polarity, ast::BoundPolarity::Negative(_)),
                    is_const: !matches!(p.modifiers.constness, ast::BoundConstness::Never),
                }),
                ast::GenericBound::Outlives(lifetime) => {
                    Some(GenericBound::Outlives(self.check_lifetime(lifetime)))
                }
                ast::GenericBound::Use(args, _) => {
                    let lifetimes = args.iter().filter_map(|arg| match arg {
                        ast::PreciseCapturingArg::Lifetime(lifetime) => Some(lifetime),
                        _ => None,
                    });
                    let lifetimes = lifetimes.map(|lifetime| self.check_lifetime(lifetime));
                    Some(GenericBound::Captures(lifetimes.collect()))
                }
            })
            .collect()
    }

    /// A path naming a trait (in bounds, `impl Trait for`, `dyn Trait`).
    fn lower_trait_path(&mut self, path: &ast::Path) -> Path {
        match self.lower_qpath(None, path, Ns::Type, true) {
            QPath::Resolved(_, p) => p,
            QPath::TypeRelative(_, seg) => {
                self.emit(err(path.span, "expected trait, found associated type"));
                Path {
                    res: Res::Err,
                    segments: vec![seg],
                    left_out: None,
                    span: path.span,
                }
            }
            QPath::LangItem(..) => unreachable!(),
        }
    }

    // ---------------------------------------------------------------------------------------
    // Types

    fn lower_ty_pat(&mut self, p: &ast::TyPat) -> TyPat {
        match &p.kind {
            ast::TyPatKind::Range(start, end, e) => TyPat::Range {
                start: start.as_ref().map(|c| self.lower_anon_const(&c.value)),
                end: end.as_ref().map(|c| self.lower_anon_const(&c.value)),
                inclusive: matches!(e, ast::RangeEnd::Included(_)),
            },
            ast::TyPatKind::NotNull => TyPat::NotNull,
            ast::TyPatKind::Or(alts) => {
                TyPat::Or(alts.iter().map(|a| self.lower_ty_pat(a)).collect())
            }
            ast::TyPatKind::Err => TyPat::Err,
        }
    }

    pub(crate) fn lower_ty(&mut self, t: &ast::Ty) -> Ty {
        use ast::TyKind as K;
        let kind = match &t.kind {
            K::Slice(e) => TyKind::Slice(Box::new(self.lower_ty(e))),
            K::Array(e, len) => {
                TyKind::Array(Box::new(self.lower_ty(e)), self.lower_const_arg(&len.value))
            }
            K::Ptr(m) => TyKind::Ptr(m.mutbl, Box::new(self.lower_ty(&m.ty))),
            K::Ref(lifetime, m) | K::PinnedRef(lifetime, m) => {
                let lifetime = self.check_reference(lifetime.as_ref(), t);
                TyKind::Ref(lifetime, m.mutbl, Box::new(self.lower_ty(&m.ty)))
            }
            K::BareFn(f) => {
                if let Some(param) = f.decl.inputs.iter().find(|p| p.is_self()) {
                    self.emit(err(
                        param.span,
                        "`self` parameter is only allowed in associated functions",
                    ));
                    return Ty {
                        kind: TyKind::Err,
                        span: t.span,
                    };
                }
                let types = f.decl.inputs.iter().map(|p| &p.ty);
                let types = types.filter(|ty| !matches!(ty.kind, K::CVarArgs));
                let (inputs, output) = self.in_binder(&f.generic_params, |cx| {
                    cx.lower_signature(types, &f.decl.output)
                });
                TyKind::FnPtr(Box::new(FnPtrTy {
                    inputs,
                    output,
                    c_variadic: f.decl.c_variadic(),
                    safety_unsafe: matches!(f.safety, ast::Safety::Unsafe(_)),
                    abi: match f.ext {
                        ast::Extern::None => Abi::Rust,
                        ast::Extern::Implicit(_) => Abi::C,
                        ast::Extern::Explicit(a, _) => lower_abi(Some(a.symbol)),
                    },
                }))
            }
            K::UnsafeBinder(b) => {
                return self.in_binder(&b.generic_params, |cx| {
                    cx.in_rib(Rib::Refused, |cx| cx.lower_ty(&b.inner_ty))
                });
            }
            K::Never => TyKind::Never,
            K::Tup(ts) => TyKind::Tup(ts.iter().map(|t| self.lower_ty(t)).collect()),
            K::Path(q, p) => {
                // A bare trait in type position (2015): a trait object.
                let qpath = self.lower_qpath(q.as_deref(), p, Ns::Type, false);
                if let QPath::Resolved(None, path) = &qpath
                    && matches!(path.res, Res::Def(DefKind::Trait | DefKind::TraitAlias, _))
                {
                    return Ty {
                        kind: TyKind::TraitObject(vec![GenericBound::Trait {
                            trait_ref: TraitRef {
                                path: path.clone(),
                                span: t.span,
                            },
                            maybe: false,
                            negative: false,
                            is_const: false,
                        }]),
                        span: t.span,
                    };
                }
                TyKind::Path(qpath)
            }
            K::TraitObject(bounds, _) => TyKind::TraitObject(self.lower_bounds(bounds)),
            K::ImplTrait(_, bounds) => {
                // Argument position: a synthetic type parameter.
                let bounds = self.apart(|cx| cx.lower_bounds(bounds));
                if self.synthetic.is_some() {
                    let syn = self.synthetic.as_mut().unwrap();
                    let index = self.synthetic_base + syn.len() as u32;
                    let name = Symbol::intern(&format!("impl#{index}"));
                    syn.push((
                        GenericParam {
                            name,
                            span: t.span,
                            index,
                            kind: GenericParamKind::Type { default: None },
                            synthetic: true,
                        },
                        bounds,
                    ));
                    let owner = self.generics.last().map_or(self.owner, |g| g.owner);
                    let res = Res::TyParam { owner, index };
                    return Ty {
                        kind: TyKind::Path(QPath::Resolved(
                            None,
                            Path {
                                res,
                                segments: vec![PathSegment {
                                    ident: Ident::new(name, t.span),
                                    res,
                                    args: None,
                                }],
                                left_out: None,
                                span: t.span,
                            },
                        )),
                        span: t.span,
                    };
                }
                let index = self.opaque_count;
                self.opaque_count += 1;
                TyKind::Opaque {
                    owner: self.owner,
                    index,
                    bounds,
                }
            }
            K::Paren(t) => return self.lower_ty(t),
            K::Infer => TyKind::Infer,
            K::ImplicitSelf => match self.self_res() {
                Some(res) => TyKind::Path(QPath::Resolved(
                    None,
                    Path {
                        res,
                        segments: vec![PathSegment {
                            ident: Ident::new(kw::SelfUpper, t.span),
                            res,
                            args: None,
                        }],
                        left_out: None,
                        span: t.span,
                    },
                )),
                None => {
                    self.emit(err(
                        t.span,
                        "`self` parameter is only allowed in associated functions",
                    ));
                    TyKind::Err
                }
            },
            K::Typeof(_) => {
                self.emit(
                    err(t.span, "`typeof` is a reserved keyword but unimplemented").code("E0516"),
                );
                TyKind::Err
            }
            K::Pat(inner, pat) => {
                TyKind::Pat(Box::new(self.lower_ty(inner)), self.lower_ty_pat(pat))
            }
            K::MacCall(_) | K::Err | K::CVarArgs | K::AnonStruct(..) | K::AnonUnion(..) => {
                TyKind::Err
            }
        };
        Ty { kind, span: t.span }
    }

    pub(crate) fn self_res(&self) -> Option<Res> {
        self.generics.iter().rev().find_map(|g| g.self_res)
    }

    /// A const generic argument or array length: a const parameter, or a body.
    pub(crate) fn lower_const_arg(&mut self, e: &ast::Expr) -> ConstArg {
        let e = strip_block(e);
        if let ast::ExprKind::Path(None, p) = &e.kind
            && p.segments.len() == 1
            && p.segments[0].args.is_none()
            && let Some((owner, index)) = self.find_const_param(p.segments[0].ident.name)
        {
            return ConstArg::Param { owner, index };
        }
        if matches!(e.kind, ast::ExprKind::Underscore) {
            return ConstArg::Infer;
        }
        ConstArg::Body(self.lower_anon_const(e))
    }

    pub(crate) fn find_const_param(&self, name: Symbol) -> Option<(DefId, u32)> {
        for g in self.generics.iter().rev() {
            if let Some(&(_, index, true)) = g.params.iter().find(|(n, _, _)| *n == name) {
                return Some((g.owner, index));
            }
        }
        None
    }

    pub(crate) fn find_ty_param(&self, name: Symbol) -> Option<(DefId, u32, bool)> {
        for g in self.generics.iter().rev() {
            if let Some(&(_, index, is_const)) = g.params.iter().find(|(n, _, _)| *n == name) {
                return Some((g.owner, index, is_const));
            }
        }
        None
    }

    // ---------------------------------------------------------------------------------------
    // Paths

    pub(crate) fn lower_generic_args(&mut self, args: &ast::GenericArgs) -> GenericArgs {
        match args {
            ast::GenericArgs::AngleBracketed { args, span } => {
                let mut out = GenericArgs {
                    span: *span,
                    args: Vec::with_capacity(args.len()),
                    ..GenericArgs::default()
                };
                for a in args {
                    match a {
                        ast::AngleBracketedArg::Arg(ast::GenericArg::Lifetime(lifetime)) => {
                            out.lifetimes.push(self.check_lifetime(lifetime));
                        }
                        ast::AngleBracketedArg::Arg(ast::GenericArg::Type(t)) => {
                            // `Foo<N>` where `N` is a const parameter: a const argument.
                            if let ast::TyKind::Path(None, p) = &t.kind
                                && p.segments.len() == 1
                                && p.segments[0].args.is_none()
                                && let Some((owner, index, true)) =
                                    self.find_ty_param(p.segments[0].ident.name)
                            {
                                out.args
                                    .push(GenericArg::Const(ConstArg::Param { owner, index }));
                                continue;
                            }
                            if let ast::TyKind::Path(None, p) = &t.kind
                                && self.path_is_value_const(p)
                            {
                                let e = ast::Expr {
                                    id: ast::NodeId::DUMMY,
                                    kind: ast::ExprKind::Path(None, p.clone()),
                                    span: t.span,
                                    attrs: Vec::new(),
                                };
                                out.args.push(GenericArg::Const(ConstArg::Body(
                                    self.lower_anon_const(&e),
                                )));
                                continue;
                            }
                            if matches!(t.kind, ast::TyKind::Infer) {
                                out.args.push(GenericArg::Infer);
                                continue;
                            }
                            out.args.push(GenericArg::Type(self.lower_ty(t)));
                        }
                        ast::AngleBracketedArg::Arg(ast::GenericArg::Const(c)) => {
                            out.args
                                .push(GenericArg::Const(self.lower_const_arg(&c.value)));
                        }
                        ast::AngleBracketedArg::Constraint(c) => {
                            let kind = match &c.kind {
                                ast::AssocItemConstraintKind::Equality(ast::Term::Ty(t)) => {
                                    AssocConstraintKind::Equality(self.lower_ty(t))
                                }
                                ast::AssocItemConstraintKind::Equality(ast::Term::Const(k)) => {
                                    AssocConstraintKind::EqualityConst(
                                        self.lower_const_arg(&k.value),
                                    )
                                }
                                ast::AssocItemConstraintKind::Bound(b) => {
                                    AssocConstraintKind::Bound(self.lower_bounds(b))
                                }
                            };
                            let args = c.gen_args.as_ref().map(|g| {
                                let args = self.in_rib(Rib::Refused, |cx| cx.lower_generic_args(g));
                                Box::new(args)
                            });
                            out.constraints.push(AssocConstraint {
                                name: c.ident,
                                args,
                                kind,
                            });
                        }
                    }
                }
                out
            }
            ast::GenericArgs::Parenthesized {
                inputs,
                output,
                span,
            } => {
                let nothing = match output {
                    ast::FnRetTy::Default(span) => *span,
                    ast::FnRetTy::Ty(ty) => ty.span,
                };
                let (tys, output) = self.lower_signature(inputs.iter(), output);
                let output = output.unwrap_or(Ty {
                    kind: TyKind::Tup(Vec::new()),
                    span: nothing,
                });
                GenericArgs {
                    args: vec![GenericArg::Type(Ty {
                        kind: TyKind::Tup(tys),
                        span: *span,
                    })],
                    constraints: vec![AssocConstraint {
                        name: Ident::new(urc_span::sym::Output, *span),
                        args: None,
                        kind: AssocConstraintKind::Equality(output),
                    }],
                    parenthesized: true,
                    lifetimes: Vec::new(),
                    span: *span,
                }
            }
            ast::GenericArgs::ParenthesizedElided(span) => GenericArgs {
                span: *span,
                ..GenericArgs::default()
            },
        }
    }

    /// The types of a function pointer, or of the arguments of a `Fn` trait.
    fn lower_signature<'t>(
        &mut self,
        inputs: impl Iterator<Item = &'t ast::P<ast::Ty>>,
        output: &ast::FnRetTy,
    ) -> (Vec<Ty>, Option<Ty>) {
        let mut signature = self.start_signature(false, true);
        let inputs = inputs
            .map(|ty| {
                self.start_input(false);
                let ty = self.lower_ty(ty);
                self.end_input(&mut signature);
                ty
            })
            .collect();
        self.start_output(&signature);
        let output = match output {
            ast::FnRetTy::Default(_) => None,
            ast::FnRetTy::Ty(ty) => Some(self.lower_ty(ty)),
        };
        self.end_signature(signature);
        (inputs, output)
    }

    /// Does a single-segment path name a constant (so `Foo<N>` passes a value)?
    fn path_is_value_const(&self, p: &ast::Path) -> bool {
        if p.segments.len() != 1 || p.segments[0].args.is_some() {
            return false;
        }
        let ident = p.segments[0].ident;
        if self.find_ty_param(ident.name).is_some() {
            return false;
        }
        let scope = self.current_scope();
        let ty = self.r.resolve_ident_lexical(ident, Ns::Type, scope);
        if matches!(ty, urc_resolve::Lookup::Found(_)) {
            return false;
        }
        matches!(
            self.r.resolve_ident_lexical(ident, Ns::Value, scope),
            urc_resolve::Lookup::Found(b) if matches!(b.res, Res::Def(DefKind::Const | DefKind::AssocConst, _))
        )
    }

    /// The scope names resolve in right now (blocks in bodies override the item's scope).
    pub(crate) fn current_scope(&self) -> DefId {
        self.body_scope().unwrap_or_else(|| self.scope())
    }

    fn lower_segment(&mut self, seg: &ast::PathSegment, res: Res) -> PathSegment {
        PathSegment {
            ident: seg.ident,
            res,
            args: seg
                .args
                .as_ref()
                .map(|a| Box::new(self.lower_generic_args(a))),
        }
    }

    /// Resolves and lowers a path in a namespace. `trait_only`: report non-traits.
    pub(crate) fn lower_qpath(
        &mut self,
        qself: Option<&ast::QSelf>,
        path: &ast::Path,
        ns: Ns,
        trait_only: bool,
    ) -> QPath {
        self.lower_qpath_in(qself, path, ns, trait_only, self.current_scope(), &|_| None)
    }

    /// Like `lower_qpath`, with a scope and a local-variable lookup for bodies.
    pub(crate) fn lower_qpath_in(
        &mut self,
        qself: Option<&ast::QSelf>,
        path: &ast::Path,
        ns: Ns,
        _trait_only: bool,
        scope: DefId,
        local: &dyn Fn(Ident) -> Option<Res>,
    ) -> QPath {
        let segs = &path.segments;
        if let Some(q) = qself {
            let qty = self.lower_ty(&q.ty);
            if q.position == 0 {
                // `<T>::a::b`
                let mut base = Ty {
                    kind: qty.kind,
                    span: qty.span,
                };
                for (i, seg) in segs.iter().enumerate() {
                    let seg = self.lower_segment(seg, Res::Err);
                    if i + 1 == segs.len() {
                        return QPath::TypeRelative(Box::new(base), seg);
                    }
                    base = Ty {
                        kind: TyKind::Path(QPath::TypeRelative(Box::new(base), seg)),
                        span: path.span,
                    };
                }
                return QPath::TypeRelative(
                    Box::new(base),
                    PathSegment {
                        ident: Ident::new(kw::Empty, path.span),
                        res: Res::Err,
                        args: None,
                    },
                );
            }
            // `<T as Trait>::Item…`: the trait's path, then the item in the trait.
            let trait_segs: Vec<Ident> = segs[..q.position].iter().map(|s| s.ident).collect();
            let trait_res = match self.r.resolve_path(&trait_segs, Ns::Type, scope, false) {
                PathResult::NonModule { res, unresolved: 0 } => res,
                _ => {
                    self.emit(
                        err(
                            path.span,
                            "failed to resolve the trait in this qualified path",
                        )
                        .code("E0433"),
                    );
                    Res::Err
                }
            };
            let mut lowered: Vec<PathSegment> = Vec::new();
            for s in &segs[..q.position] {
                let s = self.lower_segment(s, Res::Err);
                lowered.push(s);
            }
            if let Some(last) = lowered.last_mut() {
                last.res = trait_res;
            }
            let item_seg = &segs[q.position];
            let item_res = match trait_res {
                Res::Def(DefKind::Trait, t) => {
                    let item_ns = if q.position + 1 == segs.len() {
                        ns
                    } else {
                        Ns::Type
                    };
                    match self.r.ident_ns_lookup(t, item_seg.ident, item_ns) {
                        Some(b) => b.res,
                        None => {
                            self.emit(
                                err(
                                    item_seg.ident.span,
                                    format!(
                                        "cannot find associated item `{}` in trait",
                                        item_seg.ident
                                    ),
                                )
                                .code("E0576"),
                            );
                            Res::Err
                        }
                    }
                }
                Res::Err => Res::Err,
                other => {
                    let message = format!("expected trait, found {}", other.descr());
                    let span = segs[q.position - 1].ident.span;
                    self.emit(err(span, message).code("E0404"));
                    Res::Err
                }
            };
            let left_out = match ns {
                Ns::Type => self.check_lifetimes_of(item_res, path, q.position + 1),
                _ => None,
            };
            lowered.push(self.lower_segment(item_seg, item_res));
            let resolved = QPath::Resolved(
                Some(Box::new(qty)),
                Path {
                    res: item_res,
                    segments: lowered,
                    left_out,
                    span: path.span,
                },
            );
            let mut base = resolved;
            for s in &segs[q.position + 1..] {
                let seg = self.lower_segment(s, Res::Err);
                base = QPath::TypeRelative(
                    Box::new(Ty {
                        kind: TyKind::Path(base),
                        span: path.span,
                    }),
                    seg,
                );
            }
            return base;
        }

        // Generic parameters, `Self`, locals: single names and path prefixes.
        let first = segs.first().map(|s| s.ident);
        let mut base_res: Option<(Res, usize)> = None;
        if let Some(first) = first {
            if segs.len() == 1
                && ns == Ns::Value
                && let Some(res) = local(first)
            {
                base_res = Some((res, 1));
            } else if first.name == kw::SelfUpper
                && !matches!(segs.first().map(|s| s.ident.span.ctxt), None)
            {
                let res = if ns == Ns::Value && segs.len() == 1 {
                    self.generics
                        .iter()
                        .rev()
                        .find_map(|g| g.self_ctor)
                        .map(Res::SelfCtor)
                        .or_else(|| self.self_res())
                        // rustc still lets items in functions use that of the impl around them.
                        .or_else(|| self.impl_around(scope).map(Res::SelfCtor))
                } else {
                    self.self_res()
                };
                match res {
                    Some(res) => base_res = Some((res, 1)),
                    None => {
                        self.emit(
                            err(first.span, "cannot find type `Self` in this scope").code("E0411"),
                        );
                        base_res = Some((Res::Err, 1));
                    }
                }
            } else if let Some((owner, index, is_const)) = self.find_ty_param(first.name)
                && !self.is_block_item(first, if segs.len() == 1 { ns } else { Ns::Type })
            {
                if is_const {
                    if ns == Ns::Value {
                        base_res = Some((Res::ConstParam { owner, index }, 1));
                    }
                } else if ns == Ns::Type || segs.len() > 1 {
                    base_res = Some((Res::TyParam { owner, index }, 1));
                }
            }
        }
        let (res, resolved_len) = match base_res {
            Some(x) => x,
            None => {
                let idents: Vec<Ident> = segs.iter().map(|s| s.ident).collect();
                let primitive = (ns == Ns::Type || segs.len() > 1)
                    .then(|| urc_resolve::PrimTy::from_name(segs[0].ident.name))
                    .flatten();
                match (self.r.resolve_path(&idents, ns, scope, false), primitive) {
                    (PathResult::NonModule { res, unresolved }, _) => {
                        (res, segs.len() - unresolved)
                    }
                    // `u8::MAX` with a module `u8` in scope, or `char::from_u32`: the
                    // primitive type, the rest associated items (rustc's fallback).
                    (PathResult::Module(_) | PathResult::Failed { .. }, Some(p)) => {
                        (Res::PrimTy(p), 1)
                    }
                    (PathResult::Module(m), None) => {
                        if ns != Ns::Type {
                            self.emit(
                                err(
                                    path.span,
                                    format!(
                                        "expected {}, found module `{}`",
                                        ns_descr(ns),
                                        path_str(path)
                                    ),
                                )
                                .code("E0423"),
                            );
                            (Res::Err, segs.len())
                        } else {
                            (Res::Def(DefKind::Mod, m), segs.len())
                        }
                    }
                    (PathResult::Indeterminate | PathResult::Failed { .. }, _) => {
                        let (code, what) = match ns {
                            Ns::Type => ("E0412", "type"),
                            Ns::Value => ("E0425", "value"),
                            Ns::Macro => ("E0433", "macro"),
                        };
                        let first = segs[0].ident.name;
                        let missing_crate =
                            segs.len() > 1
                                && !self.r.extern_prelude.contains_key(&first)
                                && self.r.sess.opts.externs.iter().any(|entry| {
                                    entry.name == first.as_str() && entry.path.is_some()
                                });
                        let (code, msg) = if missing_crate {
                            ("E0463", format!("can't find crate for `{first}`"))
                        } else if segs.len() == 1 {
                            (
                                code,
                                format!("cannot find {what} `{}` in this scope", path_str(path)),
                            )
                        } else {
                            (
                                "E0433",
                                format!("failed to resolve: cannot find `{}`", path_str(path)),
                            )
                        };
                        self.emit(err(path.span, msg).code(code));
                        (Res::Err, segs.len())
                    }
                }
            }
        };
        if let Res::Def(_, def) = res
            && self.r.checks_use(self.owner, def)
        {
            self.library_uses
                .push((def, segs[resolved_len - 1].ident.span));
        }
        let left_out = match ns {
            Ns::Type => self.check_lifetimes_of(res, path, resolved_len),
            _ => None,
        };
        let mut lowered: Vec<PathSegment> = Vec::with_capacity(resolved_len);
        for (i, s) in segs[..resolved_len].iter().enumerate() {
            let r = if i + 1 == resolved_len { res } else { Res::Err };
            lowered.push(self.lower_segment(s, r));
        }
        let mut q = QPath::Resolved(
            None,
            Path {
                res,
                segments: lowered,
                left_out,
                span: path.span,
            },
        );
        for s in &segs[resolved_len..] {
            let seg = self.lower_segment(s, Res::Err);
            q = QPath::TypeRelative(
                Box::new(Ty {
                    kind: TyKind::Path(q),
                    span: path.span,
                }),
                seg,
            );
        }
        q
    }

    // ---------------------------------------------------------------------------------------
    // Bodies

    pub(crate) fn lower_anon_const(&mut self, e: &ast::Expr) -> BodyId {
        self.lower_body_expr(e, BodyKind::AnonConst)
    }
}

pub(crate) fn strip_block(e: &ast::Expr) -> &ast::Expr {
    // `{ N }` as a const argument is `N`, unless the block has items (which are its scope).
    if let ast::ExprKind::Block(b, None) = &e.kind
        && b.id == ast::NodeId::DUMMY
        && b.stmts.len() == 1
        && let ast::StmtKind::Expr(inner) = &b.stmts[0].kind
    {
        return strip_block(inner);
    }
    if let ast::ExprKind::Paren(inner) = &e.kind {
        return strip_block(inner);
    }
    e
}

fn ns_descr(ns: Ns) -> &'static str {
    match ns {
        Ns::Type => "type",
        Ns::Value => "value",
        Ns::Macro => "macro",
    }
}

pub(crate) fn path_str(p: &ast::Path) -> String {
    p.segments
        .iter()
        .map(|s| s.ident.as_str())
        .collect::<Vec<_>>()
        .join("::")
        .replace("{{root}}", "")
}

fn lower_abi(abi: Option<Symbol>) -> Abi {
    match abi.map(|a| a.as_str()) {
        None | Some("C") | Some("cdecl") | Some("sysv64") => Abi::C,
        Some("C-unwind") => Abi::CUnwind,
        Some("Rust") => Abi::Rust,
        Some(other) => Abi::Other(Symbol::intern(other)),
    }
}

/// The count in `align(0x1_0000)`.
fn repr_count(text: &str) -> Option<u64> {
    let text = text.trim().replace('_', "");
    let radix = match text.get(..2) {
        Some("0x") => 16,
        Some("0o") => 8,
        Some("0b") => 2,
        _ => return text.parse().ok(),
    };
    u64::from_str_radix(&text[2..], radix).ok()
}
