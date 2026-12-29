//! Resolving names and paths in module scopes.

use crate::{
    Binding, BindingKind, DefId, DefKind, ItemNode, MacroKind, Ns, PrimTy, Res, Resolver, Vis,
};
use urc_span::{Edition, Ident, Span, Symbol, SyntaxContext, kw};
use urc_syntax::token::TokenKind;

#[derive(Clone, Copy, Debug)]
pub enum PathResult {
    /// The path names a module, enum, trait or block scope.
    Module(DefId),
    /// The path resolves to `res` after its first segments; the last `unresolved` segments
    /// are associated items (`Vec::new`: `Vec` resolved, `new` left for type checking).
    NonModule {
        res: Res,
        unresolved: usize,
    },
    /// Can't tell yet: a scope on the way still has unexpanded macros or unresolved globs.
    Indeterminate,
    Failed {
        span: Span,
        segment: usize,
    },
}

/// One step of a path, for diagnostics.
#[derive(Clone, Copy, Debug)]
pub struct PathSegmentRes {
    pub ident: Ident,
    pub res: Option<Res>,
}

#[derive(Clone, Copy, Debug)]
pub enum Lookup {
    Found(Binding),
    NotFound,
    Indeterminate,
}

/// Why a name can't be looked up yet (as rustc tells them apart in early resolution).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Undetermined {
    /// An unresolved single import may define the name here: nothing outside this scope may
    /// be used instead.
    Strong,
    /// Only a macro expansion or a glob may still add it. Those can't shadow names from
    /// outer scopes (that's an ambiguity error), so outer scopes may be searched meanwhile.
    Weak,
}

impl Resolver<'_> {
    /// A name in one scope (not its parents or preludes).
    pub fn lookup_in_module(&self, module: DefId, name: Symbol, ns: Ns) -> Lookup {
        self.lookup_in_module_ident(module, Ident::with_dummy_span(name), ns)
    }

    pub fn lookup_in_module_ident(&self, module: DefId, ident: Ident, ns: Ns) -> Lookup {
        let mut ctxt = ident.span.ctxt.normalize_to_macros_2_0();
        let module_ctxt = self.def(module).span.ctxt.normalize_to_macros_2_0();
        // A qualified lookup into an existing module uses that module's
        // definition context. Items in an expansion-created module retain
        // their marks; caller tokens must not acquire them.
        while ctxt != SyntaxContext::ROOT && ctxt != module_ctxt {
            if self
                .modules
                .get(&module)
                .is_some_and(|m| m.resolutions.contains_key(&(ident.name, ns, ctxt)))
            {
                break;
            }
            ctxt = ctxt.parent();
        }
        match self.lookup_in_module_ext(module, ident.name, ns, ctxt) {
            Ok(Some(b)) => Lookup::Found(b),
            Ok(None) => Lookup::NotFound,
            Err(_) => Lookup::Indeterminate,
        }
    }

    fn lookup_in_module_ext(
        &self,
        module: DefId,
        name: Symbol,
        ns: Ns,
        ctxt: SyntaxContext,
    ) -> Result<Option<Binding>, Undetermined> {
        let Some(m) = self.modules.get(&module) else {
            return Ok(None);
        };
        let found = m.resolutions.get(&(name, ns, ctxt)).copied();
        if let Some(b) = found
            && !matches!(b.kind, BindingKind::Glob(_) | BindingKind::Implicit)
        {
            return Ok(Some(b));
        }
        // A glob binding (or none): a single import may still define the name.
        if self.single_import_pending(m, name, ns, ctxt) {
            return Err(Undetermined::Strong);
        }
        if found.is_some() {
            return Ok(found);
        }
        if let Some(&macro_def) = self.proc_macro_crates.get(&self.def(module).krate)
            && ns == Ns::Macro
        {
            return Ok(Some(Binding {
                res: Res::Def(DefKind::Macro(crate::MacroKind::Derive), macro_def),
                vis: Vis::Public,
                span: Span::DUMMY,
                kind: BindingKind::Def,
            }));
        }
        let current = self.current_import();
        let pending_glob = m
            .globs
            .iter()
            .any(|&g| Some(g) != current && !self.imports[g].resolved && !self.imports[g].failed);
        if m.pending_macros > 0 || pending_glob {
            Err(Undetermined::Weak)
        } else {
            Ok(None)
        }
    }

    fn single_import_pending(
        &self,
        m: &crate::ModuleData,
        name: Symbol,
        ns: Ns,
        ctxt: SyntaxContext,
    ) -> bool {
        let Some(list) = m.single_imports.get(&(name, ctxt)) else {
            return false;
        };
        let current = self.current_import();
        list.iter().any(|&i| {
            let imp = &self.imports[i];
            if imp.resolved || imp.failed || Some(i) == current {
                return false;
            }
            match &imp.kind {
                crate::imports::ImportKind::Single {
                    results, type_only, ..
                } => {
                    results[crate::imports::ns_index(ns)].is_none()
                        && (!*type_only || ns == Ns::Type)
                }
                _ => false,
            }
        })
    }

    fn found(res: Res) -> Lookup {
        Lookup::Found(Binding {
            res,
            vis: crate::Vis::Public,
            span: Span::DUMMY,
            kind: BindingKind::Def,
        })
    }

    /// A single name as code in `scope` sees it: the scope and the blocks around it up to the
    /// nearest module, then the extern prelude, `#[macro_use]` macros, the standard prelude,
    /// and built-in types.
    ///
    /// Like rustc during expansion, scopes that may still get the name from a macro or a
    /// glob don't stop the search: the first name found further out is used.
    pub fn resolve_ident_lexical(&self, ident: Ident, ns: Ns, scope: DefId) -> Lookup {
        self.resolve_ident_lexical_ext(ident, ns, scope, false, None)
    }

    /// `weak_before`: a scope searched before this one (the `macro_rules!` scope) may still
    /// get the name. `bang`: only a macro called like that, `name!()` or as an attribute.
    pub(crate) fn resolve_ident_lexical_ext(
        &self,
        ident: Ident,
        ns: Ns,
        scope: DefId,
        weak_before: bool,
        bang: Option<bool>,
    ) -> Lookup {
        let mut cur = scope;
        let mut no_prelude = false;
        let mut weak = weak_before;
        // Opaque marks: the name was written in a `macro` (2.0) and means what it means where
        // that macro is defined.
        let mut ctxt = ident.span.ctxt.normalize_to_macros_2_0();
        loop {
            match self.lookup_in_module_ext(cur, ident.name, ns, ctxt) {
                Ok(Some(b)) if self.is_called_like(&b.res, bang) => {
                    self.note_use(&b, ident, ns);
                    return Lookup::Found(b);
                }
                Ok(_) => {}
                Err(Undetermined::Weak) => weak = true,
                Err(Undetermined::Strong) => return Lookup::Indeterminate,
            }
            let m = &self.modules[&cur];
            no_prelude |= m.no_implicit_prelude;
            if self.def_kind(cur) == DefKind::Block
                && let Some(p) = m.parent
            {
                cur = p;
                continue;
            }
            // Not here: from the definition site of the macro that wrote the name.
            if ctxt != SyntaxContext::ROOT {
                let def = ctxt.outer_expn().data().macro_def;
                ctxt = ctxt.parent();
                if def != u32::MAX && (def as usize) < self.defs.len() {
                    // A macro can be defined in a function block, where local
                    // traits, types and items are part of its definition scope.
                    let def_module = self.scope_of(DefId(def));
                    if def_module != cur {
                        cur = def_module;
                    }
                    continue;
                }
                continue;
            }
            break;
        }
        match self.resolve_in_preludes(ident, ns, no_prelude, cur, bang) {
            Lookup::NotFound if weak => Lookup::Indeterminate,
            other => other,
        }
    }

    /// Whether a macro is called as `name!()`, or else as `#[name]`. An attribute `#[vec]` of a
    /// derive isn't the macro `vec!`: lookups go on past it.
    pub(crate) fn is_called_like(&self, res: &Res, bang: Option<bool>) -> bool {
        let (Some(bang), Res::Def(DefKind::Macro(kind), def)) = (bang, res) else {
            return true;
        };
        match kind {
            MacroKind::Attr | MacroKind::Derive => !bang,
            // The library declares its built-in attributes and derives as `macro` items.
            MacroKind::Bang => {
                bang || matches!(&self.nodes[def.0 as usize], ItemNode::Item(item)
                    if crate::cfg::has_attr(&item.attrs, "rustc_builtin_macro")
                        || has_attribute_rules(item))
            }
        }
    }

    pub fn resolve_in_preludes(
        &self,
        ident: Ident,
        ns: Ns,
        no_implicit_prelude: bool,
        scope: DefId,
        bang: Option<bool>,
    ) -> Lookup {
        let name = ident.name;
        let allow_prelude = !no_implicit_prelude || self.has_prelude_import_for(scope);
        match ns {
            Ns::Type => {
                if let Some(root) = self.extern_crate_for(name, scope) {
                    return Self::found(Res::Def(DefKind::Mod, root));
                }
            }
            Ns::Macro => {
                // Built-in macros don't need the prelude to be imported.
                if let Some(m) = self.macro_use_for(name, scope)
                    && (allow_prelude
                        || !self.path_edition(ident, scope).at_least_2018()
                        || self.is_builtin_macro(m))
                    && self.is_called_like(&Res::Def(self.def_kind(m), m), bang)
                {
                    return Self::found(Res::Def(self.def_kind(m), m));
                }
            }
            Ns::Value => {}
        }
        if allow_prelude && let Some(prelude) = self.prelude_of(scope) {
            match self.lookup_in_module(prelude, name, ns) {
                Lookup::Found(b) if self.is_called_like(&b.res, bang) => return Lookup::Found(b),
                Lookup::Found(_) => {}
                Lookup::Indeterminate => return Lookup::Indeterminate,
                Lookup::NotFound => {}
            }
        }
        if ns == Ns::Type
            && let Some(p) = PrimTy::from_name(name)
        {
            return Self::found(Res::PrimTy(p));
        }
        Lookup::NotFound
    }

    /// The crate root `$crate` means for a token: the crate of the macro that wrote it, or
    /// for a transparent macro the crate it's expanded in, that of `scope`.
    pub fn dollar_crate_root(&self, ident: Ident, scope: DefId) -> DefId {
        let expn = ident.span.ctxt.dollar_crate_expn();
        self.expn_crates
            .get(&expn)
            .and_then(|krate| self.crate_roots.get(krate.0 as usize))
            .copied()
            .unwrap_or_else(|| self.crate_root_of(scope))
    }

    /// The edition whose rules a path starting with `first` follows: that of the macro which
    /// wrote it, or of the code in `scope`.
    pub(crate) fn path_edition(&self, first: Ident, scope: DefId) -> Edition {
        first
            .span
            .expn_edition()
            .unwrap_or_else(|| self.edition_of(scope))
    }

    /// Resolves a path in `scope`; `ns` is the namespace of the last segment.
    ///
    /// `import`: resolving a `use` path. In 2015 such paths start at the crate root; in 2018
    /// and later they start in the current scope or at a crate name.
    pub fn resolve_path(&self, path: &[Ident], ns: Ns, scope: DefId, import: bool) -> PathResult {
        self.resolve_path_from(path, ns, scope, import, None)
    }

    pub(crate) fn resolve_path_from(
        &self,
        path: &[Ident],
        ns: Ns,
        scope: DefId,
        import: bool,
        mut module: Option<DefId>,
    ) -> PathResult {
        let mut i = 0;
        while i < path.len() {
            let seg = path[i];
            let is_last = i + 1 == path.len();
            let seg_ns = if is_last { ns } else { Ns::Type };
            let name = seg.name;
            // Path-root keywords.
            if i == 0 || (name == kw::Super && module.is_some()) {
                let handled = match name {
                    kw::PathRoot => {
                        // In Rust 2015 `::name` starts at this crate's root, or else names an
                        // extern crate. A macro there may still make a module of that name, but
                        // waiting for it could be waiting for the macro this path names.
                        let relative = !self.path_edition(seg, scope).at_least_2018();
                        let root = self.crate_root_of(scope);
                        let by_crate = !relative
                            || path.get(1).is_some_and(|next| {
                                let ns = if path.len() == 2 { ns } else { Ns::Type };
                                match self.lookup_in_module_ident(root, *next, ns) {
                                    Lookup::Found(_) => false,
                                    Lookup::NotFound => true,
                                    Lookup::Indeterminate => {
                                        self.extern_crate_for(next.name, scope).is_some()
                                    }
                                }
                            });
                        if by_crate {
                            // `::crate_name::…`
                            let Some(next) = path.get(1) else {
                                return PathResult::Failed {
                                    span: seg.span,
                                    segment: 0,
                                };
                            };
                            match self.extern_crate_for(next.name, scope) {
                                Some(root) => {
                                    module = Some(root);
                                    i += 2;
                                    if i == path.len() {
                                        return PathResult::Module(root);
                                    }
                                    continue;
                                }
                                None if relative => {}
                                None => {
                                    return PathResult::Failed {
                                        span: next.span,
                                        segment: 1,
                                    };
                                }
                            }
                        }
                        module = Some(self.crate_root_of(scope));
                        true
                    }
                    kw::Crate => {
                        module = Some(self.crate_root_of(scope));
                        true
                    }
                    kw::DollarCrate => {
                        module = Some(self.dollar_crate_root(seg, scope));
                        true
                    }
                    kw::SelfLower if i == 0 => {
                        module = Some(self.parent_module(scope));
                        true
                    }
                    kw::Super => {
                        let base = module.unwrap_or_else(|| self.parent_module(scope));
                        let normal = self.parent_module(base);
                        match self.modules[&normal].parent {
                            Some(p) => module = Some(self.parent_module(p)),
                            None => {
                                return PathResult::Failed {
                                    span: seg.span,
                                    segment: i,
                                };
                            }
                        }
                        true
                    }
                    _ => false,
                };
                if handled {
                    i += 1;
                    if i == path.len() {
                        return PathResult::Module(module.unwrap());
                    }
                    continue;
                }
            }
            let lookup = match module {
                Some(m) => self.lookup_in_module_ident(m, seg, seg_ns),
                None => {
                    if import && !self.path_edition(seg, scope).at_least_2018() {
                        let l = self.lookup_in_module_ident(self.crate_root_of(scope), seg, seg_ns);
                        if let Lookup::NotFound = l {
                            if let Some(root) = self.extern_crate_for(name, scope) {
                                Lookup::Found(crate::Binding {
                                    res: Res::Def(crate::DefKind::Mod, root),
                                    vis: crate::Vis::Public,
                                    span: seg.span,
                                    kind: crate::BindingKind::Def,
                                })
                            } else {
                                l
                            }
                        } else {
                            l
                        }
                    } else {
                        self.resolve_ident_lexical(seg, seg_ns, scope)
                    }
                }
            };
            let res = match lookup {
                Lookup::Found(b) => {
                    self.note_use(&b, seg, seg_ns);
                    b.res
                }
                Lookup::Indeterminate => return PathResult::Indeterminate,
                // `Enum::method`, `Trait::CONST`: not a variant or a trait item by name, so
                // an associated item of the type, found with types (as in rustc).
                Lookup::NotFound => {
                    if let Some(m) = module
                        && matches!(self.def_kind(m), DefKind::Enum | DefKind::Trait)
                    {
                        return PathResult::NonModule {
                            res: Res::Def(self.def_kind(m), m),
                            unresolved: path.len() - i,
                        };
                    }
                    return PathResult::Failed {
                        span: seg.span,
                        segment: i,
                    };
                }
            };
            if is_last {
                return match res {
                    Res::Def(DefKind::Mod | DefKind::Block, d) if ns == Ns::Type => {
                        PathResult::Module(d)
                    }
                    _ => PathResult::NonModule { res, unresolved: 0 },
                };
            }
            match res {
                Res::Def(DefKind::Mod | DefKind::Enum | DefKind::Trait | DefKind::Block, d)
                    if self.modules.contains_key(&d) =>
                {
                    module = Some(d);
                }
                Res::Err => return PathResult::NonModule { res, unresolved: 0 },
                // A type: the rest are associated items, resolved with types.
                _ => {
                    return PathResult::NonModule {
                        res,
                        unresolved: path.len() - i - 1,
                    };
                }
            }
            i += 1;
        }
        match module {
            Some(m) => PathResult::Module(m),
            None => PathResult::Failed {
                span: Span::DUMMY,
                segment: 0,
            },
        }
    }

    /// Resolves a module path right away (for `pub(in path)`): `None` if it doesn't name a
    /// module yet.
    pub(crate) fn resolve_module_path_now(&self, path: &[Ident], scope: DefId) -> Option<DefId> {
        match self.resolve_path(path, Ns::Type, scope, true) {
            PathResult::Module(m) => Some(m),
            _ => None,
        }
    }
}

/// Whether a `macro_rules!` has rules like `derive() (…) => {…}`.
fn has_attribute_rules(item: &urc_syntax::ast::Item) -> bool {
    let urc_syntax::ast::ItemKind::MacroDef(definition) = &item.kind else {
        return false;
    };
    let mut depth = 0;
    let mut starts = true;
    let mut tokens = definition.body.tokens.tokens().iter().peekable();
    while let Some(token) = tokens.next() {
        match token.kind {
            TokenKind::Open(_) => depth += 1,
            TokenKind::Close(_) => depth -= 1,
            TokenKind::Semi if depth == 0 => {
                starts = true;
                continue;
            }
            _ if starts
                && token.is_ident()
                && matches!(token.sym.as_str(), "attr" | "derive")
                && matches!(tokens.peek(), Some(next) if matches!(next.kind, TokenKind::Open(_))) =>
            {
                return true;
            }
            _ => {}
        }
        starts = false;
    }
    false
}
