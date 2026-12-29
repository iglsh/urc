//! `use` declarations, resolved to a fixed point together with macro expansion.

use crate::paths::{Lookup, PathResult};
use crate::{ALL_NS, Binding, BindingKind, DefId, DefKind, Ns, Res, Resolver, Vis};
use urc_span::hygiene::ExpnId;
use urc_span::{Diag, Ident, Span, SyntaxContext, kw};

pub(crate) struct Import {
    /// The scope the `use` is in.
    pub module: DefId,
    /// For a single import, the path up to (not including) the imported name; for a glob,
    /// the whole path.
    pub path: Vec<Ident>,
    pub kind: ImportKind,
    pub vis: Vis,
    pub span: Span,
    pub resolved: bool,
    /// Given up on (reported, or its path failed).
    pub failed: bool,
    #[allow(dead_code)]
    pub expn: ExpnId,
    /// The `macro_rules!` scope at the import: `use m;` can name a `macro_rules! m` above it.
    pub scope: crate::ScopeId,
}

pub(crate) enum ImportKind {
    Single {
        source: Ident,
        target: Ident,
        /// `use a::{self}`: only the module (type namespace).
        type_only: bool,
        /// What was found so far in each namespace (`Type`, `Value`, `Macro`).
        results: [Option<Res>; 3],
    },
    Glob {
        /// `#[prelude_import]`: the standard prelude, not an ordinary glob.
        is_prelude: bool,
        /// The sysroot crate selected for a compiler-generated prelude import.
        extern_root: Option<DefId>,
        target: Option<DefId>,
    },
}

pub(crate) fn ns_index(ns: Ns) -> usize {
    match ns {
        Ns::Type => 0,
        Ns::Value => 1,
        Ns::Macro => 2,
    }
}

impl Resolver<'_> {
    /// What `pub use … as _;` makes known to other crates.
    pub fn nameless_exports(&self) -> Vec<DefId> {
        let mut found = Vec::new();
        for import in &self.imports[self.base.imports..] {
            if let ImportKind::Single {
                target, results, ..
            } = &import.kind
                && target.as_str() == "_"
                && import.vis == Vis::Public
            {
                found.extend(results.iter().flatten().filter_map(|res| res.def_id()));
            }
        }
        found
    }

    /// One pass over the unresolved imports. Returns whether anything changed.
    pub(crate) fn resolve_imports_round(&mut self) -> bool {
        self.resolve_imports_round_with_cycles(false)
    }

    pub(crate) fn resolve_imports_round_with_cycles(&mut self, break_cycles: bool) -> bool {
        let mut progress = false;
        // Imports only transition from pending to resolved. Keep that frontier
        // rather than rescanning all imports after every macro expansion.
        self.pending_imports
            .extend(self.imports_seen..self.imports.len());
        self.imports_seen = self.imports.len();
        let pending = std::mem::take(&mut self.pending_imports);
        for idx in pending {
            if self.imports[idx].resolved {
                continue;
            }
            progress |= match self.imports[idx].kind {
                ImportKind::Single { .. } => self.resolve_single_import(idx, break_cycles),
                ImportKind::Glob { .. } => self.resolve_glob_import(idx),
            };
            if !self.imports[idx].resolved {
                self.pending_imports.push(idx);
            }
        }
        progress
    }

    /// Where a single import's name is looked up: the module its path names, or for a
    /// one-segment `use name;`, the current scope and the extern prelude.
    fn import_source_scope(&self, idx: usize) -> Result<Option<DefId>, bool> {
        let imp = &self.imports[idx];
        if imp.path.is_empty() {
            return Ok(None);
        }
        match self.resolve_path(&imp.path, Ns::Type, imp.module, true) {
            PathResult::Module(m) => Ok(Some(m)),
            // `use Enum::Variant;`, `use Trait::item;`
            PathResult::NonModule {
                res: Res::Def(crate::DefKind::Enum | crate::DefKind::Trait, d),
                unresolved: 0,
            } if self.modules.contains_key(&d) => Ok(Some(d)),
            PathResult::Indeterminate => Err(false),
            PathResult::NonModule { .. } | PathResult::Failed { .. } => Err(true),
        }
    }

    fn resolve_single_import(&mut self, idx: usize, break_cycles: bool) -> bool {
        let (source, target, type_only) = match &self.imports[idx].kind {
            ImportKind::Single {
                source,
                target,
                type_only,
                ..
            } => (*source, *target, *type_only),
            _ => unreachable!(),
        };
        let module = self.imports[idx].module;
        let vis = self.imports[idx].vis;
        let span = self.imports[idx].span;
        let textual = self.imports[idx].scope;
        // Splitting a single import leaves only the root marker in `path`.
        // In Rust 2018 and later, `use ::dep` names the extern prelude.
        let absolute_extern = matches!(self.imports[idx].path.as_slice(), [root] if root.name == kw::PathRoot)
            && self
                .path_edition(self.imports[idx].path[0], module)
                .at_least_2018();
        let relative = !self.path_edition(source, module).at_least_2018();
        let mut scope = if absolute_extern {
            Ok(None)
        } else {
            self.set_current_import(Some(idx));
            let scope = self.import_source_scope(idx);
            self.set_current_import(None);
            scope
        };
        if scope.is_err() {
            if let Some(first) = self.imports[idx].path.first().map(|id| id.name) {
                if !first.is_path_segment_keyword()
                    && !first.is_reserved(true)
                    && self.extern_crate_for(first, module).is_none()
                {
                    if self.try_load_named_crate(first).is_some() {
                        self.set_current_import(Some(idx));
                        scope = self.import_source_scope(idx);
                        self.set_current_import(None);
                    }
                }
            }
        }
        let scope = match scope {
            Ok(s) => s,
            // Failed paths are reported at the end, when nothing more can change.
            Err(_) => return false,
        };
        // `use crate;`, `use self as x;`, `use super;`: the module itself.
        if scope.is_none()
            && !absolute_extern
            && matches!(
                source.name,
                kw::Crate | kw::SelfLower | kw::Super | kw::DollarCrate
            )
        {
            if let PathResult::Module(m) = self.resolve_path(&[source], Ns::Type, module, true) {
                self.define(
                    module,
                    target,
                    Ns::Type,
                    Binding {
                        res: Res::Def(crate::DefKind::Mod, m),
                        vis,
                        span,
                        kind: BindingKind::Import(idx),
                    },
                );
                self.imports[idx].resolved = true;
                return true;
            }
            return false;
        }
        let mut progress = false;
        let mut indeterminate = false;
        for ns in ALL_NS {
            if type_only && ns != Ns::Type {
                continue;
            }
            if let ImportKind::Single { results, .. } = &self.imports[idx].kind
                && results[ns_index(ns)].is_some()
            {
                continue;
            }
            self.set_current_import(Some(idx));
            let lookup = match scope {
                Some(m) => match self.lookup_in_module_ident(m, source, ns) {
                    Lookup::Indeterminate if break_cycles => self
                        .cyclic_import_glob(m, source, ns, idx)
                        .map_or(Lookup::Indeterminate, Lookup::Found),
                    lookup => lookup,
                },
                None if absolute_extern => match self.extern_crate_for(source.name, module) {
                    Some(root) if ns == Ns::Type => Lookup::Found(Binding {
                        res: Res::Def(DefKind::Mod, root),
                        vis: Vis::Public,
                        span: source.span,
                        kind: BindingKind::Def,
                    }),
                    _ => Lookup::NotFound,
                },
                None if relative => {
                    let root = self.crate_root_of(module);
                    match self.lookup_in_module_ident(root, source, ns) {
                        // From a macro of an older edition, crates count as well.
                        Lookup::NotFound
                            if ns == Ns::Type && self.edition_of(module).at_least_2018() =>
                        {
                            self.extern_crate_for(source.name, module).map_or(
                                Lookup::NotFound,
                                |root| {
                                    Lookup::Found(Binding {
                                        res: Res::Def(DefKind::Mod, root),
                                        vis: Vis::Public,
                                        span: source.span,
                                        kind: BindingKind::Def,
                                    })
                                },
                            )
                        }
                        lookup => lookup,
                    }
                }
                None => {
                    // `use name;` in 2018: a `macro_rules!` above it, a name in scope here,
                    // or a crate.
                    let mut weak = false;
                    let textual = if ns == Ns::Macro {
                        match self.lookup_textual(source.name, textual) {
                            crate::expand::MacroLookup::Found(d) => Some(d),
                            crate::expand::MacroLookup::Indeterminate => {
                                weak = true;
                                None
                            }
                            crate::expand::MacroLookup::NotFound => None,
                        }
                    } else {
                        None
                    };
                    match textual {
                        Some(d) => Lookup::Found(Binding {
                            res: Res::Def(crate::DefKind::Macro(crate::MacroKind::Bang), d),
                            vis: Vis::Public,
                            span,
                            kind: BindingKind::Def,
                        }),
                        None => {
                            match self.resolve_ident_lexical_ext(source, ns, module, weak, None) {
                                Lookup::Found(b) if matches!(b.kind, BindingKind::Import(i) if i == idx) => {
                                    Lookup::NotFound
                                }
                                other => other,
                            }
                        }
                    }
                }
            };
            self.set_current_import(None);
            match lookup {
                Lookup::Found(b) => {
                    // A public macro may share its name with a private module.
                    // Import the accessible namespace only; binding the private
                    // module would shadow the extern crate in later imports.
                    if !self.is_accessible_from(b.vis, module) {
                        continue;
                    }
                    // An import can't make a name more visible than it is.
                    // A local macro_rules definition has textual visibility,
                    // but `pub(crate) use macro_name` gives it path visibility
                    // outside its defining module.
                    let local_macro = matches!(b.res,
                        Res::Def(crate::DefKind::Macro(crate::MacroKind::Bang), d)
                            if self.macros.get(&d).is_some_and(|m| !m.macro_2_0));
                    let import_vis = if local_macro && !matches!(vis, Vis::Public) {
                        vis
                    } else {
                        self.min_vis(vis, b.vis)
                    };
                    if let ImportKind::Single { results, .. } = &mut self.imports[idx].kind {
                        results[ns_index(ns)] = Some(b.res);
                    }
                    if target.as_str() == "_" {
                        // `use Trait as _;`: the trait is in scope for method calls.
                        if let Res::Def(crate::DefKind::Trait | crate::DefKind::TraitAlias, t) =
                            b.res
                        {
                            if !self.modules[&module].anon_traits.contains(&t) {
                                self.modules.get_mut(&module).unwrap().anon_traits.push(t);
                                self.propagate_anon_trait_to_glob_importers(module, t);
                            }
                        }
                    } else {
                        self.define(
                            module,
                            target,
                            ns,
                            Binding {
                                res: b.res,
                                vis: import_vis,
                                span,
                                kind: BindingKind::Import(idx),
                            },
                        );
                    }
                    progress = true;
                }
                Lookup::Indeterminate => indeterminate = true,
                Lookup::NotFound => {}
            }
        }
        let found_any = match &self.imports[idx].kind {
            ImportKind::Single { results, .. } => results.iter().any(Option::is_some),
            _ => false,
        };
        // A one-segment import can name a value or macro without naming a crate.
        // Resolve every namespace before attempting source-based crate discovery;
        // otherwise `pub use thread_local;` can load an unrelated registry package
        // while probing the (empty) type namespace.
        if !found_any
            && !indeterminate
            && scope.is_none()
            && (absolute_extern || !relative)
            && !source.name.is_path_segment_keyword()
            && !source.name.is_reserved(true)
            && self.extern_crate_for(source.name, module).is_none()
            && self.try_load_named_crate(source.name).is_some()
            // Finding a globally loaded crate is not progress if this
            // producer cannot name it. Otherwise a pending one-segment import
            // keeps the fixed-point loop running forever without changing it.
            && self.extern_crate_for(source.name, module).is_some()
        {
            return true;
        }
        if !indeterminate && found_any {
            self.imports[idx].resolved = true;
            progress = true;
        }
        progress
    }

    /// An explicit re-export can depend on the very name it is supposed to
    /// override. Follow the pending single imports in this namespace back to the
    /// current import before using the underlying glob.
    fn cyclic_import_glob(
        &self,
        mut module: DefId,
        mut name: Ident,
        ns: Ns,
        current: usize,
    ) -> Option<Binding> {
        let key = |name: Ident| (name.name, ns, name.span.ctxt);
        let importer = self.imports[current].module;
        let glob = *self.modules.get(&module)?.resolutions.get(&key(name))?;
        if !matches!(glob.kind, BindingKind::Glob(_))
            || !self.is_accessible_from(glob.vis, importer)
        {
            return None;
        }
        for _ in 0..64 {
            let data = self.modules.get(&module)?;
            if data.pending_macros > 0 || data.globs.iter().any(|&i| !self.imports[i].resolved) {
                return None;
            }
            if let Some(binding) = data.resolutions.get(&key(name))
                && (!matches!(binding.kind, BindingKind::Glob(_)) || binding.res != glob.res)
            {
                return None;
            }
            let mut pending = data
                .single_imports
                .get(&(name.name, name.span.ctxt))?
                .iter()
                .filter_map(|&idx| {
                    let import = &self.imports[idx];
                    let ImportKind::Single {
                        source,
                        type_only,
                        results,
                        ..
                    } = &import.kind
                    else {
                        return None;
                    };
                    (!import.resolved
                        && !import.failed
                        && (!type_only || ns == Ns::Type)
                        && results[ns_index(ns)].is_none())
                    .then_some((idx, *source))
                });
            let (idx, source) = pending.next()?;
            if pending.next().is_some() {
                return None;
            }
            if idx == current {
                return Some(glob);
            }
            if !self.is_accessible_from(self.imports[idx].vis, importer) {
                return None;
            }
            module = self.import_source_scope(idx).ok()??;
            name = source;
        }
        None
    }

    fn resolve_glob_import(&mut self, idx: usize) -> bool {
        let module = self.imports[idx].module;
        let path = self.imports[idx].path.clone();
        let glob_name = Ident::new(kw::Empty, self.imports[idx].span);
        self.set_current_import(Some(idx));
        let extern_root = match self.imports[idx].kind {
            ImportKind::Glob { extern_root, .. } => extern_root,
            _ => unreachable!("expected a glob import"),
        };
        let mut target = match extern_root {
            Some(root) => self.resolve_path_from(&path[1..], Ns::Type, module, true, Some(root)),
            // `use *;` in 2015: everything in the crate's root.
            None if path.is_empty() && !self.path_edition(glob_name, module).at_least_2018() => {
                PathResult::Module(self.crate_root_of(module))
            }
            None => self.resolve_path(&path, Ns::Type, module, true),
        };
        self.set_current_import(None);
        if extern_root.is_none()
            && !matches!(target, PathResult::Module(_) | PathResult::NonModule { .. })
        {
            if let Some(first) = path.first().map(|id| id.name) {
                if !first.is_path_segment_keyword()
                    && !first.is_reserved(true)
                    && self.extern_crate_for(first, module).is_none()
                {
                    if self.try_load_named_crate(first).is_some() {
                        self.set_current_import(Some(idx));
                        target = self.resolve_path(&path, Ns::Type, module, true);
                        self.set_current_import(None);
                    }
                }
            }
        }
        let target = match target {
            PathResult::Module(m) => m,
            PathResult::NonModule {
                res: Res::Def(crate::DefKind::Enum | crate::DefKind::Trait, d),
                unresolved: 0,
            } => d,
            _ => return false,
        };
        self.imports[idx].resolved = true;
        let is_prelude = matches!(
            self.imports[idx].kind,
            ImportKind::Glob {
                is_prelude: true,
                ..
            }
        );
        if let ImportKind::Glob { target: t, .. } = &mut self.imports[idx].kind {
            *t = Some(target);
        }
        if is_prelude {
            let krate = self.defs[self.imports[idx].module.0 as usize].krate;
            self.crate_preludes.insert(krate, target);
            self.crate_has_prelude_import.insert(krate);
            self.prelude = Some(target);
            self.has_prelude_import = true;
            return true;
        }
        self.modules
            .get_mut(&target)
            .unwrap()
            .glob_importers
            .push(idx);
        let names: Vec<((urc_span::Symbol, Ns, SyntaxContext), Binding)> = self.modules[&target]
            .resolutions
            .iter()
            .map(|(k, b)| (*k, *b))
            .collect();
        for ((name, ns, ctxt), b) in names {
            self.import_by_glob(idx, Ident::new(name, Span { ctxt, ..b.span }), ns, b);
        }
        let anon = self.modules[&target].anon_traits.clone();
        for t in anon {
            if !self.modules[&module].anon_traits.contains(&t) {
                self.modules.get_mut(&module).unwrap().anon_traits.push(t);
                self.propagate_anon_trait_to_glob_importers(module, t);
            }
        }
        true
    }

    fn import_by_glob(&mut self, idx: usize, ident: Ident, ns: Ns, b: Binding) {
        let importer = self.imports[idx].module;
        if !self.is_accessible_from(b.vis, importer) {
            return;
        }
        let vis = self.min_vis(self.imports[idx].vis, b.vis);
        let res = match b.kind {
            BindingKind::Ambiguous(_) => b.res,
            _ => b.res,
        };
        self.define(
            importer,
            ident,
            ns,
            Binding {
                res,
                vis,
                span: self.imports[idx].span,
                kind: BindingKind::Glob(idx),
            },
        );
    }

    /// A name appeared or changed in `module`: pass it on to globs importing from it.
    pub(crate) fn propagate_to_glob_importers(&mut self, module: DefId, ident: Ident, ns: Ns) {
        let importers = match self.modules.get(&module) {
            Some(m) if !m.glob_importers.is_empty() => m.glob_importers.clone(),
            _ => return,
        };
        let Some(b) = self.modules[&module]
            .resolutions
            .get(&(ident.name, ns, ident.span.ctxt.normalize_to_macros_2_0()))
            .copied()
        else {
            return;
        };
        for idx in importers {
            self.import_by_glob(idx, ident, ns, b);
        }
    }

    pub(crate) fn propagate_anon_trait_to_glob_importers(
        &mut self,
        module: DefId,
        trait_def: DefId,
    ) {
        let importers = match self.modules.get(&module) {
            Some(m) if !m.glob_importers.is_empty() => m.glob_importers.clone(),
            _ => return,
        };
        for idx in importers {
            let importer = self.imports[idx].module;
            if !self.modules[&importer].anon_traits.contains(&trait_def) {
                self.modules
                    .get_mut(&importer)
                    .unwrap()
                    .anon_traits
                    .push(trait_def);
                self.propagate_anon_trait_to_glob_importers(importer, trait_def);
            }
        }
    }

    pub(crate) fn report_unresolved_imports(&mut self) {
        for idx in self.base.imports..self.imports.len() {
            if self.imports[idx].resolved {
                continue;
            }
            self.imports[idx].failed = true;
            let imp = &self.imports[idx];
            let mut full: Vec<String> = imp
                .path
                .iter()
                .map(|i| i.name.as_str().to_string())
                .collect();
            if let ImportKind::Single {
                source, results, ..
            } = &imp.kind
            {
                if results.iter().any(Option::is_some) {
                    continue;
                }
                full.push(source.name.as_str().to_string());
            }
            let full = full.join("::").replace("{{root}}::", "::");
            self.sess.dcx.emit(
                Diag::error(format!("unresolved import `{full}`"))
                    .code("E0432")
                    .span(imp.span, "no such module or item"),
            );
        }
    }
}
