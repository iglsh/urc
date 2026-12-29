//! Which imports and macros are used. Only the linter wants to know.

use crate::imports::ImportKind;
use crate::paths::{Lookup, PathResult};
use crate::{ALL_NS, Binding, BindingKind, CrateNum, DefId, ItemNode, Ns, Res, Resolver, Vis};
use std::sync::Mutex;
use urc_span::{FxHashSet, Ident, Span, Symbol};

#[derive(Default)]
pub(crate) struct Used {
    imports: Mutex<FxHashSet<usize>>,
    macros: FxHashSet<DefId>,
    /// The calls of deprecated macros.
    deprecated: Vec<(CrateNum, DefId, Span)>,
}

/// A `use` that nothing goes through.
pub struct UnusedImport {
    pub module: DefId,
    /// Its part of the `use` tree.
    pub span: Span,
}

impl Resolver<'_> {
    /// Takes note that a name was found through what it was found through.
    pub(crate) fn note_use(&self, binding: &Binding, name: Ident, ns: Ns) {
        let (BindingKind::Import(idx) | BindingKind::Glob(idx)) = binding.kind else {
            return;
        };
        if !self.sess.opts.lint || idx < self.base.imports {
            return;
        }
        if !self.used.imports.lock().unwrap().insert(idx)
            && matches!(binding.kind, BindingKind::Import(_))
        {
            return;
        }
        // What it imports can be an import itself.
        let import = &self.imports[idx];
        let (module, name) = match &import.kind {
            ImportKind::Single { source, .. } => {
                match self.resolve_path_from(&import.path, Ns::Type, import.module, true, None) {
                    PathResult::Module(module) if !import.path.is_empty() => (module, *source),
                    _ => return,
                }
            }
            ImportKind::Glob {
                target: Some(module),
                ..
            } => (*module, name),
            ImportKind::Glob { .. } => return,
        };
        let spaces: &[Ns] = if matches!(binding.kind, BindingKind::Glob(_)) {
            &[ns]
        } else {
            &ALL_NS
        };
        for &ns in spaces {
            if let Lookup::Found(binding) = self.lookup_in_module_ident(module, name, ns) {
                self.note_use(&binding, name, ns);
            }
        }
    }

    pub(crate) fn note_macro(&mut self, def: DefId) {
        if self.sess.opts.lint {
            self.used.macros.insert(def);
        }
    }

    pub(crate) fn note_expansion(&mut self, def: DefId, call: Span) {
        if self.sess.opts.lint
            && let ItemNode::Item(item) = &self.nodes[def.0 as usize]
            && crate::cfg::has_attr(&item.attrs, "deprecated")
        {
            self.used.deprecated.push((self.current_krate, def, call));
        }
    }

    pub fn deprecated_macros(&self, krate: CrateNum) -> impl Iterator<Item = (DefId, Span)> {
        self.used
            .deprecated
            .iter()
            .filter(move |used| used.0 == krate)
            .map(|&(_, def, call)| (def, call))
    }

    pub fn is_macro_used(&self, def: DefId) -> bool {
        self.used.macros.contains(&def)
    }

    fn note_main(&self) {
        let Some(root) = self.crate_roots.first() else {
            return;
        };
        let main = Ident::with_dummy_span(Symbol::intern("main"));
        if let Lookup::Found(binding) = self.lookup_in_module_ident(*root, main, Ns::Value) {
            self.note_use(&binding, main, Ns::Value);
        }
    }

    fn note_traits(&self, uses_trait: &dyn Fn(DefId, DefId) -> bool) {
        for (idx, import) in self.imports.iter().enumerate().skip(self.base.imports) {
            let module = self.parent_module(import.module);
            let is_needed = |res: &Res| res.def_id().is_some_and(|def| uses_trait(module, def));
            let through = |res: Res, kind: BindingKind| Binding {
                res,
                vis: import.vis,
                span: import.span,
                kind,
            };
            match &import.kind {
                ImportKind::Single {
                    target, results, ..
                } => {
                    if let Some(&res) = results.iter().flatten().find(|res| is_needed(res)) {
                        self.note_use(&through(res, BindingKind::Import(idx)), *target, Ns::Type);
                    }
                }
                ImportKind::Glob {
                    target: Some(target),
                    ..
                } => {
                    let names = self
                        .modules
                        .get(target)
                        .map(|module| module.resolutions.iter());
                    for ((name, ns, _), binding) in names.into_iter().flatten() {
                        if is_needed(&binding.res) {
                            let name = Ident::with_dummy_span(*name);
                            self.note_use(&through(binding.res, BindingKind::Glob(idx)), name, *ns);
                        }
                    }
                }
                ImportKind::Glob { .. } => {}
            }
        }
    }

    /// The private imports that no path goes through. `uses_trait` says whether a module needs a trait to be
    /// in scope.
    pub fn unused_imports(&self, uses_trait: &dyn Fn(DefId, DefId) -> bool) -> Vec<UnusedImport> {
        self.note_main();
        self.note_traits(uses_trait);
        let used = self.used.imports.lock().unwrap();
        let mut unused = Vec::new();
        for (idx, import) in self.imports.iter().enumerate().skip(self.base.imports) {
            if used.contains(&idx)
                || import.vis == Vis::Public
                || import.failed
                || import.span.is_dummy()
            {
                continue;
            }
            let is_known = match &import.kind {
                ImportKind::Single { results, .. } => results.iter().any(Option::is_some),
                ImportKind::Glob {
                    is_prelude, target, ..
                } => !is_prelude && target.is_some(),
            };
            if is_known {
                unused.push(UnusedImport {
                    module: import.module,
                    span: import.span,
                });
            }
        }
        unused
    }
}

/// What a `use` brings into scope, for lints about the things themselves.
pub struct Imported {
    pub module: DefId,
    pub span: Span,
    pub defs: Vec<DefId>,
}

impl Resolver<'_> {
    pub fn imported(&self) -> Vec<Imported> {
        let imports = self.imports.iter().skip(self.base.imports);
        let imported = imports.filter_map(|import| match &import.kind {
            ImportKind::Single { results, .. } => Some(Imported {
                module: import.module,
                span: import.span,
                defs: results
                    .iter()
                    .flatten()
                    .filter_map(|res| res.def_id())
                    .collect(),
            }),
            ImportKind::Glob { .. } => None,
        });
        imported.collect()
    }
}
