//! Phase 1, collection: items into definitions and module scopes.

use crate::cfg;
use crate::cfg::CfgContext;
use crate::imports::{Import, ImportKind};
use crate::loader::{Loader, ModDir};
use crate::{
    Binding, BindingKind, CtorKind, CtorOf, DefId, DefKind, FragmentKind, InvocKind, Invocation,
    ItemNode, MacroKind, ModuleData, Ns, Res, Resolver, ScopeId, TextualScope, Vis,
};
use std::path::{Path, PathBuf};
use urc_span::hygiene::ExpnId;
use urc_span::session::Session;
use urc_span::{Diag, FxHashMap, FxHashSet, Ident, Span, Symbol, SyntaxContext, kw, sym};
use urc_syntax::ast::{
    self, AssocItemKind, ForeignItemKind, ItemKind, ModKind, P, UseTreeKind, VariantData,
};

/// A resolver with a crate that has no items yet, and the compiler's own macros.
fn empty_resolver(sess: &Session, crate_name: Symbol) -> Resolver<'_> {
    let edition = sess.edition();
    let mut r = Resolver {
        source_files: Default::default(),
        source_env: Default::default(),
        test_harnesses: Default::default(),
        crate_features: Default::default(),
        attribute_macro_names: Default::default(),
        derive_helpers: Default::default(),
        unstable_macros: Default::default(),
        crate_no_main: Default::default(),
        libtest: None,
        loads_libtest: false,
        expanded_bodies: Default::default(),
        base: Default::default(),
        sess,
        edition,
        crate_name,
        root: DefId(0),
        defs: Vec::new(),
        nodes: Vec::new(),
        modules: Default::default(),
        children: Default::default(),
        impls: Vec::new(),
        crate_attrs: Vec::new(),
        features: Default::default(),
        lang_items: Default::default(),
        extern_prelude: Default::default(),
        used_externs: Default::default(),
        crate_extern_preludes: Default::default(),
        extern_artifacts: Default::default(),
        metadata_dependencies_seen: Default::default(),
        interface_crates: Default::default(),
        validate: sess.opts.validates(),
        checked_crates: [crate::CrateNum::LOCAL].into_iter().collect(),
        source_contexts: Default::default(),
        unavailable_crates: Default::default(),
        macro_use_prelude: Default::default(),
        crate_macro_uses: Default::default(),
        prelude: None,
        has_prelude_import: false,
        no_std: false,
        no_core: false,
        no_main: false,
        recursion_limit: 0,
        has_no_end: false,
        open_files: Vec::new(),
        imports: Vec::new(),
        pending_imports: Vec::new(),
        imports_seen: 0,
        invocations: Vec::new(),
        pending_invocations: Vec::new(),
        invocations_seen: 0,
        scopes: vec![TextualScope::Empty],
        macros: Default::default(),
        item_scopes: Default::default(),
        item_expns: Default::default(),
        loader: Loader::default(),
        expn_crates: Default::default(),
        include_dirs: Default::default(),
        crate_roots: Vec::new(),
        proc_macro_crates: Default::default(),
        current_krate: crate::CrateNum::LOCAL,
        crate_cfgs: Default::default(),
        crate_has_explicit_features: Default::default(),
        crate_editions: Default::default(),
        crate_preludes: Default::default(),
        crate_has_prelude_import: Default::default(),
        uses: Vec::new(),
        used: Default::default(),
        current_import: std::sync::atomic::AtomicUsize::new(usize::MAX),
    };
    r.crate_editions.insert(crate::CrateNum::LOCAL, edition);
    let root = r.new_def(DefKind::Mod, None, crate_name, Span::DUMMY, Vis::Public);
    r.root = root;
    r.crate_roots.push(root);

    for builtin in [
        "format",
        "print",
        "println",
        "eprint",
        "eprintln",
        "write",
        "writeln",
        "vec",
        "matches",
        "todo",
        "unimplemented",
        "panic",
        "panic_2015",
        "panic_2021",
        "assert",
        "debug_assert",
        "debug_assert_eq",
        "debug_assert_ne",
        "cfg",
        "env",
        "option_env",
        "concat",
        "stringify",
        "include",
        "include_str",
        "include_bytes",
        "format_args",
        "format_args_nl",
        "const_format_args",
    ] {
        let sym = Symbol::intern(builtin);
        let def = r.new_def(
            DefKind::Macro(MacroKind::Bang),
            None,
            sym,
            Span::DUMMY,
            Vis::Public,
        );
        r.macro_use_prelude.insert(sym, def);
        r.macros.insert(
            def,
            crate::MacroData {
                def,
                kind: crate::macros::MacroImpl::Builtin(
                    crate::macros::builtin::BuiltinMacro::from_name(builtin),
                ),
                krate: crate::CrateNum::LOCAL,
                edition,
                macro_2_0: false,
            },
        );
    }
    for builtin in [
        "Clone",
        "Copy",
        "Debug",
        "Default",
        "Eq",
        "Hash",
        "Ord",
        "PartialEq",
        "PartialOrd",
        "ConstParamTy",
    ] {
        let sym = Symbol::intern(builtin);
        let def = r.new_def(
            DefKind::Macro(MacroKind::Derive),
            None,
            sym,
            Span::DUMMY,
            Vis::Public,
        );
        r.macro_use_prelude.insert(sym, def);
        r.macros.insert(
            def,
            crate::MacroData {
                def,
                kind: crate::macros::MacroImpl::Builtin(
                    crate::macros::builtin::BuiltinMacro::from_name(builtin),
                ),
                krate: crate::CrateNum::LOCAL,
                edition,
                macro_2_0: false,
            },
        );
    }
    r
}

/// The standard library, resolved and expanded as far as it goes without a crate using it.
pub(crate) fn sysroot_resolver(sess: &Session) -> Option<Resolver<'_>> {
    let mut r = empty_resolver(sess, kw::Empty);
    let root = r.root;
    let dir = ModDir::owned_by_file(Path::new(""));
    r.modules.insert(root, new_module(root, None, root, dir));
    for name in ["std", "test"] {
        let source = find_sysroot_crate(sess, name)?;
        let root = r.load_extern_crate(Symbol::intern(name), &source, None)?;
        if name == "test" {
            r.libtest = Some(root);
        }
    }
    if let Some(source) = find_sysroot_crate(sess, "proc_macro") {
        r.load_extern_crate(Symbol::intern("proc_macro"), &source, None)?;
    }
    r.resolve_items();
    r.expand_bodies();
    r.is_complete().then(|| r.into_base())
}

/// The crates that `sess` has as `--extern`, on top of the standard library, for the crates that
/// use them.
pub(crate) fn dependencies_resolver<'s>(
    sess: &'s Session,
    mut r: Resolver<'s>,
) -> Option<Resolver<'s>> {
    r.begin(sess, kw::Empty);
    r.load_extern_crates();
    r.resolve_items();
    r.expand_bodies();
    r.is_complete().then(|| r.into_base())
}

impl<'s> Resolver<'s> {
    fn is_complete(&self) -> bool {
        !self.sess.dcx.has_errors()
            && self.pending_imports.is_empty()
            && self.pending_invocations.is_empty()
    }

    fn into_base(mut self) -> Self {
        self.base = crate::Base {
            defs: self.defs.len(),
            imports: self.imports.len(),
            crates: self.crate_roots.len(),
        };
        self
    }

    /// Makes a resolver of the sysroot one for the crate `sess` is about.
    fn begin(&mut self, sess: &'s Session, crate_name: Symbol) {
        self.sess = sess;
        self.validate = sess.opts.validates();
        let edition = self.sess.edition();
        self.edition = edition;
        self.crate_name = crate_name;
        self.defs[self.root.0 as usize].name = crate_name;
        self.crate_editions.insert(crate::CrateNum::LOCAL, edition);
        for def in self.macro_use_prelude.values() {
            if let Some(data) = self.macros.get_mut(def) {
                data.edition = edition;
            }
        }
        // What the crate can name is up to its own attributes and `--extern`s.
        // The root of a workspace has none: there, its dependencies' are what counts.
        let batch = sess.opts.batch_check;
        self.extern_prelude
            .retain(|name, _| batch && matches!(name.as_str(), "core" | "alloc" | "std"));
        self.used_externs = Default::default();
        self.unavailable_crates.clear();
        self.source_files.clear();
        self.source_env.clear();
        self.prelude = None;
        self.has_prelude_import = false;
        self.adopt_copies();
    }

    /// Igel gives a workspace's compiler copies of the interfaces. Those of crates that are
    /// loaded already stand for these.
    fn adopt_copies(&mut self) {
        let mut loaded: FxHashMap<_, Vec<_>> = FxHashMap::default();
        for (path, &root) in &self.extern_artifacts {
            loaded
                .entry(path.file_name().map(ToOwned::to_owned))
                .or_default()
                .push((path.clone(), root));
        }
        for copy in &self.sess.opts.batch_artifacts {
            let copy = extern_artifact_key(copy);
            for (path, root) in loaded
                .get(&copy.file_name().map(ToOwned::to_owned))
                .into_iter()
                .flatten()
            {
                if *path != copy && std::fs::read(path).ok() == std::fs::read(&copy).ok() {
                    self.extern_artifacts.insert(copy.clone(), *root);
                }
            }
        }
    }
}

/// Whether the crate can be compiled on top of [`sysroot_resolver`]'s libraries.
fn takes_sysroot(sess: &Session, crate_name: Symbol) -> bool {
    let sysroot = |name: &str| matches!(name, "core" | "alloc" | "std");
    let mut externs = sess.opts.externs.iter();
    !sysroot(crate_name.as_str())
        && !externs.any(|entry| sysroot(&entry.name) && entry.path.is_some())
}

pub(crate) fn new_resolver<'s>(
    sess: &'s Session,
    crate_name: Symbol,
    root_file: &Path,
    base: Option<Resolver<'s>>,
) -> Resolver<'s> {
    let edition = sess.edition();
    let mut base = base.filter(|_| takes_sysroot(sess, crate_name));
    let mut loader = Loader::default();
    let mut parsed = loader.take(root_file, edition, false);
    if let Some(parsed) = &mut parsed {
        for d in std::mem::take(&mut parsed.diags) {
            sess.dcx.emit(d);
        }
        let attrs = &mut parsed.krate.attrs;
        if !cfg::process_attrs(sess, edition, attrs) {
            parsed.krate.items.clear();
        }
        // A workspace's own root has nothing in it. Those of its crates are checked by Igel.
        base = base.filter(|_| sess.opts.batch_check || !cfg::has_attr(attrs, "no_core"));
    }
    let mut r = match base {
        Some(mut base) => {
            base.begin(sess, crate_name);
            base
        }
        None => empty_resolver(sess, crate_name),
    };
    let root = r.root;
    std::mem::swap(&mut r.loader, &mut loader);
    let dir = ModDir::owned_by_file(root_file);
    r.record_source_file(root_file);
    r.open_files.extend(root_file.canonicalize());
    let Some(parsed) = parsed else {
        sess.dcx.emit(Diag::error(format!(
            "couldn't read `{}`",
            root_file.display()
        )));
        r.modules.insert(root, new_module(root, None, root, dir));
        return r;
    };
    let ast::Crate { attrs, items, span } = parsed.krate;
    r.defs[root.0 as usize].span = span;
    r.read_crate_attrs(&attrs);
    r.crate_features
        .insert(crate::CrateNum::LOCAL, r.features.clone());
    let no_implicit_prelude = cfg::has_attr(&attrs, "no_implicit_prelude");
    r.crate_attrs = attrs;
    let mut module = new_module(root, None, root, dir.clone());
    module.no_implicit_prelude = no_implicit_prelude;
    r.modules.insert(root, module);
    if r.crate_name == sym::core {
        r.add_macro_use(root);
    }

    if sess.opts.batch_check {
        r.loader.prefetch_workspace(sess);
    }
    r.load_extern_crates();

    {
        let prelude_crate = if !r.no_std
            && r.crate_name != Symbol::intern("std")
            && r.extern_prelude.contains_key(&Symbol::intern("std"))
        {
            Some(Symbol::intern("std"))
        } else if !r.no_core
            && r.crate_name != sym::core
            && r.extern_prelude.contains_key(&sym::core)
        {
            Some(sym::core)
        } else {
            None
        };
        if let Some(krate_sym) = prelude_crate {
            let extern_root = r.extern_crate_for(krate_sym, root);
            if let Some(extern_root) = extern_root {
                r.add_macro_use(extern_root);
                r.define(
                    root,
                    Ident::new(krate_sym, Span::DUMMY),
                    Ns::Type,
                    Binding {
                        res: Res::Def(DefKind::Mod, extern_root),
                        vis: Vis::Restricted(root),
                        span: Span::DUMMY,
                        kind: BindingKind::Implicit,
                    },
                );
            }
            let edition_sym = match edition {
                urc_span::Edition::E2024 => Symbol::intern("rust_2024"),
                urc_span::Edition::E2021 => Symbol::intern("rust_2021"),
                urc_span::Edition::E2018 => Symbol::intern("rust_2018"),
                urc_span::Edition::E2015 => Symbol::intern("rust_2015"),
            };
            // `#![no_implicit_prelude]` is about the names, not about the crate.
            let imports = (!no_implicit_prelude).then(|| Import {
                module: root,
                scope: ScopeId::EMPTY,
                vis: Vis::Restricted(root),
                span: Span::DUMMY,
                path: vec![
                    Ident::new(krate_sym, Span::DUMMY),
                    Ident::new(Symbol::intern("prelude"), Span::DUMMY),
                    Ident::new(edition_sym, Span::DUMMY),
                ],
                kind: ImportKind::Glob {
                    is_prelude: true,
                    extern_root,
                    target: None,
                },
                expn: ExpnId::ROOT,
                resolved: false,
                failed: false,
            });
            r.imports.extend(imports);
        }
    }

    let cfg_ctx = r.active_cfg_context();
    r.loader.prefetch(&cfg_ctx, edition, &items, &dir, false);
    r.collect_items(root, items, ScopeId::EMPTY, ExpnId::ROOT);
    r
}

pub(crate) fn new_module(
    def: DefId,
    parent: Option<DefId>,
    normal_module: DefId,
    dir: ModDir,
) -> ModuleData {
    ModuleData {
        def,
        parent,
        normal_module,
        resolutions: Default::default(),
        globs: Vec::new(),
        glob_importers: Vec::new(),
        anon_traits: Vec::new(),
        no_implicit_prelude: false,
        pending_macros: 0,
        single_imports: Default::default(),
        dir,
    }
}

/// The value of `#[lang = "…"]`.
fn lang_attr(attrs: &[ast::Attribute]) -> Option<Symbol> {
    attrs
        .iter()
        .find(|a| a.has_name(sym::lang))
        .and_then(cfg::attr_str_value)
}

impl<'s> Resolver<'s> {
    pub(crate) fn libtest(&mut self) -> Option<DefId> {
        if self.libtest.is_none() {
            let source = find_sysroot_crate(self.sess, "test")?;
            let name = Symbol::intern("test");
            let other = self.extern_prelude.remove(&name);
            self.loads_libtest = true;
            self.libtest = self.load_extern_crate(name, &source, None);
            self.loads_libtest = false;
            if let Some(other) = other {
                self.extern_prelude.insert(name, other);
            }
        }
        self.libtest
    }

    fn raise_recursion_limit(&mut self, attr: &ast::Attribute) {
        let limit = cfg::attr_str_value(attr).and_then(|limit| limit.as_str().parse().ok());
        self.recursion_limit = self.recursion_limit.max(limit.unwrap_or(0));
    }

    fn read_crate_attrs(&mut self, attrs: &[ast::Attribute]) {
        for attr in attrs {
            let Some(name) = attr.name() else { continue };
            match name.as_str() {
                "no_std" => self.no_std = true,
                "no_core" => self.no_core = true,
                "no_main" => self.no_main = true,
                "recursion_limit" => self.raise_recursion_limit(attr),
                "feature" => {
                    if let Some(item) = cfg::attr_item(attr)
                        && let ast::AttrArgs::Delimited(args) = &item.args
                    {
                        for part in cfg::split_commas(args.tokens.tokens()) {
                            if let Some(t) = part.first() {
                                self.features.insert(t.sym);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    pub(crate) fn new_scope(&mut self, s: TextualScope) -> ScopeId {
        self.scopes.push(s);
        ScopeId(self.scopes.len() as u32 - 1)
    }

    /// The visibility an item written with `vis` in `module` has.
    pub fn resolve_vis(&self, vis: &ast::Visibility, module: DefId) -> Vis {
        let normal = self.parent_module(module);
        match &vis.kind {
            ast::VisibilityKind::Public => Vis::Public,
            ast::VisibilityKind::Inherited => Vis::Restricted(normal),
            ast::VisibilityKind::Restricted {
                path, shorthand, ..
            } => {
                let first = path.segments.first().map(|s| s.ident.name);
                if *shorthand || path.segments.len() == 1 {
                    match first {
                        Some(kw::Crate) => return Vis::Restricted(self.crate_root_of(module)),
                        Some(kw::SelfLower) => return Vis::Restricted(normal),
                        Some(kw::Super) => {
                            let parent = self.modules[&normal]
                                .parent
                                .map(|p| self.parent_module(p))
                                .unwrap_or(normal);
                            return Vis::Restricted(parent);
                        }
                        _ => {}
                    }
                }
                // `pub(in path)`: the path must name an ancestor module; resolved from the
                // crate root (2018) or relative to it (2015) like any absolute path.
                let segs: Vec<Ident> = path.segments.iter().map(|s| s.ident).collect();
                match self.resolve_module_path_now(&segs, normal) {
                    Some(m) if self.is_descendant_of(normal, m) => Vis::Restricted(m),
                    _ => {
                        self.sess.dcx.emit(
                            Diag::error("visibilities can only be restricted to ancestor modules")
                                .code("E0742")
                                .span(vis.span, ""),
                        );
                        Vis::Restricted(normal)
                    }
                }
            }
        }
    }

    /// Binds a name in a scope, applying shadowing rules: definitions and single imports
    /// beat glob imports; two different globs make the name ambiguous.
    pub(crate) fn define(&mut self, module: DefId, ident: Ident, ns: Ns, binding: Binding) {
        if ident.name == kw::Underscore || ident.name == kw::Empty {
            return;
        }
        let key = (ident.name, ns, ident.span.ctxt.normalize_to_macros_2_0());
        let widens_visibility = self
            .modules
            .get(&module)
            .and_then(|m| m.resolutions.get(&key))
            .is_some_and(|old| {
                old.res == binding.res
                    && old.vis != binding.vis
                    && self.min_vis(old.vis, binding.vis) == old.vis
            });
        let m = self
            .modules
            .get_mut(&module)
            .expect("binding in a scope that isn't one");
        let changed = match m.resolutions.get(&key).copied() {
            None => {
                m.resolutions.insert(key, binding);
                true
            }
            Some(old) => {
                if matches!(old.kind, BindingKind::Implicit) {
                    m.resolutions.insert(key, binding);
                    self.propagate_to_glob_importers(module, ident, ns);
                    return;
                }
                if matches!(binding.kind, BindingKind::Implicit) {
                    return;
                }
                let old_glob = matches!(old.kind, BindingKind::Glob(_) | BindingKind::Ambiguous(_));
                let new_glob = matches!(binding.kind, BindingKind::Glob(_));
                if old.res == binding.res {
                    // Re-imported, or the same thing twice: keep the stronger binding.
                    if old_glob && !new_glob {
                        m.resolutions.insert(key, binding);
                        true
                    } else if widens_visibility {
                        m.resolutions.insert(
                            key,
                            Binding {
                                vis: binding.vis,
                                ..old
                            },
                        );
                        true
                    } else if old.kind != binding.kind
                        && matches!(old.kind, BindingKind::Ambiguous(_))
                    {
                        false
                    } else {
                        false
                    }
                } else if old_glob && !new_glob
                    || matches!((old.kind, binding.kind),
                        (BindingKind::Glob(old_import), BindingKind::Glob(new_import))
                            if old_import == new_import)
                {
                    // A glob tracks its source scope when a stronger binding replaces
                    // the source's earlier resolution.
                    m.resolutions.insert(key, binding);
                    true
                } else if !old_glob && new_glob {
                    false
                } else if old_glob && new_glob {
                    if let BindingKind::Ambiguous(_) = old.kind {
                        false
                    } else {
                        m.resolutions.insert(
                            key,
                            Binding {
                                kind: BindingKind::Ambiguous(binding.res),
                                ..old
                            },
                        );
                        true
                    }
                } else {
                    // Two definitions (or imports) with one name in one namespace.
                    let what = binding.res.descr();
                    self.sess.dcx.emit(
                        Diag::error(format!(
                            "the name `{}` is defined multiple times",
                            ident.name
                        ))
                        .code("E0428")
                        .span(binding.span, format!("`{}` redefined here", ident.name))
                        .label(
                            old.span,
                            format!("previous definition of the {what} `{}` here", ident.name),
                        ),
                    );
                    false
                }
            }
        };
        if changed {
            self.propagate_to_glob_importers(module, ident, ns);
        }
    }

    pub(crate) fn define_def(&mut self, module: DefId, ident: Ident, ns: Ns, res: Res, vis: Vis) {
        self.define(
            module,
            ident,
            ns,
            Binding {
                res,
                vis,
                span: ident.span,
                kind: BindingKind::Def,
            },
        );
    }

    /// Takes an item's `cfg`s into account and reports whether it stays.
    fn keep(&mut self, attrs: &mut Vec<ast::Attribute>, module: DefId, scope: ScopeId) -> bool {
        let cfg_ctx = self.active_cfg_context();
        if !cfg::process_attrs_ctx(&cfg_ctx, &self.sess.dcx, self.edition, attrs) {
            return false;
        }
        self.expand_attr_values(attrs, module, scope);
        true
    }

    fn keep_harness_item(&self, attrs: &[ast::Attribute]) -> bool {
        self.cfg_set(Symbol::intern("test"), None)
            || !attrs.iter().any(|a| {
                crate::test_harness::named(a, "test") || crate::test_harness::named(a, "bench")
            })
    }

    /// `#[lang = stringify!(x)]`, `#[doc = include_str!("x")]`: macro calls in attribute
    /// values expand to literals before anything reads them.
    pub(crate) fn expand_attr_values(
        &mut self,
        attrs: &mut [ast::Attribute],
        module: DefId,
        scope: ScopeId,
    ) {
        for a in attrs.iter_mut() {
            let is_doc = a.has_name(sym::doc);
            let ast::AttrKind::Normal(item) = &mut a.kind else {
                continue;
            };
            let ast::AttrArgs::Eq(_, expr) = &mut item.args else {
                continue;
            };
            let ast::ExprKind::MacCall(mac) = &expr.kind else {
                continue;
            };
            // Documentation doesn't change what's compiled: `#[doc = concat!(…)]` isn't
            // expanded (std has hundreds, many through further macros).
            if is_doc {
                expr.kind = ast::ExprKind::Lit(ast::Lit {
                    kind: urc_syntax::token::LitKind::Str,
                    symbol: kw::Empty,
                    suffix: kw::Empty,
                    span: expr.span,
                });
                continue;
            }
            match self.eager_attr_literal(mac.clone(), module, scope) {
                Ok(lit) => expr.kind = ast::ExprKind::Lit(lit),
                Err(d) => self.sess.dcx.emit(d),
            }
        }
    }

    pub(crate) fn push_invocation(
        &mut self,
        kind: InvocKind,
        module: DefId,
        scope: ScopeId,
        fragment: FragmentKind,
        span: Span,
        expn: ExpnId,
        attrs: Vec<ast::Attribute>,
    ) -> ScopeId {
        let idx = self.invocations.len();
        self.invocations.push(Invocation {
            kind,
            module,
            scope,
            fragment,
            span,
            parent_expn: expn,
            attrs,
            output_scope: None,
            done: false,
            failed: false,
        });
        if let Some(m) = self.modules.get_mut(&module) {
            m.pending_macros += 1;
        }
        self.new_scope(TextualScope::Invocation {
            invoc: idx,
            parent: scope,
        })
    }

    /// Collects items into `module` in order; returns the textual macro scope after them.
    pub(crate) fn collect_items(
        &mut self,
        module: DefId,
        items: Vec<P<ast::Item>>,
        mut scope: ScopeId,
        expn: ExpnId,
    ) -> ScopeId {
        for mut item in items {
            if !self.keep(&mut item.attrs, module, scope) {
                continue;
            }
            // Derives and attribute macros must see the same configured shape
            // that will later be lowered and type checked.
            if let ItemKind::Struct(_, generics)
            | ItemKind::Union(_, generics)
            | ItemKind::Enum(_, generics) = &mut item.kind
            {
                let ctx = self.active_cfg_context();
                generics.params.retain_mut(|param| {
                    cfg::process_attrs_ctx(&ctx, &self.sess.dcx, self.edition, &mut param.attrs)
                });
            }
            match &mut item.kind {
                ItemKind::Struct(data, _) | ItemKind::Union(data, _) => self.strip_fields(data),
                ItemKind::Enum(data, _) => {
                    let ctx = self.active_cfg_context();
                    data.variants.retain_mut(|variant| {
                        cfg::process_attrs_ctx(
                            &ctx,
                            &self.sess.dcx,
                            self.edition,
                            &mut variant.attrs,
                        )
                    });
                    for variant in &mut data.variants {
                        self.strip_fields(&mut variant.data);
                    }
                }
                _ => {}
            }
            scope = self.collect_configured_item(module, item, scope, expn, 0);
        }
        scope
    }

    /// Queues the attribute macro on an associated or foreign item, if there is one.
    /// `Ok` is the textual scope after its expansion.
    fn expand_nested_item_attribute<K>(
        &mut self,
        item: &ast::Item<K>,
        module: DefId,
        scope: ScopeId,
        fragment: FragmentKind,
        expn: ExpnId,
    ) -> Option<ScopeId> {
        let mut first = 0;
        let (index, macro_) = loop {
            let (index, macro_) = self.attribute_macro(&item.attrs, module, scope, first)?;
            // The compiler looks for the library's own by name.
            if !self.names_builtin_macro(&macro_.path, module, scope) {
                break (index, macro_);
            }
            first = index + 1;
        };
        let (path, args) = (macro_.path.clone(), macro_.args.clone());
        let span = item.attrs[index].span;
        match crate::proc_macro::item_input(item, None, |i, _| i == index, &self.sess.dcx) {
            Ok(body) => Some(self.push_invocation(
                InvocKind::Attr {
                    path,
                    body,
                    args: attribute_arguments(args),
                    item: None,
                },
                module,
                scope,
                fragment,
                span,
                expn,
                Vec::new(),
            )),
            Err(diag) => {
                self.sess.dcx.emit(diag);
                Some(scope)
            }
        }
    }

    pub(crate) fn collect_configured_item(
        &mut self,
        module: DefId,
        item: P<ast::Item>,
        scope: ScopeId,
        expn: ExpnId,
        first_attr: usize,
    ) -> ScopeId {
        let attribute = self.attribute_macro(&item.attrs, module, scope, first_attr);
        if let Some((index, macro_)) = attribute {
            let (path, args) = (macro_.path.clone(), macro_.args.clone());
            let span = item.attrs[index].span;
            return self.push_invocation(
                InvocKind::Attr {
                    path,
                    body: Vec::new(),
                    args: attribute_arguments(args),
                    item: Some((item, index)),
                },
                module,
                scope,
                FragmentKind::Items,
                span,
                expn,
                Vec::new(),
            );
        }
        if self.keep_harness_item(&item.attrs) {
            self.collect_item(module, item, scope, expn)
        } else {
            scope
        }
    }

    fn collect_item(
        &mut self,
        module: DefId,
        mut item: P<ast::Item>,
        scope: ScopeId,
        expn: ExpnId,
    ) -> ScopeId {
        let vis = self.resolve_vis(&item.vis, module);
        let ident = item.ident;
        let span = item.span;
        match &mut item.kind {
            ItemKind::MacCall(_) => {
                let ItemKind::MacCall(mac) =
                    std::mem::replace(&mut item.kind, ItemKind::Use(empty_use_tree(span)))
                else {
                    unreachable!()
                };
                let attrs = std::mem::take(&mut item.attrs);
                return self.push_invocation(
                    InvocKind::Bang(mac),
                    module,
                    scope,
                    FragmentKind::Items,
                    span,
                    expn,
                    attrs,
                );
            }
            ItemKind::MacroDef(def) => {
                let macro_rules = def.macro_rules;
                let id = self.new_def(
                    DefKind::Macro(MacroKind::Bang),
                    Some(module),
                    ident.name,
                    span,
                    vis,
                );
                self.item_scopes.insert(id, scope);
                self.item_expns.insert(id, expn);
                let exported = cfg::has_attr(&item.attrs, "macro_export");
                self.nodes[id.0 as usize] = ItemNode::Item(item);
                if macro_rules {
                    // A macro_rules definition enters textual scope. A use or
                    // #[macro_export] can also introduce a path binding.
                    if exported {
                        let root = self.crate_root_of(module);
                        self.define_def(
                            root,
                            ident,
                            Ns::Macro,
                            Res::Def(DefKind::Macro(MacroKind::Bang), id),
                            Vis::Public,
                        );
                    }
                    return self.new_scope(TextualScope::Def {
                        name: ident.name,
                        mac: id,
                        parent: scope,
                    });
                }
                self.define_def(
                    module,
                    ident,
                    Ns::Macro,
                    Res::Def(DefKind::Macro(MacroKind::Bang), id),
                    vis,
                );
                return scope;
            }
            ItemKind::Use(_) => {
                let ItemKind::Use(tree) = &item.kind else {
                    unreachable!()
                };
                let is_prelude = cfg::has_attr(&item.attrs, "prelude_import");
                if is_prelude {
                    self.has_prelude_import = true;
                    self.crate_has_prelude_import.insert(self.current_krate);
                }
                self.collect_use_tree(module, tree, &[], vis, is_prelude, expn, scope);
                if self.sess.opts.lint {
                    self.uses.push((module, item));
                }
                return scope;
            }
            ItemKind::ExternCrate(orig) => {
                let orig_name = orig.unwrap_or(ident.name);
                let target = if orig_name == kw::SelfLower {
                    Some(self.crate_root_of(module))
                } else if let Some(root) = self.extern_crate_for(orig_name, module) {
                    Some(root)
                } else {
                    self.try_load_named_crate(orig_name)
                };
                match target {
                    Some(root) => {
                        self.define_def(module, ident, Ns::Type, Res::Def(DefKind::Mod, root), vis);
                        if module == self.crate_root_of(module) {
                            // An explicit alias belongs to the producer's own
                            // extern prelude, including `extern crate self as
                            // core` when compiling core itself. Putting it only
                            // in the shared prelude either loses the alias or
                            // changes what another producer's `core` means.
                            self.crate_extern_preludes
                                .entry(self.def(module).krate)
                                .or_default()
                                .insert(ident.name, root);
                            if self.def(module).krate == crate::CrateNum::LOCAL
                                && ident.name != Symbol::intern("std")
                                && ident.name != sym::core
                                && ident.name != Symbol::intern("alloc")
                            {
                                self.extern_prelude.entry(ident.name).or_insert(root);
                            }
                        }
                        if cfg::has_attr(&item.attrs, "macro_use") {
                            self.add_macro_use(root);
                        }
                    }
                    None => self.sess.dcx.emit(
                        Diag::error(format!("can't find crate for `{orig_name}`"))
                            .code("E0463")
                            .span(span, "can't find crate"),
                    ),
                }
                return scope;
            }
            ItemKind::Mod(..) => return self.collect_mod(module, item, vis, scope, expn),
            _ => {}
        }
        let id = self.define_item(module, &mut item, vis, scope, expn);
        // Derives queue their expansions after the item they apply to.
        let derives = derive_paths(&item.attrs);
        self.nodes[id.0 as usize] = ItemNode::Item(item);
        self.push_derives(derives, id, module, scope, expn)
    }

    pub(crate) fn push_derives(
        &mut self,
        derives: Vec<(ast::Path, bool, usize)>,
        item: DefId,
        module: DefId,
        mut scope: ScopeId,
        expn: ExpnId,
    ) -> ScopeId {
        for (path, is_const, attr_index) in derives {
            let span = path.span;
            scope = self.push_invocation(
                InvocKind::Derive {
                    path,
                    item,
                    is_const,
                    attr_index,
                },
                module,
                scope,
                FragmentKind::Items,
                span,
                expn,
                Vec::new(),
            );
        }
        scope
    }

    fn add_macro_use(&mut self, krate_root: DefId) {
        let sources = self.crate_macro_uses.entry(self.current_krate).or_default();
        if !sources.contains(&krate_root) {
            sources.push(krate_root);
        }
    }

    /// Where `mod x;` in `module`, from the expansion `expn`, looks for files: next to the
    /// innermost file `include!`d into that module, or in the module's own directory.
    pub(crate) fn mod_dir(&self, module: DefId, mut expn: ExpnId) -> crate::loader::ModDir {
        while !self.include_dirs.is_empty() && expn != ExpnId::ROOT {
            if let Some((_, dir)) = self.include_dirs.get(&expn).filter(|(m, _)| *m == module) {
                return dir.clone();
            }
            expn = expn.data().parent;
        }
        self.modules[&module].dir.clone()
    }

    fn collect_mod(
        &mut self,
        module: DefId,
        mut item: P<ast::Item>,
        vis: Vis,
        scope: ScopeId,
        expn: ExpnId,
    ) -> ScopeId {
        let ident = item.ident;
        let parent_dir = self.mod_dir(module, expn);
        let ItemKind::Mod(_, kind) = &mut item.kind else {
            unreachable!()
        };
        let mut open_file = None;
        let (items, dir) = match std::mem::replace(kind, ModKind::Unloaded) {
            ModKind::Loaded {
                items,
                inline,
                span,
            } => {
                let dir = parent_dir.inline_child(ident.name, &item.attrs);
                *kind = ModKind::Loaded {
                    items: Vec::new(),
                    inline,
                    span,
                };
                (items, dir)
            }
            ModKind::Unloaded => {
                let candidates = match parent_dir.file_candidates(ident.name, &item.attrs) {
                    Ok(c) => c,
                    Err(msg) => {
                        self.sess.dcx.emit(Diag::error(msg).span(item.span, ""));
                        return scope;
                    }
                };
                let found = candidates.iter().find(|(p, _)| p.is_file()).cloned();
                // Missing alternatives matter too: creating foo.rs can change
                // the meaning of a previously selected foo/mod.rs.
                for (candidate, _) in &candidates {
                    self.record_source_file(candidate);
                }
                let Some((path, dir)) = found else {
                    let names: Vec<String> = candidates
                        .iter()
                        .map(|(p, _)| p.display().to_string())
                        .collect();
                    self.sess.dcx.emit(
                        Diag::error(format!("file not found for module `{}`", ident.name))
                            .code("E0583")
                            .span(item.span, "")
                            .help(format!(
                                "to create the module `{}`, create file \"{}\"",
                                ident.name,
                                names.join("\" or \"")
                            )),
                    );
                    return scope;
                };
                let file = path.canonicalize().unwrap_or_else(|_| path.clone());
                if let Some(from) = self.open_files.iter().position(|open| *open == file) {
                    let around = self.open_files[from..].iter().chain([&file]);
                    let around: Vec<_> = around.map(|file| file.display().to_string()).collect();
                    let message = format!("circular modules: {}", around.join(" -> "));
                    (self.sess.dcx).emit(Diag::error(message).span(item.span, ""));
                    return scope;
                }
                open_file = Some(file);
                // `cfg_if! { … mod x; … }`: the file isn't the macro's.
                let Some(parsed) = self.loader.take(
                    &path,
                    self.edition_of(module),
                    self.interface_crates.contains(&self.current_krate)
                        && !self.checked_crates.contains(&self.current_krate)
                        && !self.sess.opts.needs_dependency_bodies(),
                ) else {
                    self.sess.dcx.emit(
                        Diag::error(format!("couldn't read `{}`", path.display()))
                            .span(item.span, ""),
                    );
                    return scope;
                };
                for d in parsed.diags {
                    self.sess.dcx.emit(d);
                }
                let mut inner = parsed.krate.attrs;
                // A module file's inner attributes are the module's: `#![cfg(…)]` at the top
                // of a file removes the module.
                let cfg_ctx = self.active_cfg_context();
                if !cfg::process_attrs_ctx(&cfg_ctx, &self.sess.dcx, self.edition, &mut inner) {
                    return scope;
                }
                item.attrs.extend(inner);
                if let ItemKind::Mod(_, kind) = &mut item.kind {
                    *kind = ModKind::Loaded {
                        items: Vec::new(),
                        inline: false,
                        span: parsed.krate.span,
                    };
                }
                (parsed.krate.items, dir)
            }
        };
        let id = self.new_def(DefKind::Mod, Some(module), ident.name, item.span, vis);
        let mut data = new_module(id, Some(module), id, dir);
        data.no_implicit_prelude = cfg::has_attr(&item.attrs, "no_implicit_prelude")
            || self.modules[&module].no_implicit_prelude;
        self.modules.insert(id, data);
        self.define_def(module, ident, Ns::Type, Res::Def(DefKind::Mod, id), vis);
        if let Some(lang) = lang_attr(&item.attrs) {
            self.lang_items.insert(lang, id);
        }
        let macro_use = cfg::has_attr(&item.attrs, "macro_use");
        self.item_scopes.insert(id, scope);
        self.item_expns.insert(id, expn);
        self.nodes[id.0 as usize] = ItemNode::Item(item);
        let is_file = open_file.is_some();
        self.open_files.extend(open_file);
        let end = self.collect_items(id, items, scope, expn);
        if is_file {
            self.open_files.pop();
        }
        if macro_use { end } else { scope }
    }

    /// Defines a non-module item and binds its names; returns its `DefId`.
    fn define_item(
        &mut self,
        module: DefId,
        item: &mut P<ast::Item>,
        vis: Vis,
        scope: ScopeId,
        expn: ExpnId,
    ) -> DefId {
        let ident = item.ident;
        let span = item.span;
        let lang = lang_attr(&item.attrs);
        let (kind, ns) = match &item.kind {
            ItemKind::Struct(..) => (DefKind::Struct, Some(Ns::Type)),
            ItemKind::Union(..) => (DefKind::Union, Some(Ns::Type)),
            ItemKind::Enum(..) => (DefKind::Enum, Some(Ns::Type)),
            ItemKind::Trait(..) => (DefKind::Trait, Some(Ns::Type)),
            ItemKind::TraitAlias(..) => (DefKind::TraitAlias, Some(Ns::Type)),
            ItemKind::TyAlias(..) => (DefKind::TyAlias, Some(Ns::Type)),
            ItemKind::Fn(..) => (DefKind::Fn, Some(Ns::Value)),
            ItemKind::Const(..) => (DefKind::Const, Some(Ns::Value)),
            ItemKind::Static(s) => (
                DefKind::Static {
                    mutable: s.mutability == ast::Mutability::Mut,
                },
                Some(Ns::Value),
            ),
            ItemKind::Impl(imp) => (
                DefKind::Impl {
                    of_trait: imp.of_trait.is_some(),
                },
                None,
            ),
            ItemKind::ForeignMod(_) => (DefKind::ForeignMod, None),
            ItemKind::GlobalAsm(_) => (DefKind::GlobalAsm, None),
            ItemKind::Mod(..)
            | ItemKind::MacCall(_)
            | ItemKind::MacroDef(_)
            | ItemKind::Use(_)
            | ItemKind::ExternCrate(_) => {
                unreachable!("handled by collect_item")
            }
        };
        let id = self.new_def(kind, Some(module), ident.name, span, vis);
        self.item_scopes.insert(id, scope);
        self.item_expns.insert(id, expn);
        if let Some(lang) = lang {
            self.lang_items.insert(lang, id);
        }
        if let Some(ns) = ns {
            self.define_def(module, ident, ns, Res::Def(kind, id), vis);
        }
        match &mut item.kind {
            ItemKind::Struct(data, _) | ItemKind::Union(data, _) => {
                self.strip_fields(data);
                if let Some(ctor_kind) = ctor_kind(data) {
                    // The constructor is no more visible than the least visible field.
                    let mut ctor_vis = vis;
                    for f in data.fields() {
                        let fv = self.resolve_vis(&f.vis, module);
                        ctor_vis = self.min_vis(ctor_vis, fv);
                    }
                    if matches!(item.kind, ItemKind::Struct(..)) {
                        self.define_def(
                            module,
                            ident,
                            Ns::Value,
                            Res::Def(DefKind::Ctor(CtorOf::Struct, ctor_kind), id),
                            ctor_vis,
                        );
                    }
                }
            }
            ItemKind::Enum(def, _) => {
                let mut data = new_module(
                    id,
                    Some(module),
                    self.parent_module(module),
                    self.modules[&module].dir.clone(),
                );
                data.no_implicit_prelude = true;
                self.modules.insert(id, data);
                let cfg_ctx = self.active_cfg_context();
                def.variants.retain_mut(|v| {
                    cfg::process_attrs_ctx(&cfg_ctx, &self.sess.dcx, self.edition, &mut v.attrs)
                });
                for v in &mut def.variants {
                    self.strip_fields(&mut v.data);
                }
                for v in &def.variants {
                    let vid = self.new_def(DefKind::Variant, Some(id), v.ident.name, v.span, vis);
                    if let Some(lang) = lang_attr(&v.attrs) {
                        self.lang_items.insert(lang, vid);
                    }
                    self.define_def(id, v.ident, Ns::Type, Res::Def(DefKind::Variant, vid), vis);
                    if let Some(ck) = ctor_kind(&v.data) {
                        self.define_def(
                            id,
                            v.ident,
                            Ns::Value,
                            Res::Def(DefKind::Ctor(CtorOf::Variant, ck), vid),
                            vis,
                        );
                    }
                }
            }
            ItemKind::Trait(t) => {
                let mut data = new_module(
                    id,
                    Some(module),
                    self.parent_module(module),
                    self.modules[&module].dir.clone(),
                );
                data.no_implicit_prelude = true;
                self.modules.insert(id, data);
                let items = std::mem::take(&mut t.items);
                self.collect_assoc_items(id, module, items, scope, expn);
            }
            ItemKind::Impl(imp) => {
                self.impls.push(id);
                let items = std::mem::take(&mut imp.items);
                self.collect_assoc_items(id, module, items, scope, expn);
            }
            ItemKind::ForeignMod(fm) => {
                let items = std::mem::take(&mut fm.items);
                self.collect_foreign_items(id, module, items, scope, expn);
            }
            _ => {}
        }
        id
    }

    /// Removes fields whose `cfg` doesn't hold.
    fn strip_fields(&self, data: &mut VariantData) {
        match data {
            VariantData::Struct { fields } | VariantData::Tuple(fields, _) => {
                let cfg_ctx = self.active_cfg_context();
                fields.retain_mut(|f| {
                    cfg::process_attrs_ctx(&cfg_ctx, &self.sess.dcx, self.edition, &mut f.attrs)
                });
            }
            VariantData::Unit(_) => {}
        }
    }

    /// Associated items of a trait or impl `owner` declared in `module`.
    pub(crate) fn collect_assoc_items(
        &mut self,
        owner: DefId,
        module: DefId,
        items: Vec<P<ast::AssocItem>>,
        mut scope: ScopeId,
        expn: ExpnId,
    ) {
        let is_trait = self.def_kind(owner) == DefKind::Trait;
        let owner_vis = self.def(owner).vis;
        for mut item in items {
            if !self.keep(&mut item.attrs, module, scope) || !self.keep_harness_item(&item.attrs) {
                continue;
            }
            if let Some(after) = self.expand_nested_item_attribute(
                &item,
                module,
                scope,
                FragmentKind::AssocItems(owner),
                expn,
            ) {
                scope = after;
                continue;
            }
            let span = item.span;
            let (kind, ns) = match &item.kind {
                AssocItemKind::MacCall(_) => {
                    let AssocItemKind::MacCall(mac) = std::mem::replace(
                        &mut item.kind,
                        AssocItemKind::Type(Box::new(empty_ty_alias())),
                    ) else {
                        unreachable!()
                    };
                    let attrs = std::mem::take(&mut item.attrs);
                    scope = self.push_invocation(
                        InvocKind::Bang(mac),
                        module,
                        scope,
                        FragmentKind::AssocItems(owner),
                        span,
                        expn,
                        attrs,
                    );
                    continue;
                }
                AssocItemKind::Fn(_) => (DefKind::AssocFn, Ns::Value),
                AssocItemKind::Const(_) => (DefKind::AssocConst, Ns::Value),
                AssocItemKind::Type(_) => (DefKind::AssocTy, Ns::Type),
            };
            let vis = if is_trait {
                owner_vis
            } else {
                self.resolve_vis(&item.vis, module)
            };
            let id = self.new_def(kind, Some(owner), item.ident.name, span, vis);
            self.item_scopes.insert(id, scope);
            self.item_expns.insert(id, expn);
            if let Some(lang) = lang_attr(&item.attrs) {
                self.lang_items.insert(lang, id);
            }
            if is_trait {
                self.define_def(owner, item.ident, ns, Res::Def(kind, id), Vis::Public);
            }
            self.nodes[id.0 as usize] = ItemNode::Assoc(item);
        }
    }

    pub(crate) fn collect_foreign_items(
        &mut self,
        owner: DefId,
        module: DefId,
        items: Vec<P<ast::ForeignItem>>,
        mut scope: ScopeId,
        expn: ExpnId,
    ) {
        for mut item in items {
            if !self.keep(&mut item.attrs, module, scope) || !self.keep_harness_item(&item.attrs) {
                continue;
            }
            if let Some(after) = self.expand_nested_item_attribute(
                &item,
                module,
                scope,
                FragmentKind::ForeignItems(owner),
                expn,
            ) {
                scope = after;
                continue;
            }
            let span = item.span;
            let (kind, ns) = match &item.kind {
                ForeignItemKind::MacCall(_) => {
                    let ForeignItemKind::MacCall(mac) = std::mem::replace(
                        &mut item.kind,
                        ForeignItemKind::TyAlias(Box::new(empty_ty_alias())),
                    ) else {
                        unreachable!()
                    };
                    let attrs = std::mem::take(&mut item.attrs);
                    scope = self.push_invocation(
                        InvocKind::Bang(mac),
                        module,
                        scope,
                        FragmentKind::ForeignItems(owner),
                        span,
                        expn,
                        attrs,
                    );
                    continue;
                }
                ForeignItemKind::Fn(_) => (DefKind::Fn, Ns::Value),
                ForeignItemKind::Static(s) => (
                    DefKind::Static {
                        mutable: s.mutability == ast::Mutability::Mut,
                    },
                    Ns::Value,
                ),
                ForeignItemKind::TyAlias(_) => (DefKind::ForeignTy, Ns::Type),
            };
            let vis = self.resolve_vis(&item.vis, module);
            let id = self.new_def(kind, Some(owner), item.ident.name, span, vis);
            self.item_scopes.insert(id, scope);
            self.item_expns.insert(id, expn);
            if let Some(lang) = lang_attr(&item.attrs) {
                self.lang_items.insert(lang, id);
            }
            self.define_def(module, item.ident, ns, Res::Def(kind, id), vis);
            self.nodes[id.0 as usize] = ItemNode::Foreign(item);
        }
    }

    /// Flattens a `use` tree into imports.
    #[allow(clippy::too_many_arguments)]
    fn collect_use_tree(
        &mut self,
        module: DefId,
        tree: &ast::UseTree,
        prefix: &[Ident],
        vis: Vis,
        is_prelude: bool,
        expn: ExpnId,
        scope: ScopeId,
    ) {
        let mut path: Vec<Ident> = prefix.to_vec();
        path.extend(tree.prefix.segments.iter().map(|s| s.ident));
        match &tree.kind {
            UseTreeKind::Simple(rename) => {
                let Some(&last) = path.last() else { return };
                // `use a::{self}` / `use a::{self as b}`: the module `a` itself.
                let (source_path, source, type_only) =
                    if last.name == kw::SelfLower && path.len() > 1 {
                        let p = path[..path.len() - 1].to_vec();
                        let s = *p.last().unwrap();
                        (p[..p.len() - 1].to_vec(), s, true)
                    } else {
                        (path[..path.len() - 1].to_vec(), last, false)
                    };
                let target = rename.unwrap_or(source);
                if target.name != kw::Underscore {
                    let idx = self.imports.len();
                    self.modules
                        .get_mut(&module)
                        .unwrap()
                        .single_imports
                        .entry((target.name, target.span.ctxt.normalize_to_macros_2_0()))
                        .or_default()
                        .push(idx);
                }
                self.imports.push(Import {
                    module,
                    path: source_path,
                    kind: ImportKind::Single {
                        source,
                        target,
                        type_only,
                        results: [None; 3],
                    },
                    vis,
                    span: tree.span,
                    resolved: false,
                    failed: false,
                    expn,
                    scope,
                });
            }
            UseTreeKind::Glob => {
                if !is_prelude {
                    self.modules
                        .get_mut(&module)
                        .unwrap()
                        .globs
                        .push(self.imports.len());
                }
                self.imports.push(Import {
                    module,
                    path,
                    kind: ImportKind::Glob {
                        is_prelude,
                        extern_root: None,
                        target: None,
                    },
                    vis,
                    span: tree.span,
                    resolved: false,
                    failed: false,
                    expn,
                    scope,
                });
            }
            UseTreeKind::Nested { items, .. } => {
                for (sub, _) in items {
                    self.collect_use_tree(module, sub, &path, vis, is_prelude, expn, scope);
                }
            }
        }
    }
}

/// The tokens between an attribute's delimiters.
fn attribute_arguments(args: ast::AttrArgs) -> Vec<urc_syntax::token::Token> {
    match args {
        ast::AttrArgs::Delimited(args) => args.tokens.tokens().to_vec(),
        _ => Vec::new(),
    }
}

fn ctor_kind(data: &VariantData) -> Option<CtorKind> {
    match data {
        VariantData::Tuple(..) => Some(CtorKind::Fn),
        VariantData::Unit(_) => Some(CtorKind::Const),
        VariantData::Struct { .. } => None,
    }
}

pub(crate) fn derive_attribute(attr: &ast::Attribute) -> Option<(&ast::AttrItem, bool)> {
    let item = cfg::attr_item(attr)?;
    let name = item.path.segments.last()?.ident.name;
    match name.as_str() {
        "derive" => Some((item, false)),
        "derive_const" => Some((item, true)),
        _ => None,
    }
}

/// The name `#[derive]` gets on an item that an attribute macro after it made: what it
/// derives is done, but the attributes of its macros can still be there.
pub(crate) const EXPANDED_DERIVE: &str = "rustc_expanded_derive";

/// Whether the compiler expands an attribute itself, so that a macro after it on the same
/// item doesn't see it.
pub(crate) fn is_expanded_before_macros(attr: &ast::Attribute) -> bool {
    derive_attribute(attr).is_some()
        || attr.has_name(Symbol::intern(EXPANDED_DERIVE))
        || crate::test_harness::named(attr, "test")
        || crate::test_harness::named(attr, "bench")
}

/// Derive paths in expansion order, with their constness and attribute index.
pub(crate) fn derive_paths(attrs: &[ast::Attribute]) -> Vec<(ast::Path, bool, usize)> {
    derive_paths_of(attrs, derive_attribute)
}

pub(crate) fn derive_paths_of(
    attrs: &[ast::Attribute],
    derive: impl Fn(&ast::Attribute) -> Option<(&ast::AttrItem, bool)>,
) -> Vec<(ast::Path, bool, usize)> {
    let mut out = Vec::new();
    for (attr_index, a) in attrs.iter().enumerate() {
        let Some((item, is_const)) = derive(a) else {
            continue;
        };
        let ast::AttrArgs::Delimited(args) = &item.args else {
            continue;
        };
        for part in cfg::split_commas(args.tokens.tokens()) {
            if part.is_empty() {
                continue;
            }
            let mut toks = part.to_vec();
            toks.push(urc_syntax::token::Token::new(
                urc_syntax::token::TokenKind::Eof,
                a.span,
            ));
            let dcx = urc_span::DiagCtxt::buffered();
            let mut p = urc_syntax::Parser::new(&toks, urc_span::Edition::E2021, &dcx);
            if let Ok(path) = p.parse_path(urc_syntax::PathStyle::Mod) {
                out.push((path, is_const, attr_index));
            }
        }
    }
    out
}

fn empty_use_tree(span: Span) -> ast::UseTree {
    ast::UseTree {
        prefix: ast::Path {
            span,
            segments: Vec::new(),
        },
        kind: UseTreeKind::Glob,
        span,
    }
}

fn empty_ty_alias() -> ast::TyAlias {
    ast::TyAlias {
        defaultness: ast::Defaultness::Final,
        generics: ast::Generics::default(),
        bounds: Vec::new(),
        ty: None,
        after_where: ast::WhereClause::default(),
    }
}

/// Rust artifact names place the disambiguator after a hyphen. A prefix
/// without that boundary would also select e.g. `core_foundation` for `core`.
fn matches_rmeta_name(file_name: &str, crate_name: &str) -> bool {
    file_name
        .strip_prefix("lib")
        .and_then(|name| name.strip_suffix(".rmeta"))
        .is_some_and(|stem| {
            stem == crate_name
                || stem
                    .strip_prefix(crate_name)
                    .is_some_and(|suffix| suffix.starts_with('-'))
        })
}

/// The source interfaces that may describe an external crate: exactly the named artifact and
/// its companion, or, for a crate found by name, matching ones in the `-L` directories.
fn interface_candidates(
    sess: &Session,
    name: Symbol,
    extern_artifact: Option<&Path>,
) -> Vec<PathBuf> {
    // The exact companion is authoritative even before the archive exists:
    // urc's source interface can be published while its producer is checking.
    let Some(p) = extern_artifact else {
        let name_dashed = name.as_str().replace('_', "-");
        let name_snake = name.as_str().replace('-', "_");
        return sess
            .opts
            .search_paths
            .iter()
            .flat_map(|(_, path)| sess.directory_entries(path).to_vec())
            .filter(|path| {
                path.file_name().is_some_and(|file| {
                    let file = file.to_string_lossy();
                    matches_rmeta_name(&file, &name_snake)
                        || matches_rmeta_name(&file, &name_dashed)
                })
            })
            .collect();
    };
    let mut candidates = vec![p.to_path_buf(), p.with_extension("rmeta")];
    if !p.is_file()
        && !p.with_extension("rmeta").is_file()
        && let Some(file_name) = p.file_name()
    {
        for (_, sp) in &sess.opts.search_paths {
            let candidate = sp.join(file_name);
            candidates.push(candidate.with_extension("rmeta"));
            candidates.push(candidate);
        }
    }
    candidates
}

/// An external crate's cfgs and edition, as recorded by its producer. A crate without an
/// interface (sysroot sources, `--extern name=lib.rs`) has the session's target cfgs, and
/// no features.
pub(crate) fn load_crate_config(
    sess: &Session,
    name: Symbol,
    extern_artifact: Option<&Path>,
) -> (
    FxHashSet<(Symbol, Option<Symbol>)>,
    bool,
    Option<urc_span::Edition>,
) {
    let mut cfgs: FxHashSet<_> = sess
        .cfg
        .iter()
        .filter(|(key, _)| !matches!(key.as_str(), "feature" | "test"))
        .copied()
        .collect();
    for candidate in interface_candidates(sess, name, extern_artifact) {
        let Ok(content) = std::fs::read_to_string(&candidate) else {
            continue;
        };
        if !content.starts_with("URC_META") {
            continue;
        }
        // Older/manual interfaces can contain only features. Full producer
        // configurations also carry target_arch; those must not inherit
        // unrelated consumer cfgs.
        if content
            .lines()
            .any(|line| line.starts_with("cfg=target_arch="))
        {
            cfgs.clear();
        }
        let mut edition = None;
        for line in content.lines() {
            if let Some(cfg) = line.strip_prefix("cfg=") {
                cfgs.insert(match cfg.split_once('=') {
                    Some((key, value)) => (
                        Symbol::intern(key),
                        Some(Symbol::intern(value.trim_matches('"'))),
                    ),
                    None => (Symbol::intern(cfg), None),
                });
            } else if edition.is_none()
                && let Some(value) = line.strip_prefix("edition=")
            {
                edition = urc_span::Edition::parse(value);
            }
        }
        return (cfgs, true, edition);
    }
    (cfgs, false, None)
}

impl<'s> Resolver<'s> {
    pub(crate) fn load_extern_crate(
        &mut self,
        name: Symbol,
        path: &Path,
        meta_artifact: Option<&Path>,
    ) -> Option<DefId> {
        if path.extension().is_some_and(|ext| ext == "rmeta") {
            let source = resolve_extern_source(name.as_str(), path, self.sess)?;
            return self.load_extern_crate(name, &source, Some(path));
        }
        let relocated_artifact = meta_artifact.map(|artifact| source_artifact(artifact, self.sess));
        let meta_artifact = relocated_artifact.as_deref();
        let artifact_key = meta_artifact.map(extern_artifact_key);
        if let Some(root) = artifact_key
            .as_ref()
            .and_then(|key| self.extern_artifacts.get(key))
            .copied()
        {
            self.extern_prelude.insert(name, root);
            return Some(root);
        }
        if meta_artifact.is_none()
            && let Some(&root) = self.extern_prelude.get(&name)
        {
            return Some(root);
        }
        if std::env::var_os("URC_DEBUG_RESOLVE").is_some()
            && (name.as_str().contains("serde") || name.as_str().contains("toml"))
        {
            eprintln!(
                "DEBUG: load_extern_crate: name={name}, path={}",
                path.display()
            );
        }
        // An extern alias names the dependency in the consumer, not the
        // producer crate. In particular, core renamed to
        // rustc_std_workspace_core must keep core's language-item identity.
        let alias = name;
        let name = meta_artifact
            .and_then(|artifact| {
                let content = std::fs::read_to_string(artifact.with_extension("rmeta")).ok()?;
                if !content.starts_with("URC_META") {
                    return None;
                }
                content
                    .lines()
                    .find_map(|line| line.strip_prefix("crate-name="))
                    .map(Symbol::intern)
                    .or_else(|| {
                        artifact
                            .file_stem()?
                            .to_str()?
                            .strip_prefix("lib")
                            .map(|stem| Symbol::intern(stem.split('-').next().unwrap_or(stem)))
                    })
            })
            .unwrap_or(name);
        let krate = crate::CrateNum(self.crate_roots.len() as u32);
        let root = DefId(self.defs.len() as u32);
        self.defs.push(crate::DefData {
            kind: DefKind::Mod,
            krate,
            parent: None,
            name,
            span: Span::DUMMY,
            vis: Vis::Public,
        });
        self.nodes.push(ItemNode::None);
        self.crate_roots.push(root);
        self.extern_prelude.insert(name, root);
        self.extern_prelude.insert(alias, root);
        if !self.sess.opts.source_contexts.is_empty() {
            let actual = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
            if let Some(context) = self.sess.opts.source_contexts.iter().find(|context| {
                context.source == actual
                    && meta_artifact.is_none_or(|artifact| {
                        extern_artifact_key(&context.interface) == extern_artifact_key(artifact)
                    })
            }) {
                if context.check {
                    self.checked_crates.insert(krate);
                    if let Some(progress) = self.sess.opts.progress {
                        progress(&context.interface, "resolving", false);
                    }
                }
                self.source_contexts.insert(krate, context.clone());
            }
        }
        if let Some(key) = artifact_key {
            self.extern_artifacts.insert(key, root);
        }

        let extern_artifact = meta_artifact.or_else(|| {
            self.sess
                .opts
                .externs
                .iter()
                .find(|e| e.name == name.as_str() && !self.loads_libtest)
                .and_then(|e| e.path.as_deref())
        });
        // Bundled/sysroot libraries are compiler inputs with established
        // interfaces. An explicit raw-source --extern still gets full parsing.
        if extern_artifact.is_none()
            && matches!(name.as_str(), "core" | "alloc" | "std" | "proc_macro")
        {
            self.interface_crates.insert(krate);
        }
        // Attribute macros must be known while collecting dependency items,
        // before their generated types are needed by imports in this crate.
        if let Some(artifact) = extern_artifact {
            self.load_metadata_dependencies(artifact, &mut FxHashSet::default());
            let metadata = if artifact.extension().is_some_and(|ext| ext == "rmeta") {
                artifact.to_path_buf()
            } else {
                artifact.with_extension("rmeta")
            };
            if let Ok(content) = std::fs::read_to_string(&metadata) {
                if content.starts_with("URC_META") {
                    self.interface_crates.insert(krate);
                    if !self.source_contexts.contains_key(&krate) {
                        let entry =
                            |name: &str| content.lines().find_map(|line| line.strip_prefix(name));
                        let missing = entry("missing=")
                            .and_then(|names| serde_json::from_str(names).ok())
                            .unwrap_or_default();
                        if let (Some(directory), Some(input), Some(environment)) =
                            (entry("directory="), entry("input="), entry("environment="))
                        {
                            match (
                                serde_json::from_str(directory),
                                serde_json::from_str(input),
                                serde_json::from_str(environment),
                            ) {
                                (Ok(directory), Ok(input), Ok(environment)) => {
                                    self.source_contexts.insert(
                                        krate,
                                        urc_span::session::SourceContext {
                                            source: path
                                                .canonicalize()
                                                .unwrap_or_else(|_| path.to_path_buf()),
                                            interface: metadata.clone(),
                                            input,
                                            directory,
                                            environment,
                                            missing,
                                            check: false,
                                        },
                                    );
                                }
                                _ => self.sess.dcx.emit(urc_span::Diag::error(format!(
                                    "invalid source context in `{}`",
                                    metadata.display()
                                ))),
                            }
                        }
                    }
                }
                let mut aliases = urc_span::FxHashMap::default();
                for line in content
                    .lines()
                    .filter_map(|line| line.strip_prefix("extern="))
                {
                    let Some((alias, path)) = line.split_once('=') else {
                        continue;
                    };
                    let path = source_artifact(Path::new(path), self.sess);
                    let actual = path
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .and_then(|s| s.strip_prefix("lib"))
                        .and_then(|s| s.split('-').next())
                        .unwrap_or(alias);
                    if let Some(&root) = self
                        .extern_artifacts
                        .get(&extern_artifact_key(&path))
                        .or_else(|| {
                            // Macro libraries go by their name.
                            is_proc_macro_dylib(&path)
                                .then(|| self.extern_prelude.get(&Symbol::intern(actual)))?
                        })
                    {
                        aliases.insert(Symbol::intern(alias), root);
                    }
                }
                self.crate_extern_preludes.insert(krate, aliases);
            }
        }
        // Exact dependencies must win over implicit sysroot discovery. Loading
        // alloc/core before reading std's interface creates a second core when
        // the interface names its producer artifacts, splitting language-item
        // identities between std and its callers.
        // Raw-source and `#![no_std] extern crate std` still need this fallback
        // before their items are collected.
        if name == Symbol::intern("std")
            && extern_artifact.is_none()
            && !self.extern_prelude.contains_key(&Symbol::intern("alloc"))
            && let Some(alloc) = find_sysroot_crate(self.sess, "alloc")
        {
            self.load_extern_crate(Symbol::intern("alloc"), &alloc, None)?;
        }
        if name == Symbol::intern("alloc")
            && extern_artifact.is_none()
            && !self.extern_prelude.contains_key(&sym::core)
            && let Some(core) = find_sysroot_crate(self.sess, "core")
        {
            self.load_extern_crate(sym::core, &core, None)?;
        }
        let (cfgs, has_feats, edition) = load_crate_config(self.sess, name, extern_artifact);
        self.crate_cfgs.insert(krate, cfgs);
        if has_feats {
            self.crate_has_explicit_features.insert(krate);
        }

        let crate_edition = edition.unwrap_or(urc_span::Edition::E2021);
        self.crate_editions.insert(krate, crate_edition);

        let prev_krate = self.current_krate;
        let prev_edition = self.edition;
        self.current_krate = krate;
        self.edition = crate_edition;

        let _directory = self.enter_source_directory(krate);
        let logical_path = self
            .source_contexts
            .get(&krate)
            .map_or_else(|| path.to_owned(), |context| context.input.clone());
        self.record_source_file(&logical_path);
        let dir = ModDir::owned_by_file(&logical_path);
        let signatures_only = self.interface_crates.contains(&krate)
            && !self.checked_crates.contains(&krate)
            && !self.sess.opts.needs_dependency_bodies();
        let parsed = self
            .loader
            .take(&logical_path, self.edition, signatures_only)?;
        for d in parsed.diags {
            self.sess.dcx.emit(d);
        }
        let ast::Crate {
            mut attrs,
            mut items,
            span,
        } = parsed.krate;
        self.defs[root.0 as usize].span = span;
        if !cfg::process_attrs_ctx(
            &self.active_cfg_context(),
            &self.sess.dcx,
            self.edition,
            &mut attrs,
        ) {
            items.clear();
        }
        let mut module = new_module(root, None, root, dir.clone());
        if cfg::has_attr(&attrs, "no_main") {
            self.crate_no_main.insert(krate);
        }
        let mut features = FxHashSet::default();
        for attr in &attrs {
            if attr
                .name()
                .is_some_and(|name| name.as_str() == "recursion_limit")
            {
                self.raise_recursion_limit(attr);
            }
            if attr.name().is_some_and(|name| name.as_str() == "feature")
                && let Some(item) = cfg::attr_item(attr)
                && let ast::AttrArgs::Delimited(args) = &item.args
            {
                for part in cfg::split_commas(args.tokens.tokens()) {
                    if let Some(token) = part.first() {
                        features.insert(token.sym);
                    }
                }
            }
        }
        self.crate_features.insert(krate, features);
        let no_implicit_prelude = cfg::has_attr(&attrs, "no_implicit_prelude");
        module.no_implicit_prelude = no_implicit_prelude;
        self.modules.insert(root, module);

        if !cfg::has_attr(&attrs, "no_core") && name != sym::core {
            let is_no_std = cfg::has_attr(&attrs, "no_std");
            let prelude_crate = if !is_no_std {
                if !self.extern_prelude.contains_key(&Symbol::intern("std")) {
                    if let Some(std_path) = find_sysroot_crate(self.sess, "std") {
                        self.load_extern_crate(Symbol::intern("std"), &std_path, None);
                    }
                }
                if self.extern_prelude.contains_key(&Symbol::intern("std")) {
                    Symbol::intern("std")
                } else {
                    sym::core
                }
            } else {
                // Direct no_std dependencies can be collected before the
                // root's implicit core is loaded. Their macro prelude still
                // needs core's real definitions (not root-owned fallbacks).
                if !self.extern_prelude.contains_key(&sym::core)
                    && let Some(core_path) = find_sysroot_crate(self.sess, "core")
                {
                    self.load_extern_crate(sym::core, &core_path, None);
                }
                sym::core
            };
            let extern_root = self.extern_crate_for(prelude_crate, root);
            if let Some(extern_root) = extern_root {
                self.add_macro_use(extern_root);
                self.define(
                    root,
                    Ident::new(prelude_crate, Span::DUMMY),
                    Ns::Type,
                    Binding {
                        res: Res::Def(DefKind::Mod, extern_root),
                        vis: Vis::Restricted(root),
                        span: Span::DUMMY,
                        kind: BindingKind::Implicit,
                    },
                );
            }
            let edition_sym = match crate_edition {
                urc_span::Edition::E2024 => Symbol::intern("rust_2024"),
                urc_span::Edition::E2021 => Symbol::intern("rust_2021"),
                urc_span::Edition::E2018 => Symbol::intern("rust_2018"),
                urc_span::Edition::E2015 => Symbol::intern("rust_2015"),
            };
            let imports = (!no_implicit_prelude).then(|| Import {
                module: root,
                scope: ScopeId::EMPTY,
                vis: Vis::Restricted(root),
                span: Span::DUMMY,
                path: vec![
                    Ident::new(prelude_crate, Span::DUMMY),
                    Ident::new(Symbol::intern("prelude"), Span::DUMMY),
                    Ident::new(edition_sym, Span::DUMMY),
                ],
                kind: ImportKind::Glob {
                    is_prelude: true,
                    extern_root,
                    target: None,
                },
                expn: ExpnId::ROOT,
                resolved: false,
                failed: false,
            });
            self.imports.extend(imports);
        }

        let cfg_ctx = self.active_cfg_context();
        self.loader
            .prefetch(&cfg_ctx, self.edition, &items, &dir, signatures_only);
        self.collect_items(root, items, ScopeId::EMPTY, ExpnId::ROOT);

        if name == sym::core {
            // Core's builtin assertions use `$crate`; use their real defining
            // crate even while expanding bodies inside core itself.
            self.add_macro_use(root);
        }

        self.current_krate = prev_krate;
        self.edition = prev_edition;
        Some(root)
    }

    pub(crate) fn load_proc_macro_crate(&mut self, name: Symbol, library: &Path) -> DefId {
        let artifact_key = extern_artifact_key(library);
        if let Some(root) = self.extern_artifacts.get(&artifact_key).copied() {
            self.extern_prelude.insert(name, root);
            return root;
        }
        let krate = crate::CrateNum(self.crate_roots.len() as u32);
        let root = DefId(self.defs.len() as u32);
        self.defs.push(crate::DefData {
            kind: DefKind::Mod,
            krate,
            parent: None,
            name,
            span: Span::DUMMY,
            vis: Vis::Public,
        });
        self.nodes.push(ItemNode::None);
        self.crate_roots.push(root);
        self.extern_prelude.insert(name, root);
        self.extern_artifacts.insert(artifact_key, root);
        let mut md = new_module(
            root,
            None,
            root,
            crate::loader::ModDir {
                path: PathBuf::new(),
                relative: None,
                in_block: false,
            },
        );
        let (loaded, error) =
            match crate::proc_macro::load(self.sess.opts.sysroot.as_deref(), library) {
                Ok(loaded) => (Some(loaded), None),
                Err(error) => (None, Some(error)),
            };
        let edition = loaded
            .as_ref()
            .map_or(urc_span::Edition::E2021, |macros| macros.edition);
        self.crate_editions.insert(krate, edition);
        let default_macro = DefId(self.defs.len() as u32);
        self.defs.push(crate::DefData {
            kind: DefKind::Macro(crate::MacroKind::Derive),
            krate,
            parent: Some(root),
            name,
            span: Span::DUMMY,
            vis: Vis::Public,
        });
        self.nodes.push(ItemNode::None);
        self.macros.insert(
            default_macro,
            crate::MacroData {
                def: default_macro,
                kind: crate::macros::MacroImpl::Broken,
                krate,
                edition,
                macro_2_0: false,
            },
        );
        self.proc_macro_crates.insert(krate, default_macro);

        match loaded {
            Some(crate::proc_macro::Macros {
                macros,
                helpers,
                unstable,
                ..
            }) => {
                for (name, kind) in macros {
                    let kind = match kind.as_str() {
                        "Attr" => MacroKind::Attr,
                        "FuncLike" => MacroKind::Bang,
                        "CustomDerive" => MacroKind::Derive,
                        _ => continue,
                    };
                    let symbol = Symbol::intern(&name);
                    if kind == MacroKind::Attr {
                        self.attribute_macro_names.insert(symbol);
                    }
                    let def = DefId(self.defs.len() as u32);
                    self.defs.push(crate::DefData {
                        kind: DefKind::Macro(kind),
                        krate,
                        parent: Some(root),
                        name: symbol,
                        span: Span::DUMMY,
                        vis: Vis::Public,
                    });
                    self.nodes.push(ItemNode::None);
                    if unstable.contains(&symbol) {
                        self.unstable_macros.insert(def);
                    }
                    if kind == MacroKind::Derive
                        && let Some(names) = helpers.get(&symbol)
                    {
                        self.derive_helpers.insert(def, names.clone());
                    }

                    self.macros.insert(
                        def,
                        crate::MacroData {
                            def,
                            kind: crate::macros::MacroImpl::Procedural {
                                library: library.to_path_buf(),
                                name,
                            },
                            krate,
                            edition,
                            macro_2_0: false,
                        },
                    );
                    md.resolutions.insert(
                        (symbol, Ns::Macro, SyntaxContext::ROOT),
                        Binding {
                            res: Res::Def(DefKind::Macro(kind), def),
                            vis: Vis::Public,
                            span: Span::DUMMY,
                            kind: BindingKind::Def,
                        },
                    );
                }
            }
            None => self.sess.dcx.emit(Diag::error(error.unwrap_or_default())),
        }
        self.modules.insert(root, md);
        root
    }

    pub(crate) fn try_load_named_crate(&mut self, name: Symbol) -> Option<DefId> {
        if let Some(&root) = self.extern_prelude.get(&name) {
            return Some(root);
        }
        if self.unavailable_crates.contains(&name) {
            return None;
        }
        let found = self.load_named_crate_uncached(name);
        if found.is_none() {
            self.unavailable_crates.insert(name);
        }
        found
    }

    fn load_named_crate_uncached(&mut self, name: Symbol) -> Option<DefId> {
        let name_str = name.as_str();
        for e in &self.sess.opts.externs {
            if e.name == name_str
                && let Some(p) = &e.path
            {
                if let Some(f) = resolve_extern_source(&e.name, p, self.sess) {
                    return self.load_extern_crate(name, &f, Some(p));
                } else if is_proc_macro_dylib(p) {
                    return Some(self.load_proc_macro_crate(name, p));
                }
                let mut error = Diag::error(format!("can't find crate for `{name}`")).code("E0463");
                if !p.exists() {
                    error = error.help(format!("`{}` does not exist", p.display()));
                }
                self.sess.dcx.emit(error);
                return None;
            }
        }
        if let Some(path) = find_sysroot_crate(self.sess, name_str) {
            return self.load_extern_crate(name, &path, None);
        }
        if let Some((artifact, source)) = library_in_search_paths(name_str, self.sess) {
            return self.load_extern_crate(name, &source, Some(&artifact));
        }
        if let Some(src) = resolve_extern_source(name_str, Path::new(""), self.sess) {
            return self.load_extern_crate(name, &src, None);
        }
        let name_snake = name_str.replace('-', "_");
        for (_, search) in &self.sess.opts.search_paths {
            {
                for entry in self.sess.directory_entries(search).iter() {
                    let Some(file_name) = entry.file_name() else {
                        continue;
                    };
                    let fname = file_name.to_string_lossy();
                    if is_library_of(&fname, &name_snake) || is_library_of(&fname, name_str) {
                        let path = entry.to_path_buf();
                        if is_proc_macro_dylib(&path) {
                            return Some(self.load_proc_macro_crate(name, &path));
                        }
                    }
                }
            }
        }
        None
    }

    pub(crate) fn load_extern_crates(&mut self) {
        let mut loaded_core = false;
        let mut loaded_alloc = false;
        let mut loaded_std = false;

        // 1. Load all direct dependencies first so they take precedence in extern_prelude
        for e in &self.sess.opts.externs {
            let name_sym = Symbol::intern(&e.name);
            if let Some(p) = &e.path {
                if let Some(f) = resolve_extern_source(&e.name, p, self.sess) {
                    self.load_extern_crate(name_sym, &f, Some(p));
                    if name_sym == sym::core {
                        loaded_core = true;
                    } else if name_sym == Symbol::intern("alloc") {
                        loaded_alloc = true;
                    } else if name_sym == Symbol::intern("std") {
                        loaded_std = true;
                    }
                } else if is_proc_macro_dylib(p) && p.exists() {
                    // One that isn't there is an error where the crate is named.
                    self.load_proc_macro_crate(name_sym, p);
                }
            } else {
                // `--extern proc_macro`: a crate of the sysroot.
                self.try_load_named_crate(name_sym);
            }
        }

        // 2. Load transitive dependencies
        for e in &self.sess.opts.externs {
            if let Some(p) = &e.path {
                self.load_metadata_dependencies(p, &mut FxHashSet::default());
            }
        }

        let direct_names = self
            .sess
            .opts
            .externs
            .iter()
            .filter_map(|entry| {
                let artifact = entry.path.as_ref()?;
                let root = *self.extern_artifacts.get(&extern_artifact_key(artifact))?;
                Some((Symbol::intern(&entry.name), root))
            })
            .collect();
        self.crate_extern_preludes
            .insert(crate::CrateNum::LOCAL, direct_names);

        // A std given explicitly brings its own core and alloc: the sysroot's are others.
        if loaded_std {
            loaded_core |= self.extern_prelude.contains_key(&sym::core);
            loaded_alloc = true;
        }
        if !self.no_core && self.crate_name != sym::core && !loaded_core {
            if let Some(core_path) = find_sysroot_crate(self.sess, "core") {
                self.load_extern_crate(sym::core, &core_path, None);
            } else {
                let name = if self.no_std { "core" } else { "std" };
                let error = Diag::error(format!("can't find crate for `{name}`"));
                self.sess.dcx.emit(
                    error
                        .code("E0463")
                        .help("it is compiled from the source in a Rust toolchain: `rustup component add rust-src` installs it"),
                );
                return;
            }
        }
        if !self.no_core
            && !self.no_std
            && self.crate_name != Symbol::intern("alloc")
            && !loaded_alloc
        {
            if let Some(alloc_path) = find_sysroot_crate(self.sess, "alloc") {
                self.load_extern_crate(Symbol::intern("alloc"), &alloc_path, None);
            }
        }
        if !self.no_core
            && !self.no_std
            && self.crate_name != Symbol::intern("std")
            && self.crate_name != Symbol::intern("libc")
            && !loaded_std
        {
            if let Some(std_path) = find_sysroot_crate(self.sess, "std") {
                self.load_extern_crate(Symbol::intern("std"), &std_path, None);
            }
        }
    }

    fn load_metadata_dependencies(&mut self, artifact: &Path, seen: &mut FxHashSet<PathBuf>) {
        let relocated = source_artifact(artifact, self.sess);
        let artifact = relocated.as_path();
        if is_proc_macro_dylib(artifact) {
            return;
        }
        let artifact = if artifact.extension().is_some_and(|ext| ext == "rmeta") {
            artifact.to_path_buf()
        } else {
            artifact.with_extension("rmeta")
        };
        if !seen.insert(artifact.clone()) || self.metadata_dependencies_seen.contains(&artifact) {
            return;
        }
        let Ok(content) = std::fs::read_to_string(&artifact) else {
            return;
        };
        if !content.starts_with("URC_META") {
            return;
        }
        // A missing/incomplete publication is not remembered. Valid interfaces
        // are immutable compiler inputs; walking each root's whole closure
        // again repeats filesystem work for every shared dependency.
        self.metadata_dependencies_seen.insert(artifact.clone());
        for dependency in content
            .lines()
            .filter_map(|line| line.strip_prefix("extern="))
        {
            let Some((name, path)) = dependency.split_once('=') else {
                continue;
            };
            let path = source_artifact(Path::new(path), self.sess);
            let actual_name = path
                .file_stem()
                .and_then(|s| s.to_str())
                .and_then(|s| s.strip_prefix("lib"))
                .and_then(|s| s.split('-').next())
                .unwrap_or(name);
            let name_sym = Symbol::intern(actual_name);
            // Even an already-loaded or direct dependency can introduce macro
            // libraries needed before another crate's items are collected.
            self.load_metadata_dependencies(&path, seen);
            if self
                .extern_artifacts
                .contains_key(&extern_artifact_key(&path))
            {
                continue;
            }
            if let Some(source) = resolve_extern_source(actual_name, &path, self.sess) {
                self.load_extern_crate(name_sym, &source, Some(&path));
            } else if is_proc_macro_dylib(&path) {
                self.load_proc_macro_crate(name_sym, &path);
            } else {
                let dependent = content
                    .lines()
                    .find_map(|line| line.strip_prefix("crate-name="))
                    .unwrap_or("?");
                self.sess.dcx.emit(
                    Diag::error(format!(
                        "can't find crate for `{actual_name}` which `{dependent}` depends on"
                    ))
                    .code("E0463")
                    .help(format!("it was compiled with `{}`", path.display())),
                );
            }
        }
    }
}

/// Source interfaces in the CAS retain the producer's old output paths.
/// A workspace pass has the exact current artifact set, including host macros;
/// relocate by full hashed filename, never by a crate-name/version guess.
/// Like rustc, go by the `-L` directories before a path another build left behind.
fn source_artifact(path: &Path, session: &Session) -> PathBuf {
    // The standard library stays the toolchain's, also next to a crate named `test`.
    if (session.opts.sysroot.as_ref()).is_some_and(|sysroot| path.starts_with(sysroot)) {
        return path.to_owned();
    }
    if session.opts.batch_check
        && path.extension().is_some_and(|extension| {
            matches!(
                extension.to_str(),
                Some("rmeta" | "rlib" | "dylib" | "so" | "dll")
            )
        })
    {
        let metadata = path.with_extension("rmeta");
        if let Some(current) = session.opts.batch_artifacts.iter().find(|candidate| {
            candidate.file_name() == path.file_name()
                || (matches!(
                    path.extension().and_then(|extension| extension.to_str()),
                    Some("rmeta" | "rlib")
                ) && candidate
                    .extension()
                    .is_some_and(|extension| extension == "rmeta")
                    && candidate.file_name() == metadata.file_name())
        }) {
            return current.clone();
        }
    }
    let mut directories = session.opts.search_paths.iter();
    if let Some(name) = path.file_name()
        && !directories.any(|(_, directory)| path.parent() == Some(directory))
        && !session
            .opts
            .externs
            .iter()
            .any(|entry| entry.path.as_deref() == Some(path))
        && let Some(current) = session.opts.search_paths.iter().find_map(|(_, directory)| {
            let candidate = directory.join(name);
            candidate.is_file().then_some(candidate)
        })
    {
        return current;
    }
    path.to_owned()
}

fn extern_artifact_key(path: &Path) -> PathBuf {
    let companion = path.with_extension("rmeta");
    let path = if (path.extension().is_some_and(|ext| ext == "rlib") && companion.is_file())
        || (is_shared_library(path) && has_source_interface(&companion))
    {
        companion.as_path()
    } else {
        path
    };
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}

fn is_shared_library(p: &Path) -> bool {
    p.extension()
        .is_some_and(|ext| ext == "dylib" || ext == "so" || ext == "dll")
}

fn has_source_interface(metadata: &Path) -> bool {
    let mut start = [0; 9];
    std::fs::File::open(metadata)
        .and_then(|mut file| std::io::Read::read_exact(&mut file, &mut start))
        .is_ok_and(|()| &start == b"URC_META\n")
}

/// Shared libraries come from the host's compiler for macros, or from URC for `dylib` crates,
/// which leave their interface next to them.
fn is_proc_macro_dylib(p: &Path) -> bool {
    is_shared_library(p) && !has_source_interface(&p.with_extension("rmeta"))
}

/// `libname.rmeta`, or `libname-hash.rmeta`, whatever the extension.
fn is_library_of(file_name: &str, name: &str) -> bool {
    file_name
        .strip_prefix("lib")
        .and_then(|file_name| file_name.strip_prefix(name))
        .is_some_and(|rest| rest.starts_with(['-', '.']))
}

fn resolve_extern_source(name: &str, p: &Path, sess: &Session) -> Option<PathBuf> {
    let artifact = source_artifact(p, sess);
    let res = if sess.opts.batch_check && !is_proc_macro_dylib(&artifact) {
        sess.opts
            .source_contexts
            .iter()
            .find(|context| context.interface == artifact)
            .map(|context| context.source.clone())
            .or_else(|| resolve_extern_source_inner(name, &artifact, sess))
    } else {
        resolve_extern_source_inner(name, &artifact, sess)
    };
    if std::env::var_os("URC_DEBUG_RESOLVE").is_some() && name.contains("serde") {
        eprintln!(
            "DEBUG: resolve_extern_source(name={name}, p={}) => {res:?}",
            p.display()
        );
    }
    res
}

/// The library of a crate in the `-L` directories that another URC compiled, and its source.
fn library_in_search_paths(name: &str, sess: &Session) -> Option<(PathBuf, PathBuf)> {
    let name_snake = name.replace('-', "_");
    for (_, search) in &sess.opts.search_paths {
        for entry in sess.directory_entries(search).iter() {
            let Some(file_name) = entry.file_name() else {
                continue;
            };
            let file_name = file_name.to_string_lossy();
            if !(is_library_of(&file_name, &name_snake) || is_library_of(&file_name, name))
                || !(file_name.ends_with(".rmeta") || file_name.ends_with(".rlib"))
            {
                continue;
            }
            let artifact = entry.to_path_buf();
            if let Ok(content) = std::fs::read_to_string(&artifact)
                && content.starts_with("URC_META")
                && let Some(source) = content
                    .lines()
                    .find_map(|line| line.strip_prefix("source="))
                && Path::new(source).is_file()
            {
                return Some((artifact, PathBuf::from(source)));
            }
        }
    }
    None
}

fn resolve_extern_source_inner(name: &str, p: &Path, sess: &Session) -> Option<PathBuf> {
    if is_proc_macro_dylib(p) {
        return None;
    }
    let resolved_p =
        if p.is_file() || p.with_extension("rmeta").is_file() || p.as_os_str().is_empty() {
            p.to_path_buf()
        } else {
            sess.opts
                .search_paths
                .iter()
                .find_map(|(_, sp)| {
                    let cand = sp.join(p.file_name()?);
                    (cand.is_file() || cand.with_extension("rmeta").is_file()).then_some(cand)
                })
                .unwrap_or_else(|| p.to_path_buf())
        };
    let p = &resolved_p;

    if is_proc_macro_dylib(p) {
        return None;
    }

    if p.is_file() && p.extension().is_some_and(|ext| ext == "rs") {
        return Some(p.to_path_buf());
    }
    // An empty path requests discovery by crate name. Joining it with a source
    // filename would silently select the package in the current directory.
    if !p.as_os_str().is_empty() && p.join("src/lib.rs").is_file() {
        return Some(p.join("src/lib.rs"));
    }
    if !p.as_os_str().is_empty() && p.join("lib.rs").is_file() {
        return Some(p.join("lib.rs"));
    }

    // Prefer the exact interface over name-based discovery. In a pipeline the
    // companion exists before its .rlib, including for renamed/versioned crates.
    for metadata in [p.to_path_buf(), p.with_extension("rmeta")] {
        if let Ok(content) = std::fs::read_to_string(&metadata) {
            if content.starts_with("URC_META") {
                for line in content.lines() {
                    if let Some(src) = line.strip_prefix("source=") {
                        let source = PathBuf::from(src);
                        if source.is_file() {
                            return Some(source);
                        }
                    }
                }
            }
        }
    }

    // That artifact or none: another build of the crate, or the one std has for itself, isn't it.
    if p.extension()
        .is_some_and(|extension| extension == "rmeta" || extension == "rlib")
    {
        return None;
    }

    // A dependency reached through another crate's source is not repeated in this rustc
    // invocation's `--extern` flags. Find urc's source-bearing metadata in `-L dependency`
    // before the sysroot, preserving the exact selected version.
    library_in_search_paths(name, sess)
        .map(|(_, source)| source)
        .or_else(|| find_sysroot_crate(sess, name))
}

fn find_sysroot_crate(sess: &Session, crate_name: &str) -> Option<PathBuf> {
    for e in &sess.opts.externs {
        if e.name == crate_name {
            if let Some(p) = &e.path {
                if p.is_file() && p.extension().is_some_and(|ext| ext == "rs") {
                    return Some(p.clone());
                }
                let cand = p.join("src/lib.rs");
                if cand.is_file() {
                    return Some(cand);
                }
                let cand = p.join("lib.rs");
                if cand.is_file() {
                    return Some(cand);
                }
            }
        }
    }
    // A prepared urc sysroot contains checked source interfaces with exact
    // dependency/cfg inputs. Prefer those over the bundled compatibility std.
    if let Some(sysroot) = &sess.opts.sysroot {
        let interface = sysroot
            .join("lib/rustlib")
            .join(&sess.target().triple)
            .join("lib")
            .join(format!("lib{crate_name}.rmeta"));
        if std::fs::read_to_string(&interface).is_ok_and(|content| content.starts_with("URC_META"))
        {
            return Some(interface);
        }
    }
    // urc's own bundled libraries (e.g. urc/library/std/src/lib.rs).
    let bundled = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../library")
        .join(crate_name)
        .join("src/lib.rs");
    if bundled.is_file() {
        return Some(bundled);
    }

    if let Some(sysroot) = &sess.opts.sysroot {
        let cand = sysroot.join(format!(
            "lib/rustlib/src/rust/library/{crate_name}/src/lib.rs"
        ));
        // An explicit toolchain is authoritative. In particular, an ordinary
        // unresolved name must not scan every other installed toolchain.
        return cand.is_file().then_some(cand);
    }
    None
}
