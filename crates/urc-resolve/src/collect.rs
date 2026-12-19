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
use urc_span::{Diag, FxHashSet, Ident, Span, Symbol, SyntaxContext, kw, sym};
use urc_syntax::ast::{
    self, AssocItemKind, ForeignItemKind, ItemKind, ModKind, P, UseTreeKind, VariantData,
};

pub(crate) fn new_resolver<'s>(
    sess: &'s Session,
    crate_name: Symbol,
    root_file: &Path,
) -> Resolver<'s> {
    let edition = sess.edition();
    let mut r = Resolver {
        source_files: Default::default(),
        source_env: Default::default(),
        test_harnesses: Default::default(),
        crate_features: Default::default(),
        attribute_macro_names: Default::default(),
        derive_helpers: Default::default(),
        crate_no_main: Default::default(),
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
        crate_extern_preludes: Default::default(),
        extern_artifacts: Default::default(),
        metadata_dependencies_seen: Default::default(),
        interface_crates: Default::default(),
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
        crate_roots: Vec::new(),
        proc_macro_crates: Default::default(),
        current_krate: crate::CrateNum::LOCAL,
        crate_cfgs: Default::default(),
        crate_has_explicit_features: Default::default(),
        crate_editions: Default::default(),
        crate_preludes: Default::default(),
        crate_has_prelude_import: Default::default(),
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
    let dir = ModDir::owned_by_file(root_file);
    r.record_source_file(root_file);
    let Some(parsed) = r.loader.take(root_file, edition, false) else {
        sess.dcx.emit(Diag::error(format!(
            "couldn't read `{}`",
            root_file.display()
        )));
        r.modules.insert(root, new_module(root, None, root, dir));
        return r;
    };
    for d in parsed.diags {
        sess.dcx.emit(d);
    }
    let ast::Crate {
        mut attrs,
        mut items,
        span,
    } = parsed.krate;
    r.defs[root.0 as usize].span = span;
    if !cfg::process_attrs(sess, edition, &mut attrs) {
        items.clear();
    }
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

    if !no_implicit_prelude {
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
            r.imports.push(Import {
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
    fn read_crate_attrs(&mut self, attrs: &[ast::Attribute]) {
        for attr in attrs {
            let Some(name) = attr.name() else { continue };
            match name.as_str() {
                "no_std" => self.no_std = true,
                "no_core" => self.no_core = true,
                "no_main" => self.no_main = true,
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

    pub(crate) fn collect_configured_item(
        &mut self,
        module: DefId,
        item: P<ast::Item>,
        scope: ScopeId,
        expn: ExpnId,
        first_attr: usize,
    ) -> ScopeId {
        let helpers = std::cell::OnceCell::new();
        let attribute = item
            .attrs
            .iter()
            .enumerate()
            .skip(first_attr)
            .find_map(|(index, attr)| {
                let data = cfg::attr_item(attr)?;
                let name = data.path.segments.last()?.ident.name;
                // A loaded proc macro such as rustversion::stable must not
                // capture the built-in stability attributes on sysroot items.
                if data.path.segments.len() == 1 && matches!(name.as_str(), "stable" | "unstable") {
                    return None;
                }
                if !self.attribute_macro_names.contains(&name) {
                    return None;
                }
                if data.path.segments.len() == 1
                    && !self.derive_helpers.is_empty()
                    && helpers
                        .get_or_init(|| {
                            let mut names = FxHashSet::default();
                            for (path, _, _) in derive_paths(&item.attrs) {
                                if let crate::expand::MacroLookup::Found(def) =
                                    self.resolve_macro_path(&path, module, scope, false)
                                    && let Some(helpers) = self.derive_helpers.get(&def)
                                {
                                    names.extend(helpers.iter().copied());
                                }
                            }
                            names
                        })
                        .contains(&name)
                {
                    return None;
                }
                let is_harness_attr = crate::test_harness::named(attr, "test")
                    || crate::test_harness::named(attr, "bench");
                Some((
                    index,
                    attr.span,
                    data.path.clone(),
                    data.args.clone(),
                    is_harness_attr,
                ))
            });
        if let Some((index, attr_span, path, args, is_harness_attr)) = attribute {
            match crate::proc_macro::item_input(&item, |i, _| i == index, &self.sess.dcx) {
                Ok(body) => {
                    let args = match args {
                        ast::AttrArgs::Delimited(args) => args.tokens.tokens().to_vec(),
                        _ => Vec::new(),
                    };
                    return self.push_invocation(
                        InvocKind::Attr {
                            path,
                            body,
                            args,
                            harness_fallback: is_harness_attr.then_some((item, index)),
                        },
                        module,
                        scope,
                        FragmentKind::Items,
                        attr_span,
                        expn,
                        Vec::new(),
                    );
                }
                Err(diag) => self.sess.dcx.emit(diag),
            }
            return scope;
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
        let mut scope = scope;
        let derives = derive_paths(&item.attrs);
        self.nodes[id.0 as usize] = ItemNode::Item(item);
        for (path, is_const, attr_index) in derives {
            let span = path.span;
            scope = self.push_invocation(
                InvocKind::Derive {
                    path,
                    item: id,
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

    fn collect_mod(
        &mut self,
        module: DefId,
        mut item: P<ast::Item>,
        vis: Vis,
        scope: ScopeId,
        expn: ExpnId,
    ) -> ScopeId {
        let ident = item.ident;
        let parent_dir = self.modules[&module].dir.clone();
        let ItemKind::Mod(_, kind) = &mut item.kind else {
            unreachable!()
        };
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
                let Some(parsed) = self.loader.take(
                    &path,
                    self.edition,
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
        let end = self.collect_items(id, items, scope, expn);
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

/// Derive paths in expansion order, with their constness and attribute index.
pub(crate) fn derive_paths(attrs: &[ast::Attribute]) -> Vec<(ast::Path, bool, usize)> {
    let mut out = Vec::new();
    for (attr_index, a) in attrs.iter().enumerate() {
        let Some((item, is_const)) = derive_attribute(a) else {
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

fn extract_features_from_json(content: &str) -> Option<Vec<String>> {
    let key = "\"features\":";
    let idx = content.find(key)?;
    let rest = &content[idx + key.len()..];
    let start_bracket = rest.find('[')?;
    let end_bracket = rest[start_bracket..].find(']')?;
    let array_str = &rest[start_bracket + 1..start_bracket + end_bracket];
    let mut feats = Vec::new();
    let mut chars = array_str.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '"' {
            let mut s = String::new();
            for c2 in chars.by_ref() {
                if c2 == '\\' {
                    continue;
                }
                if c2 == '"' {
                    break;
                }
                s.push(c2);
            }
            if !s.is_empty() {
                feats.push(s);
            }
        }
    }
    Some(feats)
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

pub(crate) fn load_crate_cfgs(
    sess: &Session,
    name: Symbol,
    extern_artifact: Option<&Path>,
) -> (FxHashSet<(Symbol, Option<Symbol>)>, bool) {
    let mut cfgs = FxHashSet::default();
    for (k, v) in &sess.cfg {
        if !matches!(k.as_str(), "feature" | "test") {
            cfgs.insert((*k, *v));
        }
    }

    let has_explicit_features = false;

    let name_str = name.as_str();
    let name_dashed = name_str.replace('_', "-");
    let name_snake = name_str.replace('-', "_");

    // The exact companion is authoritative even before the archive exists:
    // urc's source interface can be published while its producer is checking.
    let mut rmeta_candidates = Vec::new();
    if let Some(p) = extern_artifact {
        rmeta_candidates.push(p.to_path_buf());
        rmeta_candidates.push(p.with_extension("rmeta"));
        if !p.is_file() && !p.with_extension("rmeta").is_file() {
            if let Some(file_name) = p.file_name() {
                for (_, sp) in &sess.opts.search_paths {
                    let candidate = sp.join(file_name);
                    rmeta_candidates.push(candidate.with_extension("rmeta"));
                    rmeta_candidates.push(candidate);
                }
            }
        }
    } else {
        let mut deps_dirs: Vec<_> = sess
            .opts
            .search_paths
            .iter()
            .map(|(_, path)| path.clone())
            .collect();
        deps_dirs.push(PathBuf::from("target/debug/deps"));
        deps_dirs.push(PathBuf::from("target/release/deps"));
        for deps_dir in deps_dirs {
            if let Ok(entries) = std::fs::read_dir(&deps_dir) {
                for entry in entries.flatten() {
                    let fname = entry.file_name();
                    let s = fname.to_string_lossy();
                    if matches_rmeta_name(&s, &name_snake) || matches_rmeta_name(&s, &name_dashed) {
                        rmeta_candidates.push(entry.path());
                    }
                }
            }
        }
    }

    for cand in rmeta_candidates {
        if cand.is_file() {
            if let Ok(content) = std::fs::read_to_string(&cand) {
                if content.starts_with("URC_META") {
                    // Older/manual interfaces can contain only features. Full
                    // producer configurations also carry target_arch; those
                    // must not inherit unrelated consumer cfgs.
                    if content
                        .lines()
                        .any(|line| line.starts_with("cfg=target_arch="))
                    {
                        cfgs.clear();
                    }
                    for line in content.lines() {
                        if let Some(cfg_str) = line.strip_prefix("cfg=") {
                            if let Some((k, v_str)) = cfg_str.split_once('=') {
                                let v = v_str.trim_matches('"');
                                let k_sym = Symbol::intern(k);
                                let v_sym = Symbol::intern(v);
                                // feature is set
                                cfgs.insert((k_sym, Some(v_sym)));
                            } else {
                                cfgs.insert((Symbol::intern(cfg_str), None));
                            }
                        }
                    }
                    return (cfgs, true);
                }
            }
        }
    }

    // 2. Try reading features from .fingerprint
    let mut fp_dirs = Vec::new();
    if let Some(p) = extern_artifact {
        if let Some(deps_dir) = p.parent() {
            if let Some(target_dir) = deps_dir.parent() {
                fp_dirs.push(target_dir.join(".fingerprint"));
            }
        }
    }
    for (_, sp) in &sess.opts.search_paths {
        if let Some(target_dir) = sp.parent() {
            fp_dirs.push(target_dir.join(".fingerprint"));
        }
    }
    fp_dirs.push(PathBuf::from("target/debug/.fingerprint"));
    fp_dirs.push(PathBuf::from("target/release/.fingerprint"));

    let prefix_dashed = format!("{name_dashed}-");
    let prefix_snake = format!("{name_snake}-");

    // Gather candidate fingerprint folders, sorted by modification time (newest first)
    let mut cand_dirs = Vec::new();
    for fp_dir in fp_dirs {
        if let Ok(entries) = std::fs::read_dir(fp_dir) {
            for entry in entries.flatten() {
                let fname = entry.file_name();
                let s = fname.to_string_lossy();
                if s.starts_with(&prefix_dashed) || s.starts_with(&prefix_snake) {
                    let mtime = entry
                        .metadata()
                        .and_then(|m| m.modified())
                        .unwrap_or(std::time::SystemTime::UNIX_EPOCH);
                    cand_dirs.push((mtime, entry.path()));
                }
            }
        }
    }
    cand_dirs.sort_by(|a, b| b.0.cmp(&a.0));

    for (_, d) in cand_dirs {
        for json_name in [
            format!("lib-{name_snake}.json"),
            format!("lib-{name_dashed}.json"),
        ] {
            let json_path = d.join(json_name);
            if json_path.is_file() {
                if let Ok(content) = std::fs::read_to_string(&json_path) {
                    if let Some(feats) = extract_features_from_json(&content) {
                        for feat in feats {
                            cfgs.insert((Symbol::intern("feature"), Some(Symbol::intern(&feat))));
                        }
                        return (cfgs, true);
                    }
                }
            }
        }
    }

    (cfgs, has_explicit_features)
}

fn read_crate_edition(
    sess: &Session,
    name: Symbol,
    extern_artifact: Option<&Path>,
) -> Option<urc_span::Edition> {
    let mut rmeta_candidates = Vec::new();
    if let Some(p) = extern_artifact {
        rmeta_candidates.push(p.to_path_buf());
        rmeta_candidates.push(p.with_extension("rmeta"));
    } else {
        let name_str = name.as_str();
        let name_dashed = name_str.replace('_', "-");
        let name_snake = name_str.replace('-', "_");

        for (_, sp) in &sess.opts.search_paths {
            if let Ok(entries) = std::fs::read_dir(sp) {
                for entry in entries.flatten() {
                    let fname = entry.file_name();
                    let s = fname.to_string_lossy();
                    if matches_rmeta_name(&s, &name_snake) || matches_rmeta_name(&s, &name_dashed) {
                        rmeta_candidates.push(entry.path());
                    }
                }
            }
        }
    }

    for cand in rmeta_candidates {
        if cand.is_file() {
            if let Ok(content) = std::fs::read_to_string(&cand) {
                if content.starts_with("URC_META") {
                    for line in content.lines() {
                        if let Some(ed_str) = line.strip_prefix("edition=") {
                            if let Some(ed) = urc_span::Edition::parse(ed_str) {
                                return Some(ed);
                            }
                        }
                    }
                }
            }
        }
    }
    None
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
                .find(|e| e.name == name.as_str())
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
                        .or_else(|| self.extern_prelude.get(&Symbol::intern(actual)))
                        .or_else(|| self.extern_prelude.get(&Symbol::intern(alias)))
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
            && !self.extern_prelude.contains_key(&Symbol::intern("alloc"))
            && let Some(alloc) = find_sysroot_crate(self.sess, "alloc")
        {
            self.load_extern_crate(Symbol::intern("alloc"), &alloc, None)?;
        }
        if name == Symbol::intern("alloc")
            && !self.extern_prelude.contains_key(&sym::core)
            && let Some(core) = find_sysroot_crate(self.sess, "core")
        {
            self.load_extern_crate(sym::core, &core, None)?;
        }
        let (cfgs, has_feats) = load_crate_cfgs(self.sess, name, extern_artifact);
        self.crate_cfgs.insert(krate, cfgs);
        if has_feats {
            self.crate_has_explicit_features.insert(krate);
        }

        let crate_edition = read_crate_edition(self.sess, name, extern_artifact)
            .unwrap_or(urc_span::Edition::E2021);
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

        if !no_implicit_prelude && !cfg::has_attr(&attrs, "no_core") && name != sym::core {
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
            self.imports.push(Import {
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

    pub(crate) fn load_proc_macro_crate(&mut self, name: Symbol, _dylib_path: &Path) -> DefId {
        let artifact_key = extern_artifact_key(_dylib_path);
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
                edition: urc_span::Edition::E2021,
                macro_2_0: false,
            },
        );
        self.proc_macro_crates.insert(krate, default_macro);

        let derives: &[&str] = match name.as_str() {
            "serde_derive" => &["Serialize", "Deserialize"],
            "thiserror_impl" => &["Error"],
            "clap_derive" => &["Parser", "Args", "Subcommand", "ValueEnum"],
            "tokio_macros" => &["main", "test", "select"],
            "zerocopy_derive" => &["AsBytes", "FromBytes", "FromZeroes", "Unaligned"],
            "async_trait" => &["async_trait"],
            "paste" => &["paste"],
            "tracing_attributes" => &["instrument"],
            _ => &[],
        };
        for derive_name in derives {
            let sym = Symbol::intern(derive_name);
            let m_def = DefId(self.defs.len() as u32);
            self.defs.push(crate::DefData {
                kind: DefKind::Macro(crate::MacroKind::Derive),
                krate,
                parent: Some(root),
                name: sym,
                span: Span::DUMMY,
                vis: Vis::Public,
            });
            self.nodes.push(ItemNode::None);
            self.macros.insert(
                m_def,
                crate::MacroData {
                    def: m_def,
                    kind: crate::macros::MacroImpl::Broken,
                    krate,
                    edition: urc_span::Edition::E2021,
                    macro_2_0: false,
                },
            );
            md.resolutions.insert(
                (sym, Ns::Macro, SyntaxContext::ROOT),
                Binding {
                    res: Res::Def(DefKind::Macro(crate::MacroKind::Derive), m_def),
                    vis: Vis::Public,
                    span: Span::DUMMY,
                    kind: BindingKind::Def,
                },
            );
        }
        if derives.is_empty() {
            let cand_d = _dylib_path.parent().map(|p| {
                let fname = _dylib_path.file_name().unwrap().to_string_lossy();
                let name_no_lib = fname.strip_prefix("lib").unwrap_or(&fname);
                p.join(name_no_lib).with_extension("d")
            });
            if let Some(d_path) = cand_d {
                if let Ok(d_content) = std::fs::read_to_string(d_path) {
                    if let Some(first_file) =
                        d_content.split_whitespace().find(|s| s.ends_with(".rs"))
                    {
                        if let Ok(rs_src) = std::fs::read_to_string(first_file) {
                            for line in rs_src.lines() {
                                if let Some(rest) = line.strip_prefix("#[proc_macro_derive(") {
                                    if let Some(macro_name) = rest.split([',', ')', ' ']).next() {
                                        if !macro_name.is_empty() {
                                            let sym = Symbol::intern(macro_name);
                                            let m_def = DefId(self.defs.len() as u32);
                                            self.defs.push(crate::DefData {
                                                kind: DefKind::Macro(crate::MacroKind::Derive),
                                                krate,
                                                parent: Some(root),
                                                name: sym,
                                                span: Span::DUMMY,
                                                vis: Vis::Public,
                                            });
                                            self.nodes.push(ItemNode::None);
                                            self.macros.insert(
                                                m_def,
                                                crate::MacroData {
                                                    def: m_def,
                                                    kind: crate::macros::MacroImpl::Broken,
                                                    krate,
                                                    edition: urc_span::Edition::E2021,
                                                    macro_2_0: false,
                                                },
                                            );
                                            md.resolutions.insert(
                                                (sym, Ns::Macro, SyntaxContext::ROOT),
                                                Binding {
                                                    res: Res::Def(
                                                        DefKind::Macro(crate::MacroKind::Derive),
                                                        m_def,
                                                    ),
                                                    vis: Vis::Public,
                                                    span: Span::DUMMY,
                                                    kind: BindingKind::Def,
                                                },
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let helpers = crate::proc_macro::derive_helpers(_dylib_path);
        match crate::proc_macro::list(self.sess.opts.sysroot.as_deref(), _dylib_path) {
            Ok(macros) => {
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
                    if kind == MacroKind::Derive
                        && let Some(names) = helpers.get(&symbol)
                        && !names.is_empty()
                    {
                        self.derive_helpers.insert(def, names.clone());
                    }

                    self.macros.insert(
                        def,
                        crate::MacroData {
                            def,
                            kind: crate::macros::MacroImpl::Procedural {
                                library: _dylib_path.to_path_buf(),
                                name,
                            },
                            krate,
                            edition: urc_span::Edition::E2021,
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
            Err(error) => self.sess.dcx.emit(Diag::error(error)),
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
        if let Some(path) = find_sysroot_crate(self.sess, name_str) {
            return self.load_extern_crate(name, &path, None);
        }
        for e in &self.sess.opts.externs {
            if e.name == name_str {
                if let Some(p) = &e.path {
                    if let Some(f) = resolve_extern_source(&e.name, p, self.sess) {
                        return self.load_extern_crate(name, &f, Some(p));
                    } else if is_proc_macro_dylib(p) {
                        return Some(self.load_proc_macro_crate(name, p));
                    }
                }
            }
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
                    if fname.starts_with(&format!("lib{name_snake}-"))
                        || fname.starts_with(&format!("lib{name_str}-"))
                    {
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
                } else if is_proc_macro_dylib(p) {
                    self.load_proc_macro_crate(name_sym, p);
                }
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

        if !self.no_core && self.crate_name != sym::core && !loaded_core {
            if let Some(core_path) = find_sysroot_crate(self.sess, "core") {
                self.load_extern_crate(sym::core, &core_path, None);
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
            }
        }
    }
}

/// Source interfaces in the CAS retain the producer's old output paths.
/// A workspace pass has the exact current artifact set, including host macros;
/// relocate by full hashed filename, never by a crate-name/version guess.
fn source_artifact(path: &Path, session: &Session) -> PathBuf {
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
    path.to_owned()
}

fn extern_artifact_key(path: &Path) -> PathBuf {
    let companion = path.with_extension("rmeta");
    let path = if path.extension().is_some_and(|ext| ext == "rlib") && companion.is_file() {
        companion.as_path()
    } else {
        path
    };
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}

fn is_proc_macro_dylib(p: &Path) -> bool {
    p.extension()
        .is_some_and(|ext| ext == "dylib" || ext == "so" || ext == "dll")
        || p.to_string_lossy().ends_with(".dylib")
        || p.to_string_lossy().ends_with(".so")
        || p.to_string_lossy().ends_with(".dll")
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

    if p.is_file() {
        // 3. Check companion .d dep-info file in the same directory (e.g. target/debug/deps/foo.d)
        if let Some(parent) = p.parent() {
            if let Some(file_name) = p.file_name().and_then(|f| f.to_str()) {
                let stem = p.file_stem().and_then(|s| s.to_str()).unwrap_or("");
                let stem_no_lib = stem.strip_prefix("lib").unwrap_or(stem);
                for d_name in [
                    format!("{stem}.d"),
                    format!("{stem_no_lib}.d"),
                    format!("{file_name}.d"),
                ] {
                    let d_path = parent.join(d_name);
                    if d_path.is_file() {
                        if let Ok(d_content) = std::fs::read_to_string(&d_path) {
                            for line in d_content.lines() {
                                if let Some((_, deps)) = line.split_once(':') {
                                    for part in deps.split_whitespace() {
                                        if part.ends_with(".rs") {
                                            let cand = PathBuf::from(part);
                                            if cand.is_file() {
                                                return Some(cand);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // A dependency reached through another crate's source is not repeated in this rustc
    // invocation's `--extern` flags. Find urc's source-bearing metadata in `-L dependency`
    // before falling back to a registry scan, preserving the exact selected version.
    let name_snake = name.replace('-', "_");
    for (_, search) in &sess.opts.search_paths {
        {
            for entry in sess.directory_entries(search).iter() {
                let Some(file_name) = entry.file_name() else {
                    continue;
                };
                let file_name = file_name.to_string_lossy();
                if (file_name.starts_with(&format!("lib{name_snake}-"))
                    || file_name.starts_with(&format!("lib{name}-")))
                    && (file_name.ends_with(".rmeta") || file_name.ends_with(".rlib"))
                {
                    if let Ok(content) = std::fs::read_to_string(entry.to_path_buf()) {
                        if content.starts_with("URC_META")
                            && let Some(source) = content
                                .lines()
                                .find_map(|line| line.strip_prefix("source="))
                            && Path::new(source).is_file()
                        {
                            return Some(PathBuf::from(source));
                        }
                    }
                    let stem = entry
                        .as_path()
                        .file_stem()
                        .unwrap()
                        .to_string_lossy()
                        .to_string();
                    let stem_no_lib = stem.strip_prefix("lib").unwrap_or(&stem);
                    for d_name in [format!("{stem}.d"), format!("{stem_no_lib}.d")] {
                        let d_path = search.join(d_name);
                        if d_path.is_file() {
                            if let Ok(d_content) = std::fs::read_to_string(&d_path) {
                                for line in d_content.lines() {
                                    if let Some((_, deps)) = line.split_once(':') {
                                        for part in deps.split_whitespace() {
                                            if part.ends_with(".rs") {
                                                let cand = PathBuf::from(part);
                                                if cand.is_file() {
                                                    return Some(cand);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // If no .d or URC_META found for this verified dependency, check registry by exact name
                    let is_exact = |dir_str: &str, prefix: &str| -> bool {
                        if let Some(after) = dir_str.strip_prefix(prefix) {
                            if let Some(ver) = after.strip_prefix('-') {
                                ver.chars().next().is_some_and(|c| c.is_ascii_digit())
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    };
                    let mut registry_bases = Vec::new();
                    if let Some(cargo_home) = std::env::var_os("CARGO_HOME").map(PathBuf::from) {
                        registry_bases.push(cargo_home.join("registry/src"));
                    }
                    if let Some(home) = std::env::var_os("HOME").map(PathBuf::from) {
                        registry_bases.push(home.join(".cargo/registry/src"));
                    }
                    let name_dashed = name.replace('_', "-");
                    for reg_base in registry_bases {
                        if let Ok(index_dirs) = std::fs::read_dir(reg_base) {
                            for index_dir in index_dirs.flatten() {
                                if let Ok(crate_dirs) = std::fs::read_dir(index_dir.path()) {
                                    for crate_dir in crate_dirs.flatten() {
                                        let dir_name = crate_dir.file_name();
                                        let dir_str = dir_name.to_string_lossy();
                                        if is_exact(&dir_str, name)
                                            || is_exact(&dir_str, &name_dashed)
                                        {
                                            let cand = crate_dir.path().join("src/lib.rs");
                                            if cand.is_file() {
                                                return Some(cand);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // 4. Sysroot fallback
    if let Some(sys_crate) = find_sysroot_crate(sess, name) {
        return Some(sys_crate);
    }

    // 5. Registry fallback: only when no search paths (-L dependency) were given (e.g. standalone single-file run)
    if sess.opts.search_paths.is_empty() {
        let is_exact = |dir_str: &str, prefix: &str| -> bool {
            if let Some(after) = dir_str.strip_prefix(prefix) {
                if let Some(ver) = after.strip_prefix('-') {
                    ver.chars().next().is_some_and(|c| c.is_ascii_digit())
                } else {
                    false
                }
            } else {
                false
            }
        };
        let mut registry_bases = Vec::new();
        if let Some(igel_home) = std::env::var_os("IGEL_HOME").map(PathBuf::from) {
            registry_bases.push(igel_home.join("registry/src"));
        }
        if let Some(cargo_home) = std::env::var_os("CARGO_HOME").map(PathBuf::from) {
            registry_bases.push(cargo_home.join("registry/src"));
        }
        if let Some(home) = std::env::var_os("HOME").map(PathBuf::from) {
            registry_bases.push(home.join(".igel/registry/src"));
            registry_bases.push(home.join(".cargo/registry/src"));
        }
        let name_dashed = name.replace('_', "-");
        for reg_base in registry_bases {
            if let Ok(index_dirs) = std::fs::read_dir(reg_base) {
                for index_dir in index_dirs.flatten() {
                    if let Ok(crate_dirs) = std::fs::read_dir(index_dir.path()) {
                        for crate_dir in crate_dirs.flatten() {
                            let dir_name = crate_dir.file_name();
                            let dir_str = dir_name.to_string_lossy();
                            if is_exact(&dir_str, name) || is_exact(&dir_str, &name_dashed) {
                                let cand = crate_dir.path().join("src/lib.rs");
                                if cand.is_file() {
                                    return Some(cand);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // 6. Workspace crates fallback
    let ws_cand = PathBuf::from(format!("crates/{name}/src/lib.rs"));
    if ws_cand.is_file() {
        return Some(ws_cand);
    }

    None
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
    // 1. Check urc's own bundled libraries (e.g. urc/library/std/src/lib.rs)
    for base in [
        PathBuf::from("urc/library"),
        PathBuf::from("library"),
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../library"),
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../library"),
    ] {
        let cand = base.join(crate_name).join("src/lib.rs");
        if cand.is_file() {
            return Some(cand);
        }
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
