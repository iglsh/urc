//! Expansion and name resolution: from a parsed root file to a fully expanded crate whose
//! module-level names are resolved.
//!
//! The work happens in two phases, like rust-analyzer's def map and rustc's resolver:
//!
//! 1. **Items.** Modules are loaded and items collected into a table of definitions; `cfg`
//!    removes what doesn't apply; imports are resolved and item-level macros expanded,
//!    together, until nothing changes (a macro can define what an import needs and an import
//!    can bring a macro into scope).
//! 2. **Bodies.** Macros inside function bodies, constants and types are expanded in place,
//!    and the items inside bodies collected, with all module-level names already known.
//!
//! What comes out: the definitions (`defs`), their syntax trees (`nodes`), and the module
//! scopes later stages resolve paths in (`modules`, through [`Resolver::resolve_path`]).

mod attributes;
mod body;
pub mod cfg;
mod collect;
pub mod defs;
mod derive;
mod directory;
mod expand;
mod imports;
mod loader;
pub mod macros;
mod paths;
mod proc_macro;
pub use proc_macro::{source_of as proc_macro_source, supported as supported_proc_macro_bridge};
mod test_harness;
mod used;

pub use defs::*;
pub use directory::forget_current_directory;
pub use paths::{Lookup, PathResult, PathSegmentRes};

use urc_span::hygiene::ExpnId;
use urc_span::session::Session;
use urc_span::{Edition, FxHashMap, FxHashSet, Ident, Span, Symbol, SyntaxContext};
use urc_syntax::ast::{self, P};

/// The syntax of a definition, moved out of the tree into this table so it can be found by
/// `DefId`. Variants, blocks and other definitions without their own node have `None`.
pub enum ItemNode {
    None,
    Item(P<ast::Item>),
    Assoc(P<ast::AssocItem>),
    Foreign(P<ast::ForeignItem>),
    /// An item as its derives see it, before an attribute macro after them changed it.
    DeriveInput(P<ast::Item>),
}

impl ItemNode {
    pub(crate) fn derive_input(&self) -> Option<&ast::Item> {
        match self {
            ItemNode::Item(item) | ItemNode::DeriveInput(item) => Some(item),
            _ => None,
        }
    }
}

/// A name in a module's scope.
#[derive(Clone, Copy, Debug)]
pub struct Binding {
    pub res: Res,
    pub vis: Vis,
    pub span: Span,
    pub kind: BindingKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindingKind {
    /// A compiler-injected standard crate name; explicit bindings may shadow it.
    Implicit,
    /// Defined here.
    Def,
    /// Brought in by a single `use` (index into the imports).
    Import(usize),
    /// Brought in by a glob import.
    Glob(usize),
    /// Two glob imports bring different things under this name; using it is an error.
    Ambiguous(Res),
}

/// A scope names can be looked up in: a module, block, enum or trait.
pub struct ModuleData {
    pub def: DefId,
    /// The scope this one is nested in: the parent module, or the enclosing block or module
    /// for a block. `None` for a crate root.
    pub parent: Option<DefId>,
    /// The nearest real module (`self` in paths): itself for modules.
    pub normal_module: DefId,
    pub resolutions: FxHashMap<(Symbol, Ns, SyntaxContext), Binding>,
    /// Glob imports into this scope (import indices).
    pub globs: Vec<usize>,
    /// Glob imports that import from this scope; new names propagate to them.
    pub glob_importers: Vec<usize>,
    /// Traits imported with `use Trait as _`: in scope for method calls without a name.
    pub anon_traits: Vec<DefId>,
    pub no_implicit_prelude: bool,
    /// Item-level macro calls in this scope not yet expanded: names may still appear.
    pub pending_macros: u32,
    /// Single imports into this scope by the name they define (import indices): while one
    /// is unresolved, its name can't be looked up past this scope.
    pub single_imports: FxHashMap<(Symbol, SyntaxContext), Vec<usize>>,
    /// Where `mod x;` inside this module looks for files.
    pub dir: loader::ModDir,
}

/// Textual scope of `macro_rules!` macros: a chain from the innermost definition outwards.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ScopeId(pub u32);

impl ScopeId {
    pub const EMPTY: ScopeId = ScopeId(0);
}

#[derive(Clone, Copy, Debug)]
pub enum TextualScope {
    Empty,
    Def {
        name: Symbol,
        mac: DefId,
        parent: ScopeId,
    },
    /// The point after a macro call: whatever `macro_rules!` its expansion defines is in scope
    /// from here on, once it is expanded.
    Invocation {
        invoc: usize,
        parent: ScopeId,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FragmentKind {
    Items,
    /// In a trait or impl (its `DefId`).
    AssocItems(DefId),
    /// In an `extern` block (the block's `DefId`).
    ForeignItems(DefId),
}

pub enum InvocKind {
    Bang(P<ast::MacCall>),
    Attr {
        path: ast::Path,
        /// The associated or foreign item it is on, without the attribute.
        body: Vec<urc_syntax::token::Token>,
        args: Vec<urc_syntax::token::Token>,
        /// The free item it is on, and the attribute's index there.
        item: Option<(P<ast::Item>, usize)>,
    },
    /// `#[derive(Path)]` on the item with this `DefId` (`#[derive_const(Path)]`: `is_const`).
    Derive {
        path: ast::Path,
        item: DefId,
        is_const: bool,
        attr_index: usize,
    },
}

impl InvocKind {
    fn describe(&self) -> &'static str {
        match self {
            InvocKind::Bang(_) => "macro",
            InvocKind::Attr { .. } => "attribute",
            InvocKind::Derive { .. } => "derive macro",
        }
    }
}

pub struct Invocation {
    pub kind: InvocKind,
    /// The scope paths resolve in.
    pub module: DefId,
    /// The textual macro scope at the call.
    pub scope: ScopeId,
    pub fragment: FragmentKind,
    pub span: Span,
    /// The expansion this call was produced by (`ROOT` for source code).
    pub parent_expn: ExpnId,
    /// Attributes of the call (`#[cfg]` already applied); `#[macro_use]`-style ones matter.
    pub attrs: Vec<ast::Attribute>,
    /// Set once expanded: the textual scope after the expansion's items.
    pub output_scope: Option<ScopeId>,
    pub done: bool,
    pub failed: bool,
}

/// Compiled `macro_rules!` and `macro` definitions.
pub struct MacroData {
    pub def: DefId,
    pub kind: macros::MacroImpl,
    /// The crate whose items `$crate` names.
    pub krate: CrateNum,
    pub edition: Edition,
    /// `macro` 2.0 (opaque hygiene) rather than `macro_rules!` (semi-transparent).
    pub macro_2_0: bool,
}

/// How much of a resolver's tables is the standard library, loaded ahead of the crate.
#[derive(Clone, Copy, Default)]
pub struct Base {
    pub defs: usize,
    pub imports: usize,
    pub crates: usize,
}

pub struct Resolver<'s> {
    pub base: Base,
    /// Physical inputs, kept per producer even when producers share source paths.
    pub source_files: FxHashMap<CrateNum, FxHashSet<std::path::PathBuf>>,
    pub source_env: FxHashMap<CrateNum, FxHashSet<String>>,
    pub test_harnesses: FxHashMap<DefId, DefId>,
    pub crate_features: FxHashMap<CrateNum, FxHashSet<Symbol>>,
    attribute_macro_names: FxHashSet<Symbol>,
    derive_helpers: FxHashMap<DefId, FxHashSet<Symbol>>,
    /// Procedural macros with `#[allow_internal_unstable]`.
    unstable_macros: FxHashSet<DefId>,
    pub crate_no_main: FxHashSet<CrateNum>,
    /// The toolchain's `test`, whatever other crates have that name.
    libtest: Option<DefId>,
    loads_libtest: bool,
    /// Crates whose bodies had to be expanded before every item was resolved.
    pub(crate) expanded_bodies: FxHashSet<CrateNum>,
    pub interface_crates: FxHashSet<CrateNum>,
    pub checked_crates: FxHashSet<CrateNum>,
    /// Whether to look for mistakes that make no difference to later stages.
    pub validate: bool,
    source_contexts: FxHashMap<CrateNum, urc_span::session::SourceContext>,
    pub sess: &'s Session,
    pub edition: Edition,
    pub crate_name: Symbol,
    pub root: DefId,
    pub defs: Vec<DefData>,
    pub nodes: Vec<ItemNode>,
    /// The `use` items and the modules or blocks they're in, for lints.
    pub uses: Vec<(DefId, P<ast::Item>)>,
    pub modules: FxHashMap<DefId, ModuleData>,
    /// Children of definitions: items of modules, associated items of traits and impls,
    /// variants of enums, foreign items of extern blocks.
    pub children: FxHashMap<DefId, Vec<DefId>>,
    pub impls: Vec<DefId>,
    pub crate_attrs: Vec<ast::Attribute>,
    pub features: FxHashSet<Symbol>,
    pub lang_items: FxHashMap<Symbol, DefId>,
    /// Crates nameable without `extern crate` (`--extern`, `core`, `std`).
    pub extern_prelude: FxHashMap<Symbol, DefId>,
    /// The crates that names in each crate being checked led to. rustc loads no others.
    pub used_externs: std::sync::RwLock<FxHashSet<(CrateNum, DefId)>>,
    /// Dependency names as used in each producer's source, including renames.
    pub crate_extern_preludes: FxHashMap<CrateNum, FxHashMap<Symbol, DefId>>,
    pub extern_artifacts: FxHashMap<std::path::PathBuf, DefId>,
    /// Exact source interfaces whose transitive metadata has already been read.
    metadata_dependencies_seen: FxHashSet<std::path::PathBuf>,
    /// Filesystem discovery is fixed for this invocation; lexical names and
    /// newly loaded extern bindings are still checked before these misses.
    unavailable_crates: FxHashSet<Symbol>,
    /// Compiler-provided fallback macros. Dependency exports never enter this table.
    pub macro_use_prelude: FxHashMap<Symbol, DefId>,
    /// `#[macro_use] extern crate` and the implicit core/std import, per producer.
    pub crate_macro_uses: FxHashMap<CrateNum, Vec<DefId>>,
    /// The module whose names are the standard prelude (`std::prelude::rust_20xx`).
    pub prelude: Option<DefId>,
    pub has_prelude_import: bool,
    pub no_std: bool,
    pub no_core: bool,
    pub no_main: bool,
    /// The largest `#![recursion_limit]` of the crates being compiled.
    pub recursion_limit: u32,
    /// Whether expanding macros reached it.
    pub(crate) has_no_end: bool,
    /// The files of the modules around the one being collected.
    pub(crate) open_files: Vec<std::path::PathBuf>,

    pub(crate) imports: Vec<imports::Import>,
    pub(crate) used: used::Used,
    pending_imports: Vec<usize>,
    imports_seen: usize,
    pub invocations: Vec<Invocation>,
    pending_invocations: Vec<usize>,
    invocations_seen: usize,
    pub scopes: Vec<TextualScope>,
    pub macros: FxHashMap<DefId, MacroData>,
    /// The textual macro scope at each item (bodies expand macros with it).
    pub item_scopes: FxHashMap<DefId, ScopeId>,
    /// The expansion each item came from.
    pub item_expns: FxHashMap<DefId, ExpnId>,
    pub(crate) loader: loader::Loader,
    /// Each expansion's crate (for `$crate`).
    pub expn_crates: FxHashMap<ExpnId, CrateNum>,
    /// The module an `include!` is in, and where that file's `mod x;` look for files.
    pub include_dirs: FxHashMap<ExpnId, (DefId, loader::ModDir)>,
    /// Roots of crates: crate 0 is the local crate.
    pub crate_roots: Vec<DefId>,
    pub proc_macro_crates: FxHashMap<CrateNum, DefId>,
    /// The crate currently being loaded (for assigning `DefData::krate`).
    pub current_krate: CrateNum,
    /// Explicit cfgs for extern crates loaded from metadata or fingerprint.
    pub crate_cfgs: FxHashMap<CrateNum, FxHashSet<(Symbol, Option<Symbol>)>>,
    /// Tracks which crates have an explicit list of known enabled features.
    pub crate_has_explicit_features: FxHashSet<CrateNum>,
    /// Per-crate editions.
    pub crate_editions: FxHashMap<CrateNum, Edition>,
    /// Per-crate preludes.
    pub crate_preludes: FxHashMap<CrateNum, DefId>,
    /// Tracks which crates have a prelude_import.
    pub crate_has_prelude_import: FxHashSet<CrateNum>,
    /// The import being resolved, which mustn't wait for itself (`usize::MAX`: none).
    pub(crate) current_import: std::sync::atomic::AtomicUsize,
}

#[derive(Clone, Copy)]
pub struct ActiveCfgContext<'a> {
    pub sess: &'a Session,
    pub cfgs: Option<&'a FxHashSet<(Symbol, Option<Symbol>)>>,
    pub has_explicit_features: bool,
    pub is_root: bool,
}

impl cfg::CfgContext for ActiveCfgContext<'_> {
    fn cfg_set(&self, name: Symbol, value: Option<Symbol>) -> bool {
        if self.is_root {
            return self.sess.cfg.contains(&(name, value));
        }
        if let Some(cfgs) = self.cfgs {
            cfgs.contains(&(name, value))
        } else {
            if name.as_str() == "feature" {
                false
            } else {
                self.sess.cfg.contains(&(name, value))
            }
        }
    }
}

impl<'s> cfg::CfgContext for Resolver<'s> {
    fn cfg_set(&self, name: Symbol, value: Option<Symbol>) -> bool {
        self.active_cfg_context().cfg_set(name, value)
    }
}

impl Resolver<'_> {
    pub(crate) fn record_source_file(&mut self, path: &std::path::Path) {
        if let Ok(path) = std::path::absolute(path) {
            self.source_files
                .entry(self.current_krate)
                .or_default()
                .insert(path);
        }
    }

    /// The files that the libraries loaded so far come from, other than the toolchain's, and
    /// the environment variables that went into them.
    pub fn dependency_inputs(&self) -> (Vec<std::path::PathBuf>, Vec<String>) {
        let sysroot = self.sess.opts.sysroot.as_deref();
        let own = |path: &&std::path::PathBuf| !sysroot.is_some_and(|root| path.starts_with(root));
        let read = self.source_files.values().flatten();
        let mut files: Vec<_> = read
            .chain(self.extern_artifacts.keys())
            .filter(own)
            .cloned()
            .collect();
        files.sort();
        files.dedup();
        let mut variables: Vec<_> = self.source_env.values().flatten().cloned().collect();
        variables.sort();
        variables.dedup();
        (files, variables)
    }

    pub(crate) fn record_source_env(&mut self, krate: CrateNum, name: &str) {
        // Igel knows what it sets itself, but not that the code depends on where the package is.
        let says_where = matches!(name, "CARGO_MANIFEST_DIR" | "CARGO_MANIFEST_PATH");
        if says_where
            || !self
                .source_contexts
                .get(&krate)
                .is_some_and(|context| context.environment.iter().any(|(key, _)| key == name))
        {
            self.source_env
                .entry(krate)
                .or_default()
                .insert(name.to_owned());
        }
    }

    pub(crate) fn macro_use_for(&self, name: Symbol, scope: DefId) -> Option<DefId> {
        if let Some(sources) = self.crate_macro_uses.get(&self.def(scope).krate) {
            for root in sources.iter().rev() {
                if let Some(binding) =
                    self.modules[root]
                        .resolutions
                        .get(&(name, Ns::Macro, SyntaxContext::ROOT))
                    && let Some(def) = binding.res.def_id()
                {
                    return Some(def);
                }
            }
        }
        self.macro_use_prelude.get(&name).copied()
    }

    pub fn extern_crate_for(&self, name: Symbol, scope: DefId) -> Option<DefId> {
        let krate = self.def(scope).krate;
        if krate != CrateNum::LOCAL
            && let Some(names) = self.crate_extern_preludes.get(&krate)
        {
            if let Some(&root) = names.get(&name) {
                if self.checked_crates.contains(&krate) {
                    self.use_extern(krate, root);
                }
                return Some(root);
            }
            // A shared frontend's root prelude also contains other workspace
            // units. Only declared aliases and implicit sysroot crates belong
            // to this producer's source context.
            if !matches!(name.as_str(), "core" | "alloc" | "std" | "proc_macro") {
                return None;
            }
        }
        let found = self
            .crate_extern_preludes
            .get(&krate)
            .and_then(|names| names.get(&name))
            .or_else(|| self.extern_prelude.get(&name))
            .copied();
        if krate == CrateNum::LOCAL
            && let Some(root) = found
        {
            self.use_extern(krate, root);
        }
        found
    }

    fn use_extern(&self, krate: CrateNum, root: DefId) {
        if !(self.used_externs.read().unwrap()).contains(&(krate, root)) {
            self.used_externs.write().unwrap().insert((krate, root));
        }
    }

    pub fn edition_of(&self, scope: DefId) -> Edition {
        let krate = self
            .defs
            .get(scope.0 as usize)
            .map(|d| d.krate)
            .unwrap_or(CrateNum::LOCAL);
        self.crate_editions
            .get(&krate)
            .copied()
            .unwrap_or(self.edition)
    }

    pub fn prelude_of(&self, scope: DefId) -> Option<DefId> {
        let krate = self
            .defs
            .get(scope.0 as usize)
            .map(|d| d.krate)
            .unwrap_or(CrateNum::LOCAL);
        self.crate_preludes.get(&krate).copied().or(self.prelude)
    }

    pub fn has_prelude_import_for(&self, scope: DefId) -> bool {
        let krate = self
            .defs
            .get(scope.0 as usize)
            .map(|d| d.krate)
            .unwrap_or(CrateNum::LOCAL);
        self.crate_has_prelude_import.contains(&krate) || self.has_prelude_import
    }

    pub fn active_cfg_context(&self) -> ActiveCfgContext<'_> {
        let is_root = self.current_krate == CrateNum::LOCAL;
        let cfgs = self.crate_cfgs.get(&self.current_krate);
        let has_explicit_features = self
            .crate_has_explicit_features
            .contains(&self.current_krate);
        ActiveCfgContext {
            sess: self.sess,
            cfgs,
            has_explicit_features,
            is_root,
        }
    }

    pub(crate) fn set_current_import(&self, idx: Option<usize>) {
        self.current_import.store(
            idx.unwrap_or(usize::MAX),
            std::sync::atomic::Ordering::Relaxed,
        );
    }

    pub(crate) fn current_import(&self) -> Option<usize> {
        let v = self
            .current_import
            .load(std::sync::atomic::Ordering::Relaxed);
        (v != usize::MAX).then_some(v)
    }
}

impl<'s> Resolver<'s> {
    pub fn source_crates(&self) -> impl Iterator<Item = (&std::path::Path, u32)> {
        self.source_contexts
            .iter()
            .map(|(krate, context)| (context.interface.as_path(), krate.0))
    }
    pub fn def(&self, id: DefId) -> &DefData {
        &self.defs[id.0 as usize]
    }

    pub fn def_kind(&self, id: DefId) -> DefKind {
        self.defs[id.0 as usize].kind
    }

    pub fn item(&self, id: DefId) -> Option<&ast::Item> {
        match &self.nodes[id.0 as usize] {
            ItemNode::Item(i) => Some(i),
            _ => None,
        }
    }

    pub fn module(&self, id: DefId) -> &ModuleData {
        &self.modules[&id]
    }

    pub fn children(&self, id: DefId) -> &[DefId] {
        self.children.get(&id).map_or(&[], |v| v)
    }

    /// The nearest enclosing module (`self` for paths) of a definition.
    pub fn parent_module(&self, mut id: DefId) -> DefId {
        loop {
            if let Some(m) = self.modules.get(&id)
                && matches!(self.def_kind(id), DefKind::Mod | DefKind::Block)
            {
                return m.normal_module;
            }
            match self.def(id).parent {
                Some(p) => id = p,
                None => return id,
            }
        }
    }

    /// The root module of the crate `def` belongs to.
    pub fn crate_root_of(&self, def: DefId) -> DefId {
        let krate = self.def(def).krate;
        self.crate_roots
            .get(krate.0 as usize)
            .copied()
            .unwrap_or(self.root)
    }

    /// The scope (module or block) an item's names resolve in.
    pub fn scope_of(&self, mut id: DefId) -> DefId {
        loop {
            match self.def(id).parent {
                Some(p) => {
                    if matches!(self.def_kind(p), DefKind::Mod | DefKind::Block) {
                        return p;
                    }
                    id = p;
                }
                None => return id,
            }
        }
    }

    pub fn def_path_str(&self, id: DefId) -> String {
        let mut parts = Vec::new();
        let mut cur = Some(id);
        while let Some(d) = cur {
            let data = self.def(d);
            if data.parent.is_some() && data.name != urc_span::kw::Empty {
                parts.push(data.name.as_str().to_string());
            } else if data.parent.is_none() {
                if data.name != urc_span::kw::Empty && !data.name.as_str().is_empty() {
                    parts.push(data.name.as_str().to_string());
                } else {
                    parts.push(self.crate_name.as_str().to_string());
                }
            }
            cur = data.parent;
        }
        parts.reverse();
        parts.join("::")
    }

    /// Is `module` (a module or block) the same as or inside `ancestor`?
    pub fn is_descendant_of(&self, mut module: DefId, ancestor: DefId) -> bool {
        loop {
            if module == ancestor {
                return true;
            }
            match self.def(module).parent {
                Some(p) => module = p,
                None => return false,
            }
        }
    }

    pub fn is_accessible_from(&self, vis: Vis, module: DefId) -> bool {
        match vis {
            Vis::Public => true,
            Vis::Restricted(m) => self.is_descendant_of(module, m),
        }
    }

    /// The more restrictive of two visibilities.
    pub fn min_vis(&self, a: Vis, b: Vis) -> Vis {
        match (a, b) {
            (Vis::Public, v) | (v, Vis::Public) => v,
            (Vis::Restricted(x), Vis::Restricted(y)) => {
                if self.is_descendant_of(x, y) {
                    Vis::Restricted(x)
                } else {
                    Vis::Restricted(y)
                }
            }
        }
    }

    pub fn new_def(
        &mut self,
        kind: DefKind,
        parent: Option<DefId>,
        name: Symbol,
        span: Span,
        vis: Vis,
    ) -> DefId {
        let krate = parent.map_or(self.current_krate, |p| self.def(p).krate);
        let id = DefId(self.defs.len() as u32);
        self.defs.push(DefData {
            kind,
            krate,
            parent,
            name,
            span,
            vis,
        });
        self.nodes.push(ItemNode::None);
        if let Some(p) = parent {
            self.children.entry(p).or_default().push(id);
        }
        id
    }

    pub fn has_feature(&self, name: &str) -> bool {
        self.features.contains(&Symbol::intern(name))
    }

    /// Resolves a lang item by name (`sized`, `add`, …).
    pub fn lang_item(&self, name: &str) -> Option<DefId> {
        self.lang_items.get(&Symbol::intern(name)).copied()
    }

    /// Lets go of the syntax trees, once they are lowered. Those of macros still say how to
    /// expand them.
    pub fn release_ast(&mut self) {
        let is_macro = |item: &ast::Item| matches!(item.kind, ast::ItemKind::MacroDef(_));
        for node in &mut self.nodes {
            if !matches!(node, ItemNode::Item(item) if is_macro(item)) {
                *node = ItemNode::None;
            }
        }
        for invocation in self.invocations.iter_mut().filter(|call| call.done) {
            invocation.attrs = Vec::new();
            invocation.kind = InvocKind::Attr {
                path: ast::Path {
                    segments: Vec::new(),
                    span: Span::DUMMY,
                },
                body: Vec::new(),
                args: Vec::new(),
                item: None,
            };
        }
    }

    /// Makes room for the definitions of a crate that goes on from this one.
    pub fn reserve_room(&mut self) {
        use urc_span::ROOM;
        self.defs.reserve_exact(ROOM);
        self.nodes.reserve_exact(ROOM);
        self.impls.reserve_exact(ROOM);
        self.imports.reserve_exact(ROOM);
        self.invocations.reserve_exact(ROOM);
        self.scopes.reserve_exact(ROOM);
        self.modules.reserve(ROOM / 4);
        self.children.reserve(ROOM / 4);
        self.macros.reserve(ROOM / 4);
        self.item_scopes.reserve(ROOM / 4);
        self.item_expns.reserve(ROOM / 4);
        self.expn_crates.reserve(ROOM / 4);
    }

    pub fn ident_ns_lookup(&self, module: DefId, ident: Ident, ns: Ns) -> Option<Binding> {
        match self.lookup_in_module_ident(module, ident, ns) {
            Lookup::Found(binding) => Some(binding),
            Lookup::NotFound | Lookup::Indeterminate => None,
        }
    }
}

/// The standard library alone, for crates to be resolved on top of. `None` if there is none,
/// or something about it isn't as expected.
/// `dependencies`: a session whose `--extern` crates come on top of it.
pub fn resolve_sysroot<'s>(
    sess: &'s Session,
    dependencies: Option<&'s Session>,
) -> Option<Resolver<'s>> {
    let resolver = collect::sysroot_resolver(sess)?;
    match dependencies {
        Some(sess) => collect::dependencies_resolver(sess, resolver),
        None => Some(resolver),
    }
}

/// Runs phase 1 and phase 2 on a crate: everything expanded, every module-level name
/// resolved. Errors go to the session's diagnostics.
pub fn resolve_crate<'s>(
    sess: &'s Session,
    crate_name: &str,
    root_file: &std::path::Path,
    base: Option<Resolver<'s>>,
) -> Resolver<'s> {
    // An image of the process can have been made elsewhere.
    forget_current_directory();
    let mut start = std::time::Instant::now();
    let mut r = collect::new_resolver(sess, Symbol::intern(crate_name), root_file, base);
    if sess.opts.time_passes {
        eprintln!(
            "resolve: {:.2}ms collect / load",
            start.elapsed().as_secs_f64() * 1000.0
        );
        start = std::time::Instant::now();
    }
    r.resolve_items();
    if sess.opts.time_passes {
        eprintln!(
            "resolve: {:.2}ms imports / item macros",
            start.elapsed().as_secs_f64() * 1000.0
        );
        start = std::time::Instant::now();
    }
    if !sess.dcx.has_errors() {
        if r.export_proc_macros() | r.inject_test_harnesses() {
            r.resolve_items();
        }
    }
    if !sess.dcx.has_errors() {
        r.expand_bodies();
    }
    if sess.opts.time_passes {
        eprintln!(
            "resolve: {:.2}ms body expansion ({} definitions)",
            start.elapsed().as_secs_f64() * 1000.0,
            r.defs.len()
        );
    }
    r
}

impl Resolver<'_> {
    /// Whether `def` is one of the standard library that something in `owner` mustn't name
    /// unless it's stable.
    pub fn checks_use(&self, owner: DefId, def: DefId) -> bool {
        let (owner, krate) = (self.def(owner).krate, self.def(def).krate);
        let staged = |krate: CrateNum| {
            (self.crate_features.get(&krate))
                .is_some_and(|features| features.contains(&Symbol::intern("staged_api")))
        };
        // What the library's own crates pass on says itself that it's unstable.
        owner != krate && self.checked_crates.contains(&owner) && staged(krate) && !staged(owner)
    }

    /// What the checked crates import of the standard library: where, what, and the path.
    pub fn library_imports(&self) -> Vec<(DefId, DefId, Span)> {
        let mut found = Vec::new();
        for import in &self.imports[self.base.imports..] {
            let (path, defs) = match &import.kind {
                imports::ImportKind::Single {
                    source, results, ..
                } => (
                    source.span,
                    results.map(|res| match res {
                        Some(Res::Def(_, def)) => Some(def),
                        _ => None,
                    }),
                ),
                imports::ImportKind::Glob {
                    is_prelude: false,
                    target,
                    ..
                } => (
                    import.path.last().map_or(import.span, |name| name.span),
                    [*target, None, None],
                ),
                _ => continue,
            };
            let defs = defs.into_iter().flatten();
            found.extend(
                defs.filter(|&def| self.checks_use(import.module, def))
                    .map(|def| (import.module, def, path)),
            );
        }
        found
    }

    /// The environment that a crate is compiled in, as far as it isn't this process's.
    pub fn environment_of(&self, krate: CrateNum, name: &str) -> Option<String> {
        let own = self.source_contexts.get(&krate);
        let own = own.map_or(&[][..], |context| context.environment.as_slice());
        match own.iter().find(|(key, _)| key == name) {
            Some((_, value)) => Some(value.clone()),
            None => std::env::var(name).ok(),
        }
    }

    pub(crate) fn source_environment(&self) -> &[(String, String)] {
        self.source_contexts
            .get(&self.current_krate)
            .map_or(&[], |context| context.environment.as_slice())
    }
}
