//! The HIR: items and bodies with every name resolved and the surface sugar removed.
//!
//! Bodies are arenas: expressions and patterns are `ExprId`/`PatId` indices into vectors
//! owned by their `Body`, so later stages keep their per-node results in plain vectors
//! indexed the same way.

use std::fmt;
pub use urc_resolve::{CtorKind, CtorOf, DefId, DefKind, FloatTy, IntTy, PrimTy, Res, UintTy, Vis};
use urc_span::{FxHashMap, Ident, Span, Symbol};
pub use urc_syntax::ast::{
    AsmMacro, AsmOptions, BinOpKind, BorrowKind, Mutability, RangeEnd, UnOp,
};
use urc_syntax::token::LitKind;

macro_rules! id {
    ($name:ident, $p:literal) => {
        #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name(pub u32);
        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, concat!($p, "{}"), self.0)
            }
        }
        impl $name {
            pub fn index(self) -> usize {
                self.0 as usize
            }
        }
    };
}

id!(BodyId, "body");
id!(ExprId, "e");
id!(PatId, "p");
id!(LocalId, "l");
id!(LoopId, "loop");
id!(ClosureId, "closure");

// -------------------------------------------------------------------------------------------
// Crate and items

#[derive(Default)]
pub struct Crate {
    pub source_crates: FxHashMap<std::path::PathBuf, u32>,
    pub crate_entries: Vec<Option<DefId>>,
    pub crate_no_main: Vec<bool>,
    pub crate_editions: Vec<urc_span::Edition>,
    /// Whether a crate's interface says it checks for overflow; `None` without one.
    pub crate_overflow_checks: Vec<Option<bool>>,
    /// The same for undefined behaviour.
    pub crate_ub_checks: Vec<Option<bool>>,
    pub crate_features: Vec<urc_span::FxHashSet<Symbol>>,
    /// Indexed by `DefId`; `None` for definitions without an item (blocks, variants, …).
    pub items: Vec<Option<Item>>,
    pub bodies: Vec<Body>,
    pub root: DefId,
    pub crate_name: Symbol,
    pub lang_items: FxHashMap<Symbol, DefId>,
    /// All impls, trait and inherent.
    pub impls: Vec<DefId>,
    /// Definition kinds and parents, for everything (also definitions without an item).
    pub def_kinds: Vec<DefKind>,
    pub def_parents: Vec<Option<DefId>>,
    pub def_names: Vec<Symbol>,
    pub def_spans: Vec<Span>,
    pub def_krates: Vec<u32>,
    /// Crates whose impls could be seen when each producer checked its source.
    /// Root checking sees its complete dependency closure; dependency inference
    /// must not acquire new candidates from downstream crates.
    pub crate_dependencies: Vec<Vec<bool>>,
    /// The crates whose scopes name something of another crate.
    pub crate_edges: urc_span::FxHashSet<(u32, u32)>,
    /// The crates whose impls count in the one being compiled: unused `--extern`s don't.
    pub used_crates: Vec<bool>,
    /// Source-backed metadata and compiler/sysroot interfaces. Their headers
    /// are validated by their producer, so discovery can index HIR shapes.
    pub interface_crates: Vec<bool>,
    pub checked_crates: Vec<bool>,
    /// What the checked crates' paths name of the standard library: where, what, and the path.
    pub library_uses: Vec<(DefId, DefId, Span)>,
    /// Active `#[link]` declarations, including empty foreign blocks.
    pub native_libs: Vec<(String, String)>,
    pub native_libs_by_crate: Vec<Vec<(String, String)>>,
    /// Traits in scope in each module and block scope (for method calls): imported traits,
    /// traits defined there, `use Trait as _`, and the prelude's.
    pub traits_in_scope: FxHashMap<DefId, Vec<DefId>>,
    pub no_std: bool,
    pub no_main: bool,
    pub recursion_limit: u32,
    /// The `main` function of a binary crate, if any.
    pub entry: Option<DefId>,
    pub features: urc_span::FxHashSet<Symbol>,
    pub special: SpecialItems,
}

/// Items the compiler looks for by what they are, not by name or type.
#[derive(Default)]
pub struct SpecialItems {
    /// Functions other languages can call.
    pub exported: Vec<DefId>,
    /// Bodies of functions std's crates declare to each other as foreign.
    pub internal: FxHashMap<Symbol, Vec<DefId>>,
    pub allocators: Vec<DefId>,
    pub assembly: Vec<DefId>,
    /// Functions named `__urc_…`, in the bundled std.
    pub hooks: Vec<DefId>,
    /// Functions that define the hidden types of aliases.
    pub opaque_definers: Vec<DefId>,
}

impl SpecialItems {
    pub fn add(&mut self, item: &Item) {
        if item.attrs.global_allocator {
            self.allocators.push(item.def);
        }
        match &item.kind {
            ItemKind::GlobalAsm(_) => self.assembly.push(item.def),
            ItemKind::Fn(f) if f.body.is_some() => {
                if item.attrs.no_mangle || item.attrs.export_name.is_some() {
                    self.exported.push(item.def);
                }
                let mut attrs = item.attrs.rustc.iter();
                if !f.foreign && attrs.any(|a| a.as_str() == "rustc_std_internal_symbol") {
                    self.internal.entry(item.name).or_default().push(item.def);
                }
                if item.name.as_str().starts_with("__urc_") {
                    self.hooks.push(item.def);
                }
                if !item.attrs.define_opaque.is_empty() {
                    self.opaque_definers.push(item.def);
                }
            }
            _ => {}
        }
    }
}

impl Crate {
    /// Diagnostic and symbol paths are rarely needed for most dependency items.
    /// Snapshot just the naming information so a lazy namer can outlive this HIR.
    pub fn definition_paths(&self) -> DefinitionPaths {
        let mut paths = DefinitionPaths::default();
        self.extend_definition_paths(&mut paths);
        paths
    }

    /// Adds the definitions that `paths`, of the crate this one goes on from, doesn't have.
    pub fn extend_definition_paths(&self, paths: &mut DefinitionPaths) {
        paths.crate_name = self.crate_name;
        let node = |i: usize| PathNode {
            name: self.def_names[i],
            parent: self.def_parents[i],
            is_impl: matches!(self.def_kinds[i], DefKind::Impl { .. }),
        };
        let from = paths.nodes.len();
        paths.nodes.extend((from..self.def_names.len()).map(node));
        paths
            .cached
            .resize_with(paths.nodes.len(), std::sync::OnceLock::new);
        let root = self.root.0 as usize;
        if root < from {
            paths.nodes[root] = node(root);
            paths.cached[root] = std::sync::OnceLock::new();
        }
    }
    /// Makes room for the definitions of a crate that goes on from this one.
    pub fn reserve_room(&mut self) {
        use urc_span::ROOM;
        self.items.reserve_exact(ROOM);
        self.bodies.reserve_exact(ROOM);
        self.impls.reserve_exact(ROOM);
        self.def_kinds.reserve_exact(ROOM);
        self.def_parents.reserve_exact(ROOM);
        self.def_names.reserve_exact(ROOM);
        self.def_spans.reserve_exact(ROOM);
        self.def_krates.reserve_exact(ROOM);
        self.traits_in_scope.reserve(ROOM / 4);
    }

    pub fn is_local(&self, def: DefId) -> bool {
        self.def_krates.get(def.0 as usize).copied().unwrap_or(0) == 0
    }

    pub fn is_checked(&self, def: DefId) -> bool {
        self.checked_crates[self.def_krates[def.0 as usize] as usize]
    }

    pub fn impl_visible_from(&self, implementation: DefId, owner: DefId) -> bool {
        let from = self.def_krates[owner.0 as usize] as usize;
        let implementation = self.def_krates[implementation.0 as usize] as usize;
        if from == 0 {
            return self.used_crates[implementation];
        }
        self.crate_dependencies[from][implementation]
    }

    pub fn edition_of(&self, def: DefId) -> urc_span::Edition {
        self.crate_editions[self.def_krates[def.0 as usize] as usize]
    }

    pub fn has_feature(&self, name: &str) -> bool {
        self.features.contains(&Symbol::intern(name))
    }

    /// The feature that a definition of the standard library takes, which can be the one of
    /// what it's in.
    pub fn unstable_feature(&self, def: DefId) -> Option<&ItemAttrs> {
        let mut at = Some(def);
        while let Some(def) = at {
            if let Some(item) = &self.items[def.0 as usize] {
                if item.attrs.unstable_feature.is_some() {
                    return Some(&item.attrs);
                }
                if item.attrs.stable {
                    return None;
                }
            }
            at = self.def_parents[def.0 as usize];
        }
        None
    }

    /// The feature that `owner`'s crate lacks for using another crate's `def`.
    pub fn missing_feature(&self, owner: DefId, def: DefId) -> Option<Symbol> {
        if self.def_krates[owner.0 as usize] == self.def_krates[def.0 as usize] {
            return None;
        }
        let attrs = self.unstable_feature(def)?;
        let enabled = &self.crate_features[self.def_krates[owner.0 as usize] as usize];
        [attrs.unstable_feature, attrs.unstable_implied_by]
            .iter()
            .flatten()
            .all(|feature| !enabled.contains(feature))
            .then_some(attrs.unstable_feature?)
    }

    pub fn has_feature_for(&self, owner: DefId, name: &str) -> bool {
        self.crate_features[self.def_krates[owner.0 as usize] as usize]
            .contains(&Symbol::intern(name))
    }

    pub fn item(&self, def: DefId) -> &Item {
        self.items[def.0 as usize]
            .as_ref()
            .unwrap_or_else(|| panic!("{def:?} has no item"))
    }

    pub fn get_item(&self, def: DefId) -> Option<&Item> {
        self.items.get(def.0 as usize).and_then(Option::as_ref)
    }

    pub fn body(&self, id: BodyId) -> &Body {
        &self.bodies[id.index()]
    }

    pub fn def_kind(&self, def: DefId) -> DefKind {
        self.def_kinds[def.0 as usize]
    }

    pub fn parent(&self, def: DefId) -> Option<DefId> {
        self.def_parents[def.0 as usize]
    }

    pub fn name(&self, def: DefId) -> Symbol {
        self.def_names[def.0 as usize]
    }

    pub fn span(&self, def: DefId) -> Span {
        self.def_spans[def.0 as usize]
    }

    pub fn lang_item(&self, name: &str) -> Option<DefId> {
        self.lang_items.get(&Symbol::intern(name)).copied()
    }

    pub fn def_path(&self, def: DefId) -> String {
        let mut parts = Vec::new();
        let mut cur = Some(def);
        while let Some(d) = cur {
            let name = self.name(d);
            let p = self.parent(d);
            if p.is_none() {
                if !name.as_str().is_empty() {
                    parts.push(name.as_str().to_string());
                } else {
                    parts.push(self.crate_name.as_str().to_string());
                }
            } else if !name.as_str().is_empty() {
                parts.push(name.as_str().to_string());
            } else if matches!(self.def_kind(d), DefKind::Impl { .. }) {
                parts.push(format!("{{impl#{}}}", d.0));
            }
            cur = p;
        }
        parts.reverse();
        parts.join("::")
    }
}

struct PathNode {
    name: Symbol,
    parent: Option<DefId>,
    is_impl: bool,
}

#[derive(Default)]
pub struct DefinitionPaths {
    crate_name: Symbol,
    nodes: Vec<PathNode>,
    cached: Vec<std::sync::OnceLock<String>>,
}

impl DefinitionPaths {
    pub fn reserve_room(&mut self) {
        self.nodes.reserve_exact(urc_span::ROOM);
        self.cached.reserve_exact(urc_span::ROOM);
    }

    pub fn get(&self, def: DefId) -> String {
        let Some(node) = self.nodes.get(def.0 as usize) else {
            return format!("{def:?}");
        };
        self.cached[def.0 as usize]
            .get_or_init(|| {
                let segment = if !node.name.as_str().is_empty() {
                    node.name.as_str().to_owned()
                } else if node.parent.is_none() {
                    self.crate_name.as_str().to_owned()
                } else if node.is_impl {
                    format!("{{impl#{}}}", def.0)
                } else {
                    String::new()
                };
                match node.parent {
                    Some(parent) => {
                        let prefix = self.get(parent);
                        if segment.is_empty() {
                            prefix
                        } else if prefix.is_empty() {
                            segment
                        } else {
                            format!("{prefix}::{segment}")
                        }
                    }
                    None => segment,
                }
            })
            .clone()
    }
}

#[cfg(test)]
mod path_tests {
    use super::*;
    #[test]
    fn lazy_paths_preserve_roots_impls_and_unnamed_blocks() {
        let nodes = vec![
            PathNode {
                name: Symbol::intern("root"),
                parent: None,
                is_impl: false,
            },
            PathNode {
                name: Symbol::intern("module"),
                parent: Some(DefId(0)),
                is_impl: false,
            },
            PathNode {
                name: Symbol::intern(""),
                parent: Some(DefId(1)),
                is_impl: true,
            },
            PathNode {
                name: Symbol::intern("method"),
                parent: Some(DefId(2)),
                is_impl: false,
            },
            PathNode {
                name: Symbol::intern(""),
                parent: Some(DefId(3)),
                is_impl: false,
            },
        ];
        let paths = DefinitionPaths {
            crate_name: Symbol::intern("fallback"),
            cached: (0..nodes.len())
                .map(|_| std::sync::OnceLock::new())
                .collect(),
            nodes,
        };
        assert!(paths.cached.iter().all(|slot| slot.get().is_none()));
        assert_eq!(paths.get(DefId(4)), "root::module::{impl#2}::method");
        assert_eq!(paths.get(DefId(3)), paths.get(DefId(4)));
    }
}

/// Attributes later stages care about, decoded once.
#[derive(Clone, Debug, Default)]
pub struct ItemAttrs {
    /// Type aliases whose hidden types this function is allowed to define.
    pub define_opaque: Vec<DefId>,
    pub no_mangle: bool,
    pub global_allocator: bool,
    pub export_name: Option<Symbol>,
    pub link_name: Option<Symbol>,
    pub link_section: Option<Symbol>,
    pub lang: Option<Symbol>,
    pub inline: Option<InlineAttr>,
    pub cold: bool,
    pub track_caller: bool,
    pub repr: Repr,
    pub used: bool,
    pub naked: bool,
    pub thread_local: bool,
    pub rustc_intrinsic: bool,
    /// Whether an impl is one that a `derive` wrote.
    pub automatically_derived: bool,
    pub must_use: bool,
    pub deprecated: Option<Deprecated>,
    pub non_exhaustive: bool,
    /// `#[rustc_*]` attributes that change semantics (`rustc_box`, `rustc_nounwind`, …).
    pub rustc: Vec<Symbol>,
    pub target_features: Vec<Symbol>,
    pub unstable_feature: Option<Symbol>,
    /// A feature that enables that one too.
    pub unstable_implied_by: Option<Symbol>,
    /// Whether it says about its stability that it's stable.
    pub stable: bool,
    pub doc_hidden: bool,
    pub legacy_const_generics: Option<Vec<usize>>,
}

/// `#[deprecated(since = "…", note = "…")]`
#[derive(Clone, Copy, Debug)]
pub struct Deprecated {
    pub since: Option<Symbol>,
    pub note: Option<Symbol>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InlineAttr {
    Hint,
    Always,
    Never,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Repr {
    pub c: bool,
    pub transparent: bool,
    pub simd: bool,
    /// `repr(u8)` and friends.
    pub int: Option<PrimTy>,
    pub align: Option<u64>,
    pub packed: Option<u64>,
}

#[derive(Clone, Debug)]
pub struct Item {
    pub def: DefId,
    pub name: Symbol,
    /// All of it but its attributes.
    pub span: Span,
    pub name_span: Span,
    pub vis: Vis,
    pub attrs: ItemAttrs,
    pub kind: ItemKind,
}

#[derive(Clone, Debug)]
pub enum ItemKind {
    Fn(FnItem),
    Const {
        ty: Ty,
        generics: Generics,
        body: Option<BodyId>,
    },
    Static {
        ty: Ty,
        mutable: bool,
        body: Option<BodyId>,
        foreign: bool,
        foreign_safe: bool,
    },
    Struct {
        data: VariantData,
        generics: Generics,
    },
    Union {
        data: VariantData,
        generics: Generics,
    },
    Enum {
        variants: Vec<Variant>,
        generics: Generics,
    },
    TyAlias {
        ty: Option<Ty>,
        generics: Generics,
        bounds: Vec<GenericBound>,
    },
    ForeignTy,
    Trait(TraitItem),
    TraitAlias {
        generics: Generics,
        bounds: Vec<GenericBound>,
    },
    Impl(ImplItem),
    /// `global_asm!`: its body is the assembly.
    GlobalAsm(BodyId),
    /// Modules, `use`, macros, extern blocks: nothing for later stages but their children.
    Other,
}

#[derive(Clone, Debug)]
pub struct FnItem {
    pub sig_span: Span,
    pub sig: FnSig,
    pub generics: Generics,
    pub body: Option<BodyId>,
    /// Whether it's written with a body. That of another crate's function may be left out.
    pub provided: bool,
    /// An associated fn's container (trait or impl), or `None` for free and foreign fns.
    pub container: Option<DefId>,
    /// In an `extern` block.
    pub foreign: bool,
    pub defaultness_default: bool,
}

#[derive(Clone, Debug)]
pub struct FnSig {
    pub inputs: Vec<Ty>,
    pub output: Option<Ty>,
    pub c_variadic: bool,
    pub safety_unsafe: bool,
    pub is_const: bool,
    pub is_async: bool,
    pub abi: Abi,
    /// `&self`/`self`/`self: T`: the first input is the receiver.
    pub has_self: bool,
    pub param_names: Vec<Ident>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Abi {
    Rust,
    C,
    CUnwind,
    /// `extern "rust-intrinsic"`, `extern "rust-call"`, `extern "system"`, … kept by name.
    Other(Symbol),
}

#[derive(Clone, Debug)]
pub struct TraitItem {
    pub generics: Generics,
    pub supertraits: Vec<GenericBound>,
    pub items: Vec<DefId>,
    pub is_auto: bool,
    pub is_unsafe: bool,
    pub is_const: bool,
}

#[derive(Clone, Debug)]
pub struct ImplItem {
    pub generics: Generics,
    pub of_trait: Option<TraitRef>,
    pub self_ty: Ty,
    pub items: Vec<DefId>,
    pub negative: bool,
    pub is_unsafe: bool,
    pub is_const: bool,
    pub default: bool,
}

#[derive(Clone, Debug)]
pub struct Variant {
    pub def: DefId,
    pub name: Symbol,
    pub span: Span,
    pub data: VariantData,
    pub discr: Option<BodyId>,
}

#[derive(Clone, Debug)]
pub struct VariantData {
    pub kind: CtorShape,
    pub fields: Vec<FieldDef>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CtorShape {
    /// `S { a: T }`
    Struct,
    /// `S(T)`
    Tuple,
    /// `S`
    Unit,
}

#[derive(Clone, Debug)]
pub struct FieldDef {
    pub name: Symbol,
    pub span: Span,
    pub vis: Vis,
    pub ty: Ty,
    /// `field: T = default`, which `S { .. }` fills in.
    pub default: Option<BodyId>,
}

// -------------------------------------------------------------------------------------------
// Generics

#[derive(Clone, Debug, Default)]
pub struct Generics {
    /// The parameters this item declares (not its parent's), without its lifetimes.
    pub params: Vec<GenericParam>,
    /// The parameters that are `#[may_dangle]`.
    pub may_dangle: Vec<Symbol>,
    /// The lifetimes this item declares. Types are without them; they only matter to the
    /// borrow checker, and `type_name` writes `'_` for each.
    pub lifetimes: Vec<Symbol>,
    /// `'a: 'b`
    pub outlives: Vec<(Lifetime, Lifetime)>,
    pub predicates: Vec<WherePredicate>,
    /// The generic item this one is nested in (an associated item's trait or impl).
    pub parent: Option<DefId>,
    /// How many parameters the parents have: this item's first parameter has that index.
    pub parent_count: u32,
    /// Traits declare `Self` as parameter 0.
    pub has_self: bool,
    pub span: Span,
}

impl Generics {
    pub fn count(&self) -> u32 {
        self.parent_count + self.params.len() as u32 + self.has_self as u32
    }
}

#[derive(Clone, Debug)]
pub struct GenericParam {
    pub name: Symbol,
    pub span: Span,
    /// The absolute index in the item's generic arguments.
    pub index: u32,
    pub kind: GenericParamKind,
    /// `impl Trait` in argument position, turned into a parameter.
    pub synthetic: bool,
}

#[derive(Clone, Debug)]
pub enum GenericParamKind {
    Type { default: Option<Ty> },
    Const { ty: Ty, default: Option<BodyId> },
}

#[derive(Clone, Debug)]
pub enum WherePredicate {
    /// `T: Bound + Bound` (also bounds written on parameters, and `Self: Trait`).
    Bound { ty: Ty, bounds: Vec<GenericBound> },
    /// `T = U`
    Eq { lhs: Ty, rhs: Ty },
}

#[derive(Clone, Debug)]
pub enum GenericBound {
    Trait {
        trait_ref: TraitRef,
        maybe: bool,
        negative: bool,
        is_const: bool,
    },
    Outlives(Lifetime),
    /// `use<'a, T>`: the lifetimes an `impl Trait` captures.
    Captures(Vec<Lifetime>),
}

#[derive(Clone, Debug)]
pub struct TraitRef {
    pub path: Path,
    pub span: Span,
}

// -------------------------------------------------------------------------------------------
// Types and paths

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Lifetime {
    Static,
    /// Left to be found, or wrong.
    #[default]
    Inferred,
    /// A parameter of an item.
    Param(DefId, Symbol),
    /// One that a function's inputs or an impl's header leave out: a parameter without a name,
    /// told apart by the number.
    Fresh(u32),
    /// Of a `for<'a>`, or left out in the inputs of a function type.
    Bound,
}

#[derive(Clone, Debug)]
pub struct Ty {
    pub kind: TyKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TyKind {
    Path(QPath),
    Ref(Lifetime, Mutability, Box<Ty>),
    Ptr(Mutability, Box<Ty>),
    Slice(Box<Ty>),
    Array(Box<Ty>, ConstArg),
    Tup(Vec<Ty>),
    FnPtr(Box<FnPtrTy>),
    Never,
    /// `_`
    Infer,
    /// `dyn Trait + Send` (or a bare trait in 2015 code).
    TraitObject(Vec<GenericBound>),
    /// `impl Trait` in return position: an opaque type defined by `owner`'s body; `index`
    /// tells several apart.
    Opaque {
        owner: DefId,
        index: u32,
        bounds: Vec<GenericBound>,
    },
    /// `impl Trait` in argument position: the synthetic type parameter it became.
    /// (Lowered to `Path(Res::TyParam)` directly; this variant isn't produced.)
    ImplicitSelf,
    /// `u32 is 1..`: a pattern type.
    Pat(Box<Ty>, TyPat),
    /// `typeof(e)` and other unsupported forms; an error was reported.
    Err,
}

/// The pattern of a pattern type.
#[derive(Clone, Debug)]
pub enum TyPat {
    /// `a..b`, `a..=b`, `..b`, `a..`: bounds are constant bodies.
    Range {
        start: Option<BodyId>,
        end: Option<BodyId>,
        inclusive: bool,
    },
    /// `!null`
    NotNull,
    Or(Vec<TyPat>),
    Err,
}

#[derive(Clone, Debug)]
pub struct FnPtrTy {
    pub inputs: Vec<Ty>,
    pub output: Option<Ty>,
    pub c_variadic: bool,
    pub safety_unsafe: bool,
    pub abi: Abi,
}

/// A const generic argument or array length.
#[derive(Clone, Debug)]
pub enum ConstArg {
    /// An expression with its own body.
    Body(BodyId),
    /// A path to a const parameter.
    Param {
        owner: DefId,
        index: u32,
    },
    Infer,
}

#[derive(Clone, Debug)]
pub enum QPath {
    /// A path resolved completely, with an optional `<qself as …>`.
    Resolved(Option<Box<Ty>>, Path),
    /// `<T>::name`, `T::name`, `Vec::<u8>::new`: an associated item of a type, found when
    /// type checking.
    TypeRelative(Box<Ty>, PathSegment),
    /// A lang item path the lowering made up (`IntoIterator::into_iter` in `for` loops).
    LangItem(Symbol, Span),
}

#[derive(Clone, Debug)]
pub struct Path {
    pub res: Res,
    pub segments: Vec<PathSegment>,
    /// The lifetimes of the type or trait it names, if it has some and the path doesn't show
    /// them.
    pub left_out: Option<Box<[Lifetime]>>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct PathSegment {
    pub ident: Ident,
    /// What this segment alone resolved to (modules, types, the final item).
    pub res: Res,
    pub args: Option<Box<GenericArgs>>,
}

#[derive(Clone, Debug, Default)]
pub struct GenericArgs {
    pub args: Vec<GenericArg>,
    pub lifetimes: Vec<Lifetime>,
    pub constraints: Vec<AssocConstraint>,
    /// `Fn(A, B) -> C` sugar: `args` holds the tuple `(A, B)`, the constraint `Output = C`.
    pub parenthesized: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum GenericArg {
    Type(Ty),
    Const(ConstArg),
    Infer,
}

#[derive(Clone, Debug)]
pub struct AssocConstraint {
    pub name: Ident,
    pub args: Option<Box<GenericArgs>>,
    pub kind: AssocConstraintKind,
}

#[derive(Clone, Debug)]
pub enum AssocConstraintKind {
    Equality(Ty),
    EqualityConst(ConstArg),
    Bound(Vec<GenericBound>),
}

// -------------------------------------------------------------------------------------------
// Bodies

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyKind {
    Fn,
    Const,
    Static,
    /// An array length, const generic argument, enum discriminant, or default.
    AnonConst,
    /// The default value of a field of the owner.
    FieldDefault {
        variant: u32,
        field: u32,
    },
}

pub struct Body {
    pub owner: DefId,
    pub kind: BodyKind,
    pub params: Vec<PatId>,
    pub value: ExprId,
    pub exprs: Vec<Expr>,
    pub pats: Vec<Pat>,
    pub locals: Vec<Local>,
    pub loops: Vec<LoopData>,
    pub closures: Vec<ClosureData>,
    /// The scope (module or block) names in this body resolve in, for method-call traits.
    pub scope: DefId,
    /// Each block's own item scope, if it has items.
    pub span: Span,
}

impl Body {
    pub fn expr(&self, id: ExprId) -> &Expr {
        &self.exprs[id.index()]
    }

    /// The patterns directly inside a pattern, in source order.
    pub fn pat_children(&self, p: PatId) -> Vec<PatId> {
        self.pat(p).children()
    }

    pub fn pat(&self, id: PatId) -> &Pat {
        &self.pats[id.index()]
    }

    pub fn local(&self, id: LocalId) -> &Local {
        &self.locals[id.index()]
    }
}

#[derive(Clone, Debug)]
pub struct Local {
    pub name: Ident,
    pub mutable: bool,
    pub span: Span,
    /// The pattern that binds it.
    pub pat: PatId,
}

#[derive(Clone, Debug)]
pub struct LoopData {
    pub label: Option<Ident>,
    /// A labeled block (`'a: { … }`) rather than a loop: `continue` can't target it.
    pub is_block: bool,
}

#[derive(Clone, Debug)]
pub struct ClosureData {
    pub params: Vec<(PatId, Option<Ty>)>,
    pub ret: Option<Ty>,
    pub body: ExprId,
    pub by_move: bool,
    /// Locals captured by value however they are used: an `async` or generator closure's
    /// parameters, owned by the body it returns.
    pub owned: Vec<LocalId>,
    /// The body of an `async` or generator closure.
    pub of_closure: bool,
    /// The same, of a `move` closure: it borrows from the closure's environment.
    pub lent: bool,
    pub kind: ClosureKind,
    /// `#[rustc_inherit_overflow_checks]`: arithmetic is checked as the program asks for.
    pub inherits_overflow_checks: bool,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClosureKind {
    Closure,
    /// `async` blocks and `async` closures' bodies.
    Async,
    /// `gen` blocks.
    Gen,
    /// `#[coroutine] || { yield … }`
    Coroutine,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lit {
    pub kind: LitKind,
    pub symbol: Symbol,
    pub suffix: Symbol,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<ExprId>,
    pub unsafe_: bool,
    /// The block's item scope, if it declares items.
    pub scope: Option<DefId>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    /// Whether a semicolon says that the value of an expression isn't used.
    pub semi: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    Let {
        super_: bool,
        pat: PatId,
        ty: Option<Ty>,
        init: Option<ExprId>,
        els: Option<Block>,
    },
    /// An expression statement (`;` or block-like).
    Expr(ExprId),
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub pat: PatId,
    pub guard: Option<ExprId>,
    pub body: ExprId,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatchSource {
    Normal,
    /// The `match` a `for` loop became.
    ForLoop,
    /// The `match` `?` became.
    Try,
    /// `if let` / `while let` without chains became a match? (no: those stay `Let`).
    Await,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoopSource {
    Loop,
    While,
    ForLoop,
}

#[derive(Clone, Debug)]
pub struct ExprField {
    pub name: Ident,
    pub expr: ExprId,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StructTail {
    None,
    Base(ExprId),
    /// `..` with default field values.
    Defaults,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Lit(Lit),
    Path(QPath),
    Call(ExprId, Vec<ExprId>),
    MethodCall {
        receiver: ExprId,
        segment: PathSegment,
        args: Vec<ExprId>,
    },
    Binary(BinOpKind, ExprId, ExprId),
    Unary(UnOp, ExprId),
    Cast(ExprId, Ty),
    /// Type ascription.
    Type(ExprId, Ty),
    AddrOf(BorrowKind, Mutability, ExprId),
    Field(ExprId, Ident),
    /// With the span of `[index]`.
    Index(ExprId, ExprId, Span),
    Tuple(Vec<ExprId>),
    Array(Vec<ExprId>),
    Repeat(ExprId, ConstArg),
    Struct {
        path: QPath,
        fields: Vec<ExprField>,
        tail: StructTail,
    },
    If {
        cond: ExprId,
        then: ExprId,
        els: Option<ExprId>,
    },
    /// `let pat = init` in a condition.
    Let {
        pat: PatId,
        init: ExprId,
    },
    Loop {
        body: Block,
        id: LoopId,
        source: LoopSource,
    },
    Match {
        scrutinee: ExprId,
        arms: Vec<Arm>,
        source: MatchSource,
    },
    Block(Block, Option<LoopId>),
    Assign(ExprId, ExprId),
    AssignOp(BinOpKind, ExprId, ExprId),
    Break {
        target: Option<LoopId>,
        value: Option<ExprId>,
    },
    Continue {
        target: Option<LoopId>,
    },
    Return(Option<ExprId>),
    Closure(ClosureId),
    /// `const { … }`
    ConstBlock(ExprId),
    Yield(Option<ExprId>),
    /// `e.await`: kept for the coroutine lowering.
    Await(ExprId),
    FormatArgs(Box<FormatArgs>),
    InlineAsm(Box<InlineAsm>),
    OffsetOf(Ty, Vec<Ident>),
    /// `become f(x)`
    Become(ExprId),
    Err,
}

#[derive(Clone, Debug)]
pub struct FormatArgs {
    pub template: Vec<FormatPiece>,
    pub args: Vec<ExprId>,
    pub span: Span,
}

/// `asm!`, `naked_asm!` or `global_asm!`.
#[derive(Clone, Debug)]
pub struct InlineAsm {
    pub kind: AsmMacro,
    pub template: Vec<AsmPiece>,
    pub operands: Vec<AsmOperand>,
    pub options: AsmOptions,
    pub clobber_abis: Vec<Symbol>,
}

impl InlineAsm {
    /// Control never comes back from it, `label` blocks aside.
    pub fn diverges(&self) -> bool {
        self.kind == AsmMacro::NakedAsm || self.options.contains(AsmOptions::NORETURN)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AsmPiece {
    Text(String),
    /// `{0}`, `{name:w}`: an operand, and how to write its register.
    Operand {
        index: usize,
        modifier: Option<char>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsmReg {
    Class(Symbol),
    Explicit(Symbol),
}

#[derive(Clone, Debug)]
pub struct AsmOperand {
    pub kind: AsmOperandKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug)]
pub enum AsmOperandKind {
    In {
        reg: AsmReg,
        value: ExprId,
    },
    Out {
        reg: AsmReg,
        late: bool,
        place: Option<ExprId>,
    },
    InOut {
        reg: AsmReg,
        late: bool,
        place: ExprId,
    },
    SplitInOut {
        reg: AsmReg,
        late: bool,
        value: ExprId,
        place: Option<ExprId>,
    },
    Const(ExprId),
    Sym(ExprId),
    Label(ExprId),
}

impl AsmOperandKind {
    pub fn exprs(self) -> impl Iterator<Item = ExprId> {
        let (a, b) = match self {
            AsmOperandKind::In { value: e, .. }
            | AsmOperandKind::InOut { place: e, .. }
            | AsmOperandKind::Const(e)
            | AsmOperandKind::Sym(e)
            | AsmOperandKind::Label(e) => (Some(e), None),
            AsmOperandKind::Out { place, .. } => (place, None),
            AsmOperandKind::SplitInOut { value, place, .. } => (Some(value), place),
        };
        a.into_iter().chain(b)
    }
}

#[derive(Clone, Debug)]
pub enum FormatPiece {
    Literal(Symbol),
    /// `{}`, `{:?}`, `{x:>5}`…: which argument, how, with what options.
    Placeholder {
        arg: usize,
        trait_: FormatTrait,
        spec: FormatSpec,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FormatTrait {
    Display,
    Debug,
    LowerHex,
    UpperHex,
    Octal,
    Binary,
    LowerExp,
    UpperExp,
    Pointer,
}

impl FormatTrait {
    pub fn argument_constructor(self) -> &'static str {
        match self {
            Self::Display => "new_display",
            Self::Debug => "new_debug",
            Self::LowerHex => "new_lower_hex",
            Self::UpperHex => "new_upper_hex",
            Self::Octal => "new_octal",
            Self::Binary => "new_binary",
            Self::LowerExp => "new_lower_exp",
            Self::UpperExp => "new_upper_exp",
            Self::Pointer => "new_pointer",
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FormatSpec {
    pub fill: Option<char>,
    pub align: u8,
    pub sign_plus: bool,
    pub sign_minus: bool,
    pub alternate: bool,
    pub zero_pad: bool,
    pub width: Option<FormatCount>,
    pub precision: Option<FormatCount>,
    pub debug_hex: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FormatCount {
    Literal(usize),
    /// An argument (index) holding the count.
    Arg(usize),
}

#[derive(Clone, Debug)]
pub struct Pat {
    pub kind: PatKind,
    pub span: Span,
}

impl Pat {
    /// The patterns directly inside a pattern, in source order.
    pub fn children(&self) -> Vec<PatId> {
        match &self.kind {
            PatKind::Binding { sub, .. } => sub.iter().copied().collect(),
            PatKind::Struct { fields, .. } => fields.iter().map(|f| f.pat).collect(),
            PatKind::TupleStruct { pats, .. } | PatKind::Tuple { pats, .. } | PatKind::Or(pats) => {
                pats.clone()
            }
            PatKind::Box(s) | PatKind::Deref(s) | PatKind::Ref(s, _) => vec![*s],
            PatKind::Slice {
                before,
                rest,
                after,
                ..
            } => before.iter().chain(rest).chain(after).copied().collect(),
            PatKind::Wild
            | PatKind::Never
            | PatKind::Err
            | PatKind::Path(_)
            | PatKind::Lit(_)
            | PatKind::Range { .. } => Vec::new(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindingMode {
    Value { mutable: bool },
    Ref { mutable: bool },
}

#[derive(Clone, Debug)]
pub struct FieldPat {
    pub name: Ident,
    pub pat: PatId,
}

#[derive(Clone, Debug)]
pub enum PatKind {
    Wild,
    Binding {
        mode: BindingMode,
        local: LocalId,
        sub: Option<PatId>,
    },
    Struct {
        path: QPath,
        fields: Vec<FieldPat>,
        rest: bool,
    },
    /// `S(a, .., b)`: `rest` is the position of the `..`.
    TupleStruct {
        path: QPath,
        pats: Vec<PatId>,
        rest: Option<usize>,
    },
    /// A unit struct or variant, or a constant.
    Path(QPath),
    Tuple {
        pats: Vec<PatId>,
        rest: Option<usize>,
    },
    Box(PatId),
    Deref(PatId),
    Ref(PatId, Mutability),
    /// A literal, `-literal`, or `const { … }`.
    Lit(ExprId),
    Range {
        lo: Option<ExprId>,
        hi: Option<ExprId>,
        end: RangeEnd,
    },
    /// `[a, b, rest @ .., z]`
    Slice {
        before: Vec<PatId>,
        rest: Option<PatId>,
        after: Vec<PatId>,
        has_rest: bool,
    },
    Or(Vec<PatId>),
    Never,
    Err,
}
