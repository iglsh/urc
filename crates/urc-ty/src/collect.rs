//! Item-level queries: generics, where-clauses, types, signatures, ADT definitions, impls.

use crate::TyCtxt;
use crate::lower_ty::TyLowerer;
use crate::ty::*;
use std::sync::{Arc, OnceLock};
use urc_hir as hir;
use urc_hir::{BodyId, CtorShape, DefId, DefKind, Mutability, Res};
use urc_span::{FxHashMap, Span, Symbol, kw};

#[derive(Clone, Debug)]
pub struct Generics {
    pub def: DefId,
    pub parent: Option<DefId>,
    pub parent_count: u32,
    /// This item's own parameters (for traits, `Self` first).
    pub params: Vec<GenericParamDef>,
    pub has_self: bool,
}

#[derive(Clone, Debug)]
pub struct GenericParamDef {
    pub name: Symbol,
    pub index: u32,
    pub kind: GenericParamDefKind,
}

#[derive(Clone, Debug)]
pub enum GenericParamDefKind {
    Type { has_default: bool, synthetic: bool },
    Const { has_default: bool },
}

impl Generics {
    pub fn count(&self) -> u32 {
        self.parent_count + self.params.len() as u32
    }

    pub fn own_count(&self) -> usize {
        self.params.len()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AdtKind {
    Struct,
    Enum,
    Union,
}

#[derive(Clone, Debug)]
pub struct FieldDef {
    pub name: Symbol,
    pub ty: Ty,
    pub vis: hir::Vis,
    pub span: Span,
    /// The body of the field's default value.
    pub default: Option<hir::BodyId>,
}

#[derive(Clone, Debug)]
pub struct VariantDef {
    /// The variant's `DefId`, or the struct's for structs and unions.
    pub def: DefId,
    pub name: Symbol,
    pub fields: Vec<FieldDef>,
    pub shape: CtorShape,
    /// An explicit discriminant (`A = 5`).
    pub discr_body: Option<BodyId>,
}

#[derive(Clone, Debug)]
pub struct AdtDef {
    pub def: DefId,
    pub kind: AdtKind,
    pub variants: Vec<VariantDef>,
    pub repr: hir::Repr,
    /// `Box<T>`: the `owned_box` lang item.
    pub is_box: bool,
    pub is_phantom_data: bool,
    pub is_manually_drop: bool,
    pub non_exhaustive: bool,
}

impl AdtDef {
    pub fn is_enum(&self) -> bool {
        self.kind == AdtKind::Enum
    }

    pub fn is_struct(&self) -> bool {
        self.kind == AdtKind::Struct
    }

    pub fn is_union(&self) -> bool {
        self.kind == AdtKind::Union
    }

    pub fn non_enum_variant(&self) -> &VariantDef {
        &self.variants[0]
    }

    pub fn variant_index(&self, def: DefId) -> Option<usize> {
        self.variants.iter().position(|v| v.def == def)
    }
}

/// A type reduced to what impls can be indexed by.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SimplifiedType {
    Bool,
    Char,
    Int(hir::IntTy),
    Uint(hir::UintTy),
    Float(hir::FloatTy),
    Str,
    Never,
    Adt(DefId),
    Foreign(DefId),
    Array,
    Slice,
    Ptr(Mutability),
    Ref(Mutability),
    FnPtr(usize),
    Tuple(usize),
    Dyn(Option<DefId>),
    Closure,
    Pat,
}

pub fn simplify(t: Ty) -> Option<SimplifiedType> {
    Some(match *t.kind() {
        TyKind::Bool => SimplifiedType::Bool,
        TyKind::Char => SimplifiedType::Char,
        TyKind::Int(i) => SimplifiedType::Int(i),
        TyKind::Uint(u) => SimplifiedType::Uint(u),
        TyKind::Float(f) => SimplifiedType::Float(f),
        TyKind::Str => SimplifiedType::Str,
        TyKind::Never => SimplifiedType::Never,
        TyKind::Adt(d, _) => SimplifiedType::Adt(d),
        TyKind::Foreign(d) => SimplifiedType::Foreign(d),
        TyKind::Array(..) => SimplifiedType::Array,
        TyKind::Slice(_) => SimplifiedType::Slice,
        TyKind::RawPtr(_, m) => SimplifiedType::Ptr(m),
        TyKind::Ref(_, m) => SimplifiedType::Ref(m),
        TyKind::FnPtr(sig) => SimplifiedType::FnPtr(sig.inputs().len()),
        TyKind::FnDef(..) => SimplifiedType::FnPtr(usize::MAX),
        TyKind::Tuple(ts) => SimplifiedType::Tuple(ts.as_slice().len()),
        TyKind::Dynamic(p) => SimplifiedType::Dyn(p.principal().map(|(d, _)| d)),
        TyKind::Closure(..) | TyKind::Coroutine(..) => SimplifiedType::Closure,
        TyKind::Pat(..) => SimplifiedType::Pat,
        _ => return None,
    })
}

/// A conservative shape from resolved syntax. Unrecognized aliases
/// go in the blanket bucket, so discovery never needs to lower their arguments
/// and cannot exclude a potentially applicable impl.
fn simplify_interface(ty: &hir::Ty) -> Option<SimplifiedType> {
    Some(match &ty.kind {
        hir::TyKind::Ref(_, m, _) => SimplifiedType::Ref(*m),
        hir::TyKind::Ptr(m, _) => SimplifiedType::Ptr(*m),
        hir::TyKind::Slice(_) => SimplifiedType::Slice,
        hir::TyKind::Array(..) => SimplifiedType::Array,
        hir::TyKind::Tup(types) => SimplifiedType::Tuple(types.len()),
        hir::TyKind::FnPtr(signature) => SimplifiedType::FnPtr(signature.inputs.len()),
        hir::TyKind::Never => SimplifiedType::Never,
        hir::TyKind::Pat(..) => SimplifiedType::Pat,
        hir::TyKind::Path(hir::QPath::Resolved(None, path)) => match path.res {
            Res::Def(DefKind::Struct | DefKind::Enum | DefKind::Union, definition) => {
                SimplifiedType::Adt(definition)
            }
            Res::Def(DefKind::ForeignTy, definition) => SimplifiedType::Foreign(definition),
            Res::PrimTy(primitive) => match primitive {
                hir::PrimTy::Bool => SimplifiedType::Bool,
                hir::PrimTy::Char => SimplifiedType::Char,
                hir::PrimTy::Str => SimplifiedType::Str,
                hir::PrimTy::Int(kind) => SimplifiedType::Int(kind),
                hir::PrimTy::Uint(kind) => SimplifiedType::Uint(kind),
                hir::PrimTy::Float(kind) => SimplifiedType::Float(kind),
            },
            _ => return None,
        },
        _ => return None,
    })
}

#[derive(Default, Debug)]
pub struct TraitImpls {
    pub all: Vec<DefId>,
    pub blanket: Vec<DefId>,
    pub non_blanket: FxHashMap<SimplifiedType, Vec<DefId>>,
}

#[derive(Default)]
struct InherentImpls {
    by_shape: FxHashMap<SimplifiedType, Vec<DefId>>,
    unresolved: Vec<DefId>,
}

#[derive(Default)]
pub struct Queries {
    generics: Vec<OnceLock<Arc<Generics>>>,
    all_params: Vec<OnceLock<Arc<Vec<GenericParamDef>>>>,
    predicates: Vec<OnceLock<Arc<Vec<Predicate>>>>,
    type_of: Vec<OnceLock<Ty>>,
    fn_sig: Vec<OnceLock<FnSig>>,
    adt: Vec<OnceLock<Arc<AdtDef>>>,
    impl_trait_ref: Vec<OnceLock<Option<TraitRef>>>,
    assoc_by_name: Vec<OnceLock<Arc<FxHashMap<(Symbol, bool), DefId>>>>,
    item_bounds: Vec<OnceLock<Arc<Vec<Predicate>>>>,
    pub(crate) param_env: Vec<OnceLock<Arc<crate::traits::ParamEnv>>>,
    /// `impl_specializes(a, b)` answers.
    specializes: urc_span::sync::Mutex<FxHashMap<(DefId, DefId), bool>>,
    trait_impls: OnceLock<FxHashMap<DefId, TraitImpls>>,
    inherent_impls: OnceLock<InherentImpls>,
    /// How many impls the indexes cover, if they are there.
    indexed: usize,
}

impl Queries {
    pub(crate) fn reserve_room(&mut self) {
        self.generics.reserve_exact(urc_span::ROOM);
        self.all_params.reserve_exact(urc_span::ROOM);
        self.predicates.reserve_exact(urc_span::ROOM);
        self.type_of.reserve_exact(urc_span::ROOM);
        self.fn_sig.reserve_exact(urc_span::ROOM);
        self.adt.reserve_exact(urc_span::ROOM);
        self.impl_trait_ref.reserve_exact(urc_span::ROOM);
        self.assoc_by_name.reserve_exact(urc_span::ROOM);
        self.item_bounds.reserve_exact(urc_span::ROOM);
        self.param_env.reserve_exact(urc_span::ROOM);
    }

    /// How many items there are answers about.
    pub(crate) fn items(&self) -> usize {
        self.generics.len()
    }

    pub(crate) fn indexed(&self) -> usize {
        self.indexed
    }

    /// Makes room for the definitions of `hir`, which extends the crate these are about.
    pub(crate) fn extend(&mut self, hir: &hir::Crate) {
        fn grow<T>(v: &mut Vec<OnceLock<T>>, n: usize) {
            v.resize_with(n, OnceLock::new);
        }
        let n = hir.items.len();
        grow(&mut self.generics, n);
        grow(&mut self.all_params, n);
        grow(&mut self.predicates, n);
        grow(&mut self.type_of, n);
        grow(&mut self.fn_sig, n);
        grow(&mut self.adt, n);
        grow(&mut self.impl_trait_ref, n);
        grow(&mut self.assoc_by_name, n);
        grow(&mut self.item_bounds, n);
        grow(&mut self.param_env, n);
        let new = &hir.impls[self.indexed..];
        if let Some(index) = self.trait_impls.get_mut() {
            index_trait_impls(index, hir, new);
        }
        if let Some(index) = self.inherent_impls.get_mut() {
            index.add(hir, new);
        }
        self.indexed = hir.impls.len();
    }
}

/// Lowering a header can evaluate const arguments that need trait selection. The index must
/// be available to that query, so it's made without lowering types or evaluating constants.
fn index_trait_impls(index: &mut FxHashMap<DefId, TraitImpls>, hir: &hir::Crate, impls: &[DefId]) {
    for &imp in impls {
        let Some(hir::ItemKind::Impl(header)) = hir.get_item(imp).map(|item| &item.kind) else {
            continue;
        };
        let Some(trait_ref) = &header.of_trait else {
            continue;
        };
        let Res::Def(DefKind::Trait | DefKind::TraitAlias, trait_def) = trait_ref.path.res else {
            continue;
        };
        let entry = index.entry(trait_def).or_default();
        entry.all.push(imp);
        if let Some(shape) = simplify_interface(&header.self_ty) {
            entry.non_blanket.entry(shape).or_default().push(imp);
        } else {
            entry.blanket.push(imp);
        }
    }
}

impl InherentImpls {
    /// Like [`index_trait_impls`], this doesn't lower headers: a const argument can look up an
    /// inherent associated const.
    fn add(&mut self, hir: &hir::Crate, impls: &[DefId]) {
        for &imp in impls {
            let Some(hir::ItemKind::Impl(header)) = hir.get_item(imp).map(|item| &item.kind) else {
                continue;
            };
            if header.of_trait.is_some() {
                continue;
            }
            if let Some(shape) = simplify_interface(&header.self_ty) {
                self.by_shape.entry(shape).or_default().push(imp);
            } else {
                self.unresolved.push(imp);
            }
        }
    }
}

const Q_TYPE_OF: u8 = 1;
const Q_PREDICATES: u8 = 2;
const Q_SIG: u8 = 3;
const Q_ADT: u8 = 4;
const Q_ITEM_BOUNDS: u8 = 5;
const Q_IMPL_TRAIT: u8 = 7;
/// And the parameter's index.
const Q_CONST_PARAM: u8 = 128;

impl<'h> TyCtxt<'h> {
    fn hir_generics(&self, def: DefId) -> Option<&'h hir::Generics> {
        let item = self.hir.get_item(def)?;
        Some(match &item.kind {
            hir::ItemKind::Fn(f) => &f.generics,
            hir::ItemKind::Const { generics, .. } => generics,
            hir::ItemKind::Struct { generics, .. }
            | hir::ItemKind::Union { generics, .. }
            | hir::ItemKind::Enum { generics, .. } => generics,
            hir::ItemKind::TyAlias { generics, .. } => generics,
            hir::ItemKind::Trait(t) => &t.generics,
            hir::ItemKind::TraitAlias { generics, .. } => generics,
            hir::ItemKind::Impl(i) => &i.generics,
            _ => return None,
        })
    }

    /// The generic parameters of an item, parents included by reference.
    pub fn generics_of(&self, def: DefId) -> Arc<Generics> {
        self.q.generics[def.0 as usize]
            .get_or_init(|| {
                let _query = crate::QueryScope::enter();
                let kind = self.hir.def_kind(def);
                // Variants and constructors share their enum's (or struct's) generics.
                if kind == DefKind::Variant
                    && let Some(p) = self.hir.parent(def)
                {
                    let g = self.generics_of(p);
                    return Arc::new(Generics {
                        def,
                        ..(*g).clone()
                    });
                }
                let Some(hg) = self.hir_generics(def) else {
                    return Arc::new(Generics {
                        def,
                        parent: None,
                        parent_count: 0,
                        params: Vec::new(),
                        has_self: false,
                    });
                };
                let parent_count = hg.parent.map_or(0, |p| self.generics_of(p).count());
                let mut params = Vec::new();
                if hg.has_self {
                    params.push(GenericParamDef {
                        name: kw::SelfUpper,
                        index: parent_count,
                        kind: GenericParamDefKind::Type {
                            has_default: false,
                            synthetic: false,
                        },
                    });
                }
                for p in &hg.params {
                    params.push(GenericParamDef {
                        name: p.name,
                        index: p.index,
                        kind: match &p.kind {
                            hir::GenericParamKind::Type { default } => GenericParamDefKind::Type {
                                has_default: default.is_some(),
                                synthetic: p.synthetic,
                            },
                            hir::GenericParamKind::Const { default, .. } => {
                                GenericParamDefKind::Const {
                                    has_default: default.is_some(),
                                }
                            }
                        },
                    });
                }
                Arc::new(Generics {
                    def,
                    parent: hg.parent,
                    parent_count,
                    params,
                    has_self: hg.has_self,
                })
            })
            .clone()
    }

    /// All parameters of an item in order, parents first.
    pub fn all_params(&self, def: DefId) -> Arc<Vec<GenericParamDef>> {
        self.q.all_params[def.0 as usize]
            .get_or_init(|| {
                let _query = crate::QueryScope::enter();
                let g = self.generics_of(def);
                let mut out = Vec::with_capacity(g.count() as usize);
                if let Some(parent) = g.parent {
                    out.extend(self.all_params(parent).iter().cloned());
                }
                out.extend(g.params.iter().cloned());
                Arc::new(out)
            })
            .clone()
    }

    /// The arguments that name an item's own parameters: `Param(0), Param(1), …`.
    pub fn identity_args(&self, def: DefId) -> Args {
        let params = self.all_params(def);
        let v: Vec<GenericArg> = params
            .iter()
            .map(|p| match p.kind {
                GenericParamDefKind::Type { .. } => GenericArg::Ty(Ty::param(p.index, p.name)),
                GenericParamDefKind::Const { .. } => {
                    let ty = self.const_param_ty(def, p.index);
                    GenericArg::Const(Const::new(ty, ConstKind::Param(p.index, p.name)))
                }
            })
            .collect();
        Args::new(&v)
    }

    /// The type of a const parameter.
    pub fn const_param_ty(&self, def: DefId, index: u32) -> Ty {
        let mut cur = Some(def);
        while let Some(d) = cur {
            if let Some(hg) = self.hir_generics(d) {
                for p in &hg.params {
                    if p.index == index
                        && let hir::GenericParamKind::Const { ty, .. } = &p.kind
                    {
                        let on_cycle = || {
                            let message = format!(
                                "cycle detected when computing type of `{}::{}`",
                                self.def_path(d),
                                p.name.as_str()
                            );
                            self.emit(Diag_cycle(ty.span, message));
                            Ty::ERROR
                        };
                        return self.guarded(Q_CONST_PARAM | index as u8, d, on_cycle, || {
                            TyLowerer::of_const_param(self, d, index).lower(ty)
                        });
                    }
                }
                cur = hg.parent;
            } else {
                cur = self.hir.parent(d);
            }
        }
        Ty::ERROR
    }

    /// The default of a generic parameter, in terms of the earlier parameters.
    pub fn param_default(&self, def: DefId, index: u32) -> Option<GenericArg> {
        let hg = self.hir_generics(def)?;
        let p = hg.params.iter().find(|p| p.index == index)?;
        match &p.kind {
            hir::GenericParamKind::Type { default: Some(t) } => {
                Some(GenericArg::Ty(TyLowerer::new(self, def).lower(t)))
            }
            hir::GenericParamKind::Const {
                default: Some(b),
                ty,
            } => {
                let ty = TyLowerer::new(self, def).lower(ty);
                Some(GenericArg::Const(self.eval_const_body(
                    *b,
                    ty,
                    self.identity_args(def),
                )))
            }
            _ => None,
        }
    }

    /// The where-clauses of an item, its parents' included, with implied `Sized` bounds.
    pub fn predicates_of(&self, def: DefId) -> Arc<Vec<Predicate>> {
        if let Some(p) = self.q.predicates[def.0 as usize].get() {
            return p.clone();
        }
        let preds = self.guarded(
            Q_PREDICATES,
            def,
            || None,
            || Some(Arc::new(self.compute_predicates(def))),
        );
        // Resolving `Self::Assoc` can consult this trait while its predicates
        // are being lowered. The cycle fallback is temporary; caching it would
        // discard all of the trait's bounds and its parameters' Sized bounds.
        let Some(preds) = preds else {
            return Arc::new(Vec::new());
        };
        let _ = self.q.predicates[def.0 as usize].set(preds.clone());
        self.q.predicates[def.0 as usize].get().unwrap().clone()
    }

    fn compute_predicates(&self, def: DefId) -> Vec<Predicate> {
        let mut out = Vec::new();
        let kind = self.hir.def_kind(def);
        if kind == DefKind::Variant {
            if let Some(p) = self.hir.parent(def) {
                return (*self.predicates_of(p)).clone();
            }
        }
        let Some(hg) = self.hir_generics(def) else {
            return out;
        };
        if let Some(p) = hg.parent {
            out.extend(self.predicates_of(p).iter().copied());
        }
        let lowerer = TyLowerer::new(self, def);
        let mut maybe_sized: Vec<Ty> = Vec::new();
        for pred in &hg.predicates {
            match pred {
                hir::WherePredicate::Bound { ty, bounds } => {
                    let ty = lowerer.lower(ty);
                    if self.relaxes_sized(bounds) {
                        maybe_sized.push(ty);
                    }
                    lowerer.lower_bounds(ty, bounds, &mut out);
                }
                hir::WherePredicate::Eq { .. } => {}
            }
        }
        // Every type parameter is `Sized` unless it says `?Sized`.
        if let Some(sized) = self.lang_item("sized") {
            for p in &hg.params {
                if let hir::GenericParamKind::Type { .. } = p.kind {
                    let t = Ty::param(p.index, p.name);
                    if !maybe_sized.contains(&t) {
                        out.push(Predicate::Trait(TraitRef::new(sized, Args::from_tys(&[t]))));
                    }
                }
            }
        }
        // In a trait: `Self: Trait`, and the supertraits.
        if let Some(item) = self.hir.get_item(def)
            && let hir::ItemKind::Trait(t) = &item.kind
        {
            let self_ty = Ty::param(hg.parent_count, kw::SelfUpper);
            out.push(Predicate::Trait(TraitRef::new(
                def,
                self.identity_args(def),
            )));
            lowerer.lower_bounds(self_ty, &t.supertraits, &mut out);
        }
        // A trait alias: its bounds, about `Self` (`trait Thin = Pointee<Metadata = ()>`).
        if let Some(item) = self.hir.get_item(def)
            && let hir::ItemKind::TraitAlias { bounds, .. } = &item.kind
        {
            let self_ty = Ty::param(hg.parent_count, kw::SelfUpper);
            lowerer.lower_bounds(self_ty, bounds, &mut out);
        }
        out
    }

    /// Do these bounds opt out of the implicit `Sized`: `?Sized`, or a bound from the sized
    /// hierarchy (`PointeeSized`, `MetaSized`)?
    pub fn relaxes_sized(&self, bounds: &[hir::GenericBound]) -> bool {
        bounds.iter().any(|b| match b {
            hir::GenericBound::Trait {
                maybe: true,
                trait_ref,
                ..
            } => self.is_lang(trait_ref.path.res, "sized"),
            hir::GenericBound::Trait {
                maybe: false,
                negative: false,
                trait_ref,
                ..
            } => {
                self.is_lang(trait_ref.path.res, "pointee_sized")
                    || self.is_lang(trait_ref.path.res, "meta_sized")
            }
            _ => false,
        })
    }

    /// The bounds of the `index`-th `impl Trait` in `owner`'s signature, about that opaque
    /// type (`impl FnMut(u8) -> bool`: `Opaque: FnMut<(u8,)>`, `<Opaque as FnOnce>::Output == bool`).
    pub fn opaque_bounds(&self, owner: DefId, index: u32) -> Vec<Predicate> {
        fn in_args<'t>(a: &'t hir::GenericArgs, index: u32) -> Option<&'t [hir::GenericBound]> {
            a.args
                .iter()
                .find_map(|g| match g {
                    hir::GenericArg::Type(t) => find(t, index),
                    _ => None,
                })
                .or_else(|| {
                    a.constraints.iter().find_map(|c| match &c.kind {
                        hir::AssocConstraintKind::Equality(t) => find(t, index),
                        hir::AssocConstraintKind::Bound(bs) => in_bounds(bs, index),
                        hir::AssocConstraintKind::EqualityConst(_) => None,
                    })
                })
        }
        fn in_bounds<'t>(
            bs: &'t [hir::GenericBound],
            index: u32,
        ) -> Option<&'t [hir::GenericBound]> {
            bs.iter().find_map(|b| match b {
                hir::GenericBound::Trait { trait_ref, .. } => trait_ref
                    .path
                    .segments
                    .iter()
                    .find_map(|s| s.args.as_deref().and_then(|a| in_args(a, index))),
                hir::GenericBound::Outlives(_) | hir::GenericBound::Captures(_) => None,
            })
        }
        fn find(t: &hir::Ty, index: u32) -> Option<&[hir::GenericBound]> {
            match &t.kind {
                hir::TyKind::Opaque {
                    index: i, bounds, ..
                } => {
                    if *i == index {
                        Some(bounds)
                    } else {
                        in_bounds(bounds, index)
                    }
                }
                hir::TyKind::Ref(_, _, t)
                | hir::TyKind::Ptr(_, t)
                | hir::TyKind::Slice(t)
                | hir::TyKind::Array(t, _)
                | hir::TyKind::Pat(t, _) => find(t, index),
                hir::TyKind::Tup(ts) => ts.iter().find_map(|t| find(t, index)),
                hir::TyKind::Path(q) => {
                    let mut q = q;
                    loop {
                        match q {
                            hir::QPath::Resolved(qself, path) => {
                                return qself.as_deref().and_then(|t| find(t, index)).or_else(
                                    || {
                                        path.segments.iter().find_map(|s| {
                                            s.args.as_deref().and_then(|a| in_args(a, index))
                                        })
                                    },
                                );
                            }
                            hir::QPath::TypeRelative(base, seg) => {
                                if let Some(b) = seg.args.as_deref().and_then(|a| in_args(a, index))
                                {
                                    return Some(b);
                                }
                                match &base.kind {
                                    hir::TyKind::Path(inner) => q = inner,
                                    _ => return find(base, index),
                                }
                            }
                            hir::QPath::LangItem(..) => return None,
                        }
                    }
                }
                hir::TyKind::FnPtr(f) => f
                    .inputs
                    .iter()
                    .chain(f.output.as_ref())
                    .find_map(|t| find(t, index)),
                hir::TyKind::TraitObject(bs) => in_bounds(bs, index),
                _ => None,
            }
        }
        if index == ASYNC_FUTURE {
            return self.async_future_bounds(owner);
        }
        let Some(item) = self.hir.get_item(owner) else {
            return Vec::new();
        };
        let bounds = match &item.kind {
            hir::ItemKind::TyAlias { ty: Some(ty), .. } => find(ty, index),
            hir::ItemKind::Fn(f) => f
                .sig
                .output
                .as_ref()
                .and_then(|t| find(t, index))
                .or_else(|| f.sig.inputs.iter().find_map(|t| find(t, index)))
                .or_else(|| {
                    self.hir_generics(owner).and_then(|hg| {
                        hg.predicates.iter().find_map(|pred| match pred {
                            hir::WherePredicate::Bound { ty, bounds } => {
                                find(ty, index).or_else(|| in_bounds(bounds, index))
                            }
                            _ => None,
                        })
                    })
                }),
            _ => None,
        };
        let Some(bounds) = bounds else {
            return Vec::new();
        };
        let alias = AliasTy {
            def: owner,
            args: self.identity_args(owner),
            index,
        };
        let self_ty = Ty::new(TyKind::Alias(AliasKind::Opaque, alias));
        let mut out = Vec::new();
        TyLowerer::new(self, owner).lower_bounds(self_ty, bounds, &mut out);
        out
    }

    /// `Sized + Future<Output = T>` for the future of a trait's `async fn f() -> T`.
    fn async_future_bounds(&self, owner: DefId) -> Vec<Predicate> {
        let future = self.fn_sig(owner).output();
        let args = Args::from_tys(&[future]);
        let mut out = Vec::new();
        if let Some(sized) = self.lang_item("sized") {
            out.push(Predicate::Trait(TraitRef::new(sized, args)));
        }
        if let Some(trait_) = self.lang_item("future_trait") {
            out.push(Predicate::Trait(TraitRef::new(trait_, args)));
            if let Some(def) = self.assoc_item(trait_, Symbol::intern("Output"), false) {
                let alias = AliasTy {
                    def,
                    args,
                    index: 0,
                };
                out.push(Predicate::Projection(alias, self.async_output(owner)));
            }
        }
        out
    }

    /// What an `impl Trait` return type of `owner` is: the type its body returns (in
    /// `owner`'s generic parameters). For code generation; type checking keeps it opaque.
    pub fn opaque_hidden_type(&self, owner: DefId, index: u32) -> Ty {
        let body = match self.hir.get_item(owner).map(|i| &i.kind) {
            Some(hir::ItemKind::Fn(f)) if index == ASYNC_FUTURE && f.body.is_some() => {
                return self.own_output(owner);
            }
            Some(hir::ItemKind::Fn(f)) => f.body,
            Some(hir::ItemKind::TyAlias { .. }) => {
                return self
                    .named_opaque_bodies
                    .get(&owner)
                    .into_iter()
                    .flatten()
                    .find_map(|&body| {
                        self.typeck(body)
                            .opaque_hidden
                            .iter()
                            .find(|(key, _)| *key == (owner, index))
                            .map(|&(_, ty)| ty)
                    })
                    .unwrap_or(Ty::ERROR);
            }
            _ => None,
        };
        let Some(body) = body else { return Ty::ERROR };
        self.typeck(body)
            .opaque_hidden
            .iter()
            .find(|(key, _)| *key == (owner, index))
            .map_or(Ty::ERROR, |&(_, t)| t)
    }

    /// Is an associated type `Sized` by its declaration (no `?Sized` or weaker bound)?
    pub fn assoc_ty_is_sized(&self, def: DefId) -> bool {
        match self.hir.get_item(def).map(|i| &i.kind) {
            Some(hir::ItemKind::TyAlias { bounds, .. }) => !self.relaxes_sized(bounds),
            _ => true,
        }
    }

    pub fn is_lang(&self, res: Res, name: &str) -> bool {
        match (res, self.lang_item(name)) {
            (Res::Def(_, d), Some(l)) => d == l,
            _ => false,
        }
    }

    /// The bounds of an associated type, about `<Self as Trait>::Assoc` (`type Item: Clone`).
    pub fn item_bounds(&self, def: DefId) -> Arc<Vec<Predicate>> {
        if let Some(p) = self.q.item_bounds[def.0 as usize].get() {
            return p.clone();
        }
        let preds = self.guarded(
            Q_ITEM_BOUNDS,
            def,
            || Arc::new(Vec::new()),
            || {
                let mut out = Vec::new();
                if let Some(item) = self.hir.get_item(def)
                    && let hir::ItemKind::TyAlias { bounds, .. } = &item.kind
                {
                    let alias = AliasTy {
                        def,
                        args: self.identity_args(def),
                        index: 0,
                    };
                    let self_ty = Ty::new(TyKind::Alias(AliasKind::Projection, alias));
                    TyLowerer::new(self, def).lower_bounds(self_ty, bounds, &mut out);
                }
                Arc::new(out)
            },
        );
        let _ = self.q.item_bounds[def.0 as usize].set(preds.clone());
        self.q.item_bounds[def.0 as usize].get().unwrap().clone()
    }

    /// The type of an item: what a path to it has (before substitution).
    pub fn type_of(&self, def: DefId) -> Ty {
        if let Some(&t) = self.q.type_of[def.0 as usize].get() {
            return t;
        }
        let t = self.guarded(
            Q_TYPE_OF,
            def,
            || {
                self.emit(Diag_cycle(
                    self.hir.span(def),
                    format!(
                        "cycle detected when computing the type of `{}`",
                        self.def_path(def)
                    ),
                ));
                Ty::ERROR
            },
            || self.compute_type_of(def),
        );
        let _ = self.q.type_of[def.0 as usize].set(t);
        *self.q.type_of[def.0 as usize].get().unwrap()
    }

    fn compute_type_of(&self, def: DefId) -> Ty {
        let kind = self.hir.def_kind(def);
        match kind {
            DefKind::Struct | DefKind::Enum | DefKind::Union => {
                return Ty::adt(def, self.identity_args(def));
            }
            DefKind::Variant => {
                let parent = self.hir.parent(def).unwrap();
                return Ty::adt(parent, self.identity_args(parent));
            }
            DefKind::Fn | DefKind::AssocFn => return Ty::fn_def(def, self.identity_args(def)),
            DefKind::ForeignTy => return Ty::new(TyKind::Foreign(def)),
            _ => {}
        }
        let Some(item) = self.hir.get_item(def) else {
            return Ty::ERROR;
        };
        let lowerer = TyLowerer::new(self, def);
        match &item.kind {
            hir::ItemKind::Const { ty, .. } | hir::ItemKind::Static { ty, .. } => lowerer.lower(ty),
            hir::ItemKind::GlobalAsm(_) => Ty::UNIT,
            hir::ItemKind::TyAlias { ty: Some(ty), .. } => lowerer.lower(ty),
            hir::ItemKind::TyAlias { ty: None, .. } => {
                // An associated type without a value (in a trait): the projection itself.
                let alias = AliasTy {
                    def,
                    args: self.identity_args(def),
                    index: 0,
                };
                Ty::new(TyKind::Alias(AliasKind::Projection, alias))
            }
            hir::ItemKind::Impl(imp) => lowerer.lower(&imp.self_ty),
            _ => Ty::ERROR,
        }
    }

    /// The signature of a function, or of a tuple struct's or variant's constructor.
    pub fn fn_sig(&self, def: DefId) -> FnSig {
        if let Some(&s) = self.q.fn_sig[def.0 as usize].get() {
            return s;
        }
        let sig = self.guarded(
            Q_SIG,
            def,
            || FnSig::new(&[], Ty::ERROR, false, false, Abi::Rust),
            || self.compute_fn_sig(def),
        );
        let _ = self.q.fn_sig[def.0 as usize].set(sig);
        *self.q.fn_sig[def.0 as usize].get().unwrap()
    }

    fn compute_fn_sig(&self, def: DefId) -> FnSig {
        match self.hir.def_kind(def) {
            DefKind::Struct | DefKind::Variant => {
                let adt_def = if self.hir.def_kind(def) == DefKind::Variant {
                    self.hir.parent(def).unwrap()
                } else {
                    def
                };
                let adt = self.adt_def(adt_def);
                let v = adt
                    .variants
                    .iter()
                    .find(|v| v.def == def)
                    .unwrap_or(&adt.variants[0]);
                let inputs: Vec<Ty> = v.fields.iter().map(|f| f.ty).collect();
                return FnSig::new(
                    &inputs,
                    Ty::adt(adt_def, self.identity_args(adt_def)),
                    false,
                    false,
                    Abi::Rust,
                );
            }
            _ => {}
        }
        let Some(item) = self.hir.get_item(def) else {
            return FnSig::new(&[], Ty::ERROR, false, false, Abi::Rust);
        };
        let hir::ItemKind::Fn(f) = &item.kind else {
            return FnSig::new(&[], Ty::ERROR, false, false, Abi::Rust);
        };
        let lowerer = TyLowerer::new(self, def);
        let inputs: Vec<Ty> = f.sig.inputs.iter().map(|t| lowerer.lower(t)).collect();
        let output = f.sig.output.as_ref().map_or(Ty::UNIT, |t| lowerer.lower(t));
        let output = if !f.sig.is_async {
            output
        } else if self.assoc_container(def).is_some_and(|c| self.is_trait(c)) {
            // Each implementation has a future of its own.
            Ty::new(TyKind::Alias(
                AliasKind::Opaque,
                AliasTy {
                    def,
                    args: self.identity_args(def),
                    index: ASYNC_FUTURE,
                },
            ))
        } else {
            self.async_future(def, &inputs, output)
        };
        let abi = if item.attrs.rustc_intrinsic {
            Abi::RustIntrinsic
        } else {
            Abi::from(f.sig.abi)
        };
        FnSig::new(&inputs, output, f.sig.c_variadic, f.sig.safety_unsafe, abi)
    }

    /// The future of an `async fn` with a body of its own.
    fn async_future(&self, def: DefId, inputs: &[Ty], output: Ty) -> Ty {
        let body = match self.hir.get_item(def).map(|item| &item.kind) {
            Some(hir::ItemKind::Fn(f)) => f.body,
            _ => None,
        };
        let mut args = self.identity_args(def).as_slice().to_vec();
        let sig = FnSig::new(&[], output, false, false, Abi::Rust);
        args.push(GenericArg::Ty(Ty::I32));
        args.push(GenericArg::Ty(Ty::fn_ptr(sig)));
        args.push(GenericArg::Ty(Ty::tuple(inputs)));
        Ty::new(TyKind::Coroutine(
            crate::ty::ClosureRef {
                owner: def,
                body: body.map_or(u32::MAX, |body| body.0),
                index: u32::MAX,
                by_move: false,
            },
            Args::new(&args),
        ))
    }

    /// What a function returns, seen from its own body: for a trait's `async fn`, the future of
    /// the default body.
    pub fn own_output(&self, def: DefId) -> Ty {
        let sig = self.fn_sig(def);
        match *sig.output().kind() {
            TyKind::Alias(AliasKind::Opaque, alias) if alias.index == ASYNC_FUTURE => {
                self.async_future(alias.def, sig.inputs(), self.async_output(alias.def))
            }
            _ => sig.output(),
        }
    }

    /// The type an `async fn` declares to return.
    fn async_output(&self, def: DefId) -> Ty {
        match self.hir.get_item(def).map(|item| &item.kind) {
            Some(hir::ItemKind::Fn(f)) => {
                let lowerer = TyLowerer::new(self, def);
                (f.sig.output.as_ref()).map_or(Ty::UNIT, |t| lowerer.lower(t))
            }
            _ => Ty::ERROR,
        }
    }

    /// A struct's, enum's or union's definition.
    pub fn adt_def(&self, def: DefId) -> Arc<AdtDef> {
        if let Some(a) = self.q.adt[def.0 as usize].get() {
            return a.clone();
        }
        let adt = self.guarded(
            Q_ADT,
            def,
            || Arc::new(empty_adt(def)),
            || Arc::new(self.compute_adt_def(def)),
        );
        let _ = self.q.adt[def.0 as usize].set(adt);
        self.q.adt[def.0 as usize].get().unwrap().clone()
    }

    fn compute_adt_def(&self, def: DefId) -> AdtDef {
        let Some(item) = self.hir.get_item(def) else {
            return empty_adt(def);
        };
        let lowerer = TyLowerer::new(self, def);
        let lower_fields = |data: &hir::VariantData| -> Vec<FieldDef> {
            data.fields
                .iter()
                .map(|f| FieldDef {
                    name: f.name,
                    ty: lowerer.lower(&f.ty),
                    vis: f.vis,
                    span: f.span,
                    default: f.default,
                })
                .collect()
        };
        let (kind, variants) = match &item.kind {
            hir::ItemKind::Struct { data, .. } => (
                AdtKind::Struct,
                vec![VariantDef {
                    def,
                    name: item.name,
                    fields: lower_fields(data),
                    shape: data.kind,
                    discr_body: None,
                }],
            ),
            hir::ItemKind::Union { data, .. } => (
                AdtKind::Union,
                vec![VariantDef {
                    def,
                    name: item.name,
                    fields: lower_fields(data),
                    shape: data.kind,
                    discr_body: None,
                }],
            ),
            hir::ItemKind::Enum { variants, .. } => (
                AdtKind::Enum,
                variants
                    .iter()
                    .map(|v| VariantDef {
                        def: v.def,
                        name: v.name,
                        fields: lower_fields(&v.data),
                        shape: v.data.kind,
                        discr_body: v.discr,
                    })
                    .collect(),
            ),
            _ => return empty_adt(def),
        };
        AdtDef {
            def,
            kind,
            variants,
            repr: item.attrs.repr.clone(),
            is_box: self.lang_item("owned_box") == Some(def),
            is_phantom_data: self.lang_item("phantom_data") == Some(def),
            is_manually_drop: self.lang_item("manually_drop") == Some(def),
            non_exhaustive: item.attrs.non_exhaustive,
        }
    }

    /// The trait an impl implements, with the impl's self type as `Self`.
    pub fn impl_trait_ref(&self, def: DefId) -> Option<TraitRef> {
        let cached = &self.q.impl_trait_ref[def.0 as usize];
        if let Some(&known) = cached.get() {
            return known;
        }
        let on_cycle = || {
            let message = format!(
                "cycle detected when computing trait implemented by `{}`",
                self.def_path(def)
            );
            self.emit(Diag_cycle(self.hir.span(def), message));
            None
        };
        let found = self.guarded(Q_IMPL_TRAIT, def, on_cycle, || {
            let item = self.hir.get_item(def)?;
            let hir::ItemKind::Impl(imp) = &item.kind else {
                return None;
            };
            let t = imp.of_trait.as_ref()?;
            let self_ty = self.type_of(def);
            let lowerer = TyLowerer::new(self, def);
            let mut projections = Vec::new();
            lowerer.lower_trait_ref(&t.path, self_ty, &mut projections)
        });
        *cached.get_or_init(|| found)
    }

    /// An associated item of a trait or impl, by name; `value`: functions and consts (or
    /// types).
    pub fn assoc_item(&self, container: DefId, name: Symbol, value: bool) -> Option<DefId> {
        let map = self.q.assoc_by_name[container.0 as usize].get_or_init(|| {
            let _query = crate::QueryScope::enter();
            let mut m = FxHashMap::default();
            if let Some(item) = self.hir.get_item(container) {
                let items = match &item.kind {
                    hir::ItemKind::Trait(t) => &t.items,
                    hir::ItemKind::Impl(i) => &i.items,
                    _ => return Arc::new(m),
                };
                for &d in items {
                    let is_value =
                        matches!(self.hir.def_kind(d), DefKind::AssocFn | DefKind::AssocConst);
                    m.insert((self.hir.name(d), is_value), d);
                }
            }
            Arc::new(m)
        });
        map.get(&(name, value)).copied()
    }

    /// The items of a trait or impl.
    pub fn assoc_items(&self, container: DefId) -> &'h [DefId] {
        match self.hir.get_item(container).map(|i| &i.kind) {
            Some(hir::ItemKind::Trait(t)) => &t.items,
            Some(hir::ItemKind::Impl(i)) => &i.items,
            _ => &[],
        }
    }

    /// The trait or impl an associated item belongs to.
    pub fn assoc_container(&self, def: DefId) -> Option<DefId> {
        let p = self.hir.parent(def)?;
        matches!(self.hir.def_kind(p), DefKind::Trait | DefKind::Impl { .. }).then_some(p)
    }

    /// Impls of a trait, indexed by their self type's simplified shape.
    pub fn trait_impl_table(&self, trait_: DefId) -> Option<&TraitImpls> {
        let map = self.q.trait_impls.get_or_init(|| {
            let _query = crate::QueryScope::enter();
            let mut index = FxHashMap::default();
            index_trait_impls(&mut index, self.hir, &self.hir.impls);
            index
        });
        map.get(&trait_)
    }

    /// All impls of a trait.
    pub fn trait_impls(&self, trait_: DefId) -> &[DefId] {
        self.trait_impl_table(trait_).map_or(&[], |t| &t.all)
    }

    /// Whether some impl of a trait is for an ADT, whatever its arguments, or for any type.
    pub fn may_implement(&self, trait_: DefId, adt: DefId) -> bool {
        self.trait_impl_table(trait_).is_none_or(|table| {
            let shape = SimplifiedType::Adt(adt);
            table.non_blanket.contains_key(&shape) || !table.blanket.is_empty()
        })
    }

    /// Structural drop analysis only needs to know whether an ADT declares a
    /// destructor. Use the impl index rather than scanning every destructor in
    /// the dependency graph for each concrete instantiation. Unindexed headers
    /// (including aliases) still go through type lowering.
    pub fn has_drop_impl(&self, adt: DefId) -> bool {
        let Some(drop) = self.common_lang.drop else {
            return false;
        };
        let Some(table) = self.trait_impl_table(drop) else {
            return false;
        };
        let shape = SimplifiedType::Adt(adt);
        table.non_blanket.contains_key(&shape)
            || table
                .blanket
                .iter()
                .any(|&implementation| simplify(self.type_of(implementation)) == Some(shape))
    }

    /// Iterates only over impls of `trait_` that can match `self_ty`.
    pub fn for_each_relevant_impl(&self, trait_: DefId, self_ty: Ty, mut f: impl FnMut(DefId)) {
        if let Some(table) = self.trait_impl_table(trait_) {
            if let Some(st) = simplify(self_ty) {
                if let Some(impls) = table.non_blanket.get(&st) {
                    for &imp in impls {
                        f(imp);
                    }
                }
                for &imp in &table.blanket {
                    f(imp);
                }
            } else if matches!(self_ty.kind(), TyKind::Param(..)) {
                self.for_each_blanket_impl(trait_, f);
            } else {
                for &imp in &table.all {
                    f(imp);
                }
            }
        }
    }

    /// The impls of a trait that can be for a rigid type: a parameter, or a projection that
    /// can't be normalized. Unlike an inference variable neither becomes a `Vec<_>`, `&_` or
    /// tuple.
    pub fn for_each_blanket_impl(&self, trait_: DefId, f: impl FnMut(DefId)) {
        if let Some(table) = self.trait_impl_table(trait_) {
            table.blanket.iter().copied().for_each(f);
        }
    }

    /// Does impl `a` specialize impl `b`: same trait, `a`'s header an instance of `b`'s, and
    /// `a`'s where-clauses implying `b`'s (`impl<I: FusedIterator> X for Fuse<I>` over
    /// `impl<I: Iterator> X for Fuse<I>`)?
    pub fn impl_specializes(&self, a: DefId, b: DefId) -> bool {
        if a == b {
            return false;
        }
        if let Some(&r) = self.q.specializes.lock().unwrap().get(&(a, b)) {
            return r;
        }
        // An in-progress proof is thread-local, not a cached negative answer.
        // Parallel lazy MIR construction can ask for the same relationship:
        // publishing a provisional `false` lets another worker pick a different
        // impl or report an ambiguous call. Independent workers may duplicate a
        // proof, but only complete, cycle-independent answers are shared.
        thread_local! {
            static ACTIVE_SPECIALIZATIONS: std::cell::RefCell<(Vec<(usize, DefId, DefId)>, u64)> =
                const { std::cell::RefCell::new((Vec::new(), 0)) };
        }
        let key = (self as *const Self as usize, a, b);
        let generation = ACTIVE_SPECIALIZATIONS.with(|active| {
            let mut active = active.borrow_mut();
            if active.0.contains(&key) {
                active.1 = active.1.wrapping_add(1);
                None
            } else {
                let generation = active.1;
                active.0.push(key);
                Some(generation)
            }
        });
        let Some(generation) = generation else {
            return false;
        };
        let r = (|| {
            let (ta, tb) = (self.impl_trait_ref(a)?, self.impl_trait_ref(b)?);
            if ta.def != tb.def {
                return Some(false);
            }
            let env = crate::traits::ParamEnv::for_item(self, a);
            let infcx = crate::infer::InferCtxt::new(self);
            let solver = crate::traits::Solver::new(self, &infcx, &env, &crate::traits::NoClosures);
            let b_args = solver.fresh_args(b);
            if infcx.unify_args(ta.args, tb.subst(b_args).args).is_err() {
                return Some(false);
            }
            let predicates: Vec<_> = self
                .predicates_of(b)
                .iter()
                .map(|p| p.subst(b_args))
                .collect();
            // Parameters absent from the impl header can be fixed by a later
            // associated-type equality (I::Item = T). Propagate those equalities
            // before proving earlier bounds such as Collection: Extend<T>.
            solver.solve_now(predicates.clone());
            Some(
                predicates
                    .into_iter()
                    .all(|p| solver.evaluate(p) == crate::traits::Eval::Holds),
            )
        })()
        .unwrap_or(false);
        let independent = ACTIVE_SPECIALIZATIONS.with(|active| {
            let mut active = active.borrow_mut();
            let popped = active.0.pop();
            debug_assert_eq!(popped, Some(key));
            active.1 == generation
        });
        if independent {
            self.q.specializes.lock().unwrap().insert((a, b), r);
        }
        r
    }

    /// Inherent impls with a member of this name and a matching receiver shape.
    pub fn inherent_impls(
        &self,
        shape: SimplifiedType,
        name: Symbol,
    ) -> impl Iterator<Item = DefId> + '_ {
        self.inherent_impls_in_namespace(shape, name, true)
    }

    pub(crate) fn inherent_impls_in_namespace(
        &self,
        shape: SimplifiedType,
        name: Symbol,
        value: bool,
    ) -> impl Iterator<Item = DefId> + '_ {
        let index = self.q.inherent_impls.get_or_init(|| {
            let _query = crate::QueryScope::enter();
            let mut index = InherentImpls::default();
            index.add(self.hir, &self.hir.impls);
            index
        });
        index
            .by_shape
            .get(&shape)
            .into_iter()
            .flatten()
            .copied()
            .filter(move |&implementation| self.assoc_item(implementation, name, value).is_some())
            .chain(
                index
                    .unresolved
                    .iter()
                    .copied()
                    .filter(move |&implementation| {
                        self.assoc_item(implementation, name, value).is_some()
                            && simplify(self.type_of(implementation)) == Some(shape)
                    }),
            )
    }

    pub fn is_trait(&self, def: DefId) -> bool {
        self.hir.def_kind(def) == DefKind::Trait
    }

    pub fn is_auto_trait(&self, def: DefId) -> bool {
        matches!(self.hir.get_item(def).map(|i| &i.kind), Some(hir::ItemKind::Trait(t)) if t.is_auto)
    }

    /// Is `def` (a `Fn`/`FnMut`/`FnOnce` lang item) one of the closure traits?
    pub fn fn_trait_kind(&self, def: DefId) -> Option<ClosureKind> {
        if Some(def) == self.lang_item("fn") {
            Some(ClosureKind::Fn)
        } else if Some(def) == self.lang_item("fn_mut") {
            Some(ClosureKind::FnMut)
        } else if Some(def) == self.lang_item("fn_once") {
            Some(ClosureKind::FnOnce)
        } else {
            None
        }
    }

    /// The same for `AsyncFn`/`AsyncFnMut`/`AsyncFnOnce`.
    pub fn async_fn_trait_kind(&self, def: DefId) -> Option<ClosureKind> {
        if Some(def) == self.lang_item("async_fn") {
            Some(ClosureKind::Fn)
        } else if Some(def) == self.lang_item("async_fn_mut") {
            Some(ClosureKind::FnMut)
        } else if Some(def) == self.lang_item("async_fn_once") {
            Some(ClosureKind::FnOnce)
        } else {
            None
        }
    }
}

/// How a closure may be called.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub enum ClosureKind {
    Fn,
    FnMut,
    FnOnce,
}

fn empty_adt(def: DefId) -> AdtDef {
    AdtDef {
        def,
        kind: AdtKind::Struct,
        variants: Vec::new(),
        repr: hir::Repr::default(),
        is_box: false,
        is_phantom_data: false,
        is_manually_drop: false,
        non_exhaustive: false,
    }
}

#[allow(non_snake_case)]
fn Diag_cycle(span: Span, msg: String) -> urc_span::Diag {
    urc_span::Diag::error(msg).code("E0391").span(span, "")
}
