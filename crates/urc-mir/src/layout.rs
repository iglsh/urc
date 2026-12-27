//! Memory layout of types: size, alignment, field offsets, enum tags, and how values are
//! passed (in one register, two, or memory).
//!
//! Fields and tags go where rustc puts them (see [`shape`]).

mod shape;

use shape::{Calculator, Kind};
use std::cell::RefCell;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, RwLock};
use urc_hir::Repr;
use urc_hir::{DefId, FloatTy, IntTy, UintTy};
use urc_span::FxHashMap;
use urc_ty::collect::AdtDef;
use urc_ty::{Args, Const, ConstKind, ExistentialPredicate, Ty, TyCtxt, TyKind};

const RECENT_LAYOUTS: usize = 1024;
/// Works out something about a type that depends on the types in it, unless that would never end.
fn nested<T>(
    types: &'static std::thread::LocalKey<RefCell<Vec<Ty>>>,
    ty: Ty,
    compute: impl FnOnce() -> T,
) -> Option<T> {
    let endless = types.with_borrow(|types| types.contains(&ty) || types.len() >= MOST_NESTED);
    if endless {
        return None;
    }
    types.with_borrow_mut(|types| types.push(ty));
    let result = compute();
    types.with_borrow_mut(|types| types.pop());
    Some(result)
}

/// How many types deep the layout or cleanup of a type can depend on others.
const MOST_NESTED: usize = 512;

thread_local! {
    /// The types whose layouts are being computed, each for the one before.
    static COMPUTING: RefCell<Vec<Ty>> = const { RefCell::new(Vec::new()) };
    /// The types that are being checked for something to drop.
    static DROPPING: RefCell<Vec<Ty>> = const { RefCell::new(Vec::new()) };
    // Codegen asks for the same scalar and aggregate layouts on every load,
    // store and projection. Keep these reads off the shared RwLock. Context
    // identities must not be addresses: stack addresses are reused between
    // targets and between binaries in a shared compilation.
    static LAYOUTS: std::cell::RefCell<[Option<(u64, Ty, Arc<Layout>)>; RECENT_LAYOUTS]> = const {
        std::cell::RefCell::new([const { None }; RECENT_LAYOUTS])
    };
}

thread_local! {
    static ACTIVE_LENGTHS: std::cell::RefCell<urc_span::FxHashSet<(usize, Const)>> = const { std::cell::RefCell::new(urc_span::FxHashSet::with_hasher(urc_span::FxBuildHasher)) };
}
struct LengthGuard((usize, Const));
impl Drop for LengthGuard {
    fn drop(&mut self) {
        ACTIVE_LENGTHS.with(|active| {
            active.borrow_mut().remove(&self.0);
        });
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Integer {
    I8,
    I16,
    I32,
    I64,
    I128,
}

impl Integer {
    pub fn size(self) -> u64 {
        match self {
            Integer::I8 => 1,
            Integer::I16 => 2,
            Integer::I32 => 4,
            Integer::I64 => 8,
            Integer::I128 => 16,
        }
    }

    pub fn fitting(min: i128, max: i128, signed: bool) -> Integer {
        for i in [Integer::I8, Integer::I16, Integer::I32, Integer::I64] {
            let bits = i.size() * 8;
            let (lo, hi) = if signed {
                (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
            } else {
                (0, (1i128 << bits) - 1)
            };
            if min >= lo && max <= hi {
                return i;
            }
        }
        Integer::I128
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Primitive {
    Int(Integer, bool),
    F16,
    F32,
    F64,
    F128,
    Pointer,
}

impl Primitive {
    pub fn size(self, ptr: u64) -> u64 {
        match self {
            Primitive::Int(i, _) => i.size(),
            Primitive::F16 => 2,
            Primitive::F32 => 4,
            Primitive::F64 => 8,
            Primitive::F128 => 16,
            Primitive::Pointer => ptr,
        }
    }

    pub fn align(self, ptr: u64) -> u64 {
        self.size(ptr).min(16)
    }

    pub fn is_float(self) -> bool {
        matches!(
            self,
            Primitive::F16 | Primitive::F32 | Primitive::F64 | Primitive::F128
        )
    }
}

/// A scalar and the values it may hold (`start..=end`, wrapping): invalid values are
/// niches enums can use.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Scalar {
    pub prim: Primitive,
    pub start: u128,
    pub end: u128,
}

impl Scalar {
    pub fn full(prim: Primitive, ptr: u64) -> Scalar {
        let bits = prim.size(ptr) * 8;
        let end = if bits >= 128 {
            u128::MAX
        } else {
            (1u128 << bits) - 1
        };
        Scalar {
            prim,
            start: 0,
            end,
        }
    }

    fn mask(&self, ptr: u64) -> u128 {
        let bits = self.prim.size(ptr) * 8;
        if bits >= 128 {
            u128::MAX
        } else {
            (1u128 << bits) - 1
        }
    }

    /// How many invalid values this scalar has.
    pub fn niche_count(&self, ptr: u64) -> u128 {
        let mask = self.mask(ptr);
        let valid = self.end.wrapping_sub(self.start) & mask;
        mask - valid
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abi {
    Uninhabited,
    Scalar(Scalar),
    ScalarPair(Scalar, Scalar),
    Aggregate { sized: bool },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FieldsShape {
    Primitive,
    Union(usize),
    Array { stride: u64, count: u64 },
    Arbitrary { offsets: Vec<u64> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TagEncoding {
    /// The tag is the discriminant.
    Direct,
    /// Variants other than `untagged` are encoded in invalid values of a field:
    /// variant `v` is `niche_start + (v - variants_start)`.
    Niche {
        untagged: u32,
        variants_start: u32,
        variants_end: u32,
        niche_start: u128,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Variants {
    Single {
        index: u32,
    },
    Multiple {
        tag: Scalar,
        encoding: TagEncoding,
        tag_offset: u64,
        variants: Vec<Arc<Layout>>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
    pub abi: Abi,
    pub fields: FieldsShape,
    pub variants: Variants,
    /// The largest niche anywhere in this layout: its offset and scalar.
    pub niche: Option<(u64, Scalar)>,
}

impl Layout {
    pub fn is_zst(&self) -> bool {
        self.size == 0 && matches!(self.abi, Abi::Aggregate { sized: true } | Abi::Uninhabited)
    }

    /// Where a scalar pair's second scalar is. Not always field 1: the pair may come from
    /// a single field (a wrapper struct, a closure capturing one pair) or a niche variant.
    pub fn pair_b_offset(&self, ptr: u64) -> u64 {
        match self.abi {
            Abi::ScalarPair(a, b) => a.prim.size(ptr).next_multiple_of(b.prim.align(ptr)),
            _ => self.field_offset(1),
        }
    }

    pub fn field_offset(&self, i: usize) -> u64 {
        match &self.fields {
            FieldsShape::Primitive | FieldsShape::Union(_) => 0,
            FieldsShape::Array { stride, .. } => stride * i as u64,
            FieldsShape::Arbitrary { offsets } => offsets.get(i).copied().unwrap_or(0),
        }
    }

    fn scalar(s: Scalar, ptr: u64) -> Layout {
        let size = s.prim.size(ptr);
        let niche = (s.niche_count(ptr) > 0).then_some((0, s));
        Layout {
            size,
            align: s.prim.align(ptr),
            abi: Abi::Scalar(s),
            fields: FieldsShape::Primitive,
            variants: Variants::Single { index: 0 },
            niche,
        }
    }

    fn uninhabited() -> Layout {
        Layout {
            size: 0,
            align: 1,
            abi: Abi::Uninhabited,
            fields: FieldsShape::Arbitrary {
                offsets: Vec::new(),
            },
            variants: Variants::Single { index: 0 },
            niche: None,
        }
    }

    pub fn is_unsized(&self) -> bool {
        matches!(self.abi, Abi::Aggregate { sized: false })
    }
}

#[derive(Debug, Clone)]
pub enum LayoutError {
    /// It contains itself, or ever larger types.
    Endless(Ty),
    Unknown(Ty),
    SizeOverflow(Ty),
}

/// The answers of a [`LayoutCx`], for a crate that extends the one it was for.
#[derive(Default)]
pub struct LayoutCache {
    layouts: RwLock<FxHashMap<Ty, Arc<Layout>>>,
    drops: RwLock<FxHashMap<Ty, bool>>,
    const_lengths: RwLock<FxHashMap<Const, u64>>,
    unsized_tails: RwLock<FxHashMap<DefId, bool>>,
}

pub struct LayoutCx<'a, 'h> {
    pub tcx: &'a TyCtxt<'h>,
    identity: u64,
    cache: RwLock<FxHashMap<Ty, Arc<Layout>>>,
    pub ptr: u64,
    drop_cache: RwLock<FxHashMap<Ty, bool>>,
    const_lengths: RwLock<FxHashMap<Const, u64>>,
    /// Structs whose last field can be unsized.
    unsized_tails: RwLock<FxHashMap<DefId, bool>>,
    unsafe_cell: Option<DefId>,
    unsafe_pinned: Option<DefId>,
    opaque_coroutine_drop: bool,
    mcx: Option<&'a crate::mono::MonoCtxt<'a, 'h>>,
    coroutines: RwLock<FxHashMap<urc_ty::ClosureRef, Arc<crate::build::coroutine::CoroutineBody>>>,
}

fn align_to(x: u64, a: u64) -> u64 {
    (x + a - 1) / a * a
}

impl<'a, 'h> LayoutCx<'a, 'h> {
    pub fn new(tcx: &'a TyCtxt<'h>) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        LayoutCx {
            tcx,
            identity: NEXT.fetch_add(1, Ordering::Relaxed),
            cache: RwLock::new(FxHashMap::default()),
            ptr: tcx.pointer_width as u64 / 8,
            drop_cache: RwLock::new(FxHashMap::default()),
            const_lengths: RwLock::new(FxHashMap::default()),
            unsized_tails: RwLock::new(FxHashMap::default()),
            unsafe_cell: tcx.lang_item("unsafe_cell"),
            unsafe_pinned: tcx.lang_item("unsafe_pinned"),
            opaque_coroutine_drop: false,
            coroutines: RwLock::new(FxHashMap::default()),
            mcx: None,
        }
    }

    /// Frame construction must not recursively build other future frames just
    /// to conservatively retain possibly-owned values.
    pub(crate) fn for_frame_drop_analysis(tcx: &'a TyCtxt<'h>) -> Self {
        let mut cx = Self::new(tcx);
        cx.opaque_coroutine_drop = true;
        cx
    }

    pub fn with_mono(tcx: &'a TyCtxt<'h>, mcx: &'a crate::mono::MonoCtxt<'a, 'h>) -> Self {
        Self::resume(LayoutCache::default(), tcx, mcx)
    }

    pub fn resume(
        cache: LayoutCache,
        tcx: &'a TyCtxt<'h>,
        mcx: &'a crate::mono::MonoCtxt<'a, 'h>,
    ) -> Self {
        LayoutCx {
            cache: cache.layouts,
            drop_cache: cache.drops,
            const_lengths: cache.const_lengths,
            unsized_tails: cache.unsized_tails,
            mcx: Some(mcx),
            ..Self::new(tcx)
        }
    }

    pub fn into_cache(self) -> LayoutCache {
        LayoutCache {
            layouts: self.cache,
            drops: self.drop_cache,
            const_lengths: self.const_lengths,
            unsized_tails: self.unsized_tails,
        }
    }

    pub fn coroutine_body(
        &self,
        c: urc_ty::ClosureRef,
    ) -> Arc<crate::build::coroutine::CoroutineBody> {
        if let Some(mcx) = self.mcx {
            return mcx.coroutine_body(c);
        }
        if let Some(body) = self.coroutines.read().unwrap().get(&c) {
            return body.clone();
        }
        let body = Arc::new(crate::build::coroutine::build(
            self.tcx,
            c,
            self.tcx.overflow_checks,
        ));
        self.coroutines
            .write()
            .unwrap()
            .entry(c)
            .or_insert(body)
            .clone()
    }

    pub fn coroutine_fields(&self, c: urc_ty::ClosureRef, args: Args) -> Vec<Ty> {
        self.coroutine_body(c)
            .fields
            .iter()
            .map(|ty| crate::monomorphize(self.tcx, args, *ty))
            .collect()
    }

    /// Cached structural drop analysis, shared by code generation and async cleanup.
    pub fn needs_drop(&self, t: Ty) -> bool {
        if let Some(result) = self.drop_cache.read().unwrap().get(&t) {
            return *result;
        }
        // One that contains itself is an error once it's used.
        nested(&DROPPING, t, || self.needs_drop_uncached(t)).unwrap_or(true)
    }

    fn needs_drop_uncached(&self, t: Ty) -> bool {
        let result = match *t.kind() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Never
            | TyKind::RawPtr(..)
            | TyKind::Ref(..)
            | TyKind::FnDef(..)
            | TyKind::FnPtr(_)
            | TyKind::Str => false,
            TyKind::Tuple(ts) => ts.as_slice().iter().any(|&t| self.needs_drop(t)),
            TyKind::Array(e, len) => {
                self.needs_drop(e) && self.eval_len(len).is_none_or(|len| len != 0)
            }
            TyKind::Slice(e) => self.needs_drop(e),
            TyKind::Pat(..) => false,
            TyKind::Adt(d, args) => {
                if self.tcx.has_drop_impl(d) {
                    self.drop_cache.write().unwrap().insert(t, true);
                    return true;
                }
                let adt = self.tcx.adt_def(d);
                if adt.is_manually_drop || adt.is_union() {
                    self.drop_cache.write().unwrap().insert(t, false);
                    return false;
                }
                adt.variants.iter().any(|v| {
                    v.fields.iter().any(|f| {
                        self.needs_drop(crate::normalize_erasing(self.tcx, f.ty.subst(args)))
                    })
                })
            }
            TyKind::Closure(_, args) => urc_ty::traits::closure_upvars_from_args(args)
                .unwrap_or_default()
                .iter()
                .any(|&t| self.needs_drop(t)),
            TyKind::Coroutine(_, _) if self.opaque_coroutine_drop => true,
            TyKind::Coroutine(c, args) => self
                .coroutine_fields(c, args)
                .iter()
                .any(|&t| self.needs_drop(t)),
            _ => true,
        };
        self.drop_cache.write().unwrap().insert(t, result);
        result
    }

    pub fn layout_of(&self, ty: Ty) -> Result<Arc<Layout>, LayoutError> {
        use std::hash::BuildHasher;
        let slot = urc_span::FxBuildHasher.hash_one(ty) as usize % RECENT_LAYOUTS;
        if let Some(layout) = LAYOUTS.with(|cache| {
            cache.borrow()[slot]
                .as_ref()
                .and_then(|(identity, cached_ty, layout)| {
                    (*identity == self.identity && *cached_ty == ty).then(|| layout.clone())
                })
        }) {
            return Ok(layout);
        }
        let cached = self.cache.read().unwrap().get(&ty).cloned();
        let layout = match cached {
            Some(layout) => layout,
            None => {
                let layout = Arc::new(self.compute_once(ty)?);
                self.cache.write().unwrap().insert(ty, layout.clone());
                layout
            }
        };
        // Each worker owns the hot Arc counter. Sharing one scalar layout's
        // counter between all emitters still bounces its cache line even when
        // the lookup itself no longer takes a shared lock.
        let layout = Arc::new((*layout).clone());
        LAYOUTS.with(|cache| {
            cache.borrow_mut()[slot] = Some((self.identity, ty, layout.clone()));
        });
        Ok(layout)
    }

    /// The layout of a type that needs its own first isn't known.
    fn compute_once(&self, ty: Ty) -> Result<Layout, LayoutError> {
        nested(&COMPUTING, ty, || self.compute(ty)).unwrap_or(Err(LayoutError::Endless(ty)))
    }

    fn int(&self, i: Integer, signed: bool) -> Layout {
        Layout::scalar(Scalar::full(Primitive::Int(i, signed), self.ptr), self.ptr)
    }

    fn ptr_scalar(&self, non_null: bool) -> Scalar {
        let mut s = Scalar::full(Primitive::Pointer, self.ptr);
        if non_null {
            s.start = 1;
        }
        s
    }

    /// The metadata of a pointer to `pointee`: `None` for thin pointers.
    pub fn pointee_metadata(&self, pointee: Ty) -> Option<Scalar> {
        let mut tail = self.tcx.pointee_tail(pointee)?;
        // The last field can have the type that a projection stands for.
        for _ in 0..64 {
            if !matches!(tail.kind(), TyKind::Alias(..)) {
                break;
            }
            let known = crate::normalize_erasing(self.tcx, tail);
            if known == tail {
                break;
            }
            tail = self.tcx.pointee_tail(known)?;
        }
        match *tail.kind() {
            TyKind::Slice(_) | TyKind::Str => Some(Scalar::full(
                Primitive::Int(self.usize_int(), false),
                self.ptr,
            )),
            TyKind::Dynamic(_) => Some(self.ptr_scalar(true)),
            _ => None,
        }
    }

    fn usize_int(&self) -> Integer {
        if self.ptr == 8 {
            Integer::I64
        } else {
            Integer::I32
        }
    }

    fn pointer_layout(&self, pointee: Ty, non_null: bool) -> Layout {
        let data = self.ptr_scalar(non_null);
        match self.pointee_metadata(pointee) {
            None => Layout::scalar(data, self.ptr),
            Some(meta) => {
                let size = self.ptr * 2;
                Layout {
                    size,
                    align: self.ptr,
                    abi: Abi::ScalarPair(data, meta),
                    fields: FieldsShape::Arbitrary {
                        offsets: vec![0, self.ptr],
                    },
                    variants: Variants::Single { index: 0 },
                    niche: non_null.then_some((0, data)),
                }
            }
        }
    }

    fn compute(&self, ty: Ty) -> Result<Layout, LayoutError> {
        let ptr = self.ptr;
        Ok(match *ty.kind() {
            TyKind::Bool => Layout::scalar(
                Scalar {
                    prim: Primitive::Int(Integer::I8, false),
                    start: 0,
                    end: 1,
                },
                ptr,
            ),
            TyKind::Char => Layout::scalar(
                Scalar {
                    prim: Primitive::Int(Integer::I32, false),
                    start: 0,
                    end: 0x10FFFF,
                },
                ptr,
            ),
            TyKind::Int(i) => self.int(int_of(i, self.usize_int()), true),
            TyKind::Uint(u) => self.int(uint_of(u, self.usize_int()), false),
            TyKind::Float(f) => {
                let p = match f {
                    FloatTy::F16 => Primitive::F16,
                    FloatTy::F32 => Primitive::F32,
                    FloatTy::F64 => Primitive::F64,
                    FloatTy::F128 => Primitive::F128,
                };
                Layout::scalar(Scalar::full(p, ptr), ptr)
            }
            TyKind::Never => Layout::uninhabited(),
            // The base type with fewer valid values in its (first) scalar: niches.
            TyKind::Pat(base, r) => {
                let mut l = (*self.layout_of(base)?).clone();
                let restrict = |s: Scalar| Scalar {
                    start: r.start,
                    end: r.end,
                    ..s
                };
                l.abi = match l.abi {
                    Abi::Scalar(s) => Abi::Scalar(restrict(s)),
                    Abi::ScalarPair(a, b) => Abi::ScalarPair(restrict(a), b),
                    other => other,
                };
                if let Abi::Scalar(s) | Abi::ScalarPair(s, _) = l.abi {
                    l.niche = (s.niche_count(ptr) > 0).then_some((0, s));
                }
                l
            }
            TyKind::Ref(inner, _) => self.pointer_layout(inner, true),
            TyKind::RawPtr(inner, _) => self.pointer_layout(inner, false),
            TyKind::FnPtr(_) => Layout::scalar(self.ptr_scalar(true), ptr),
            TyKind::FnDef(..) => self
                .aggregate(&[], &Repr::default(), Kind::AlwaysSized)
                .unwrap(),
            TyKind::Str => self.unsized_array(Ty::U8)?,
            TyKind::Slice(e) => self.unsized_array(e)?,
            TyKind::Dynamic(_) | TyKind::Foreign(_) => Layout {
                size: 0,
                align: 1,
                abi: Abi::Aggregate { sized: false },
                fields: FieldsShape::Arbitrary {
                    offsets: Vec::new(),
                },
                variants: Variants::Single { index: 0 },
                niche: None,
            },
            TyKind::Array(e, len) => {
                let el = self.layout_of(e)?;
                let n = self.eval_len(len).ok_or(LayoutError::Unknown(ty))?;
                let stride = align_to(el.size, el.align);
                let size = stride.checked_mul(n).ok_or(LayoutError::SizeOverflow(ty))?;
                let abi = if n == 0 {
                    Abi::Aggregate { sized: true }
                } else if matches!(el.abi, Abi::Uninhabited) {
                    Abi::Uninhabited
                } else {
                    Abi::Aggregate { sized: true }
                };
                Layout {
                    size,
                    align: el.align,
                    abi,
                    fields: FieldsShape::Array { stride, count: n },
                    variants: Variants::Single { index: 0 },
                    niche: if n > 0 { el.niche } else { None },
                }
            }
            TyKind::Tuple(ts) => {
                let fields: Vec<Arc<Layout>> = ts
                    .as_slice()
                    .iter()
                    .map(|&t| self.layout_of(t))
                    .collect::<Result<_, _>>()?;
                self.aggregate(&fields, &Repr::default(), Kind::MaybeUnsized)
                    .ok_or(LayoutError::SizeOverflow(ty))?
            }
            TyKind::Coroutine(c, args) => {
                let fields = self
                    .coroutine_fields(c, args)
                    .iter()
                    .map(|ty| self.layout_of(*ty))
                    .collect::<Result<Vec<_>, _>>()?;
                let body = self.coroutine_body(c);
                let mut layout = self
                    .frame(&fields, body.captures + 1, &body.conflicts)
                    .ok_or(LayoutError::SizeOverflow(ty))?;
                // Suspension slots are MaybeUninit storage. A never-typed
                // temporary on an unreachable loop edge does not make the
                // future uninhabited, and inactive slots supply no niches.
                layout.abi = Abi::Aggregate { sized: true };
                layout.niche = None;
                layout
            }
            TyKind::Closure(_, args) => {
                let upvars = urc_ty::traits::closure_upvars_from_args(args).unwrap_or_default();
                let fields: Vec<Arc<Layout>> = upvars
                    .iter()
                    .map(|&t| self.layout_of(t))
                    .collect::<Result<_, _>>()?;
                self.aggregate(&fields, &Repr::default(), Kind::AlwaysSized)
                    .ok_or(LayoutError::SizeOverflow(ty))?
            }
            TyKind::Adt(d, args) => self.adt_layout(ty, d, args)?,
            TyKind::Param(..) | TyKind::Infer(_) | TyKind::Alias(..) | TyKind::Error => {
                return Err(LayoutError::Unknown(ty));
            }
        })
    }

    pub fn eval_len(&self, c: Const) -> Option<u64> {
        if let ConstKind::Value(value) = c.kind() {
            return u64::try_from(value).ok();
        }
        if let Some(value) = self.const_lengths.read().unwrap().get(&c) {
            return Some(*value);
        }
        let key = (self as *const Self as usize, c);
        if !ACTIVE_LENGTHS.with(|active| active.borrow_mut().insert(key)) {
            return None;
        }
        let _guard = LengthGuard(key);
        let value = match c.kind() {
            ConstKind::Value(v) => Some(v as u64),
            ConstKind::Unevaluated { .. } => self.tcx_eval(c),
            _ => None,
        }?;
        self.const_lengths.write().unwrap().insert(c, value);
        Some(value)
    }

    fn tcx_eval(&self, c: Const) -> Option<u64> {
        if let ConstKind::Unevaluated { body, args, .. } = c.kind() {
            let r =
                self.tcx
                    .eval_const_body_with_layout(urc_hir::BodyId(body), c.ty(), args, &|ty| {
                        self.layout_of(ty)
                            .ok()
                            .map(|layout| (layout.size as u128, layout.align as u128))
                    });
            return r.try_to_usize();
        }
        None
    }

    fn unsized_array(&self, elem: Ty) -> Result<Layout, LayoutError> {
        let el = self.layout_of(elem)?;
        Ok(Layout {
            size: 0,
            align: el.align,
            abi: Abi::Aggregate { sized: false },
            fields: FieldsShape::Array {
                stride: align_to(el.size, el.align),
                count: 0,
            },
            variants: Variants::Single { index: 0 },
            niche: None,
        })
    }

    fn aggregate(&self, fields: &[Arc<Layout>], repr: &Repr, kind: Kind) -> Option<Layout> {
        Calculator { ptr: self.ptr }.univariant(fields, repr, kind)
    }

    /// The frame of a coroutine. Those of its fields from `first` on that don't conflict may
    /// share their place.
    fn frame(
        &self,
        fields: &[Arc<Layout>],
        first: usize,
        conflicts: &[Vec<bool>],
    ) -> Option<Layout> {
        let saved = first..(first + conflicts.len()).min(fields.len());
        let mut others = fields.to_vec();
        others.drain(saved.clone());
        let mut layout = self.aggregate(&others, &Repr::default(), Kind::AlwaysSized)?;
        let FieldsShape::Arbitrary { offsets } = &mut layout.fields else {
            return Some(layout);
        };
        let ends = offsets.iter().zip(&others);
        let start = ends.map(|(offset, field)| offset + field.size).max();
        let start = start.unwrap_or(0);
        let arrange = |order: &[usize]| -> Option<(u64, Vec<Option<u64>>)> {
            let mut places: Vec<Option<u64>> = vec![None; saved.len()];
            let mut end = start;
            for &i in order {
                let field = &fields[first + i];
                let mut taken: Vec<(u64, u64)> = (0..saved.len())
                    .filter(|&other| conflicts[i][other])
                    .filter_map(|other| Some((places[other]?, fields[first + other].size)))
                    .filter(|&(_, size)| size != 0)
                    .collect();
                taken.sort_unstable();
                let mut place = start.checked_next_multiple_of(field.align)?;
                for (offset, size) in taken {
                    if place.checked_add(field.size)? > offset {
                        place = place.max((offset + size).checked_next_multiple_of(field.align)?);
                    } else {
                        break;
                    }
                }
                places[i] = Some(place);
                end = end.max(place.checked_add(field.size)?);
            }
            Some((end, places))
        };
        // The large ones first, as small ones fit in what they leave, or those of a small
        // alignment first, as they fit behind the state.
        let mut order: Vec<usize> = (0..saved.len()).collect();
        order.sort_by_key(|&i| {
            let field = &fields[first + i];
            std::cmp::Reverse((field.align, field.size))
        });
        let large_first = arrange(&order)?;
        order.sort_by_key(|&i| {
            let field = &fields[first + i];
            (field.align, std::cmp::Reverse(field.size))
        });
        let (end, places) = std::cmp::min_by_key(large_first, arrange(&order)?, |(end, _)| *end);
        let aligns = fields[saved].iter().map(|field| field.align);
        layout.align = aligns.fold(layout.align, u64::max);
        offsets.splice(first..first, places.into_iter().flatten());
        layout.size = end.checked_next_multiple_of(layout.align)?;
        Some(layout)
    }

    /// Whether some value of this struct has an unsized last field.
    fn maybe_unsized(&self, adt: &AdtDef) -> bool {
        let Some(last) = adt.non_enum_variant().fields.last() else {
            return false;
        };
        if let Some(known) = self.unsized_tails.read().unwrap().get(&adt.def) {
            return *known;
        }
        let Some(sized) = self.tcx.lang_item("sized") else {
            return false;
        };
        let env = urc_ty::traits::ParamEnv::for_item(self.tcx, adt.def);
        let infcx = urc_ty::infer::InferCtxt::new(self.tcx);
        let solver =
            urc_ty::traits::Solver::new(self.tcx, &infcx, &env, &urc_ty::traits::NoClosures)
                .revealing();
        let goal = urc_ty::TraitRef::new(sized, Args::from_tys(&[last.ty]));
        let answer = solver.evaluate(urc_ty::Predicate::Trait(goal)) == urc_ty::traits::Eval::Fails;
        self.unsized_tails.write().unwrap().insert(adt.def, answer);
        answer
    }

    fn adt_layout(&self, ty: Ty, d: DefId, args: Args) -> Result<Layout, LayoutError> {
        let adt = self.tcx.adt_def(d);
        let repr = &adt.repr;
        let field_layouts = |v: usize| -> Result<Vec<Arc<Layout>>, LayoutError> {
            adt.variants[v]
                .fields
                .iter()
                .map(|f| self.layout_of(self.tcx_normalize(f.ty.subst(args))))
                .collect()
        };
        if adt.is_union() {
            let fields = field_layouts(0)?;
            let mut size = 0;
            let mut align = 1;
            for f in &fields {
                size = size.max(f.size);
                align = align.max(f.align);
            }
            if let Some(a) = repr.align {
                align = align.max(a);
            }
            if let Some(p) = repr.packed {
                align = align.min(p);
            }
            return Ok(Layout {
                size: align_to(size, align),
                align,
                abi: Abi::Aggregate { sized: true },
                fields: FieldsShape::Union(fields.len()),
                variants: Variants::Single { index: 0 },
                niche: None,
            });
        }
        if adt.is_struct() {
            let fields = field_layouts(0)?;
            let kind = if self.maybe_unsized(&adt) {
                Kind::MaybeUnsized
            } else {
                Kind::AlwaysSized
            };
            let mut l = self
                .aggregate(&fields, repr, kind)
                .ok_or(LayoutError::SizeOverflow(ty))?;
            if repr.simd {
                l.align = l.align.max(l.size.next_power_of_two());
                l.size = align_to(l.size, l.align);
            }
            // Other references may change what a cell holds: its niches aren't stable.
            if [self.unsafe_cell, self.unsafe_pinned].contains(&Some(d)) {
                let full = |s: Scalar| Scalar::full(s.prim, self.ptr);
                l.niche = None;
                l.abi = match l.abi {
                    Abi::Scalar(s) => Abi::Scalar(full(s)),
                    Abi::ScalarPair(a, b) => Abi::ScalarPair(full(a), full(b)),
                    other => other,
                };
            }
            // `#[rustc_layout_scalar_valid_range_start(1)]` (`NonNull`, `NonZero` internals).
            if let Some(start) = self.valid_range_start(d)
                && let Abi::Scalar(mut s) = l.abi
            {
                s.start = start;
                l.abi = Abi::Scalar(s);
                l.niche = (s.niche_count(self.ptr) > 0).then_some((0, s));
            }
            return Ok(l);
        }
        self.enum_layout(ty, &adt, args)
    }

    fn valid_range_start(&self, d: DefId) -> Option<u128> {
        let item = self.tcx.hir.get_item(d)?;
        item.attrs
            .rustc
            .iter()
            .any(|s| s.as_str() == "rustc_layout_scalar_valid_range_start")
            .then_some(1)
    }

    fn tcx_normalize(&self, t: Ty) -> Ty {
        crate::normalize_erasing(self.tcx, t)
    }

    /// Discriminant values of an enum's variants.
    pub fn discriminants(&self, adt: &AdtDef) -> Vec<i128> {
        let mut out = Vec::with_capacity(adt.variants.len());
        let mut next: i128 = 0;
        let repr_ty = adt
            .repr
            .int
            .map(urc_ty::lower_ty::prim_ty)
            .unwrap_or(Ty::ISIZE);
        for v in &adt.variants {
            if let Some(b) = v.discr_body {
                let c = self.tcx.eval_const_body(b, repr_ty, Args::EMPTY);
                if let Some(bits) = c.try_to_bits() {
                    next = if repr_ty.is_signed() {
                        urc_ty::consteval::sext(bits, repr_ty, self.tcx.pointer_width)
                    } else {
                        bits as i128
                    };
                }
            }
            out.push(next);
            next = next.wrapping_add(1);
        }
        out
    }

    fn enum_layout(&self, ty: Ty, adt: &AdtDef, args: Args) -> Result<Layout, LayoutError> {
        let n = adt.variants.len();
        if n == 0 {
            return Ok(Layout::uninhabited());
        }
        let variant_fields: Vec<Vec<Arc<Layout>>> = (0..n)
            .map(|v| {
                adt.variants[v]
                    .fields
                    .iter()
                    .map(|f| self.layout_of(self.tcx_normalize(f.ty.subst(args))))
                    .collect::<Result<_, _>>()
            })
            .collect::<Result<_, _>>()?;
        Calculator { ptr: self.ptr }
            .enumeration(&variant_fields, &adt.repr, &self.discriminants(adt))
            .ok_or(LayoutError::SizeOverflow(ty))
    }

    /// The layout of a variant (for `Downcast`).
    pub fn variant_layout(&self, l: &Arc<Layout>, v: u32) -> Arc<Layout> {
        match &l.variants {
            Variants::Single { .. } => l.clone(),
            Variants::Multiple { variants, .. } => variants[v as usize].clone(),
        }
    }

    /// Is a `dyn` type's principal (for vtables)?
    pub fn dyn_principal(&self, t: Ty) -> Option<DefId> {
        match *t.kind() {
            TyKind::Dynamic(p) => p.as_slice().iter().find_map(|p| match p {
                ExistentialPredicate::Trait { def, .. } => Some(*def),
                _ => None,
            }),
            _ => None,
        }
    }
}

fn int_of(i: IntTy, usize_int: Integer) -> Integer {
    match i {
        IntTy::Isize => usize_int,
        IntTy::I8 => Integer::I8,
        IntTy::I16 => Integer::I16,
        IntTy::I32 => Integer::I32,
        IntTy::I64 => Integer::I64,
        IntTy::I128 => Integer::I128,
    }
}

fn uint_of(u: UintTy, usize_int: Integer) -> Integer {
    match u {
        UintTy::Usize => usize_int,
        UintTy::U8 => Integer::I8,
        UintTy::U16 => Integer::I16,
        UintTy::U32 => Integer::I32,
        UintTy::U64 => Integer::I64,
        UintTy::U128 => Integer::I128,
    }
}
