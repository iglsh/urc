//! Whether a `match` covers every value, and the patterns that can't fail do.
//!
//! The algorithm is rustc's: the patterns of the arms are the rows of a matrix. Its first
//! column is split into the constructors that make a difference to it, and for each of them the
//! rows that match it are looked at again with the constructor's fields as columns. What's left
//! without a row isn't covered.
//!
//! What can't be known here (a constant that can't be evaluated, a type that isn't known) counts
//! as covered.

pub mod reach;

use crate::TyCtxt;
use crate::collect::{AdtDef, VariantDef};
use crate::traits::ParamEnv;
use crate::ty::*;
use crate::typeck::TypeckResults;
use std::cell::{Cell, OnceCell, RefCell};
use std::sync::Arc;
use urc_hir as hir;
use urc_hir::{BodyId, DefKind, ExprId, ExprKind, MatchSource, PatId, PatKind, RangeEnd};
use urc_span::{Diag, FxHashMap};

/// Rows looked at before a match is taken to be exhaustive.
const FUEL: u64 = 4_000_000;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ctor {
    Wild,
    /// Alternatives.
    Or,
    /// The only constructor of a struct, tuple, reference or union.
    Single,
    Variant(usize),
    Bool(bool),
    /// Integers as [`Ints`] numbers them, both ends included.
    Int(u128, u128),
    Slice(Slice),
    /// Something that covers no known set of values, like a string.
    Opaque,
}

/// `[_, _]`, or `[_, .., _]` if there's a rest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Slice {
    before: usize,
    after: usize,
    rest: bool,
}

impl Slice {
    fn arity(self) -> usize {
        self.before + self.after
    }

    fn covers(self, other: Slice) -> bool {
        match (self.rest, other.rest) {
            (false, false) => self.arity() == other.arity(),
            (false, true) => false,
            (true, _) => self.arity() <= other.arity(),
        }
    }
}

#[derive(Clone)]
struct Pattern {
    ctor: Ctor,
    fields: Vec<Pattern>,
    /// What it matches, if it says so.
    ty: Option<Ty>,
}

static WILD: Pattern = Pattern {
    ctor: Ctor::Wild,
    fields: Vec::new(),
    ty: None,
};

impl Pattern {
    fn wild() -> Pattern {
        Pattern {
            ctor: Ctor::Wild,
            fields: Vec::new(),
            ty: None,
        }
    }

    fn new(ctor: Ctor, fields: Vec<Pattern>, ty: Ty) -> Pattern {
        Pattern {
            ctor,
            fields,
            ty: Some(ty),
        }
    }
}

/// A pattern for values that aren't covered.
#[derive(Clone)]
enum Witness {
    Wild,
    Of(Ctor, Vec<Witness>, Ty),
}

#[derive(Clone, Copy)]
struct Column {
    ty: Ty,
    /// Whether a value is there for sure. Behind a reference or in a union, there may be none
    /// of an empty type.
    valid: bool,
    /// What the `match` is about, rather than a part of it.
    top: bool,
}

/// How the values of an integer type are numbered: in order, from `min` to `max`. For `usize`
/// and `isize` these are beyond their finite values, which programs can't rely on.
struct Ints {
    ty: Ty,
    bits: u32,
    signed: bool,
    pointer_sized: bool,
}

impl Ints {
    fn of(ty: Ty, pointer_width: u32) -> Option<Ints> {
        let (bits, signed, pointer_sized) = match *ty.kind() {
            TyKind::Char => (32, false, false),
            TyKind::Int(hir::IntTy::Isize) => (pointer_width, true, true),
            TyKind::Uint(hir::UintTy::Usize) => (pointer_width, false, true),
            _ => {
                let bits = match ty {
                    Ty::I8 | Ty::U8 => 8,
                    Ty::I16 | Ty::U16 => 16,
                    Ty::I32 | Ty::U32 => 32,
                    Ty::I64 | Ty::U64 => 64,
                    Ty::I128 | Ty::U128 => 128,
                    _ => return None,
                };
                (bits, ty.is_signed(), false)
            }
        };
        Some(Ints {
            ty,
            bits,
            signed,
            pointer_sized,
        })
    }

    fn mask(&self) -> u128 {
        u128::MAX >> (128 - self.bits)
    }

    fn offset(&self) -> u128 {
        (self.pointer_sized && self.signed) as u128
    }

    fn min(&self) -> u128 {
        0
    }

    fn max(&self) -> u128 {
        match *self.ty.kind() {
            TyKind::Char => 0x10_FFFF,
            _ if self.pointer_sized => self.mask() + 1 + self.offset(),
            _ => self.mask(),
        }
    }

    fn number(&self, bits: u128) -> u128 {
        let bits = bits & self.mask();
        let sign = if self.signed { 1 << (self.bits - 1) } else { 0 };
        (bits ^ sign) + self.offset()
    }

    /// The ranges of all values.
    fn all(&self) -> Vec<(u128, u128)> {
        match *self.ty.kind() {
            TyKind::Char => vec![(0, 0xD7FF), (0xE000, 0x10_FFFF)],
            _ => vec![(self.min(), self.max())],
        }
    }

    fn value(&self, number: u128) -> String {
        if *self.ty.kind() == TyKind::Char {
            return char::from_u32(number as u32).map_or_else(String::new, |c| format!("{c:?}"));
        }
        let number = number - self.offset();
        if number == self.mask() {
            return format!("{}::MAX", self.ty);
        }
        if !self.signed {
            return format!("{number}_{}", self.ty);
        }
        if number == 0 {
            return format!("{}::MIN", self.ty);
        }
        let zero = 1u128 << (self.bits - 1);
        let value = number.wrapping_sub(zero) as i128;
        format!("{value}_{}", self.ty)
    }

    fn range(&self, lo: u128, hi: u128) -> String {
        let below = self.pointer_sized && self.signed && lo == 0;
        let above = self.pointer_sized && hi == self.max();
        match (below, above) {
            (true, true) => "_".to_owned(),
            (true, false) if hi == 0 => format!("..{}::MIN", self.ty),
            (true, false) => format!("..={}", self.value(hi)),
            (false, true) if lo == hi => format!("{}::MAX..", self.ty),
            (false, true) => format!("{}..", self.value(lo)),
            _ if lo == hi => self.value(lo),
            _ if self.bits == 128 && hi == self.max() => format!("{}..", self.value(lo)),
            _ => format!("{}..={}", self.value(lo), self.value(hi)),
        }
    }
}

/// An arm: its patterns for the columns.
struct Row<'p> {
    pats: Vec<&'p Pattern>,
    /// It may not be taken, so it covers nothing. It still tells which values are treated
    /// differently.
    guarded: bool,
}

impl<'p> Row<'p> {
    fn head(&self) -> Ctor {
        self.pats[self.pats.len() - 1].ctor
    }

    fn with(&self, pats: Vec<&'p Pattern>) -> Row<'p> {
        Row {
            pats,
            guarded: self.guarded,
        }
    }
}

struct Checker<'a, 'h> {
    tcx: &'a TyCtxt<'h>,
    body: &'h hir::Body,
    results: &'a TypeckResults,
    env: OnceCell<Arc<ParamEnv>>,
    exhaustive_patterns: bool,
    empty: RefCell<FxHashMap<Ty, bool>>,
    fuel: Cell<u64>,
    /// Something isn't known, so nothing is reported.
    unknown: Cell<bool>,
    found: RefCell<Vec<Diag>>,
    /// Alternatives to leave out the others of, for [`reach`].
    only: RefCell<FxHashMap<PatId, std::ops::Range<usize>>>,
}

/// Reports the matches in a body that don't cover every value.
pub(crate) fn check_body(tcx: &TyCtxt<'_>, id: BodyId, results: &TypeckResults) {
    if results.tainted_by_errors {
        return;
    }
    let body = tcx.hir.body(id);
    let checker = Checker::new(tcx, body, results);
    for &param in &body.params {
        checker.irrefutable(param, "function argument", None);
    }
    for closure in &body.closures {
        for &(param, _) in &closure.params {
            checker.irrefutable(param, "closure argument", None);
        }
    }
    for (index, expr) in body.exprs.iter().enumerate() {
        match &expr.kind {
            ExprKind::Match {
                scrutinee,
                arms,
                source,
            } => checker.check_match(ExprId(index as u32), *scrutinee, arms, *source),
            ExprKind::Block(block, _) | ExprKind::Loop { body: block, .. } => {
                checker.check_block(block)
            }
            _ => {}
        }
    }
    let mut found = checker.found.into_inner();
    found.sort_by_key(|diag| diag.labels[0].span.lo);
    for diag in found {
        tcx.emit(diag);
    }
}

impl<'a, 'h> Checker<'a, 'h> {
    fn new(tcx: &'a TyCtxt<'h>, body: &'h hir::Body, results: &'a TypeckResults) -> Self {
        Checker {
            tcx,
            body,
            results,
            env: OnceCell::new(),
            exhaustive_patterns: tcx.hir.has_feature_for(body.owner, "exhaustive_patterns"),
            empty: RefCell::default(),
            fuel: Cell::new(FUEL),
            unknown: Cell::new(false),
            found: RefCell::default(),
            only: RefCell::default(),
        }
    }

    fn check_block(&self, block: &hir::Block) {
        for stmt in &block.stmts {
            if let hir::StmtKind::Let { pat, init, els, .. } = &stmt.kind {
                match els {
                    Some(els) => self.check_block(els),
                    None => self.irrefutable(*pat, "local binding", *init),
                }
            }
        }
    }

    /// Whether a pattern matches everything by how it's written.
    fn matches_all(&self, pat: PatId) -> bool {
        match &self.body.pat(pat).kind {
            PatKind::Wild | PatKind::Err | PatKind::Never => true,
            PatKind::Binding { sub, .. } => sub.is_none_or(|sub| self.matches_all(sub)),
            PatKind::Tuple { pats, .. } => pats.iter().all(|&pat| self.matches_all(pat)),
            PatKind::Ref(pat, _) => self.matches_all(*pat),
            PatKind::Or(pats) => pats.iter().any(|&pat| self.matches_all(pat)),
            _ => false,
        }
    }

    /// The type of what's matched against a pattern, before it goes through references.
    fn matched_ty(&self, pat: PatId) -> Ty {
        let peeled = self.results.pat_adjustments.get(&pat);
        match peeled.and_then(|peeled| peeled.first()) {
            Some(&ty) => ty,
            None => self.results.pat_ty(pat),
        }
    }

    fn irrefutable(&self, pat: PatId, what: &str, init: Option<ExprId>) {
        if self.matches_all(pat) {
            return;
        }
        let ty = self.matched_ty(pat);
        let valid = init.is_none_or(|init| self.is_valid(init));
        let pattern = self.lower(pat);
        let witnesses = self.uncovered(&[(pattern, false)], ty, valid);
        if !witnesses.is_empty() {
            self.report_refutable(pat, what, &witnesses);
        }
    }

    fn report_refutable(&self, pat: PatId, what: &str, witnesses: &[Witness]) {
        let (_, label) = self.describe(witnesses);
        self.found.borrow_mut().push(
            Diag::error(format!("refutable pattern in {what}"))
                .code("E0005")
                .span(self.body.pat(pat).span, label),
        );
    }

    fn check_match(
        &self,
        whole: ExprId,
        scrutinee: ExprId,
        arms: &[hir::Arm],
        source: MatchSource,
    ) {
        if matches!(source, MatchSource::Try | MatchSource::Await) {
            return;
        }
        let unguarded = || arms.iter().filter(|arm| arm.guard.is_none());
        if unguarded().any(|arm| self.matches_all(arm.pat)) {
            return;
        }
        // `for` is `match next() { None => …, Some(pattern) => … }`.
        if source == MatchSource::ForLoop {
            let Some(arm) = arms.last() else { return };
            if let PatKind::TupleStruct { pats, .. } = &self.body.pat(arm.pat).kind
                && let [pat] = pats[..]
            {
                self.irrefutable(pat, "`for` loop binding", None);
            }
            return;
        }
        let ty = self.results.expr_ty_adjusted(scrutinee);
        let rows: Vec<(Pattern, bool)> = (arms.iter())
            .map(|arm| (self.lower(arm.pat), arm.guard.is_some()))
            .collect();
        let witnesses = self.uncovered(&rows, ty, self.is_valid(scrutinee));
        if witnesses.is_empty() {
            return;
        }
        let ty = self.normalize(ty);
        let has_variants = match *ty.kind() {
            TyKind::Adt(def, _) => {
                let adt = self.tcx.adt_def(def);
                adt.is_enum() && !adt.variants.is_empty()
            }
            _ => false,
        };
        let span = self.body.expr(scrutinee).span;
        let span = if span.is_dummy() {
            self.body.expr(whole).span
        } else {
            span
        };
        let diag = if arms.is_empty() && !has_variants {
            Diag::error(format!(
                "non-exhaustive patterns: type `{}` is non-empty",
                self.type_name(ty)
            ))
            .span(span, "")
        } else {
            let (patterns, label) = self.describe(&witnesses);
            Diag::error(format!("non-exhaustive patterns: {patterns} not covered"))
                .span(span, label)
        };
        self.found
            .borrow_mut()
            .push(diag.code("E0004").note(format!(
                "the matched value is of type `{}`",
                self.type_name(ty)
            )));
    }

    /// Whether a value is in the place an expression names (see [`Column::valid`]).
    fn is_valid(&self, expr: ExprId) -> bool {
        if let Some(adjustments) = self.results.adjustments.get(&expr)
            && (adjustments.iter())
                .any(|adjustment| matches!(adjustment.kind, crate::typeck::Adjust::Deref(_)))
        {
            return false;
        }
        match &self.body.expr(expr).kind {
            ExprKind::Unary(hir::UnOp::Deref, _) => false,
            ExprKind::Field(base, _) => {
                let union = match *self.results.expr_ty_adjusted(*base).kind() {
                    TyKind::Adt(def, _) => self.tcx.adt_def(def).is_union(),
                    _ => false,
                };
                !union && self.is_valid(*base)
            }
            ExprKind::Index(base, ..) => self.is_valid(*base),
            _ => true,
        }
    }

    // ---------------------------------------------------------------------------------------
    // Patterns

    fn give_up(&self) -> Pattern {
        self.unknown.set(true);
        Pattern::wild()
    }

    fn lower(&self, id: PatId) -> Pattern {
        let pattern = self.lower_unadjusted(id);
        let Some(peeled) = self.results.pat_adjustments.get(&id) else {
            return pattern;
        };
        (peeled.iter().rev()).fold(pattern, |inner, &ty| match ty.kind() {
            TyKind::Ref(..) => Pattern::new(Ctor::Single, vec![inner], ty),
            _ => self.give_up(),
        })
    }

    /// The subpatterns of a tuple or tuple struct with `count` fields.
    fn lower_fields(&self, pats: &[PatId], rest: Option<usize>, count: usize) -> Vec<Pattern> {
        let skipped = count.saturating_sub(pats.len());
        let rest = rest.unwrap_or(pats.len());
        let mut fields: Vec<Pattern> = pats[..rest].iter().map(|&pat| self.lower(pat)).collect();
        fields.extend((0..skipped).map(|_| Pattern::wild()));
        fields.extend(pats[rest..].iter().map(|&pat| self.lower(pat)));
        fields.truncate(count);
        fields
    }

    fn lower_unadjusted(&self, id: PatId) -> Pattern {
        let ty = self.results.pat_ty(id);
        match &self.body.pat(id).kind {
            PatKind::Wild | PatKind::Err | PatKind::Never => Pattern::wild(),
            PatKind::Binding { sub, .. } => sub.map_or_else(Pattern::wild, |sub| self.lower(sub)),
            PatKind::Or(alts) => {
                let alts = self
                    .kept(id, alts)
                    .iter()
                    .map(|&alt| self.lower(alt))
                    .collect();
                Pattern::new(Ctor::Or, alts, ty)
            }
            PatKind::Tuple { pats, rest } => {
                let count = match ty.kind() {
                    TyKind::Tuple(types) => types.as_slice().len(),
                    _ => 0,
                };
                Pattern::new(Ctor::Single, self.lower_fields(pats, *rest, count), ty)
            }
            PatKind::Ref(sub, _) => Pattern::new(Ctor::Single, vec![self.lower(*sub)], ty),
            PatKind::TupleStruct { pats, rest, .. } => {
                let Some((ctor, count)) = self.adt_ctor(id, ty) else {
                    return self.give_up();
                };
                Pattern::new(ctor, self.lower_fields(pats, *rest, count), ty)
            }
            PatKind::Struct { fields, .. } => {
                let Some((ctor, count)) = self.adt_ctor(id, ty) else {
                    return self.give_up();
                };
                let mut out: Vec<Pattern> = (0..count).map(|_| Pattern::wild()).collect();
                let indices = self.results.pat_fields.get(&id);
                for (field, &index) in fields.iter().zip(indices.into_iter().flatten()) {
                    if let Some(slot) = out.get_mut(index) {
                        *slot = self.lower(field.pat);
                    }
                }
                Pattern::new(ctor, out, ty)
            }
            PatKind::Path(_) => {
                if let Some(&(def, args)) = self.results.pat_consts.get(&id) {
                    return self.lower_const(def, args, self.normalize(ty));
                }
                match self.adt_ctor(id, ty) {
                    Some((ctor, count)) => {
                        let fields = (0..count).map(|_| Pattern::wild()).collect();
                        Pattern::new(ctor, fields, ty)
                    }
                    None => self.give_up(),
                }
            }
            PatKind::Lit(expr) => self.lower_literal(*expr, self.normalize(ty)),
            PatKind::Range { lo, hi, end } => {
                let ty = self.normalize(ty);
                let Some(ints) = Ints::of(ty, self.tcx.pointer_width) else {
                    return if ty.is_float() {
                        Pattern::new(Ctor::Opaque, Vec::new(), ty)
                    } else {
                        Pattern::wild()
                    };
                };
                let bound = |expr: &ExprId| self.int(*expr, ty).map(|bits| ints.number(bits));
                let (lo, hi) = (lo.as_ref().map(bound), hi.as_ref().map(bound));
                let lo = lo.unwrap_or(Some(ints.min()));
                let hi = match hi {
                    Some(Some(hi)) if !matches!(end, RangeEnd::Included(_)) => hi.checked_sub(1),
                    Some(hi) => hi,
                    None => Some(ints.max()),
                };
                match (lo, hi) {
                    (Some(lo), Some(hi)) if lo <= hi => {
                        Pattern::new(Ctor::Int(lo, hi), Vec::new(), ty)
                    }
                    _ => Pattern::wild(),
                }
            }
            PatKind::Slice {
                before,
                after,
                has_rest,
                ..
            } => {
                // An array whose length isn't known yet.
                let ty = self.normalize(ty);
                if matches!(*ty.kind(), TyKind::Array(_, len) if len.try_to_usize().is_none()) {
                    return self.give_up();
                }
                let fields = before.iter().chain(after).map(|&pat| self.lower(pat));
                let slice = Slice {
                    before: before.len(),
                    after: after.len(),
                    rest: *has_rest,
                };
                Pattern::new(Ctor::Slice(slice), fields.collect(), ty)
            }
            PatKind::Box(_) | PatKind::Deref(_) => self.give_up(),
        }
    }

    /// The constructor a struct-like pattern names, and how many fields it has.
    fn adt_ctor(&self, id: PatId, ty: Ty) -> Option<(Ctor, usize)> {
        let (_, index) = self.results.variant_of_pat(id)?;
        let TyKind::Adt(def, _) = *ty.kind() else {
            return None;
        };
        let adt = self.tcx.adt_def(def);
        if adt.is_union() {
            return None;
        }
        let count = adt.variants.get(index)?.fields.len();
        let ctor = if adt.is_enum() {
            Ctor::Variant(index)
        } else {
            Ctor::Single
        };
        Some((ctor, count))
    }

    /// The value of an integer in a pattern.
    fn int(&self, expr: ExprId, ty: Ty) -> Option<u128> {
        let ty = self.normalize(ty);
        let value = self.tcx.eval_const_argument(self.body, expr, ty)?;
        value.try_to_bits()
    }

    fn lower_literal(&self, expr: ExprId, ty: Ty) -> Pattern {
        if let TyKind::Ref(inner, _) = *ty.kind() {
            let bytes = match *inner.kind() {
                TyKind::Str => return self.opaque_ref(inner, ty),
                TyKind::Slice(Ty::U8) | TyKind::Array(Ty::U8, _) => {
                    self.tcx.byte_literal(self.body, expr)
                }
                _ => None,
            };
            let Some(bytes) = bytes else {
                return Pattern::wild();
            };
            let slice = Slice {
                before: bytes.len(),
                after: 0,
                rest: false,
            };
            let byte = |byte| {
                let byte = u128::from(byte);
                Pattern::new(Ctor::Int(byte, byte), Vec::new(), Ty::U8)
            };
            let bytes = bytes.into_iter().map(byte).collect();
            let bytes = Pattern::new(Ctor::Slice(slice), bytes, inner);
            return Pattern::new(Ctor::Single, vec![bytes], ty);
        }
        if ty.is_float() || ty == Ty::STR {
            return Pattern::new(Ctor::Opaque, Vec::new(), ty);
        }
        match self.int(expr, ty) {
            Some(bits) => self.lower_value(bits, ty),
            None => Pattern::wild(),
        }
    }

    fn opaque_ref(&self, inner: Ty, ty: Ty) -> Pattern {
        let inner = Pattern::new(Ctor::Opaque, Vec::new(), inner);
        Pattern::new(Ctor::Single, vec![inner], ty)
    }

    fn lower_value(&self, bits: u128, ty: Ty) -> Pattern {
        let ctor = if ty == Ty::BOOL {
            Ctor::Bool(bits != 0)
        } else if let Some(ints) = Ints::of(ty, self.tcx.pointer_width) {
            let number = ints.number(bits);
            Ctor::Int(number, number)
        } else {
            return Pattern::wild();
        };
        Pattern::new(ctor, Vec::new(), ty)
    }

    fn lower_const(&self, def: hir::DefId, args: Args, ty: Ty) -> Pattern {
        match *ty.kind() {
            TyKind::Float(_) => return Pattern::new(Ctor::Opaque, Vec::new(), ty),
            TyKind::Ref(inner, _) if inner == Ty::STR => return self.opaque_ref(inner, ty),
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Adt(..) => {}
            _ => return Pattern::wild(),
        }
        let in_trait = (self.tcx.hir.parent(def))
            .is_some_and(|parent| self.tcx.hir.def_kind(parent) == DefKind::Trait);
        let body = match self.tcx.hir.get_item(def).map(|item| &item.kind) {
            Some(hir::ItemKind::Const {
                body: Some(body), ..
            }) if !in_trait => *body,
            _ => return Pattern::wild(),
        };
        let Some(bits) = self.tcx.eval_const_body(body, ty, args).try_to_bits() else {
            return Pattern::wild();
        };
        let TyKind::Adt(def, _) = *ty.kind() else {
            return self.lower_value(bits, ty);
        };
        let adt = self.tcx.adt_def(def);
        let is_it = |variant: &VariantDef| {
            self.tcx.eval_unit_variant_discriminant(variant.def, 0) == Some(bits)
        };
        match adt.variants.iter().position(is_it) {
            Some(index) if adt.is_enum() => Pattern::new(Ctor::Variant(index), Vec::new(), ty),
            _ => Pattern::wild(),
        }
    }

    // ---------------------------------------------------------------------------------------
    // Types

    fn normalize(&self, ty: Ty) -> Ty {
        if !ty.can_normalize() {
            return ty;
        }
        let env = self
            .env
            .get_or_init(|| ParamEnv::for_item(self.tcx, self.body.owner));
        super::normalize(self.tcx, env, ty)
    }

    /// Whether a type has no values.
    fn is_empty(&self, ty: Ty) -> bool {
        self.is_empty_in(ty, &mut Vec::new())
    }

    fn is_empty_in(&self, ty: Ty, around: &mut Vec<Ty>) -> bool {
        let ty = match *ty.kind() {
            TyKind::Never => return true,
            TyKind::Array(..) if ty.can_normalize() => self.normalize(ty),
            TyKind::Adt(..) | TyKind::Tuple(_) | TyKind::Array(..) => ty,
            TyKind::Alias(..) => {
                let normal = self.normalize(ty);
                if normal == ty {
                    return false;
                }
                normal
            }
            _ => return false,
        };
        if let Some(&empty) = self.empty.borrow().get(&ty) {
            return empty;
        }
        // One that contains itself.
        if around.contains(&ty) || around.len() > 32 {
            return false;
        }
        around.push(ty);
        let empty = match *ty.kind() {
            TyKind::Never => true,
            TyKind::Tuple(types) => {
                (types.as_slice().iter()).any(|&ty| self.is_empty_in(ty, around))
            }
            TyKind::Array(element, len) => {
                len.try_to_usize().is_some_and(|len| len > 0) && self.is_empty_in(element, around)
            }
            TyKind::Adt(def, args) => {
                let adt = self.tcx.adt_def(def);
                let mut variant_is_empty = |variant: &VariantDef| {
                    (variant.fields.iter())
                        .any(|field| self.is_empty_in(field.ty.subst(args), around))
                };
                match adt.kind {
                    crate::collect::AdtKind::Union => false,
                    crate::collect::AdtKind::Struct => {
                        !self.is_foreign_non_exhaustive(&adt)
                            && adt.variants.iter().any(&mut variant_is_empty)
                    }
                    crate::collect::AdtKind::Enum => {
                        !self.is_foreign_non_exhaustive(&adt)
                            && adt.variants.iter().all(&mut variant_is_empty)
                    }
                }
            }
            _ => false,
        };
        around.pop();
        if around.is_empty() {
            self.empty.borrow_mut().insert(ty, empty);
        }
        empty
    }

    fn is_foreign_non_exhaustive(&self, adt: &AdtDef) -> bool {
        let krate = |def: hir::DefId| self.tcx.hir.def_krates[def.0 as usize];
        adt.non_exhaustive && krate(adt.def) != krate(self.body.owner)
    }

    // ---------------------------------------------------------------------------------------
    // The matrix

    fn uncovered(&self, rows: &[(Pattern, bool)], ty: Ty, valid: bool) -> Vec<Witness> {
        if self.unknown.replace(false) {
            return Vec::new();
        }
        let ty = self.normalize(ty);
        if ty.has_errors() || ty.has_infer() {
            return Vec::new();
        }
        self.fuel.set(FUEL);
        let rows = (rows.iter())
            .map(|&(ref pattern, guarded)| Row {
                pats: vec![pattern],
                guarded,
            })
            .collect();
        let column = Column {
            ty,
            valid,
            top: true,
        };
        let mut witnesses = self.solve(rows, &mut vec![column]);
        if self.unknown.replace(false) {
            return Vec::new();
        }
        witnesses
            .iter_mut()
            .filter_map(|witness| witness.pop())
            .collect()
    }

    /// What no row covers, as one pattern for each column. The columns that are next come last.
    fn solve(&self, rows: Vec<Row<'_>>, columns: &mut Vec<Column>) -> Vec<Vec<Witness>> {
        let Some(&column) = columns.last() else {
            return if rows.iter().all(|row| row.guarded) {
                vec![Vec::new()]
            } else {
                Vec::new()
            };
        };
        let cost = rows.len() as u64 + 1;
        if self.fuel.get() < cost || self.unknown.get() {
            self.unknown.set(true);
            return Vec::new();
        }
        self.fuel.set(self.fuel.get() - cost);
        if rows.iter().any(|row| row.head() == Ctor::Or) {
            fn expand<'p>(row: Row<'p>, out: &mut Vec<Row<'p>>) {
                let last = row.pats[row.pats.len() - 1];
                if last.ctor != Ctor::Or {
                    return out.push(row);
                }
                for alt in &last.fields {
                    let mut pats = row.pats.clone();
                    *pats.last_mut().unwrap() = alt;
                    expand(row.with(pats), out);
                }
            }
            let mut expanded = Vec::with_capacity(rows.len());
            for row in rows {
                expand(row, &mut expanded);
            }
            return self.solve(expanded, columns);
        }
        columns.pop();
        let ty = self.column_ty(column.ty, &rows);
        let split = self.split(ty, column, rows.iter().map(Row::head));
        let Split {
            present,
            missing,
            unlisted,
            ..
        } = split;
        let mut witnesses = Vec::new();
        if unlisted {
            // Only rows that take anything cover what isn't listed.
            let rows = (rows.into_iter())
                .filter(|row| row.head() == Ctor::Wild)
                .map(|mut row| {
                    row.pats.pop();
                    row
                })
                .collect();
            let found = self.solve(rows, columns);
            for witness in &missing {
                for rest in &found {
                    let mut rest = rest.clone();
                    rest.push(witness.clone());
                    witnesses.push(rest);
                }
            }
        } else {
            let depth = columns.len();
            for ctor in present {
                let fields = self.field_types(ctor, ty);
                let count = fields.len();
                let valid = column.valid && !matches!(ty.kind(), TyKind::Ref(..));
                columns.extend(fields.into_iter().rev().map(|ty| Column {
                    ty,
                    valid,
                    top: false,
                }));
                let rows = (rows.iter())
                    .filter_map(|row| Some(row.with(self.specialize(&row.pats, ctor, count)?)))
                    .collect();
                for mut witness in self.solve(rows, columns) {
                    let mut fields = witness.split_off(witness.len() - count);
                    fields.reverse();
                    witness.push(Witness::Of(ctor, fields, ty));
                    witnesses.push(witness);
                }
                columns.truncate(depth);
                // No message names that many.
                if witnesses.len() > 256 || self.unknown.get() {
                    break;
                }
            }
        }
        columns.push(column);
        witnesses
    }

    /// The type of a column. Patterns can know better, as for an `impl Trait` that's known here.
    fn column_ty(&self, ty: Ty, rows: &[Row<'_>]) -> Ty {
        let ty = self.normalize(ty);
        if !matches!(ty.kind(), TyKind::Alias(..) | TyKind::Param(..)) {
            return ty;
        }
        (rows.iter())
            .find_map(|row| row.pats[row.pats.len() - 1].ty)
            .map_or(ty, |ty| self.normalize(ty))
    }

    /// The part of a row that remains if its first pattern matches `ctor`, starting with what
    /// it asks of the fields.
    fn specialize<'p>(
        &self,
        row: &[&'p Pattern],
        ctor: Ctor,
        count: usize,
    ) -> Option<Vec<&'p Pattern>> {
        let (&head, rest) = row.split_last()?;
        let mut out = Vec::with_capacity(rest.len() + count);
        out.extend_from_slice(rest);
        match (head.ctor, ctor) {
            (Ctor::Wild, _) => out.extend((0..count).map(|_| &WILD)),
            (Ctor::Slice(pattern), Ctor::Slice(slice)) => {
                if !pattern.covers(slice) {
                    return None;
                }
                let skipped = count - pattern.arity();
                let (before, after) = head.fields.split_at(pattern.before);
                out.extend(after.iter().rev());
                out.extend((0..skipped).map(|_| &WILD));
                out.extend(before.iter().rev());
            }
            (Ctor::Int(lo, hi), Ctor::Int(from, to)) => {
                if from < lo || to > hi {
                    return None;
                }
            }
            (pattern, ctor) if pattern == ctor => {
                if head.fields.len() != count {
                    self.unknown.set(true);
                    return None;
                }
                out.extend(head.fields.iter().rev());
            }
            _ => return None,
        }
        Some(out)
    }

    fn field_types(&self, ctor: Ctor, ty: Ty) -> Vec<Ty> {
        match (ctor, *ty.kind()) {
            (Ctor::Single, TyKind::Tuple(types)) => types.as_slice().to_vec(),
            (Ctor::Single, TyKind::Ref(inner, _)) => vec![inner],
            (Ctor::Single | Ctor::Variant(_), TyKind::Adt(def, args)) => {
                let adt = self.tcx.adt_def(def);
                if adt.is_union() {
                    return Vec::new();
                }
                let variant = match ctor {
                    Ctor::Variant(index) => &adt.variants[index],
                    _ => adt.non_enum_variant(),
                };
                let fields = variant.fields.iter();
                fields.map(|field| field.ty.subst(args)).collect()
            }
            (Ctor::Slice(slice), TyKind::Slice(element) | TyKind::Array(element, _)) => {
                vec![element; slice.arity()]
            }
            _ => Vec::new(),
        }
    }

    /// Sorts the constructors of a type by whether a column has them.
    fn split(&self, ty: Ty, column: Column, heads: impl Iterator<Item = Ctor> + Clone) -> Split {
        let seen = heads.filter(|ctor| *ctor != Ctor::Wild);
        let none_seen = seen.clone().next().is_none();
        let mut present = Vec::new();
        let mut missing = Vec::new();
        let mut missing_empty = Vec::new();
        let mut hidden = false;
        let mut no_constructors = false;
        let fits = |ctor: Ctor| {
            matches!(
                (ctor, ty.kind()),
                (
                    Ctor::Single,
                    TyKind::Adt(..) | TyKind::Tuple(_) | TyKind::Ref(..)
                ) | (Ctor::Variant(_), TyKind::Adt(..))
                    | (Ctor::Bool(_), TyKind::Bool)
                    | (
                        Ctor::Int(..),
                        TyKind::Char | TyKind::Int(_) | TyKind::Uint(_)
                    )
                    | (Ctor::Slice(_), TyKind::Slice(_) | TyKind::Array(..))
                    | (Ctor::Opaque, TyKind::Str | TyKind::Float(_))
            )
        };
        if !seen.clone().all(fits) || ty.has_errors() {
            self.unknown.set(true);
            return Split::default();
        }
        match *ty.kind() {
            TyKind::Bool => {
                for value in [true, false] {
                    let ctor = Ctor::Bool(value);
                    if seen.clone().any(|seen| seen == ctor) {
                        present.push(ctor);
                    } else {
                        missing.push(ctor);
                    }
                }
            }
            TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) => {
                let Some(ints) = Ints::of(ty, self.tcx.pointer_width) else {
                    return Split::default();
                };
                let ranges: Vec<(u128, u128)> = seen
                    .filter_map(|ctor| match ctor {
                        Ctor::Int(lo, hi) => Some((lo, hi)),
                        _ => None,
                    })
                    .collect();
                for all in ints.all() {
                    split_range(all, &ranges, |lo, hi, seen| {
                        let list = if seen { &mut present } else { &mut missing };
                        list.push(Ctor::Int(lo, hi));
                    });
                }
            }
            TyKind::Slice(element) | TyKind::Array(element, _) => {
                let len = match *self.normalize(ty).kind() {
                    TyKind::Array(_, len) => len.try_to_usize().map(|len| len as usize),
                    _ => None,
                };
                let slices = seen.filter_map(|ctor| match ctor {
                    Ctor::Slice(slice) => Some(slice),
                    _ => None,
                });
                let is_empty = self.is_empty(element);
                for slice in split_slices(len, slices.clone()) {
                    let ctor = Ctor::Slice(slice);
                    if slices.clone().any(|seen| seen.covers(slice)) {
                        present.push(ctor);
                    } else if is_empty && len.unwrap_or(slice.arity()) != 0 {
                        missing_empty.push(ctor);
                    } else {
                        missing.push(ctor);
                    }
                }
            }
            TyKind::Adt(def, args) if self.tcx.adt_def(def).is_enum() => {
                let adt = self.tcx.adt_def(def);
                hidden = self.is_foreign_non_exhaustive(&adt);
                no_constructors = adt.variants.is_empty() && !hidden;
                let mut found = vec![false; adt.variants.len()];
                for ctor in seen {
                    if let Ctor::Variant(index) = ctor {
                        found[index] = true;
                    }
                }
                for (index, variant) in adt.variants.iter().enumerate() {
                    let ctor = Ctor::Variant(index);
                    if found[index] {
                        present.push(ctor);
                    } else if (variant.fields.iter())
                        .any(|field| self.is_empty(field.ty.subst(args)))
                    {
                        missing_empty.push(ctor);
                    } else {
                        missing.push(ctor);
                    }
                }
            }
            TyKind::Adt(..) | TyKind::Tuple(_) | TyKind::Ref(..) => {
                if !none_seen {
                    present.push(Ctor::Single);
                } else if !matches!(ty.kind(), TyKind::Ref(..)) && self.is_empty(ty) {
                    missing_empty.push(Ctor::Single);
                } else {
                    missing.push(Ctor::Single);
                }
            }
            TyKind::Never => no_constructors = true,
            _ => hidden = true,
        }
        let omits_empty = column.valid || self.exhaustive_patterns || column.top && no_constructors;
        let has_empty = (no_constructors || !missing_empty.is_empty())
            && !(column.valid && (self.exhaustive_patterns || column.top && no_constructors));
        let mut missing: Vec<Witness> = (missing.into_iter())
            .chain(missing_empty.into_iter().filter(|_| !omits_empty))
            .map(|ctor| {
                let fields = vec![Witness::Wild; self.field_types(ctor, ty).len()];
                Witness::Of(ctor, fields, ty)
            })
            .collect();
        if no_constructors && !omits_empty {
            missing.push(Witness::Wild);
        }
        // A `_` is needed anyway; and which are missing says little if all are, except at the top.
        if hidden || !missing.is_empty() && !column.top && present.is_empty() {
            missing = vec![Witness::Wild];
        }
        Split {
            present,
            unlisted: !missing.is_empty(),
            has_empty,
            missing,
        }
    }

    // ---------------------------------------------------------------------------------------
    // Messages

    fn describe(&self, witnesses: &[Witness]) -> (String, String) {
        const LIMIT: usize = 3;
        let names: Vec<String> = witnesses.iter().map(|w| self.print(w)).collect();
        let listed = match &names[..] {
            [only] => format!("`{only}`"),
            [head @ .., last] if head.len() < LIMIT => {
                format!("`{}` and `{last}`", head.join("`, `"))
            }
            _ => format!(
                "`{}` and {} more",
                names[..LIMIT].join("`, `"),
                names.len() - LIMIT
            ),
        };
        let plural = if names.len() == 1 { "" } else { "s" };
        let label = format!("pattern{plural} {listed} not covered");
        (listed, label)
    }

    fn type_name(&self, ty: Ty) -> String {
        super::type_name(self.tcx, ty)
    }

    fn print(&self, witness: &Witness) -> String {
        let Witness::Of(ctor, fields, ty) = witness else {
            return "_".to_owned();
        };
        let list = |fields: &[Witness]| {
            let fields: Vec<String> = fields.iter().map(|field| self.print(field)).collect();
            fields.join(", ")
        };
        match (*ctor, *ty.kind()) {
            (Ctor::Bool(value), _) => value.to_string(),
            (Ctor::Int(lo, hi), _) => match Ints::of(*ty, self.tcx.pointer_width) {
                Some(ints) => ints.range(lo, hi),
                None => "_".to_owned(),
            },
            (Ctor::Single, TyKind::Ref(_, mutability)) => {
                let mutability = match mutability {
                    hir::Mutability::Mut => "mut ",
                    hir::Mutability::Not => "",
                };
                format!("&{mutability}{}", list(fields))
            }
            (Ctor::Single, TyKind::Tuple(_)) if fields.len() == 1 => format!("({},)", list(fields)),
            (Ctor::Single, TyKind::Tuple(_)) => format!("({})", list(fields)),
            (Ctor::Slice(slice), _) => {
                let array = matches!(ty.kind(), TyKind::Array(..));
                let (mut before, mut after) = fields.split_at(slice.before);
                if slice.rest && array {
                    while let [others @ .., last] = before
                        && self.print(last) == "_"
                    {
                        before = others;
                    }
                    while let [first, others @ ..] = after
                        && self.print(first) == "_"
                    {
                        after = others;
                    }
                }
                let parts = [
                    list(before),
                    if slice.rest { ".." } else { "" }.to_owned(),
                    list(after),
                ];
                let parts: Vec<&str> = (parts.iter())
                    .map(String::as_str)
                    .filter(|part| !part.is_empty())
                    .collect();
                format!("[{}]", parts.join(", "))
            }
            (Ctor::Single | Ctor::Variant(_), TyKind::Adt(def, _)) => {
                let adt = self.tcx.adt_def(def);
                let (variant, name) = match *ctor {
                    Ctor::Variant(index) => {
                        let variant = &adt.variants[index];
                        let prelude = ["Some", "Ok"].iter().any(|name| {
                            let variant = self.tcx.lang_item(name);
                            variant.and_then(|variant| self.tcx.hir.parent(variant)) == Some(def)
                        });
                        let name = if prelude {
                            variant.name.to_string()
                        } else {
                            format!("{}::{}", super::def_name(self.tcx, def), variant.name)
                        };
                        (variant, name)
                    }
                    _ => (adt.non_enum_variant(), super::def_name(self.tcx, def)),
                };
                match variant.shape {
                    hir::CtorShape::Unit => name,
                    hir::CtorShape::Tuple if fields.is_empty() => name,
                    hir::CtorShape::Tuple => format!("{name}({})", list(fields)),
                    hir::CtorShape::Struct => {
                        let mut parts: Vec<String> = (fields.iter().zip(&variant.fields))
                            .map(|(witness, field)| (field.name, self.print(witness)))
                            .filter(|(_, witness)| witness != "_")
                            .map(|(field, witness)| format!("{field}: {witness}"))
                            .collect();
                        if parts.len() < variant.fields.len() {
                            parts.push("..".to_owned());
                        }
                        format!("{name} {{ {} }}", parts.join(", "))
                    }
                }
            }
            _ => "_".to_owned(),
        }
    }
}

#[derive(Default)]
struct Split {
    /// The constructors to go on with.
    present: Vec<Ctor>,
    /// Patterns for the others.
    missing: Vec<Witness>,
    /// Whether there are others.
    unlisted: bool,
    /// Whether there are others of no value that rustc doesn't call unreachable.
    has_empty: bool,
}

/// Cuts a range where one of `ranges` starts or ends, and says of each part whether one
/// covers it.
fn split_range(
    (min, max): (u128, u128),
    ranges: &[(u128, u128)],
    mut part: impl FnMut(u128, u128, bool),
) {
    // Where ranges start, and the first value after them.
    let mut starts = Vec::new();
    let mut ends = Vec::new();
    for &(lo, hi) in ranges {
        let (lo, hi) = (lo.max(min), hi.min(max));
        if lo <= hi {
            starts.push(lo);
            if hi < max {
                ends.push(hi + 1);
            }
        }
    }
    starts.sort_unstable();
    ends.sort_unstable();
    let (mut started, mut ended) = (0, 0);
    let mut from = min;
    loop {
        while starts.get(started).is_some_and(|&start| start <= from) {
            started += 1;
        }
        while ends.get(ended).is_some_and(|&end| end <= from) {
            ended += 1;
        }
        let next = match (starts.get(started), ends.get(ended)) {
            (Some(&start), Some(&end)) => Some(start.min(end)),
            (start, end) => start.or(end).copied(),
        };
        part(from, next.map_or(max, |next| next - 1), started > ended);
        match next {
            Some(next) => from = next,
            None => return,
        }
    }
}

/// The lengths of slices that patterns tell apart, for an array only its own.
fn split_slices(len: Option<usize>, slices: impl Iterator<Item = Slice>) -> Vec<Slice> {
    let (mut before, mut after, mut fixed) = (0, 0, 0);
    let mut any_fixed = false;
    for slice in slices {
        if slice.rest {
            before = before.max(slice.before);
            after = after.max(slice.after);
        } else {
            fixed = fixed.max(slice.arity());
            any_fixed = true;
        }
    }
    // Longer than any that is matched by its length.
    if any_fixed && fixed + 1 >= before + after {
        before = fixed + 1 - after;
    }
    let exactly = |len| Slice {
        before: len,
        after: 0,
        rest: false,
    };
    let longer = Slice {
        before,
        after,
        rest: true,
    };
    match len {
        Some(len) if len <= before + after => vec![exactly(len)],
        Some(_) => vec![longer],
        None => (0..before + after)
            .map(exactly)
            .chain(std::iter::once(longer))
            .collect(),
    }
}
