//! Type checking a body.
//!
//! One [`FnCtxt`] per body (closures are checked with their parent body). Expressions are
//! checked against an expectation; what can't be decided right away (trait bounds,
//! associated types of not-yet-known types) goes into an obligation queue that's retried
//! as types become known. At the end, integer and float variables default, the queue must
//! be empty, and every type is resolved ("writeback").

mod asm;
mod captures;
pub(crate) mod closure;
mod coerce;
mod expr;
mod method;
mod op;
mod pat;
mod path;

use crate::TyCtxt;
use crate::collect::ClosureKind;
use crate::infer::{DefinedOpaque, InferCtxt, TypeError};
use crate::traits::{ClosureInfo, Eval, ParamEnv, Projected, SelectResult, Solver, SolverCache};
use crate::ty::*;
use std::cell::{Cell, RefCell};
use urc_hir as hir;
use urc_hir::{BodyId, DefId, ExprId, LocalId, Mutability, PatId};
use urc_span::{Diag, FxHashMap, Span, Symbol};

/// An implicit conversion applied to an expression's value, in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Adjust {
    /// `*` through a reference or raw pointer (built-in) or `Deref::deref`.
    Deref(Option<OverloadedDeref>),
    /// `&` / `&mut`.
    Borrow(Mutability),
    /// `&raw const`/`&raw mut` (for `&mut T` → `*mut T` coercions).
    RawBorrow(Mutability),
    /// `&[T; N]` → `&[T]`, `&T` → `&dyn Trait`, `Box<T>` → `Box<dyn Trait>`.
    Unsize,
    /// `!` → any type.
    NeverToAny,
    /// A function item → a function pointer.
    ReifyFnPointer,
    /// A non-capturing closure → a function pointer.
    ClosureFnPointer,
    /// A safe function pointer → an unsafe function pointer.
    SafeToUnsafeFnPointer,
    /// `*mut T` → `*const T`.
    MutToConstPointer,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OverloadedDeref {
    pub method: DefId,
    pub args: Args,
    pub mutbl: Mutability,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Adjustment {
    pub kind: Adjust,
    /// The type after this step.
    pub target: Ty,
}

/// How a closure uses a captured variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CaptureKind {
    ByValue,
    ByRef(Mutability),
}

/// A step from a captured variable to the captured place, with the type after it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CaptureProj {
    Deref(Ty),
    Field(u32, Ty),
}

/// A capture: a variable, or a place in one (`p.a`, `*r`).
#[derive(Clone, Debug)]
pub struct Upvar {
    pub local: LocalId,
    pub projs: Vec<CaptureProj>,
    pub kind: CaptureKind,
    /// The type of the captured place.
    pub ty: Ty,
}

impl Upvar {
    /// How the by-move version of a coroutine captures it (see [`ClosureRef::by_move`]):
    /// owned, unless it's behind a reference.
    pub fn by_move_kind(&self) -> CaptureKind {
        // Boxes are never captured through (`Captures`), so this is one of a reference.
        let through_ref = |p: &CaptureProj| matches!(p, CaptureProj::Deref(_));
        if self.projs.iter().any(through_ref) {
            return self.kind;
        }
        CaptureKind::ByValue
    }

    /// The type of the closure's field.
    pub fn field_ty(&self, kind: CaptureKind) -> Ty {
        match kind {
            CaptureKind::ByValue => self.ty,
            CaptureKind::ByRef(m) => Ty::reference(self.ty, m),
        }
    }
}

#[derive(Clone, Debug)]
pub struct ClosureResult {
    pub kind: ClosureKind,
    pub sig: FnSig,
    pub upvars: Vec<Upvar>,
    /// Outside variables the body names, captured or not (`let _ = x;`).
    pub mentioned: Vec<LocalId>,
    /// The closure's type (with its final arguments).
    pub ty: Ty,
}

/// A resolved callee: a method call, an overloaded operator, a type-relative path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Callee {
    pub def: DefId,
    pub args: Args,
}

/// Everything later stages need to know about a body's types.
#[derive(Clone, Debug, Default)]
pub struct TypeckResults {
    pub expr_tys: Vec<Ty>,
    pub pat_tys: Vec<Ty>,
    pub local_tys: Vec<Ty>,
    pub adjustments: FxHashMap<ExprId, Vec<Adjustment>>,
    /// Match ergonomics: the reference types a pattern dereferenced implicitly.
    pub pat_adjustments: FxHashMap<PatId, Vec<Ty>>,
    /// The effective binding mode of each binding pattern.
    pub binding_modes: FxHashMap<PatId, hir::BindingMode>,
    /// Generic arguments of path expressions (functions, constants, constructors).
    pub node_args: FxHashMap<ExprId, Args>,
    /// What a type-relative path (`Vec::new`) or a method call resolved to.
    pub type_dependent: FxHashMap<ExprId, Callee>,
    /// Overloaded operators: `a + b` on a type with `impl Add`, `a[i]`, `*a`, `-a`.
    pub overloaded: FxHashMap<ExprId, Callee>,
    /// Field accesses: the field's index.
    pub field_indices: FxHashMap<ExprId, usize>,
    /// Struct expressions and patterns: each written field's index, by position.
    pub struct_fields: FxHashMap<ExprId, Vec<usize>>,
    pub pat_fields: FxHashMap<PatId, Vec<usize>>,
    /// The variant a struct expression, tuple-struct or struct pattern refers to.
    pub variants: FxHashMap<u32, (DefId, usize)>,
    pub closures: Vec<Option<ClosureResult>>,
    /// Casts to check for validity at codegen (`as`).
    pub casts: Vec<(ExprId, Ty, Ty)>,
    /// `offset_of!`: the container type and each step (variant, field, field type).
    pub offset_of: FxHashMap<ExprId, (Ty, Vec<(u32, u32, Ty)>)>,
    /// Hidden types defined by this function, keyed by opaque owner and index.
    pub opaque_hidden: Vec<((hir::DefId, u32), Ty)>,
    /// What was taken to hold for coroutines of this body before it was known what they keep.
    pub coroutine_obligations: Vec<(TraitRef, Span)>,
    /// Patterns that are constants (`FOO`, `Self::MAX`, `Alignment::MIN`): the item and
    /// its arguments.
    pub pat_consts: FxHashMap<PatId, (DefId, Args)>,
    /// Unsafe blocks with nothing in them that asks for one, by their spans.
    pub idle_unsafe: Vec<Span>,
    pub tainted_by_errors: bool,
}

impl TypeckResults {
    fn empty(body: &hir::Body) -> TypeckResults {
        TypeckResults {
            expr_tys: vec![Ty::ERROR; body.exprs.len()],
            pat_tys: vec![Ty::ERROR; body.pats.len()],
            local_tys: vec![Ty::ERROR; body.locals.len()],
            closures: vec![None; body.closures.len()],
            ..TypeckResults::default()
        }
    }

    /// For a body whose types are asked for while they're being inferred.
    pub(crate) fn unknown(body: &hir::Body) -> TypeckResults {
        TypeckResults {
            tainted_by_errors: true,
            ..TypeckResults::empty(body)
        }
    }

    /// Does a binding in `pat` borrow what it matches?
    pub fn pat_has_ref(&self, body: &hir::Body, pat: PatId) -> bool {
        let mode = self.binding_modes.get(&pat);
        matches!(mode, Some(hir::BindingMode::Ref { .. }))
            || (body.pat_children(pat).into_iter()).any(|pat| self.pat_has_ref(body, pat))
    }

    /// Does a binding in `pat` borrow what it matches mutably?
    pub fn pat_has_ref_mut(&self, body: &hir::Body, pat: PatId) -> bool {
        matches!(
            self.binding_modes.get(&pat),
            Some(hir::BindingMode::Ref { mutable: true })
        ) || body
            .pat_children(pat)
            .into_iter()
            .any(|p| self.pat_has_ref_mut(body, p))
    }

    pub fn expr_ty(&self, e: ExprId) -> Ty {
        self.expr_tys[e.index()]
    }

    /// The type after adjustments.
    pub fn expr_ty_adjusted(&self, e: ExprId) -> Ty {
        match self.adjustments.get(&e).and_then(|a| a.last()) {
            Some(a) => a.target,
            None => self.expr_ty(e),
        }
    }

    pub fn pat_ty(&self, p: PatId) -> Ty {
        self.pat_tys[p.index()]
    }

    pub fn variant_of_expr(&self, e: ExprId) -> Option<(DefId, usize)> {
        self.variants.get(&e.0).copied()
    }

    pub fn variant_of_pat(&self, p: PatId) -> Option<(DefId, usize)> {
        self.variants.get(&(p.0 | 0x8000_0000)).copied()
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Expectation {
    None,
    HasType(Ty),
    /// `e as T`: a hint only (integer literals take it).
    Castable(Ty),
}

impl Expectation {
    fn only_has_type(self) -> Option<Ty> {
        match self {
            Expectation::HasType(t) => Some(t),
            _ => None,
        }
    }

    fn hint(self) -> Option<Ty> {
        match self {
            Expectation::HasType(t) | Expectation::Castable(t) => Some(t),
            Expectation::None => None,
        }
    }
}

struct LoopCtxt {
    /// The type `break` values coerce to, once there is one.
    break_ty: Option<Ty>,
    may_break: bool,
}

/// A predicate that must hold, with where it comes from.
#[derive(Clone)]
pub(crate) struct Obligation {
    pub predicate: Predicate,
    pub span: Span,
    /// The predicate as it was when it couldn't be decided: while it is the same, it
    /// still can't.
    stalled: Option<Predicate>,
    /// What it's needed for.
    origin: Option<std::rc::Rc<Origin>>,
}

impl Obligation {
    fn new(predicate: Predicate, span: Span) -> Obligation {
        Obligation {
            predicate,
            span,
            stalled: None,
            origin: None,
        }
    }

    fn origins(&self) -> impl Iterator<Item = &Origin> {
        std::iter::successors(self.origin.as_deref(), |o| o.origin.as_deref())
    }

    /// How often this is needed for `goal` itself.
    fn comes_from(&self, goal: (DefId, Args)) -> usize {
        self.origins().filter(|origin| origin.goal == goal).count()
    }
}

/// A trait with its arguments, or an associated type with those, that was replaced by what it
/// needs.
struct Origin {
    goal: (DefId, Args),
    origin: Option<std::rc::Rc<Origin>>,
}

/// How many goals can come of one another.
const MOST_ORIGINS: usize = 512;
/// More goals than any function has at once after some of them were replaced a few times.
const MOST_PENDING: usize = 50_000;

pub(crate) struct FnCtxt<'a, 'h> {
    pub tcx: &'a TyCtxt<'h>,
    pub body: &'h hir::Body,
    pub body_id: BodyId,
    pub owner: DefId,
    pub infcx: InferCtxt<'a>,
    pub env: std::sync::Arc<ParamEnv>,
    pub r: RefCell<TypeckResults>,
    obligations: RefCell<Vec<Obligation>>,
    /// Closures analyzed in a probe: their type's arguments were rolled back with it.
    pub(crate) unrecorded_closures: RefCell<Vec<usize>>,
    /// How closures are going to be called, by what they're for: one for an `F: FnOnce()` is
    /// no more than that, whatever its body does.
    pub(crate) wanted_kinds: RefCell<FxHashMap<usize, ClosureKind>>,
    /// Accepted `Fn*` obligations of closures whose kind wasn't known yet.
    assumed_kinds: RefCell<Vec<(Predicate, Span)>>,
    solver_cache: SolverCache,
    /// The return type of the body being checked (closures push theirs).
    ret_tys: RefCell<Vec<Ty>>,
    /// What the `AsyncFn` bound on the closure about to be checked says it evaluates to.
    awaited_output: Cell<Option<Ty>>,
    /// What the enclosing generator yields.
    yield_ty: Cell<Option<Ty>>,
    loops: RefCell<Vec<Option<LoopCtxt>>>,
    /// The expression currently being checked diverges (has type `!` or a diverging part).
    diverges: Cell<bool>,
    /// Inside `unsafe` (blocks or functions).
    in_unsafe: Cell<u32>,
    /// How often something was unsafe so far.
    unsafe_operations: Cell<u32>,
    /// The exact place being written or addressed, rather than read. This must
    /// not suppress checks on other expressions used to compute that place.
    union_place: Cell<Option<ExprId>>,
    raw_borrow_place: Cell<Option<ExprId>>,
    /// Closure signatures and kinds while checking (indexed like `body.closures`).
    closure_info: RefCell<Vec<Option<(FnSig, Option<ClosureKind>, Ty)>>>,
    /// The elements of `[x; N]` expressions, to check that they are `Copy` where that matters.
    repeats: RefCell<Vec<(ExprId, Ty, Const)>>,
    /// Variables constrained by a never coercion.
    diverging_vars: RefCell<Vec<Ty>>,
    /// Blocks with items (`use` in a function body) around the expression being checked,
    /// innermost last: their traits are in scope too.
    block_scopes: RefCell<Vec<urc_hir::DefId>>,
    /// Traits usable for method calls here.
    pub traits_in_scope: Vec<DefId>,
    /// While looking for what a failed lookup would have found.
    ignore_privacy: std::cell::Cell<bool>,
    /// Whether a type that dereferences to ever more was reported.
    derefs_forever: Cell<bool>,
    method_candidates:
        RefCell<FxHashMap<(Option<DefId>, Symbol), std::sync::Arc<[method::TraitMethodCandidate]>>>,
}

pub fn check_body(tcx: &TyCtxt<'_>, body_id: BodyId) -> TypeckResults {
    let body = tcx.hir.body(body_id);
    let owner = body.owner;
    let generic_consts = || {
        ["generic_const_exprs", "min_generic_const_args"]
            .iter()
            .any(|feature| tcx.hir.has_feature_for(owner, feature))
    };
    // An array length can't use the parameters around it, so what is asked of them says nothing.
    let env = match body.kind {
        hir::BodyKind::AnonConst if !generic_consts() => std::sync::Arc::new(ParamEnv {
            def: Some(owner),
            preds: Vec::new(),
        }),
        _ => ParamEnv::for_item(tcx, owner),
    };
    let mut traits_in_scope = tcx
        .hir
        .traits_in_scope
        .get(&body.scope)
        .cloned()
        .unwrap_or_default();
    // The trait being implemented or defined around the body is in scope (as in rustc):
    // `"…".fmt(f)` in `impl fmt::Display for E` needs no `use fmt::Display`.
    let mut cur = Some(owner);
    while let Some(d) = cur {
        match tcx.hir.def_kind(d) {
            urc_hir::DefKind::Impl { of_trait: true } => {
                if let Some(tr) = tcx.impl_trait_ref(d)
                    && !traits_in_scope.contains(&tr.def)
                {
                    traits_in_scope.push(tr.def);
                }
                break;
            }
            urc_hir::DefKind::Trait => {
                if !traits_in_scope.contains(&d) {
                    traits_in_scope.push(d);
                }
                break;
            }
            urc_hir::DefKind::Impl { .. } | urc_hir::DefKind::Mod => break,
            _ => cur = tcx.hir.parent(d),
        }
    }
    let fcx = FnCtxt {
        tcx,
        body,
        body_id,
        owner,
        infcx: InferCtxt::new(tcx),
        env,
        r: RefCell::new(TypeckResults::empty(body)),
        obligations: RefCell::new(Vec::new()),
        unrecorded_closures: RefCell::new(Vec::new()),
        wanted_kinds: RefCell::default(),
        assumed_kinds: RefCell::new(Vec::new()),
        solver_cache: SolverCache::default(),
        ret_tys: RefCell::new(Vec::new()),
        awaited_output: Cell::new(None),
        yield_ty: Cell::new(None),
        loops: RefCell::new((0..body.loops.len()).map(|_| None).collect()),
        diverges: Cell::new(false),
        in_unsafe: Cell::new(0),
        unsafe_operations: Cell::new(0),
        union_place: Cell::new(None),
        raw_borrow_place: Cell::new(None),
        closure_info: RefCell::new(vec![None; body.closures.len()]),
        repeats: RefCell::new(Vec::new()),
        diverging_vars: RefCell::new(Vec::new()),
        block_scopes: RefCell::new(Vec::new()),
        traits_in_scope,
        ignore_privacy: std::cell::Cell::new(false),
        derefs_forever: Cell::new(false),
        method_candidates: RefCell::new(FxHashMap::default()),
    };
    fcx.check();
    fcx.writeback()
}

impl<'a, 'h> FnCtxt<'a, 'h> {
    pub(crate) fn emit(&self, d: Diag) {
        self.r.borrow_mut().tainted_by_errors = true;
        self.tcx.emit(d);
    }

    pub(crate) fn err(&self, span: Span, msg: impl Into<String>) {
        self.emit(Diag::error(msg).span(span, ""));
    }

    pub(crate) fn tainted(&self) -> bool {
        self.r.borrow().tainted_by_errors
    }

    pub(crate) fn solver(&self) -> Solver<'_, 'h> {
        Solver::new(self.tcx, &self.infcx, &self.env, self).with_cache(&self.solver_cache)
    }

    pub(crate) fn next_ty_var(&self, span: Span) -> Ty {
        self.infcx.new_ty_var(span)
    }

    pub(crate) fn resolve(&self, t: Ty) -> Ty {
        self.infcx.resolve_vars(t)
    }

    pub(crate) fn shallow(&self, t: Ty) -> Ty {
        self.infcx.shallow_resolve(t)
    }

    /// Resolves what can be resolved, normalizing projections, and retries pending
    /// obligations if the type is still a variable.
    pub(crate) fn structurally_resolve(&self, t: Ty) -> Ty {
        let t = self.normalize(self.shallow(t));
        let t = self.shallow(t);
        if t.is_ty_var() {
            self.select_where_possible();
            return self.shallow(t);
        }
        t
    }

    /// The traits whose methods are callable here: the body's, and those its innermost
    /// block with items imports.
    pub(crate) fn traits_here(&self) -> Vec<urc_hir::DefId> {
        let mut traits = self.traits_in_scope.clone();
        if let Some(b) = self.block_scopes.borrow().last()
            && let Some(more) = self.tcx.hir.traits_in_scope.get(b)
        {
            for &t in more {
                if !traits.contains(&t) {
                    traits.push(t);
                }
            }
        }
        traits
    }

    pub(crate) fn register(&self, p: Predicate, span: Span) {
        self.obligations.borrow_mut().push(Obligation::new(p, span));
    }

    /// Replaces opaque types defined by this body with inference variables bound by
    /// what the opaque type declares (`-> impl FnMut(u8)`: `?T: FnMut<(u8,)>`).
    fn instantiate_opaques(&self, t: Ty, span: Span) -> Ty {
        struct Inst<'f, 'a, 'h> {
            fcx: &'f FnCtxt<'a, 'h>,
            span: Span,
        }
        impl crate::fold::TypeFolder for Inst<'_, '_, '_> {
            fn fold_ty(&mut self, t: Ty) -> Ty {
                if let TyKind::Alias(AliasKind::Opaque, a) = *t.kind()
                    && (a.def == self.fcx.owner
                        || (distinct_params(a.args)
                            && self
                                .fcx
                                .tcx
                                .hir
                                .get_item(self.fcx.owner)
                                .is_some_and(|i| i.attrs.define_opaque.contains(&a.def))))
                {
                    let known = self.fcx.infcx.defined_opaques();
                    if let Some(known) = known.iter().find(|known| {
                        known.key == (a.def, a.index)
                            && (a.def == self.fcx.owner || known.args == a.args)
                    }) {
                        return known.hidden;
                    }
                    let v = (self.fcx.infcx).define_opaque((a.def, a.index), a.args, self.span);
                    // The bounds mention the opaque type itself, now the variable (it's
                    // recorded above), and maybe nested ones (`impl Iterator<Item = impl Ord>`).
                    for p in self.fcx.tcx.opaque_bounds(a.def, a.index) {
                        let p = crate::fold::fold_predicate(p.subst(a.args), self);
                        self.fcx.register(p, self.span);
                    }
                    return v;
                }
                if !t.has_aliases() {
                    return t;
                }
                crate::fold::super_fold_ty(t, self)
            }
        }
        if !t.has_aliases() {
            return t;
        }
        crate::fold::TypeFolder::fold_ty(&mut Inst { fcx: self, span }, t)
    }

    pub(crate) fn register_trait(&self, def: DefId, args: Args, span: Span) {
        self.register(Predicate::Trait(TraitRef::new(def, args)), span);
    }

    /// Requires `T: Sized` (if the lang item exists).
    pub(crate) fn require_sized(&self, t: Ty, span: Span) {
        if let Some(s) = self.tcx.lang_item("sized") {
            self.register_trait(s, Args::from_tys(&[t]), span);
        }
    }

    pub(crate) fn type_is_sized(&self, t: Ty) -> bool {
        if let Some(s) = self.tcx.lang_item("sized") {
            let pred = Predicate::Trait(TraitRef::new(s, Args::from_tys(&[t])));
            self.solver().evaluate(pred) != crate::traits::Eval::Fails
        } else {
            true
        }
    }

    /// Normalizes projections (registering obligations for those not decidable yet).
    pub(crate) fn normalize(&self, t: Ty) -> Ty {
        // An inference variable can already be bound to a projection.
        let t = self.resolve(t);
        if !t.can_normalize() {
            return t;
        }
        let mut pending = Vec::new();
        let n = self.solver().normalize(t, &mut pending);
        for p in pending {
            self.register(p, Span::DUMMY);
        }
        n
    }

    pub(crate) fn normalize_sig(&self, sig: FnSig) -> FnSig {
        if sig.inputs_and_output.flags() & (flags::HAS_ALIAS | flags::HAS_UNEVALUATED) == 0 {
            return sig;
        }
        let types =
            crate::fold::fold_slice(sig.inputs_and_output.as_slice(), |ty| self.normalize(ty));
        FnSig {
            inputs_and_output: types.map_or(sig.inputs_and_output, |types| TyList::new(&types)),
            ..sig
        }
    }

    /// `expected` and `actual` must be the same type; reports a mismatch.
    pub(crate) fn demand_eq(&self, span: Span, expected: Ty, actual: Ty) -> bool {
        match self.infcx.unify(expected, actual) {
            Ok(()) => true,
            Err(e) => {
                self.report_mismatch(span, expected, actual, e);
                false
            }
        }
    }

    pub(crate) fn report_mismatch(&self, span: Span, expected: Ty, actual: Ty, _e: TypeError) {
        let (exp, act) = (self.resolve(expected), self.resolve(actual));
        if exp.has_errors() || act.has_errors() {
            self.r.borrow_mut().tainted_by_errors = true;
            return;
        }
        let span = if span == Span::DUMMY {
            self.body.span
        } else {
            span
        };
        self.emit(
            Diag::error("mismatched types")
                .code("E0308")
                .span(span, format!("expected `{exp}`, found `{act}`")),
        );
    }

    // ---------------------------------------------------------------------------------------
    // Obligations

    /// What `f` does counts only if it's `Ok`, also what it found out has to hold.
    pub(crate) fn attempt<T, E>(&self, f: impl FnOnce() -> Result<T, E>) -> Result<T, E> {
        let obligations = self.obligations.borrow().clone();
        let result = self.infcx.commit_if_ok(f);
        if result.is_err() {
            *self.obligations.borrow_mut() = obligations;
        }
        result
    }

    /// Processes the obligation queue until nothing more can be decided.
    pub(crate) fn select_where_possible(&self) {
        self.record_closures();
        let mut rounds = 0;
        // Auto traits already replaced by what they need. `Node<{integer}>: Send` can need itself
        // by way of an `Arc<Node<{integer}>>`, which then holds if everything else does.
        let mut expanded = urc_span::FxHashSet::default();
        // The same for other goals, but these can't need themselves. A parser made of parsers
        // needs that each is one, that its output is this and that its error is that, which
        // all need the same of its parts.
        let mut known = urc_span::FxHashMap::default();
        loop {
            rounds += 1;
            let pending = std::mem::take(&mut *self.obligations.borrow_mut());
            if pending.is_empty() || rounds > 64 {
                *self.obligations.borrow_mut() = pending;
                return;
            }
            let n = pending.len();
            // `W<?A>: Trait` for `W<(W<?A>, W<?B>)>: Trait`: ever more of them.
            if n > MOST_PENDING && rounds > 12 {
                self.report_overflow(pending.last().unwrap());
                return;
            }
            let mut progress = false;
            let mut keep = Vec::new();
            for mut obligation in pending {
                let (p, span) = (obligation.predicate, obligation.span);
                let now = self.stall_state(p);
                if now.is_some() && now == obligation.stalled {
                    keep.push(obligation);
                    continue;
                }
                let auto_goal = match p {
                    Predicate::Trait(tr) if self.tcx.is_auto_trait(tr.def) => {
                        Some(self.infcx.resolve_trait_ref(tr))
                    }
                    _ => None,
                };
                if auto_goal.is_some_and(|goal| expanded.contains(&goal)) {
                    progress = true;
                    continue;
                }
                let goal = match now {
                    Some(Predicate::Trait(tr)) if auto_goal.is_none() => Some((tr.def, tr.args)),
                    Some(Predicate::Projection(alias, _)) => Some((alias.def, alias.args)),
                    _ => None,
                };
                if let Some(goal) = goal
                    && let Some(&answer) = known.get(&goal)
                    && obligation.comes_from(goal) == 0
                {
                    let same = match (p, answer) {
                        (Predicate::Projection(_, ty), Some(answer)) => {
                            let agree = || self.infcx.unify(ty, answer);
                            self.infcx.commit_if_ok(agree).is_ok()
                        }
                        _ => true,
                    };
                    if same {
                        progress = true;
                        continue;
                    }
                }
                // It needs itself, or ever more.
                let is_endless = goal.is_some_and(|goal| {
                    let most = match p {
                        Predicate::Trait(_) => 0,
                        _ => 2,
                    };
                    obligation.comes_from(goal) > most
                }) || obligation.origins().count() > MOST_ORIGINS;
                if is_endless {
                    self.report_overflow(&obligation);
                    self.obligations.borrow_mut().clear();
                    return;
                }
                let unfinished = crate::UNFINISHED.get();
                match self.process_obligation(p, span) {
                    ObligationResult::Done(nested) => {
                        progress = true;
                        expanded.extend(auto_goal);
                        let mut origin = obligation.origin.clone();
                        if let Some(goal) = goal {
                            let answer = match p {
                                Predicate::Projection(_, ty) => Some(self.resolve(ty)),
                                _ => None,
                            };
                            known.insert(goal, answer);
                            origin = Some(std::rc::Rc::new(Origin { goal, origin }));
                        }
                        if unfinished != crate::UNFINISHED.get()
                            && let Predicate::Trait(goal) = p
                        {
                            let mut results = self.r.borrow_mut();
                            results.coroutine_obligations.push((goal, span));
                        }
                        for n in nested {
                            self.obligations.borrow_mut().push(Obligation {
                                origin: origin.clone(),
                                ..Obligation::new(n, span)
                            });
                        }
                    }
                    ObligationResult::Stuck => {
                        // Trying can have learned something too.
                        obligation.stalled = now.filter(|_| self.stall_state(p) == now);
                        keep.push(obligation);
                    }
                    ObligationResult::Error => {
                        progress = true;
                        self.report_unsatisfied(p, span);
                    }
                }
            }
            let mut obligations = self.obligations.borrow_mut();
            let added = !obligations.is_empty();
            keep.append(&mut obligations);
            *obligations = keep;
            if !progress && !added {
                return;
            }
            if obligations.len() == n && !added && !progress {
                return;
            }
        }
    }

    fn report_overflow(&self, obligation: &Obligation) {
        let first = obligation.origins().last().map(|origin| origin.goal);
        let of_trait = |(def, args)| TraitRef::new(def, args);
        let what = match (first, obligation.predicate) {
            (Some(goal), _) if self.tcx.is_trait(goal.0) => Some(of_trait(goal)),
            (None, Predicate::Trait(tr)) => Some(self.infcx.resolve_trait_ref(tr)),
            _ => None,
        };
        let what = match what {
            Some(tr) => format!("{}: {}", tr.self_ty(), self.trait_name(tr)),
            None => crate::traits::pred_to_string(self.tcx, obligation.predicate),
        };
        let message = format!("overflow evaluating the requirement `{what}`");
        self.emit(Diag::error(message).code("E0275").span(obligation.span, ""));
    }

    /// `Trait<A, B>`: with the arguments after `Self`.
    fn trait_name(&self, tr: TraitRef) -> String {
        let name = self.tcx.def_path(tr.def);
        let rest = tr.args.as_slice().iter().skip(1).map(|arg| match arg {
            GenericArg::Ty(ty) => ty.to_string(),
            GenericArg::Const(c) => format!("{c:?}"),
        });
        match rest.collect::<Vec<_>>() {
            rest if rest.is_empty() => name,
            rest => format!("{name}<{}>", rest.join(", ")),
        }
    }

    /// What deciding `p` depends on, or `None` if that isn't only its types.
    fn stall_state(&self, p: Predicate) -> Option<Predicate> {
        match p {
            Predicate::Trait(tr) => {
                let tr = self.infcx.resolve_trait_ref(tr);
                // These look into closures, which can be analyzed at any time.
                let structural = self.tcx.is_auto_trait(tr.def)
                    || ["copy", "clone", "trivial_clone"]
                        .iter()
                        .any(|name| self.tcx.lang_item(name) == Some(tr.def));
                let open = tr.args.flags() & flags::NEEDS_CLOSURE_INFO != 0;
                (!structural || !open).then_some(Predicate::Trait(tr))
            }
            Predicate::Projection(alias, ty) => Some(Predicate::Projection(
                AliasTy {
                    args: self.infcx.resolve_args(alias.args),
                    ..alias
                },
                self.resolve(ty),
            )),
            _ => None,
        }
    }

    fn process_obligation(&self, p: Predicate, span: Span) -> ObligationResult {
        match p {
            Predicate::Trait(tr) => {
                let solver = self.solver();
                let resolved = self.infcx.resolve_trait_ref(tr);
                if self.tcx.is_auto_trait(resolved.def) && !resolved.args.has_infer() {
                    match solver.evaluate(Predicate::Trait(resolved)) {
                        crate::traits::Eval::Holds => return ObligationResult::Done(Vec::new()),
                        crate::traits::Eval::Fails => return ObligationResult::Error,
                        crate::traits::Eval::Ambiguous => {}
                    }
                }
                let r = self.infcx.commit_if_ok(|| match solver.select(tr) {
                    SelectResult::Ok(sel) => Ok(Ok(sel.nested)),
                    SelectResult::Ambiguous => Err(true),
                    SelectResult::Err => Err(false),
                });
                match r {
                    Ok(Ok(nested)) => {
                        if let TyKind::Closure(c, args) = *self.shallow(resolved.self_ty()).kind()
                            && self
                                .tcx
                                .fn_trait_kind(resolved.def)
                                .is_some_and(|kind| kind != ClosureKind::FnOnce)
                            && crate::traits::ClosureInfo::closure_kind(self, c, args).is_none()
                        {
                            let mut assumed = self.assumed_kinds.borrow_mut();
                            assumed.push((Predicate::Trait(resolved), span));
                        }
                        ObligationResult::Done(nested)
                    }
                    Ok(Err(())) => ObligationResult::Error,
                    Err(true) => ObligationResult::Stuck,
                    Err(false) => ObligationResult::Error,
                }
            }
            Predicate::Projection(alias, ty) => {
                let solver = self.solver();
                match solver.project(alias) {
                    Projected::Normalized(t, nested) => {
                        let mut pending = Vec::new();
                        let t = solver.normalize(t, &mut pending);
                        // The other side in normal form too (a variable may hold an
                        // unnormalized projection).
                        let ty = solver.normalize_keep(self.resolve(ty));
                        if self.infcx.commit_if_ok(|| self.infcx.unify(t, ty)).is_err() {
                            // Another argument may still determine a type used
                            // by this projection. Do not treat its unresolved
                            // alias as a concrete type mismatch yet.
                            if (t.has_aliases() || ty.has_aliases())
                                && (t.has_infer() || ty.has_infer())
                            {
                                return ObligationResult::Stuck;
                            }
                            self.report_mismatch(span, ty, t, TypeError::Mismatch(ty, t));
                        }
                        let mut all = nested;
                        all.extend(pending);
                        ObligationResult::Done(all)
                    }
                    Projected::Rigid => {
                        let a = Ty::new(TyKind::Alias(AliasKind::Projection, alias));
                        let ty = solver.normalize_keep(self.resolve(ty));
                        let _ = self.infcx.unify(a, ty);
                        ObligationResult::Done(Vec::new())
                    }
                    Projected::Ambiguous => ObligationResult::Stuck,
                    Projected::Error => ObligationResult::Error,
                }
            }
            Predicate::NegTrait(_) | Predicate::MaybeSized(_) => ObligationResult::Done(Vec::new()),
        }
    }

    pub(crate) fn evaluate(&self, p: Predicate) -> Eval {
        self.solver().evaluate(p)
    }

    fn report_unsatisfied(&self, p: Predicate, span: Span) {
        if self.tainted() {
            // After another error, unsatisfied bounds are usually its consequence.
            let resolved = match p {
                Predicate::Trait(t) => self
                    .infcx
                    .resolve_args(t.args)
                    .as_slice()
                    .iter()
                    .any(|a| a.as_ty().is_some_and(|t| t.has_errors())),
                _ => false,
            };
            if resolved {
                return;
            }
        }
        match p {
            Predicate::Trait(tr) => {
                let tr = self.infcx.resolve_trait_ref(tr);
                let self_ty = tr.self_ty();
                if self_ty.has_errors() {
                    return;
                }
                if self.tcx.is_auto_trait(tr.def) && self.tcx.is_coroutine(self_ty) {
                    self.emit(self.tcx.unsafe_future(tr).span(span, ""));
                    return;
                }
                let trait_name = self.trait_name(tr);
                let msg = if Some(tr.def) == self.tcx.lang_item("sized") {
                    format!(
                        "the size for values of type `{self_ty}` cannot be known at compilation time"
                    )
                } else {
                    format!("the trait bound `{self_ty}: {trait_name}` is not satisfied")
                };
                let err_span = if span.is_dummy() {
                    self.tcx.hir.span(self.owner)
                } else {
                    span
                };
                self.emit(
                    Diag::error(msg)
                        .code("E0277")
                        .span(
                            err_span,
                            format!("the trait `{trait_name}` is not implemented for `{self_ty}`"),
                        )
                        .note(format!(
                            "while checking `{}`",
                            self.tcx.def_path(self.owner)
                        )),
                );
            }
            Predicate::Projection(alias, ty) => {
                let ty = self.resolve(ty);
                self.emit(
                    Diag::error(format!(
                        "type mismatch resolving `{} == {ty}`",
                        self.tcx.def_path(alias.def)
                    ))
                    .code("E0271")
                    .span(span, ""),
                );
            }
            _ => {}
        }
    }

    // ---------------------------------------------------------------------------------------
    // The body

    fn check(&self) {
        let body = self.body;
        let item = self.tcx.hir.get_item(self.owner);
        let is_unsafe_fn =
            matches!(item.map(|i| &i.kind), Some(hir::ItemKind::Fn(f)) if f.sig.safety_unsafe);
        if is_unsafe_fn {
            self.in_unsafe.set(1);
        }
        match body.kind {
            hir::BodyKind::Fn => {
                let sig = self.normalize_sig(self.tcx.fn_sig(self.owner));
                // The function defines its `impl Trait` return types: inferred here.
                self.infcx.define_opaques_of(self.owner);
                let ret = self.normalize(self.tcx.own_output(self.owner));
                let mut ret = self.instantiate_opaques(ret, body.span);
                if let TyKind::Coroutine(_, args) = *ret.kind() {
                    if let Some(s) = crate::traits::closure_sig_from_args(args) {
                        ret = self.instantiate_opaques(s.output(), body.span);
                    }
                }
                self.ret_tys.borrow_mut().push(ret);
                for (i, &p) in body.params.iter().enumerate() {
                    let mut ty = sig.inputs().get(i).copied().unwrap_or(Ty::ERROR);
                    // A named opaque type this function defines is transparent in it. Its own
                    // `impl Trait` parameters are generic parameters.
                    if item.is_some_and(|item| !item.attrs.define_opaque.is_empty()) {
                        ty = self.instantiate_opaques(ty, body.pat(p).span);
                    }
                    self.check_pat_top(p, ty, true);
                    let allow_unsized = self
                        .tcx
                        .hir
                        .has_feature_for(self.owner, "unsized_fn_params")
                        || self.tcx.hir.has_feature_for(self.owner, "unsized_locals")
                        || self.tcx.hir.def_names.get(self.owner.0 as usize)
                            == Some(&urc_span::Symbol::intern("forget_unsized"));
                    // The check of the function's signature says so, where it's made.
                    if !allow_unsized && !self.tcx.is_validated(self.owner) {
                        self.require_sized(ty, body.pat(p).span);
                    }
                }
                self.check_expr_coercible_to(body.value, ret);
            }
            hir::BodyKind::Const | hir::BodyKind::Static => {
                let ty = self.normalize(self.tcx.type_of(self.owner));
                self.ret_tys.borrow_mut().push(ty);
                self.check_expr_coercible_to(body.value, ty);
            }
            hir::BodyKind::FieldDefault { variant, field } => {
                let adt = self.tcx.adt_def(self.owner);
                let ty = self.normalize(adt.variants[variant as usize].fields[field as usize].ty);
                self.ret_tys.borrow_mut().push(ty);
                self.check_expr_coercible_to(body.value, ty);
            }
            hir::BodyKind::AnonConst => match self.tcx.anon_const_type(self.body_id) {
                Some(ty) => {
                    self.ret_tys.borrow_mut().push(ty);
                    self.check_expr_coercible_to(body.value, ty);
                }
                None => {
                    // Its type wasn't come across: `usize` when nothing says otherwise.
                    self.ret_tys.borrow_mut().push(Ty::USIZE);
                    let ty = self.check_expr_with(body.value, Expectation::None);
                    let ty = self.shallow(ty);
                    if ty.is_ty_var() || matches!(ty.kind(), TyKind::Infer(InferTy::IntVar(_))) {
                        let _ = self.infcx.unify(ty, Ty::USIZE);
                    }
                }
            },
        }
        self.select_where_possible();
        self.analyze_closures(false);
        self.check_repeats();
        self.select_where_possible();
        self.fallback();
        self.select_where_possible();
        self.check_opaque_uses();
        self.analyze_closures(true);
        self.select_where_possible();
        self.check_assumed_kinds();
        self.check_casts();
        self.select_where_possible();
        self.report_ambiguities();
    }

    /// `[x; N]` copies `x` unless `x` is a constant or needed once at most.
    fn check_repeats(&self) {
        let Some(copy) = self.tcx.lang_item("copy") else {
            return;
        };
        for (x, ty, len) in self.repeats.take() {
            let constant = match &self.body.expr(x).kind {
                hir::ExprKind::ConstBlock(_) => true,
                hir::ExprKind::Path(hir::QPath::Resolved(_, path)) => matches!(
                    path.res,
                    hir::Res::Def(hir::DefKind::Const | hir::DefKind::AssocConst, _)
                ),
                hir::ExprKind::Path(_) => {
                    (self.r.borrow().type_dependent.get(&x)).is_some_and(|item| {
                        self.tcx.hir.def_kind(item.def) == hir::DefKind::AssocConst
                    })
                }
                _ => false,
            };
            let len = self.infcx.resolve_const(len);
            if !constant
                && !matches!(len.kind(), ConstKind::Infer(..))
                && len.try_to_usize().is_none_or(|n| n > 1)
            {
                let tr = TraitRef::new(copy, Args::from_tys(&[ty]));
                self.register(Predicate::Trait(tr), self.span(x));
            }
        }
    }

    /// Closures were taken to implement what was asked of them before their kind was known.
    fn check_assumed_kinds(&self) {
        for (p, span) in self.assumed_kinds.take() {
            if self.solver().evaluate(p) == crate::traits::Eval::Fails {
                self.report_unsatisfied(p, span);
            }
        }
    }

    /// A function that uses its own `impl Trait` type with other arguments than its parameters
    /// (`f(&x)` in `f<T>(x: T) -> impl Sized`) gets what the type hides for those.
    fn check_opaque_uses(&self) {
        let opaques = self.infcx.defined_opaques();
        for (i, opaque) in opaques.iter().enumerate() {
            let own = |other: &&DefinedOpaque| other.key == opaque.key;
            let definition = opaques.iter().find(own).unwrap_or(opaque);
            if opaque.key.0 != self.owner || opaques[..i].iter().all(|other| !own(&other)) {
                continue;
            }
            let hidden = self.resolve(definition.hidden);
            if !hidden.has_infer() {
                self.demand_eq(self.body.span, hidden.subst(opaque.args), opaque.hidden);
            }
        }
    }

    /// Default numeric variables and unresolved never-coercion targets.
    fn fallback(&self) {
        self.default_to_f32();
        self.infcx.default_numeric_vars();
        let krate = self.tcx.hir.def_krates[self.owner.0 as usize];
        let edition = self.tcx.hir.crate_editions[krate as usize];
        for &v in self.diverging_vars.borrow().iter() {
            if let TyKind::Infer(InferTy::TyVar(n)) = *self.shallow(v).kind() {
                // Before edition 2024 this is `()` in a stable release and `!` in newer ones,
                // so take `!` where only that works.
                let unit = edition < urc_span::Edition::E2024
                    && (self.fallback_works(n, Ty::UNIT) || !self.fallback_works(n, Ty::NEVER));
                let fallback = if unit { Ty::UNIT } else { Ty::NEVER };
                self.infcx.force_ty_var(n, fallback);
            }
        }
    }

    /// Whether nothing asked of a type variable fails if it is `ty`.
    fn fallback_works(&self, var: u32, ty: Ty) -> bool {
        self.infcx.probe(|| {
            self.infcx.force_ty_var(var, ty);
            (self.obligations.borrow().iter()).all(|o| self.evaluate(o.predicate) != Eval::Fails)
        })
    }

    /// A float literal that must convert into an `f32` is one, as `f64` never does.
    fn default_to_f32(&self) {
        let Some(from) = self.tcx.lang_item("From") else {
            return;
        };
        for o in self.obligations.borrow().iter() {
            if let Predicate::Trait(tr) = o.predicate
                && tr.def == from
                && self.shallow(tr.self_ty()) == Ty::F32
                && let source = self.shallow(tr.args.ty(1))
                && matches!(source.kind(), TyKind::Infer(InferTy::FloatVar(_)))
            {
                let _ = self.infcx.unify(source, Ty::F32);
            }
        }
    }

    fn report_ambiguities(&self) {
        let pending = std::mem::take(&mut *self.obligations.borrow_mut());
        for Obligation {
            predicate: p, span, ..
        } in pending
        {
            if self.tainted() {
                break;
            }
            match p {
                Predicate::Trait(tr) => {
                    let tr = self.infcx.resolve_trait_ref(tr);
                    if tr.self_ty().has_infer() {
                        self.emit(Diag::error("type annotations needed").code("E0282").span(
                            span,
                            format!(
                                "cannot infer type for `{}`: self_ty={}, args={:?}",
                                self.tcx.def_path(tr.def),
                                self.infcx.shallow_resolve(tr.self_ty()),
                                tr.args
                            ),
                        ));
                    } else {
                        self.report_unsatisfied(p, span);
                    }
                }
                Predicate::Projection(..) => {}
                _ => {}
            }
        }
    }

    pub(crate) fn enter_unsafe<R>(&self, block: Span, f: impl FnOnce() -> R) -> R {
        // An unsafe function's own is 1.
        const BLOCK: u32 = 2;
        let (around, before) = (self.in_unsafe.get(), self.unsafe_operations.get());
        self.in_unsafe.set(around + BLOCK);
        let r = f();
        self.in_unsafe.set(around);
        if around >= BLOCK || self.unsafe_operations.get() == before {
            self.r.borrow_mut().idle_unsafe.push(block);
        }
        r
    }

    pub(crate) fn require_unsafe_call(&self, def: DefId, span: Span) {
        if span.expn_edition().unwrap_or(urc_span::Edition::E2024) < urc_span::Edition::E2024
            && self.tcx.hir.get_item(def).is_some_and(|item| {
                item.attrs
                    .rustc
                    .iter()
                    .any(|name| name.as_str() == "rustc_deprecated_safe_2024")
            })
        {
            self.unsafe_operations.set(self.unsafe_operations.get() + 1);
            return;
        }
        self.require_unsafe(span, "call to unsafe function");
    }

    pub(crate) fn require_unsafe(&self, span: Span, what: &str) {
        self.unsafe_operations.set(self.unsafe_operations.get() + 1);
        if self.in_unsafe.get() == 0 {
            self.emit(
                Diag::error(format!(
                    "{what} is unsafe and requires unsafe function or block"
                ))
                .code("E0133")
                .span(span, what.to_string()),
            );
        }
    }

    // ---------------------------------------------------------------------------------------
    // Writeback

    fn writeback(self) -> TypeckResults {
        let mut r = self.r.into_inner();
        let infcx = &self.infcx;
        for (goal, _) in &mut r.coroutine_obligations {
            goal.args = crate::fold::fold_args(infcx.resolve_args(goal.args), &mut Erased);
        }
        let mut seen = urc_span::FxHashSet::default();
        r.coroutine_obligations.retain(|goal| seen.insert(*goal));
        r.opaque_hidden = (infcx.defined_opaques().into_iter())
            .map(|DefinedOpaque { key, args, hidden }| {
                let mut hidden = erase_infer(infcx.resolve_vars(hidden));
                // In terms of the alias's own parameters.
                let mut captures = false;
                if key.0 != self.owner && hidden.has_params() {
                    let mut names = crate::fold::ParamsOf {
                        used: args,
                        own: self.tcx.identity_args(key.0),
                        unknown: false,
                    };
                    hidden = crate::fold::TypeFolder::fold_ty(&mut names, hidden);
                    captures = names.unknown;
                }
                if captures {
                    self.tcx.emit(
                        Diag::error(
                            "hidden type captures a generic parameter outside its opaque alias",
                        )
                        .code("E0700")
                        .span(self.body.span, "generic capture in a named opaque type"),
                    );
                }
                (key, hidden)
            })
            .collect();
        let mut unresolved_reported = r.tainted_by_errors;
        let mut fix = |t: Ty, span: Span, r_tainted: &mut bool| -> Ty {
            let t = infcx.resolve_vars(t);
            if t.has_infer() {
                if !unresolved_reported && !*r_tainted {
                    self.tcx.emit(
                        Diag::error("type annotations needed")
                            .code("E0282")
                            .span(span, format!("cannot infer type in writeback: {:?}", t)),
                    );
                    unresolved_reported = true;
                    *r_tainted = true;
                }
                return erase_infer(t);
            }
            t
        };
        let mut tainted = r.tainted_by_errors;
        for (i, t) in r.expr_tys.iter_mut().enumerate() {
            *t = fix(*t, self.body.exprs[i].span, &mut tainted);
        }
        for (i, t) in r.pat_tys.iter_mut().enumerate() {
            *t = fix(*t, self.body.pats[i].span, &mut tainted);
        }
        for (i, t) in r.local_tys.iter_mut().enumerate() {
            *t = fix(*t, self.body.locals[i].span, &mut tainted);
        }
        for adjs in r.adjustments.values_mut() {
            for a in adjs.iter_mut() {
                a.target = erase_infer(infcx.resolve_vars(a.target));
                if let Adjust::Deref(Some(d)) = &mut a.kind {
                    d.args = infcx.resolve_args(d.args);
                }
            }
        }
        for tys in r.pat_adjustments.values_mut() {
            for t in tys.iter_mut() {
                *t = erase_infer(infcx.resolve_vars(*t));
            }
        }
        for a in r.node_args.values_mut() {
            *a = erase_args(infcx.resolve_args(*a));
        }
        for c in r
            .type_dependent
            .values_mut()
            .chain(r.overloaded.values_mut())
        {
            c.args = erase_args(infcx.resolve_args(c.args));
        }
        // Operators whose operand types weren't known yet: built in after all.
        let expr_tys = &r.expr_tys;
        let adjustments = &r.adjustments;
        let operand = |e: ExprId| {
            let adjusted = adjustments.get(&e).and_then(|a| a.last());
            adjusted.map_or(expr_tys[e.index()], |a| a.target)
        };
        r.overloaded.retain(|&e, _| match self.body.expr(e).kind {
            hir::ExprKind::Binary(op, l, rhs) | hir::ExprKind::AssignOp(op, l, rhs) => {
                let (l, rhs) = (operand(l), operand(rhs));
                let shift = matches!(op, hir::BinOpKind::Shl | hir::BinOpKind::Shr);
                !((l == rhs || shift)
                    && !matches!(l.kind(), TyKind::RawPtr(..))
                    && op::builtin_binop(op, l, rhs))
            }
            _ => true,
        });
        for (_, from, to) in r.casts.iter_mut() {
            *from = erase_infer(infcx.resolve_vars(*from));
            *to = erase_infer(infcx.resolve_vars(*to));
        }
        for (_, a) in r.pat_consts.values_mut() {
            *a = erase_args(infcx.resolve_args(*a));
        }
        for (container, steps) in r.offset_of.values_mut() {
            *container = erase_infer(infcx.resolve_vars(*container));
            for (_, _, t) in steps.iter_mut() {
                *t = erase_infer(infcx.resolve_vars(*t));
            }
        }
        let infos = self.closure_info.borrow();
        for (i, c) in r.closures.iter_mut().enumerate() {
            if let Some(c) = c {
                let tys: Vec<Ty> = c
                    .sig
                    .inputs_and_output
                    .as_slice()
                    .iter()
                    .map(|&t| erase_infer(infcx.resolve_vars(t)))
                    .collect();
                c.sig = FnSig {
                    inputs_and_output: TyList::new(&tys),
                    ..c.sig
                };
                c.ty = erase_infer(infcx.resolve_vars(c.ty));
                for u in c.upvars.iter_mut() {
                    u.ty = erase_infer(infcx.resolve_vars(u.ty));
                    for proj in u.projs.iter_mut() {
                        let (CaptureProj::Deref(ty) | CaptureProj::Field(_, ty)) = proj;
                        *ty = erase_infer(infcx.resolve_vars(*ty));
                    }
                }
            } else if let Some((sig, kind, ty)) = infos[i] {
                *c = Some(ClosureResult {
                    kind: kind.unwrap_or(ClosureKind::Fn),
                    sig,
                    upvars: Vec::new(),
                    mentioned: Vec::new(),
                    ty: erase_infer(infcx.resolve_vars(ty)),
                });
            }
        }
        r.tainted_by_errors |= tainted;
        r
    }
}

enum ObligationResult {
    Done(Vec<Predicate>),
    Stuck,
    Error,
}

/// Unresolved variables after reporting become errors.
/// Replaces what's left of inference variables.
struct Erased;
impl crate::fold::TypeFolder for Erased {
    fn fold_ty(&mut self, t: Ty) -> Ty {
        if !t.has_infer() {
            return t;
        }
        match t.kind() {
            TyKind::Infer(InferTy::IntVar(_)) => Ty::I32,
            TyKind::Infer(InferTy::FloatVar(_)) => Ty::F64,
            TyKind::Infer(_) => Ty::ERROR,
            _ => crate::fold::super_fold_ty(t, self),
        }
    }

    fn fold_const(&mut self, c: Const) -> Const {
        match c.kind() {
            ConstKind::Infer(_) => Const::error(c.ty()),
            _ => crate::fold::super_fold_const(c, self),
        }
    }
}

fn erase_infer(t: Ty) -> Ty {
    crate::fold::TypeFolder::fold_ty(&mut Erased, t)
}

fn erase_args(a: Args) -> Args {
    crate::fold::fold_args(a, &mut ArgsEraser)
}

struct ArgsEraser;

impl crate::fold::TypeFolder for ArgsEraser {
    fn fold_ty(&mut self, t: Ty) -> Ty {
        erase_infer(t)
    }

    fn fold_const(&mut self, c: Const) -> Const {
        match c.kind() {
            ConstKind::Infer(_) => Const::error(c.ty()),
            _ => c,
        }
    }
}

impl ClosureInfo for FnCtxt<'_, '_> {
    fn closure_sig(&self, c: ClosureRef, args: Args) -> Option<FnSig> {
        if c.owner == self.owner && c.body == self.body_id.0 {
            return self
                .closure_info
                .borrow()
                .get(c.index as usize)
                .and_then(|x| x.map(|(s, _, _)| s));
        }
        crate::traits::closure_sig_from_args(args)
    }

    fn closure_kind(&self, c: ClosureRef, args: Args) -> Option<ClosureKind> {
        if c.owner == self.owner && c.body == self.body_id.0 {
            if self
                .closure_info
                .borrow()
                .get(c.index as usize)
                .and_then(|x| x.and_then(|(_, k, _)| k))
                .is_none()
            {
                self.analyze_closure(c.index as usize, false);
            }
            return self
                .closure_info
                .borrow()
                .get(c.index as usize)
                .and_then(|x| x.and_then(|(_, k, _)| k));
        }
        crate::traits::closure_kind_from_args(args)
    }

    fn closure_upvars(&self, c: ClosureRef, args: Args) -> Option<Vec<Ty>> {
        if c.owner == self.owner && c.body == self.body_id.0 && !c.by_move {
            if self
                .r
                .borrow()
                .closures
                .get(c.index as usize)
                .and_then(|x| x.as_ref())
                .is_none()
            {
                self.analyze_closure(c.index as usize, false);
            }
            return self
                .r
                .borrow()
                .closures
                .get(c.index as usize)
                .and_then(|x| {
                    x.as_ref().map(|c| {
                        c.upvars
                            .iter()
                            .map(|u| self.resolve(u.field_ty(u.kind)))
                            .collect()
                    })
                });
        }
        let s = args.as_slice();
        let last = self.shallow(s.last()?.as_ty()?);
        match last.kind() {
            TyKind::Tuple(ts) => Some(ts.as_slice().to_vec()),
            _ if last.is_unit() => Some(Vec::new()),
            _ => None,
        }
    }
}

/// Whether these are all different generic parameters: what a use of a named opaque type must
/// have to define it.
fn distinct_params(args: Args) -> bool {
    let args = args.as_slice();
    args.iter().enumerate().all(|(i, arg)| {
        let param = match arg {
            GenericArg::Ty(t) => matches!(t.kind(), TyKind::Param(..)),
            GenericArg::Const(c) => matches!(c.kind(), ConstKind::Param(..)),
        };
        param && !args[..i].contains(arg)
    })
}
