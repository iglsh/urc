//! Trait solving: which impl (or where-clause, or built-in rule) proves `T: Trait`, and
//! what associated types normalize to.
//!
//! Selection assembles candidates (where-clauses in scope, impls, built-in impls, the
//! traits of a `dyn` type), drops the ones that don't unify, and confirms the one left,
//! producing nested obligations (the impl's where-clauses). Several candidates left is
//! ambiguity: the caller retries once more types are known.

use crate::TyCtxt;
use crate::collect::ClosureKind;
use crate::fold::TypeFolder;
use crate::infer::InferCtxt;
use crate::ty::*;
use urc_hir::{self as hir, DefId};
use urc_span::{FxHashMap, FxHashSet, Span, Symbol, kw};

/// Where-clauses in scope, elaborated with supertraits.
#[derive(Clone, Debug, Default)]
pub struct ParamEnv {
    pub def: Option<DefId>,
    pub preds: Vec<Predicate>,
}

const Q_PARAM_ENV: u8 = 6;

impl ParamEnv {
    pub fn empty() -> ParamEnv {
        ParamEnv {
            def: None,
            preds: Vec::new(),
        }
    }

    /// The where-clauses of an item, with what supertraits imply, normalized
    /// (`F: FnMut(<Self as Iterator>::Item)` in `impl Iterator for Map<I, F>` is about
    /// `I::Item`). Computed once per item.
    pub fn for_item(tcx: &TyCtxt<'_>, def: DefId) -> std::sync::Arc<ParamEnv> {
        Self::try_for_item(tcx, def).unwrap_or_else(|| {
            tcx.emit(urc_span::Diag::error(format!(
                "cycle while computing the parameter environment of `{}`",
                tcx.def_path(def)
            )));
            std::sync::Arc::new(ParamEnv::empty())
        })
    }

    /// Const evaluation can consult the environment whose predicates it is
    /// currently lowering. Defer that evaluation on a cycle; never wait on our
    /// own OnceLock, or publish an empty environment as a completed answer.
    pub(crate) fn try_for_item(tcx: &TyCtxt<'_>, def: DefId) -> Option<std::sync::Arc<ParamEnv>> {
        let cache = &tcx.q.param_env[def.0 as usize];
        if let Some(env) = cache.get() {
            return Some(env.clone());
        }
        let env = tcx.guarded(
            Q_PARAM_ENV,
            def,
            || None,
            || {
                let preds = tcx.predicates_of(def).iter().copied().collect();
                Some(Self::of_predicates(tcx, Some(def), preds))
            },
        )?;
        // Other workers may compute the same environment. Only complete
        // answers are shared, and no query holds a blocking initializer while
        // requesting another query that might depend on it.
        let _ = cache.set(env);
        Some(cache.get().unwrap().clone())
    }

    /// Where-clauses with what they imply, normalized.
    pub(crate) fn of_predicates(
        tcx: &TyCtxt<'_>,
        def: Option<DefId>,
        mut preds: Vec<Predicate>,
    ) -> std::sync::Arc<ParamEnv> {
        elaborate(tcx, &mut preds);
        let env = ParamEnv { def, preds };
        if !env.preds.iter().any(pred_has_aliases) {
            std::sync::Arc::new(env)
        } else {
            let infcx = InferCtxt::new(tcx);
            let solver = Solver::new(tcx, &infcx, &env, &NoClosures);
            // Variables of this temporary context must not leak into the environment:
            // resolved, or the predicate stays as written.
            let mut pending = Vec::new();
            let normalized: Vec<Predicate> = env
                .preds
                .iter()
                .map(|&p| solver.normalize_predicate(p, &mut pending))
                .collect();
            // What a projection's value depends on (`type Item = B` with `B` fixed by the
            // impl's `F: FnMut(I::Item) -> Option<B>`): worked out from the same
            // where-clauses.
            for _ in 0..8 {
                if pending.is_empty() {
                    break;
                }
                let mut next = Vec::new();
                for o in pending.drain(..) {
                    match o {
                        Predicate::Trait(tr) => {
                            if let SelectResult::Ok(sel) = solver.select(tr) {
                                next.extend(sel.nested);
                            }
                        }
                        Predicate::Projection(a, t) => {
                            if let Projected::Normalized(n, nested) = solver.project(a) {
                                let _ = infcx.unify(n, t);
                                next.extend(nested);
                            }
                        }
                        _ => {}
                    }
                }
                pending = next;
            }
            let preds: Vec<Predicate> = env
                .preds
                .iter()
                .zip(normalized)
                .map(|(&p, n)| {
                    let n = match n {
                        Predicate::Trait(t) => Predicate::Trait(infcx.resolve_trait_ref(t)),
                        Predicate::Projection(a, t) => Predicate::Projection(
                            AliasTy {
                                args: infcx.resolve_args(a.args),
                                ..a
                            },
                            infcx.resolve_vars(t),
                        ),
                        other => other,
                    };
                    if pred_has_infer(&n) { p } else { n }
                })
                .collect();
            // `URC_DEBUG_ENV=<part of a path>`: show what an item's where-clauses become.
            if let Ok(filter) = std::env::var("URC_DEBUG_ENV")
                && let Some(def) = def
                && tcx.def_path(def).contains(&filter)
            {
                eprintln!("param env of `{}`:", tcx.def_path(def));
                let show = |p: &Predicate| pred_to_string(tcx, *p);
                for (before, after) in env.preds.iter().zip(&preds) {
                    eprintln!("  {}\n    => {}", show(before), show(after));
                }
            }
            std::sync::Arc::new(ParamEnv { def, preds })
        }
    }
}

/// A predicate for debugging output: `Trait<Self, Args…>`, `Assoc<Self, Args…> == T`.
pub fn pred_to_string(tcx: &TyCtxt<'_>, p: Predicate) -> String {
    let args = |a: Args| {
        a.as_slice()
            .iter()
            .map(|g| match g {
                GenericArg::Ty(t) => t.to_string(),
                GenericArg::Const(c) => format!("{c:?}"),
            })
            .collect::<Vec<_>>()
            .join(", ")
    };
    match p {
        Predicate::Trait(t) => format!("{}<{}>", tcx.def_path(t.def), args(t.args)),
        Predicate::Projection(a, t) => format!("{}<{}> == {t}", tcx.def_path(a.def), args(a.args)),
        other => format!("{other:?}"),
    }
}

fn debug_solver() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("URC_DEBUG_SOLVER").is_ok())
}

/// The type variables in a type.
fn ty_vars(t: Ty) -> Vec<u32> {
    struct Collect(Vec<u32>);
    impl TypeFolder for Collect {
        fn fold_ty(&mut self, t: Ty) -> Ty {
            if let TyKind::Infer(InferTy::TyVar(v)) = *t.kind() {
                self.0.push(v);
                return t;
            }
            if !t.has_infer() {
                return t;
            }
            crate::fold::super_fold_ty(t, self)
        }
    }
    let mut c = Collect(Vec::new());
    c.fold_ty(t);
    c.0
}

fn pred_has_infer(p: &Predicate) -> bool {
    let args_have = |a: Args| {
        a.as_slice()
            .iter()
            .any(|a| a.as_ty().is_some_and(|t| t.has_infer()))
    };
    match *p {
        Predicate::Trait(tr) => args_have(tr.args),
        Predicate::Projection(a, t) => args_have(a.args) || t.has_infer(),
        _ => false,
    }
}

fn pred_has_aliases(p: &Predicate) -> bool {
    let args_have = |a: Args| {
        a.as_slice()
            .iter()
            .any(|a| a.as_ty().is_some_and(|t| t.has_aliases()))
    };
    match *p {
        Predicate::Trait(tr) => args_have(tr.args),
        Predicate::Projection(a, t) => args_have(a.args) || t.has_aliases(),
        _ => false,
    }
}

fn projection_root(mut ty: Ty) -> Ty {
    while let TyKind::Alias(AliasKind::Projection, alias) = *ty.kind() {
        let Some(self_ty) = alias.args.get(0).and_then(|arg| arg.as_ty()) else {
            break;
        };
        ty = self_ty;
    }
    ty
}

/// Adds supertrait predicates (transitively) and associated-type bounds of traits.
pub fn elaborate(tcx: &TyCtxt<'_>, preds: &mut Vec<Predicate>) {
    let mut i = 0;
    while i < preds.len() {
        if let Predicate::Trait(tr) = preds[i] {
            let trait_self = Ty::param(tcx.generics_of(tr.def).parent_count, kw::SelfUpper);
            for p in tcx.predicates_of(tr.def).iter() {
                // A trait implies its supertraits and bounds on associated
                // types of Self declared in the supertrait list.
                if let Predicate::Trait(sup) = p
                    && sup.def != tr.def
                    && projection_root(sup.self_ty()) == trait_self
                {
                    let sup = Predicate::Trait(sup.subst(tr.args));
                    if !preds.contains(&sup) && preds.len() < 4096 {
                        preds.push(sup);
                    }
                }
                if let Predicate::Projection(a, t) = p
                    && a.args
                        .get(0)
                        .and_then(|arg| arg.as_ty())
                        .is_some_and(|ty| projection_root(ty) == trait_self)
                {
                    let proj = Predicate::Projection(
                        AliasTy {
                            args: a.args.subst(tr.args),
                            ..*a
                        },
                        t.subst(tr.args),
                    );
                    if !preds.contains(&proj) && preds.len() < 4096 {
                        preds.push(proj);
                    }
                }
            }
        }
        i += 1;
    }
}

#[derive(Clone, Debug)]
pub enum SelectionKind {
    Impl {
        def: DefId,
        args: Args,
    },
    Param,
    Builtin,
    /// The type is `dyn Trait` and the trait is (a supertrait of) its principal.
    Object,
    Closure(ClosureKind),
    FnPointer,
}

#[derive(Clone, Debug)]
pub struct Selection {
    pub kind: SelectionKind,
    pub nested: Vec<Predicate>,
}

#[derive(Clone, Debug)]
pub enum SelectResult {
    Ok(Selection),
    Ambiguous,
    Err,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Eval {
    Holds,
    Ambiguous,
    Fails,
}

fn goal_flags(goal: Predicate) -> u8 {
    match goal {
        Predicate::Trait(tr) => tr.args.flags(),
        Predicate::Projection(alias, ty) => alias.args.flags() | ty.flags(),
        _ => 0,
    }
}

/// Numbers inference variables in the order they're met.
#[derive(Default)]
struct Renumber {
    types: Vec<InferTy>,
    consts: Vec<u32>,
}

impl Renumber {
    fn count(&self) -> usize {
        self.types.len() + self.consts.len()
    }
}

/// Puts the variables back in the place of their numbers.
struct Renamed<'a>(&'a Renumber);

impl TypeFolder for Renamed<'_> {
    fn fold_ty(&mut self, t: Ty) -> Ty {
        match *t.kind() {
            TyKind::Infer(InferTy::TyVar(n) | InferTy::IntVar(n) | InferTy::FloatVar(n)) => {
                Ty::new(TyKind::Infer(self.0.types[n as usize]))
            }
            _ if t.has_infer() => crate::fold::super_fold_ty(t, self),
            _ => t,
        }
    }

    fn fold_const(&mut self, c: Const) -> Const {
        match c.kind() {
            ConstKind::Infer(n) => {
                let var = self.0.consts[n as usize];
                Const::new(self.fold_ty(c.ty()), ConstKind::Infer(var))
            }
            _ => crate::fold::super_fold_const(c, self),
        }
    }
}

impl TypeFolder for Renumber {
    fn fold_ty(&mut self, t: Ty) -> Ty {
        let TyKind::Infer(var) = *t.kind() else {
            return match t.has_infer() {
                true => crate::fold::super_fold_ty(t, self),
                false => t,
            };
        };
        let known = self.types.iter().position(|&other| other == var);
        let n = known.unwrap_or_else(|| {
            self.types.push(var);
            self.types.len() - 1
        }) as u32;
        Ty::new(TyKind::Infer(match var {
            InferTy::TyVar(_) => InferTy::TyVar(n),
            InferTy::IntVar(_) => InferTy::IntVar(n),
            InferTy::FloatVar(_) => InferTy::FloatVar(n),
        }))
    }

    fn fold_const(&mut self, c: Const) -> Const {
        let ConstKind::Infer(var) = c.kind() else {
            return crate::fold::super_fold_const(c, self);
        };
        let known = self.consts.iter().position(|&other| other == var);
        let n = known.unwrap_or_else(|| {
            self.consts.push(var);
            self.consts.len() - 1
        }) as u32;
        Const::new(self.fold_ty(c.ty()), ConstKind::Infer(n))
    }
}

#[derive(Clone, Debug)]
enum Candidate {
    Param(TraitRef),
    Impl(DefId),
    Builtin(Vec<Predicate>),
    Object(TraitRef),
    Closure(ClosureKind),
    FnPointer,
}

#[derive(Clone, Debug)]
pub enum Projected {
    Normalized(Ty, Vec<Predicate>),
    Ambiguous,
    /// Can't be normalized (a projection on a type parameter): it stays an alias.
    Rigid,
    Error,
}

/// Closure information the solver needs (signatures and kinds are known to type checking).
pub trait ClosureInfo {
    fn closure_sig(&self, c: ClosureRef, args: Args) -> Option<FnSig>;
    fn closure_kind(&self, c: ClosureRef, args: Args) -> Option<ClosureKind>;
    fn closure_upvars(&self, c: ClosureRef, args: Args) -> Option<Vec<Ty>>;
}

pub struct NoClosures;

impl ClosureInfo for NoClosures {
    fn closure_sig(&self, _: ClosureRef, args: Args) -> Option<FnSig> {
        closure_sig_from_args(args)
    }
    fn closure_kind(&self, _: ClosureRef, args: Args) -> Option<ClosureKind> {
        closure_kind_from_args(args)
    }
    fn closure_upvars(&self, _: ClosureRef, args: Args) -> Option<Vec<Ty>> {
        closure_upvars_from_args(args)
    }
}

/// Closure types carry `[parent args…, kind, sig, upvars]`: the last three arguments.
pub fn closure_sig_from_args(args: Args) -> Option<FnSig> {
    let s = args.as_slice();
    match s.get(s.len().checked_sub(2)?)?.as_ty()?.kind() {
        TyKind::FnPtr(sig) => Some(*sig),
        _ => None,
    }
}

pub fn closure_kind_from_args(args: Args) -> Option<ClosureKind> {
    let s = args.as_slice();
    match s.get(s.len().checked_sub(3)?)?.as_ty()? {
        t if t == Ty::I8 => Some(ClosureKind::Fn),
        t if t == Ty::I16 => Some(ClosureKind::FnMut),
        t if t == Ty::I32 => Some(ClosureKind::FnOnce),
        _ => None,
    }
}

pub fn closure_kind_ty(k: ClosureKind) -> Ty {
    match k {
        ClosureKind::Fn => Ty::I8,
        ClosureKind::FnMut => Ty::I16,
        ClosureKind::FnOnce => Ty::I32,
    }
}

pub fn closure_upvars_from_args(args: Args) -> Option<Vec<Ty>> {
    let s = args.as_slice();
    let last = s.last()?.as_ty()?;
    match last.kind() {
        TyKind::Tuple(ts) => Some(ts.as_slice().to_vec()),
        _ if last.is_unit() => Some(Vec::new()),
        _ => None,
    }
}

/// The by-move version of the coroutine `output` that the closure `c` returns, if that
/// coroutine borrows from the closure's environment.
pub fn by_move_coroutine(c: ClosureRef, output: Ty, resolve: impl Fn(Ty) -> Ty) -> Option<Ty> {
    let TyKind::Coroutine(inner, args) = *resolve(output).kind() else {
        return None;
    };
    // A coroutine closure's body is lowered right before the closure itself.
    if inner.by_move || inner.owner != c.owner || inner.body != c.body || inner.index + 1 != c.index
    {
        return None;
    }
    let mut args = args.as_slice().to_vec();
    let n = args.len();
    let captures = resolve(args.get(n.checked_sub(3)?)?.as_ty()?);
    if !matches!(captures.kind(), TyKind::Tuple(_)) {
        return None;
    }
    args[n - 3] = GenericArg::Ty(closure_kind_ty(ClosureKind::FnOnce));
    args[n - 1] = GenericArg::Ty(captures);
    let inner = ClosureRef {
        by_move: true,
        ..inner
    };
    Some(Ty::new(TyKind::Coroutine(inner, Args::new(&args))))
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct AutoProof {
    goal: TraitRef,
    /// Lowest active stack frame used coinductively; MAX means no cycle.
    dependency: usize,
}

#[derive(PartialEq, Eq, Hash)]
struct AmbiguousAutoGoal {
    goal: TraitRef,
    state: u64,
}

/// Answers that survive individual solver calls in one body and parameter
/// environment. Speculative/ambiguous answers and inference effects stay local.
#[derive(Default)]
pub(crate) struct SolverCache {
    auto_proven: std::cell::RefCell<FxHashSet<TraitRef>>,
    projections: std::cell::RefCell<FxHashMap<AliasTy, Ty>>,
    evaluations: std::cell::RefCell<FxHashMap<TraitRef, Eval>>,
    answers: Answers,
}

/// Answers to goals that depend on nothing but the goal, in one parameter environment.
#[derive(Default)]
struct Answers {
    /// Definite answers, but about auto traits, for goals without inference variables.
    closed: std::cell::RefCell<FxHashMap<Predicate, Eval>>,
    /// The answers for goals with inference variables, and the goals as they are after that.
    /// The variables are numbered from 0. With the level, up to the third: these try less.
    open: std::cell::RefCell<FxHashMap<(Predicate, u32), (Eval, Predicate)>>,
    /// The implementation chosen of several candidates, `None` if it's ambiguous.
    chosen: std::cell::RefCell<FxHashMap<(Predicate, u32), Option<DefId>>>,
}

pub struct Solver<'a, 'h> {
    pub tcx: &'a TyCtxt<'h>,
    pub infcx: &'a InferCtxt<'a>,
    pub env: &'a ParamEnv,
    pub closures: &'a dyn ClosureInfo,
    /// Nesting of selection, evaluation and projection, whichever path led here: past
    /// [`MAX_NESTING`] the answer is "ambiguous" (rustc's overflow) instead of a stack
    /// overflow.
    nesting: std::cell::Cell<u32>,
    search_steps: std::cell::Cell<u32>,
    /// How many steps all proofs together can still take.
    budget: std::cell::Cell<u32>,
    /// The goals being selected for, as they were when that began.
    goals: std::cell::RefCell<Vec<TraitRef>>,
    auto_stack: std::cell::RefCell<Vec<AutoProof>>,
    auto_proven: std::cell::RefCell<Vec<AutoProof>>,
    auto_proven_stable: std::cell::RefCell<FxHashSet<TraitRef>>,
    auto_ambiguous: std::cell::RefCell<FxHashSet<AmbiguousAutoGoal>>,
    projection_cache: std::cell::RefCell<FxHashMap<AliasTy, Projected>>,
    /// What was found out about goals. A candidate is evaluated when it's picked and again
    /// when it's confirmed: without this, a type made of `n` adapters takes 2^n steps.
    answers: Answers,
    /// How often a goal wasn't looked into: a limit was reached, or it's being decided.
    gave_up: std::cell::Cell<u32>,
    /// What opaque types hide in normal form, also their hidden types if that's set.
    revealed: std::cell::RefCell<FxHashMap<(AliasTy, bool), Ty>>,
    /// Those being looked into.
    revealing: std::cell::RefCell<Vec<AliasTy>>,
    /// How often a goal needed itself.
    cycles: std::cell::Cell<u32>,
    shared_cache: Option<&'a SolverCache>,
    /// After type checking, `impl Trait` types are what they hide, also in what others need.
    reveal: bool,
    /// The crate whose impls are compared: what other crates may have impls for isn't known.
    comparing: Option<u32>,
}

const MAX_DEPTH: u32 = 128;
/// How many projections can come of one another: more than the types of an instance are deep
/// (`<&mut &mut I as Iterator>::Item`).
const MOST_PROJECTIONS: u32 = 256;
const MAX_NESTING: u32 = 256;
const MAX_SEARCH_STEPS: u32 = 16_384;

/// Leaves one level of solver nesting when dropped.
struct Nest<'s>(&'s std::cell::Cell<u32>);

impl Drop for Nest<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() - 1);
    }
}

impl<'a, 'h> Solver<'a, 'h> {
    pub fn new(
        tcx: &'a TyCtxt<'h>,
        infcx: &'a InferCtxt<'a>,
        env: &'a ParamEnv,
        closures: &'a dyn ClosureInfo,
    ) -> Self {
        Solver {
            tcx,
            infcx,
            env,
            closures,
            nesting: std::cell::Cell::new(0),
            budget: std::cell::Cell::new(u32::MAX),
            goals: Default::default(),
            search_steps: std::cell::Cell::new(0),
            auto_stack: std::cell::RefCell::new(Vec::new()),
            auto_proven: std::cell::RefCell::new(Vec::new()),
            auto_proven_stable: std::cell::RefCell::new(FxHashSet::default()),
            auto_ambiguous: std::cell::RefCell::new(FxHashSet::default()),
            projection_cache: std::cell::RefCell::new(FxHashMap::default()),
            answers: Default::default(),
            gave_up: Default::default(),
            cycles: Default::default(),
            revealed: Default::default(),
            revealing: Default::default(),
            shared_cache: None,
            comparing: None,
            reveal: false,
        }
    }

    /// For code generation: `impl Trait` types are what they hide.
    pub fn revealing(mut self) -> Self {
        self.reveal = true;
        self
    }

    pub(crate) fn comparing(mut self, crate_: u32) -> Self {
        self.comparing = Some(crate_);
        self
    }

    pub(crate) fn with_cache(mut self, cache: &'a SolverCache) -> Self {
        self.shared_cache = Some(cache);
        self
    }

    fn lang(&self, name: &str) -> Option<DefId> {
        self.tcx.lang_item(name)
    }

    fn is_lang(&self, def: DefId, name: &str) -> bool {
        self.lang(name) == Some(def)
    }

    /// Fresh inference variables for an item's generic parameters.
    pub fn fresh_args(&self, def: DefId) -> Args {
        let params = self.tcx.all_params(def);
        let fresh = |p: &crate::collect::GenericParamDef| match p.kind {
            crate::collect::GenericParamDefKind::Type { .. } => {
                GenericArg::Ty(self.infcx.new_ty_var(Span::DUMMY))
            }
            crate::collect::GenericParamDefKind::Const { .. } => {
                let ty = self.tcx.const_param_ty(def, p.index);
                GenericArg::Const(self.infcx.new_const_var(ty))
            }
        };
        if params.len() <= 8 {
            let mut values = [GenericArg::Ty(Ty::ERROR); 8];
            for (slot, parameter) in values.iter_mut().zip(params.iter()) {
                *slot = fresh(parameter);
            }
            Args::new(&values[..params.len()])
        } else {
            Args::new(&params.iter().map(fresh).collect::<Vec<_>>())
        }
    }

    // ---------------------------------------------------------------------------------------
    // Selection

    pub fn select(&self, tr: TraitRef) -> SelectResult {
        self.select_depth(tr, 0)
    }

    /// Works on obligations right away (a few rounds), for their effect on inference
    /// variables: projections unify with their values, selections bring their own.
    pub fn solve_now(&self, mut preds: Vec<Predicate>) {
        let mut selected = FxHashSet::default();
        for _ in 0..MAX_DEPTH {
            if preds.is_empty() {
                return;
            }
            let mut next = Vec::new();
            let mut progress = false;
            for p in preds {
                match p {
                    Predicate::Trait(tr) => {
                        let tr = self.infcx.resolve_trait_ref(tr);
                        // This helper only propagates inference. Expanding a
                        // closed proof here cannot constrain its callers and
                        // can traverse entire recursive ASTs for Send/Sync.
                        // The body's obligation queue validates it separately.
                        if !tr.args.has_infer() {
                            continue;
                        }
                        if selected.contains(&tr) {
                            continue;
                        }
                        match self.select(tr) {
                            SelectResult::Ok(sel) => {
                                selected.insert(tr);
                                next.extend(sel.nested);
                                progress = true;
                            }
                            SelectResult::Ambiguous => next.push(Predicate::Trait(tr)),
                            SelectResult::Err => {}
                        }
                    }
                    Predicate::Projection(a, t) => {
                        // What it takes to know this is only found out once.
                        if self.evaluate_depth(p, 1) == Eval::Holds {
                            progress = true;
                            continue;
                        }
                        let t = self.infcx.shallow_resolve(t);
                        match self.project(a) {
                            Projected::Normalized(n, nested) => {
                                progress = true;
                                let n = self.infcx.shallow_resolve(n);
                                if let TyKind::Alias(AliasKind::Projection, next_a) = *n.kind() {
                                    if next_a != a {
                                        next.push(Predicate::Projection(next_a, t));
                                    } else {
                                        let _ = self.infcx.unify(n, t);
                                    }
                                } else {
                                    // `Result<I::Term, ?E>`: the parts must be comparable.
                                    let n = self.normalize(self.infcx.resolve_vars(n), &mut next);
                                    let t = self.normalize(self.infcx.resolve_vars(t), &mut next);
                                    let _ = self.infcx.unify(n, t);
                                }
                                next.extend(nested);
                            }
                            Projected::Rigid => {
                                progress = true;
                                let rigid_ty = Ty::new(TyKind::Alias(AliasKind::Projection, a));
                                let _ = self.infcx.unify(rigid_ty, t);
                            }
                            Projected::Ambiguous => next.push(Predicate::Projection(a, t)),
                            Projected::Error => {}
                        }
                    }
                    _ => {}
                }
            }
            if !progress {
                return;
            }
            preds = next;
        }
    }

    /// After `steps` more steps every answer is "ambiguous".
    pub(crate) fn limit(&self, steps: u32) {
        self.budget.set(steps);
    }

    /// Whether answers were given up because of [`Self::limit`].
    pub(crate) fn is_exhausted(&self) -> bool {
        self.budget.get() == 0
    }

    /// Bounds both recursive depth and total work in a single proof. A wide
    /// impl search can repeatedly instantiate and normalize new types without
    /// reaching the depth limit. Defer that proof as ambiguous as well.
    fn nest(&self) -> Option<Nest<'_>> {
        let n = self.nesting.get();
        let steps = if n == 0 { 0 } else { self.search_steps.get() };
        let budget = self.budget.get();
        if n >= MAX_NESTING || steps >= MAX_SEARCH_STEPS || budget == 0 {
            self.gave_up.set(self.gave_up.get() + 1);
            return None;
        }
        if budget != u32::MAX {
            self.budget.set(budget - 1);
        }
        self.search_steps.set(steps + 1);
        self.nesting.set(n + 1);
        Some(Nest(&self.nesting))
    }

    fn has_unresolved_projection(&self, t: Ty) -> bool {
        if !t.has_aliases() {
            return false;
        }
        let t = self.infcx.shallow_resolve(t);
        if !t.has_infer() {
            return false;
        }
        match *t.kind() {
            // `T::Assoc<?X>` stays that whatever `?X` is.
            TyKind::Alias(AliasKind::Projection, alias) => {
                let count = (self.tcx.assoc_container(alias.def))
                    .map_or(0, |trait_| self.tcx.generics_of(trait_).count() as usize);
                alias.args.len() <= count
                    || alias.args.truncate(count).has_infer()
                    || !matches!(self.project(alias), Projected::Rigid)
            }
            TyKind::Tuple(ts) => ts
                .as_slice()
                .iter()
                .any(|&f| self.has_unresolved_projection(f)),
            TyKind::Ref(inner, _) | TyKind::RawPtr(inner, _) => {
                self.has_unresolved_projection(inner)
            }
            _ => false,
        }
    }
}

struct ExtractProjections<'a> {
    infcx: &'a InferCtxt<'a>,
    obligations: Vec<Predicate>,
}

/// Equalities implied by repeated terms in an impl header, expressed entirely
/// using terms from the goal. No impl-local inference variables escape here.
fn header_equalities(header: TraitRef, goal: TraitRef) -> Vec<(GenericArg, GenericArg)> {
    fn walk(
        h: GenericArg,
        g: GenericArg,
        seen: &mut FxHashMap<GenericArg, GenericArg>,
        out: &mut Vec<(GenericArg, GenericArg)>,
        depth: u32,
    ) {
        if std::mem::discriminant(&h) != std::mem::discriminant(&g) {
            return;
        }
        if let Some(&previous) = seen.get(&h) {
            if previous != g
                && !out
                    .iter()
                    .any(|&(a, b)| (a == previous && b == g) || (a == g && b == previous))
            {
                out.push((previous, g));
            }
        } else {
            seen.insert(h, g);
        }
        if depth >= 64 {
            return;
        }
        let (GenericArg::Ty(h), GenericArg::Ty(g)) = (h, g) else {
            return;
        };
        let ty = |h,
                  g,
                  seen: &mut FxHashMap<GenericArg, GenericArg>,
                  out: &mut Vec<(GenericArg, GenericArg)>| {
            walk(GenericArg::Ty(h), GenericArg::Ty(g), seen, out, depth + 1)
        };
        match (*h.kind(), *g.kind()) {
            (TyKind::Adt(h, ha), TyKind::Adt(g, ga))
            | (TyKind::FnDef(h, ha), TyKind::FnDef(g, ga))
                if h == g && ha.len() == ga.len() =>
            {
                for (&h, &g) in ha.as_slice().iter().zip(ga.as_slice()) {
                    walk(h, g, seen, out, depth + 1);
                }
            }
            (TyKind::Ref(h, hm), TyKind::Ref(g, gm))
            | (TyKind::RawPtr(h, hm), TyKind::RawPtr(g, gm))
                if hm == gm =>
            {
                ty(h, g, seen, out)
            }
            (TyKind::Slice(h), TyKind::Slice(g)) => ty(h, g, seen, out),
            (TyKind::Array(h, hn), TyKind::Array(g, gn)) => {
                ty(h, g, seen, out);
                walk(
                    GenericArg::Const(hn),
                    GenericArg::Const(gn),
                    seen,
                    out,
                    depth + 1,
                );
            }
            (TyKind::Tuple(h), TyKind::Tuple(g)) if h.as_slice().len() == g.as_slice().len() => {
                for (&h, &g) in h.as_slice().iter().zip(g.as_slice()) {
                    ty(h, g, seen, out);
                }
            }
            _ => {}
        }
    }
    let mut seen = FxHashMap::default();
    let mut out = Vec::new();
    for (&h, &g) in header.args.as_slice().iter().zip(goal.args.as_slice()) {
        walk(h, g, &mut seen, &mut out, 0);
    }
    out
}

impl<'a> TypeFolder for ExtractProjections<'a> {
    fn fold_ty(&mut self, t: Ty) -> Ty {
        if let TyKind::Alias(AliasKind::Projection, alias) = *t.kind() {
            let folded_alias = AliasTy {
                args: crate::fold::fold_args(alias.args, self),
                ..alias
            };
            let var = self.infcx.new_ty_var(Span::DUMMY);
            self.obligations
                .push(Predicate::Projection(folded_alias, var));
            var
        } else {
            crate::fold::super_fold_ty(t, self)
        }
    }
}

struct WaitingProjections<'s, 'a, 'h> {
    solver: &'s Solver<'a, 'h>,
    obligations: Vec<Predicate>,
}

impl TypeFolder for WaitingProjections<'_, '_, '_> {
    fn fold_ty(&mut self, t: Ty) -> Ty {
        if !t.has_aliases() {
            return t;
        }
        let t = self.solver.infcx.shallow_resolve(t);
        if self.solver.has_unresolved_projection(t)
            && let TyKind::Alias(AliasKind::Projection, alias) = *t.kind()
        {
            let var = self.solver.infcx.new_ty_var(Span::DUMMY);
            self.obligations.push(Predicate::Projection(alias, var));
            return var;
        }
        crate::fold::super_fold_ty(t, self)
    }
}

impl<'a, 'h> Solver<'a, 'h> {
    fn select_depth(&self, tr: TraitRef, depth: u32) -> SelectResult {
        if depth > MAX_DEPTH {
            self.gave_up.set(self.gave_up.get() + 1);
            return SelectResult::Ambiguous;
        }
        let Some(_nest) = self.nest() else {
            return SelectResult::Ambiguous;
        };
        let tr = self.normalize_trait_ref(self.infcx.resolve_trait_ref(tr));
        let self_ty = self.infcx.shallow_resolve(tr.self_ty());
        if self_ty.is_error()
            || tr
                .args
                .as_slice()
                .iter()
                .any(|a| a.as_ty().is_some_and(|t| t.is_error()))
        {
            return SelectResult::Ok(Selection {
                kind: SelectionKind::Builtin,
                nested: Vec::new(),
            });
        }
        // An unknown self type could be anything: ambiguous without looking (as in rustc;
        // assembling every impl here and evaluating each is exponential).
        if self_ty.is_ty_var() {
            return SelectResult::Ambiguous;
        }
        if self.has_unresolved_projection(self_ty) {
            return SelectResult::Ambiguous;
        }
        if (self.comparing)
            .is_some_and(|crate_| !crate::check::coherence::is_knowable(self.tcx, tr, crate_))
        {
            // Nobody can implement it without what it asks for.
            let refuted = (self.tcx.predicates_of(tr.def).iter()).any(|predicate| {
                matches!(predicate, Predicate::Trait(asked) if asked.def != tr.def
                        && matches!(asked.self_ty().kind(), TyKind::Param(0, _)))
                    && self.infcx.probe(|| {
                        self.evaluate_depth(predicate.subst(tr.args), depth + 1) == Eval::Fails
                    })
            });
            return match refuted {
                true => SelectResult::Err,
                false => SelectResult::Ambiguous,
            };
        }
        self.goals.borrow_mut().push(tr);
        let result = self.select_among(tr, self_ty, depth);
        self.goals.borrow_mut().pop();
        result
    }

    /// Whether what's asked is asked while looking for the answer to the same with inference
    /// variables that say no more: `U: Dist<?A>` for `U: Dist<(?A, ?B)>` for `U: Dist<?T>`.
    /// That's ambiguous without looking (as in rustc; there is no end to it otherwise).
    fn repeats_open_goal(&self, tr: TraitRef) -> bool {
        fn covers(goal: GenericArg, open: GenericArg) -> bool {
            match (goal, open) {
                (GenericArg::Ty(goal), GenericArg::Ty(open)) => {
                    if matches!(goal.kind(), TyKind::Infer(_)) || goal == open {
                        return true;
                    }
                    let all = |goal: &[Ty], open: &[Ty]| {
                        goal.len() == open.len()
                            && (goal.iter().zip(open))
                                .all(|(&g, &o)| covers(GenericArg::Ty(g), GenericArg::Ty(o)))
                    };
                    match (*goal.kind(), *open.kind()) {
                        (TyKind::Adt(g, ga), TyKind::Adt(o, oa)) => g == o && every(ga, oa),
                        (TyKind::Ref(g, gm), TyKind::Ref(o, om))
                        | (TyKind::RawPtr(g, gm), TyKind::RawPtr(o, om)) => {
                            gm == om && all(&[g], &[o])
                        }
                        (TyKind::Slice(g), TyKind::Slice(o)) => all(&[g], &[o]),
                        (TyKind::Array(g, gn), TyKind::Array(o, on)) => {
                            all(&[g], &[o]) && covers(GenericArg::Const(gn), GenericArg::Const(on))
                        }
                        (TyKind::Tuple(g), TyKind::Tuple(o)) => all(g.as_slice(), o.as_slice()),
                        _ => false,
                    }
                }
                _ => goal == open,
            }
        }
        fn every(goal: Args, open: Args) -> bool {
            goal.len() == open.len()
                && (goal.as_slice().iter().zip(open.as_slice())).all(|(&g, &o)| covers(g, o))
        }
        if self.goals.borrow().is_empty() || !tr.args.has_infer() {
            return false;
        }
        let tr = self.infcx.resolve_trait_ref(tr);
        let open = |arg: &GenericArg| {
            (arg.as_ty()).is_some_and(|ty| matches!(ty.kind(), TyKind::Infer(_)))
        };
        tr.args.as_slice().iter().any(open)
            && (self.goals.borrow().iter())
                .any(|goal| goal.def == tr.def && every(tr.args, goal.args))
    }

    /// Whether `tr`, about which everything is known, is being decided.
    fn is_open_goal(&self, tr: TraitRef) -> bool {
        if self.goals.borrow().is_empty()
            || self.tcx.is_auto_trait(tr.def)
            || self.is_lang(tr.def, "sized")
        {
            return false;
        }
        let tr = self.infcx.resolve_trait_ref(tr);
        !tr.args.has_infer() && self.goals.borrow().contains(&tr)
    }

    fn open(&self, tr: TraitRef) -> impl Drop {
        struct Open<'a>(&'a std::cell::RefCell<Vec<TraitRef>>);
        impl Drop for Open<'_> {
            fn drop(&mut self) {
                self.0.borrow_mut().pop();
            }
        }
        self.goals
            .borrow_mut()
            .push(self.infcx.resolve_trait_ref(tr));
        Open(&self.goals)
    }

    /// Whether what a candidate asks for can still hold.
    fn can_confirm(&self, tr: TraitRef, candidate: &Candidate, depth: u32) -> bool {
        self.infcx.probe(|| {
            self.confirm(tr, candidate).is_some_and(|(nested, _)| {
                (nested.iter()).all(|p| self.evaluate_depth(*p, depth + 1) != Eval::Fails)
            })
        })
    }

    /// `Inc<S, usize>: Program<S, <?R as Reader>::Offset>`: the header of an impl matches the
    /// projection only once that is known. If a single impl can match, it's that one, and the
    /// projection must turn out to be what its header says.
    fn select_whatever_projects(&self, tr: TraitRef, self_ty: Ty, depth: u32) -> SelectResult {
        let relax = || {
            let mut waiting = WaitingProjections {
                solver: self,
                obligations: Vec::new(),
            };
            let relaxed = crate::fold::fold_trait_ref(tr, &mut waiting);
            (relaxed, waiting.obligations)
        };
        let unique = self.infcx.probe(|| {
            let candidates = self.assemble(relax().0, self_ty);
            matches!(candidates.as_slice(), [Candidate::Impl(_)])
        });
        if !unique {
            return SelectResult::Ambiguous;
        }
        let (relaxed, obligations) = relax();
        if (relaxed.args.as_slice().iter())
            .any(|a| (a.as_ty()).is_some_and(|t| self.has_unresolved_projection(t)))
        {
            return SelectResult::Ambiguous;
        }
        match self.select_among(relaxed, self_ty, depth) {
            SelectResult::Ok(mut selection) => {
                selection.nested.extend(obligations);
                SelectResult::Ok(selection)
            }
            other => other,
        }
    }

    fn select_among(&self, tr: TraitRef, self_ty: Ty, depth: u32) -> SelectResult {
        // Which of several candidates it is takes trying them, with all that they need.
        let Some((resolved, goal, _)) = self.open_goal(Predicate::Trait(tr)) else {
            return self.select_anew(tr, self_ty, depth, |_| {});
        };
        let key = (goal, depth.min(2));
        let answers = self.answers_about(goal);
        let known = answers.chosen.borrow().get(&key).copied();
        match known {
            Some(Some(def)) => return self.confirm_only(tr, &Candidate::Impl(def)),
            Some(None) => return SelectResult::Ambiguous,
            None => {}
        }
        let gave_up = self.gave_up.get();
        let result = self.select_anew(tr, self_ty, depth, |chosen| {
            if let Candidate::Impl(def) = chosen
                && self.gave_up.get() == gave_up
            {
                answers.chosen.borrow_mut().insert(key, Some(*def));
            }
        });
        if matches!(result, SelectResult::Ambiguous)
            && self.gave_up.get() == gave_up
            && self.resolved(resolved) == Some(resolved)
        {
            answers.chosen.borrow_mut().insert(key, None);
        }
        result
    }

    /// `choose` is told what was chosen if there was more than one candidate.
    fn select_anew(
        &self,
        tr: TraitRef,
        self_ty: Ty,
        depth: u32,
        choose: impl FnOnce(&Candidate),
    ) -> SelectResult {
        let mut candidates = self.assemble(tr, self_ty);
        let several = candidates.len() > 1;
        if tr
            .args
            .as_slice()
            .iter()
            .any(|a| a.as_ty().is_some_and(|t| self.has_unresolved_projection(t)))
        {
            // A known self type can determine a parameter whose projection
            // appears in another argument. Use an exact impl match only if
            // no other candidate could match after those projections resolve.
            let [Candidate::Impl(exact)] = candidates.as_slice() else {
                return match candidates.is_empty() {
                    true => self.select_whatever_projects(tr, self_ty, depth),
                    false => SelectResult::Ambiguous,
                };
            };
            let unique = self.infcx.probe(|| {
                let mut extractor = ExtractProjections {
                    infcx: self.infcx,
                    obligations: Vec::new(),
                };
                let relaxed = crate::fold::fold_trait_ref(tr, &mut extractor);
                matches!(
                    self.assemble(relaxed, self_ty).as_slice(),
                    [Candidate::Impl(possible)] if possible == exact
                )
            });
            if !unique {
                return SelectResult::Ambiguous;
            }
        }
        if candidates.is_empty() {
            return SelectResult::Err;
        }
        // Where-clauses win over impls (rustc's winnowing), when they apply at all. One that
        // says nothing about parameters (`where String: Clone`) adds nothing to an impl. What
        // an `impl Into<u32>` promises isn't such a clause.
        let is_alias = |ty: Ty| matches!(self.infcx.shallow_resolve(ty).kind(), TyKind::Alias(..));
        if candidates.len() > 1
            && candidates.iter().any(|c| matches!(c, Candidate::Impl(_)))
            && candidates.iter().all(|c| match c {
                Candidate::Param(p) => {
                    !p.args.has_params() && !p.args.has_infer() && !is_alias(p.self_ty())
                }
                Candidate::Impl(_) => self.can_confirm(tr, c, depth),
                _ => false,
            })
        {
            candidates.retain(|c| matches!(c, Candidate::Impl(_)));
        }
        if candidates.iter().any(|c| matches!(c, Candidate::Param(_))) {
            candidates.retain(|c| matches!(c, Candidate::Param(_)));
            // The same where-clause twice is one candidate.
            let mut uniq: Vec<Candidate> = Vec::new();
            for c in candidates {
                if let Candidate::Param(p) = &c
                    && uniq.iter().any(|u| matches!(u, Candidate::Param(q) if self.infcx.resolve_trait_ref(*q) == self.infcx.resolve_trait_ref(*p)))
                {
                    continue;
                }
                uniq.push(c);
            }
            candidates = uniq;
        }
        // As in rustc: a built-in answer that needs nothing more wins (`dyn Debug:
        // PointeeSized`), and a `dyn` type's own traits win over impls.
        if candidates.len() > 1 {
            if let Some(i) = candidates
                .iter()
                .position(|c| matches!(c, Candidate::Builtin(n) if n.is_empty()))
            {
                let c = candidates.swap_remove(i);
                candidates = vec![c];
            } else if candidates.iter().any(|c| matches!(c, Candidate::Object(_))) {
                candidates.retain(|c| !matches!(c, Candidate::Impl(_)));
            }
        }
        if candidates.len() > 1 && (depth < 2 || !tr.args.has_infer()) {
            // Several impls: keep those whose where-clauses can still hold.
            // (Specialization below then picks the most specific.)
            // Closed nested goals still need this check: FlatMap<Vec<_>> is
            // not TrustedLen merely because the array-only FlattenCompat impl
            // has a matching outer header. Skipping its projected Item bound
            // incorrectly selects Vec's trusted-length specialization.
            candidates.retain(|c| self.can_confirm(tr, c, depth));
        }
        // An embedded inference variable can distinguish otherwise separate impls. This is
        // common for arrays: `[T; ?N]: Default` has one impl per supported length, and a later
        // use of the value can still determine `N`. Defer specialization while multiple
        // candidates remain. If their obligations definitively failed above, there is
        // nothing left for later inference to choose.
        if tr.args.has_infer() && candidates.len() > 1 {
            // Specializations can share type equalities even when their headers
            // differ (Vec's SpecExtend is one example). Apply only equalities
            // shared by every candidate, without choosing an impl.
            // Distinct headers such as [T; 0] and [T; 1] remain ambiguous.
            let headers: Option<Vec<_>> = candidates
                .iter()
                .map(|c| match c {
                    Candidate::Impl(def) => {
                        self.tcx.impl_trait_ref(*def).map(|header| (*def, header))
                    }
                    _ => None,
                })
                .collect();
            if let Some(headers) = headers
                && let Some(&(def, header)) = headers.first()
            {
                let mut common = header_equalities(header, tr);
                for (_, other) in headers.iter().skip(1) {
                    let equalities = header_equalities(*other, tr);
                    common.retain(|&(a, b)| {
                        equalities
                            .iter()
                            .any(|&(x, y)| (a == x && b == y) || (a == y && b == x))
                    });
                }
                if !common.is_empty() {
                    let result = self.infcx.commit_if_ok(|| {
                        for (a, b) in common {
                            match (a, b) {
                                (GenericArg::Ty(a), GenericArg::Ty(b)) => self.infcx.unify(a, b)?,
                                (GenericArg::Const(a), GenericArg::Const(b)) => {
                                    self.infcx.unify_const(a, b)?
                                }
                                _ => {
                                    unreachable!("equal terms have matching generic argument kinds")
                                }
                            }
                        }
                        Ok::<_, crate::infer::TypeError>(self.infcx.resolve_trait_ref(tr))
                    });
                    if let Ok(resolved) = result
                        && resolved != tr
                    {
                        return self.select_depth(resolved, depth + 1);
                    }
                }
                if headers.iter().all(|(_, h)| *h == header) {
                    let args = self.fresh_args(def);
                    if self
                        .infcx
                        .commit_if_ok(|| self.infcx.unify_args(tr.args, header.args.subst(args)))
                        .is_ok()
                    {
                        let resolved = self.infcx.resolve_trait_ref(tr);
                        if !resolved.args.has_infer() {
                            return self.select_depth(resolved, depth + 1);
                        }
                    }
                }
            }
            return SelectResult::Ambiguous;
        }
        // Specialization: of impls that all apply, the one specializing all others.
        if candidates.len() > 1 && candidates.iter().all(|c| matches!(c, Candidate::Impl(_))) {
            let imps: Vec<DefId> = candidates
                .iter()
                .filter_map(|c| {
                    if let Candidate::Impl(d) = c {
                        Some(*d)
                    } else {
                        None
                    }
                })
                .collect();
            if let Some(&best) = imps.iter().find(|&&a| {
                imps.iter().all(|&b| {
                    a == b || (self.tcx.impl_specializes(a, b) && !self.tcx.impl_specializes(b, a))
                })
            }) {
                candidates = vec![Candidate::Impl(best)];
            }
        }
        if self_ty.is_ty_var() && candidates.len() != 1 {
            return SelectResult::Ambiguous;
        }
        match candidates.len() {
            0 => SelectResult::Err,
            1 => {
                let chosen = candidates.pop().unwrap();
                if several {
                    choose(&chosen);
                }
                self.confirm_only(tr, &chosen)
            }
            _ => SelectResult::Ambiguous,
        }
    }

    fn confirm_only(&self, tr: TraitRef, candidate: &Candidate) -> SelectResult {
        let Some((nested, args)) = self.confirm(tr, candidate) else {
            return SelectResult::Err;
        };
        let kind = match (candidate, args) {
            (Candidate::Impl(def), Some(args)) => SelectionKind::Impl { def: *def, args },
            _ => self.kind_of(candidate),
        };
        SelectResult::Ok(Selection { kind, nested })
    }

    fn kind_of(&self, c: &Candidate) -> SelectionKind {
        match c {
            Candidate::Param(_) => SelectionKind::Param,
            Candidate::Impl(d) => SelectionKind::Impl {
                def: *d,
                args: Args::EMPTY,
            },
            Candidate::Builtin(_) => SelectionKind::Builtin,
            Candidate::Object(_) => SelectionKind::Object,
            Candidate::Closure(k) => SelectionKind::Closure(*k),
            Candidate::FnPointer => SelectionKind::FnPointer,
        }
    }

    fn assemble(&self, tr: TraitRef, self_ty: Ty) -> Vec<Candidate> {
        let mut out = Vec::new();
        // A numeric literal's type is still open. A where-clause like
        // `i32: From<T>` and its supertraits describe i32, and cannot
        // determine the type of an unrelated integer literal.
        let numeric_infer = matches!(
            self_ty.kind(),
            TyKind::Infer(InferTy::IntVar(_) | InferTy::FloatVar(_))
        );
        // A where-clause doesn't say what an opaque type hides: `T: Foo` is no reason for the
        // `impl Foo` that `f<T: Foo>` returns to be a `T`.
        self.infcx.with_opaque_types(|| {
            for p in self.env.preds.iter().filter(|_| !numeric_infer) {
                if let Predicate::Trait(p) = p
                    && p.def == tr.def
                    && self
                        .infcx
                        .probe(|| self.infcx.unify_args(p.args, tr.args).is_ok())
                {
                    out.push(Candidate::Param(*p));
                }
            }
        });
        // A projection or opaque type without a value here: what its declaration promises
        // (`type IntoIter: Iterator<Item = Self::Item>`, `-> impl FnMut(u8)`).
        if let TyKind::Alias(kind @ (AliasKind::Projection | AliasKind::Opaque), alias) =
            *self_ty.kind()
        {
            for p in self.alias_bounds(kind, alias) {
                if let Predicate::Trait(b) = p
                    && b.def == tr.def
                {
                    let b = self.normalize_trait_ref(b);
                    if self.infcx.probe(|| self.unify_bound(b, tr).is_some()) {
                        out.push(Candidate::Param(b));
                    }
                }
            }
        }
        // `dyn Trait` implements its principal trait, the supertraits, and its auto traits.
        if let TyKind::Dynamic(preds) = *self_ty.kind() {
            for obj_tr in self.object_traits(self_ty, preds) {
                if obj_tr.def != tr.def {
                    continue;
                }
                // `trait Bar<T: Iterator>: Foo<T::Item>`
                let obj_tr = if obj_tr.has_aliases() {
                    self.normalize_trait_ref(obj_tr)
                } else {
                    obj_tr
                };
                if self
                    .infcx
                    .probe(|| self.infcx.unify_args(obj_tr.args, tr.args).is_ok())
                {
                    out.push(Candidate::Object(obj_tr));
                }
            }
        }
        self.assemble_builtin(tr, self_ty, &mut out);
        if matches!(
            self_ty.kind(),
            TyKind::Infer(InferTy::IntVar(_) | InferTy::FloatVar(_))
        ) && out.iter().any(|c| matches!(c, Candidate::Builtin(_)))
        {
            return out;
        }
        // rustc_deny_explicit_impl: only a parameter bound or a compiler
        // proof can provide this trait.
        if self.is_lang(tr.def, "transmute_trait") {
            return out;
        }
        // Impls.
        let mut negative = false;
        let checking_owner = self
            .env
            .def
            .filter(|_| self.shared_cache.is_some() && tr.args.has_infer());
        let consider = |imp| {
            if checking_owner.is_some_and(|owner| !self.tcx.hir.impl_visible_from(imp, owner)) {
                return;
            }
            // Nor does an implementation: `&mut I` isn't what an `impl Iterator` hides.
            let Some(impl_tr) = self.tcx.impl_trait_ref(imp) else {
                return;
            };
            if !self.infcx.may_match(impl_tr.args, tr.args) {
                return;
            }
            let matches = || {
                let args = self.fresh_args(imp);
                let impl_tr = impl_tr.subst(args);
                if self.infcx.unify_args(impl_tr.args, tr.args).is_ok() {
                    return true;
                }
                if impl_tr.has_aliases() {
                    let mut extractor = ExtractProjections {
                        infcx: self.infcx,
                        obligations: Vec::new(),
                    };
                    let extracted_args = crate::fold::fold_args(impl_tr.args, &mut extractor);
                    if self.infcx.unify_args(extracted_args, tr.args).is_ok() {
                        return true;
                    }
                }
                false
            };
            let fits = (self.infcx).with_opaque_types(|| self.infcx.probe(matches));
            if fits {
                let item = self.tcx.hir.get_item(imp);
                if item.is_some_and(|i| {
                    i.attrs
                        .rustc
                        .contains(&urc_span::Symbol::intern("rustc_reservation_impl"))
                }) {
                    return;
                }
                let is_neg =
                    matches!(item.map(|i| &i.kind), Some(urc_hir::ItemKind::Impl(i)) if i.negative);
                if is_neg {
                    negative = true;
                } else {
                    out.push(Candidate::Impl(imp));
                }
            }
        };
        if let TyKind::Alias(AliasKind::Projection, _) = self_ty.kind() {
            self.tcx.for_each_blanket_impl(tr.def, consider);
        } else {
            self.tcx.for_each_relevant_impl(tr.def, self_ty, consider);
        }
        if negative && !out.iter().any(|c| matches!(c, Candidate::Param(_))) {
            out.retain(|c| !matches!(c, Candidate::Builtin(_)));
        }
        // An auto trait with no impl and no negative impl: structural.
        if !negative && out.is_empty() && self.tcx.is_auto_trait(tr.def) {
            if let Some(nested) = self.auto_trait_components(tr, self_ty) {
                out.push(Candidate::Builtin(nested));
            }
        }
        out
    }

    /// The declared bounds of a projection or opaque type, about it (with its arguments).
    fn alias_bounds(&self, kind: AliasKind, alias: AliasTy) -> Vec<Predicate> {
        let bounds: Vec<Predicate> = match kind {
            AliasKind::Projection => self.tcx.item_bounds(alias.def).iter().copied().collect(),
            AliasKind::Opaque => self.tcx.opaque_bounds(alias.def, alias.index),
            _ => return Vec::new(),
        };
        let mut preds: Vec<Predicate> = bounds.iter().map(|p| p.subst(alias.args)).collect();
        elaborate(self.tcx, &mut preds);
        // A nested bound such as `type Output: TryFrom<Input, Error: Into<Failure>>`
        // belongs to Output's declaration. When selecting Into for TryFrom::Error,
        // carry the constraints on that projection from its receiver's bounds.
        if kind == AliasKind::Projection
            && let Some(receiver) = alias.args.get(0).and_then(|arg| arg.as_ty())
            && let TyKind::Alias(outer_kind @ (AliasKind::Projection | AliasKind::Opaque), outer) =
                *receiver.kind()
        {
            // Bounds on what is projected from it are for those projections in turn.
            let self_ty = Ty::new(TyKind::Alias(kind, alias));
            let about = |mut ty: Ty| {
                while ty != self_ty {
                    match *ty.kind() {
                        TyKind::Alias(AliasKind::Projection, a) if !a.args.is_empty() => {
                            ty = a.args.ty(0);
                        }
                        _ => return false,
                    }
                }
                true
            };
            for predicate in self.alias_bounds(outer_kind, outer) {
                let applies = match predicate {
                    Predicate::Trait(tr) => about(tr.self_ty()),
                    Predicate::Projection(projection, _) => about(projection.args.ty(0)),
                    _ => false,
                };
                if applies && !preds.contains(&predicate) {
                    preds.push(predicate);
                }
            }
        }
        // The bounds' own equalities apply inside them: `type TryType: Try<Residual = Self>`
        // makes the supertrait `FromResidual<<TryType as Try>::Residual>` `FromResidual<Self>`.
        let eqs: Vec<(AliasTy, Ty)> = preds
            .iter()
            .filter_map(|p| match *p {
                Predicate::Projection(a, t) => Some((a, t)),
                _ => None,
            })
            .collect();
        if eqs.is_empty() {
            return preds;
        }
        struct Subst<'e>(&'e [(AliasTy, Ty)], u32);
        impl TypeFolder for Subst<'_> {
            fn fold_ty(&mut self, t: Ty) -> Ty {
                if !t.has_aliases() || self.1 > 8 {
                    return t;
                }
                if let TyKind::Alias(AliasKind::Projection, a) = *t.kind()
                    && let Some(&(_, v)) = self
                        .0
                        .iter()
                        .find(|(b, _)| b.def == a.def && b.args == a.args)
                {
                    self.1 += 1;
                    let r = self.fold_ty(v);
                    self.1 -= 1;
                    return r;
                }
                crate::fold::super_fold_ty(t, self)
            }
        }
        preds
            .into_iter()
            .map(|p| match p {
                Predicate::Trait(tr) => Predicate::Trait(TraitRef::new(
                    tr.def,
                    crate::fold::fold_args(tr.args, &mut Subst(&eqs, 0)),
                )),
                Predicate::Projection(alias, ty) => {
                    let mut substitute = Subst(&eqs, 0);
                    Predicate::Projection(
                        AliasTy {
                            args: crate::fold::fold_args(alias.args, &mut substitute),
                            ..alias
                        },
                        substitute.fold_ty(ty),
                    )
                }
                other => other,
            })
            .collect()
    }

    /// The traits a `dyn` type implements: its principal (with `Self` = the dyn type), the
    /// principal's supertraits, and its auto traits.
    pub fn object_traits(&self, self_ty: Ty, preds: PredList) -> Vec<TraitRef> {
        let mut out = Vec::new();
        for p in preds.as_slice() {
            match *p {
                ExistentialPredicate::Trait { def, args } => {
                    let mut full = vec![GenericArg::Ty(self_ty)];
                    full.extend_from_slice(args.as_slice());
                    out.push(TraitRef::new(def, Args::new(&full)));
                }
                ExistentialPredicate::AutoTrait(def) => {
                    out.push(TraitRef::new(def, Args::from_tys(&[self_ty])))
                }
                ExistentialPredicate::Projection { .. } => {}
            }
        }
        let mut preds: Vec<Predicate> = out.iter().map(|t| Predicate::Trait(*t)).collect();
        elaborate(self.tcx, &mut preds);
        preds
            .into_iter()
            .filter_map(|p| match p {
                Predicate::Trait(t) => Some(t),
                _ => None,
            })
            .collect()
    }

    fn assemble_builtin(&self, tr: TraitRef, self_ty: Ty, out: &mut Vec<Candidate>) {
        let def = tr.def;
        // `T: Alias` for a trait alias: its bounds hold for `T`.
        if self.tcx.hir.def_kind(def) == urc_hir::DefKind::TraitAlias {
            let trait_self = Ty::param(self.tcx.generics_of(def).parent_count, kw::SelfUpper);
            let nested = self
                .tcx
                .predicates_of(def)
                .iter()
                .filter(|p| match p {
                    Predicate::Trait(t) => t.self_ty() == trait_self && t.def != def,
                    Predicate::Projection(a, _) => {
                        a.args.get(0) == Some(GenericArg::Ty(trait_self))
                    }
                    _ => false,
                })
                .map(|p| p.subst(tr.args))
                .collect();
            out.push(Candidate::Builtin(nested));
            return;
        }
        if self.is_lang(def, "transmute_trait") {
            let safety = tr
                .args
                .get(2)
                .and_then(|assume| assume.as_const())
                .and_then(|assume| {
                    self.tcx
                        .const_bool_field(assume, urc_span::Symbol::intern("safety"))
                });
            if let Some(source) = tr.args.get(1).and_then(|arg| arg.as_ty())
                && self.proves_transmute(source, self_ty, safety == Some(true))
            {
                out.push(Candidate::Builtin(Vec::new()));
            }
        } else if self.is_lang(def, "sized") {
            if let Some(nested) = self.sized_components(self_ty) {
                out.push(Candidate::Builtin(nested));
            }
        } else if self.is_lang(def, "meta_sized") || self.is_lang(def, "pointee_sized") {
            let ok =
                !matches!(self_ty.kind(), TyKind::Foreign(_)) || self.is_lang(def, "pointee_sized");
            if ok {
                out.push(Candidate::Builtin(Vec::new()));
            }
        } else if self.is_lang(def, "copy")
            || self.is_lang(def, "clone")
            || self.is_lang(def, "trivial_clone")
        {
            if let Some(nested) = self.copy_components(tr, self_ty) {
                out.push(Candidate::Builtin(nested));
            }
        } else if let Some(kind) = self
            .tcx
            .fn_trait_kind(def)
            .or_else(|| self.tcx.async_fn_trait_kind(def))
        {
            // `AsyncFn*` can lend.
            let lending = self.tcx.async_fn_trait_kind(def).is_some();
            match *self_ty.kind() {
                TyKind::Closure(c, args) => {
                    if !lending
                        && kind != ClosureKind::FnOnce
                        && self.by_move_output(c, args).is_some()
                    {
                        // What it returns borrows from it.
                    } else if let Some(k) = self.closures.closure_kind(c, args) {
                        if k <= kind || kind == ClosureKind::FnOnce {
                            out.push(Candidate::Closure(k));
                        }
                    } else {
                        out.push(Candidate::Closure(kind));
                    }
                }
                TyKind::FnDef(..) | TyKind::FnPtr(_) => {
                    let has_target_features = match *self_ty.kind() {
                        TyKind::FnDef(def, _) => self
                            .tcx
                            .hir
                            .get_item(def)
                            .is_some_and(|item| !item.attrs.target_features.is_empty()),
                        _ => false,
                    };
                    if let Some(sig) = self.fn_sig_of(self_ty)
                        && !sig.unsafe_
                        && !sig.c_variadic
                        && (sig.abi == Abi::Rust
                            || sig.abi.uses_c_calling_convention() && !has_target_features)
                    {
                        out.push(Candidate::FnPointer);
                    }
                }
                _ => {}
            }
        } else if self.is_lang(def, "tuple_trait") {
            if matches!(self_ty.kind(), TyKind::Tuple(_)) || self_ty.is_unit() {
                out.push(Candidate::Builtin(Vec::new()));
            }
        } else if self.is_lang(def, "pointee_trait")
            || self.is_lang(def, "discriminant_kind")
            || self.is_lang(def, "destruct")
            || self.is_lang(def, "fn_ptr_trait") && matches!(self_ty.kind(), TyKind::FnPtr(_))
            || self.is_lang(def, "fn_addr_trait")
                && matches!(self_ty.kind(), TyKind::FnPtr(_) | TyKind::FnDef(..))
        {
            out.push(Candidate::Builtin(Vec::new()));
        } else if self.is_lang(def, "unsize") {
            let target = tr.args.ty(1);
            if let Some(nested) =
                self.unsize_components(self_ty, self.infcx.shallow_resolve(target))
            {
                out.push(Candidate::Builtin(nested));
            }
        } else if self.is_lang(def, "freeze") || self.is_lang(def, "unpin") {
            // Structural like auto traits; handled with them when there are no impls.
        } else if self.is_lang(def, "bikeshed_guaranteed_no_drop") {
            out.push(Candidate::Builtin(Vec::new()));
        } else if self.is_lang(def, "future_trait") {
            if self.is_coroutine(self_ty, hir::ClosureKind::Async) {
                out.push(Candidate::Builtin(Vec::new()));
            }
        } else if matches!(self_ty.kind(), TyKind::Coroutine(..))
            && (self.is_lang(def, "iterator") || self.is_lang(def, "fused_iterator"))
        {
            if self.is_coroutine(self_ty, hir::ClosureKind::Gen) {
                out.push(Candidate::Builtin(Vec::new()));
            }
        }
    }

    fn is_coroutine(&self, ty: Ty, kind: hir::ClosureKind) -> bool {
        matches!(*ty.kind(), TyKind::Coroutine(c, _) if self.tcx.coroutine_kind(c) == kind)
    }

    /// What `FnOnce` returns for a closure whose coroutine borrows from its environment.
    pub fn by_move_output(&self, c: ClosureRef, args: Args) -> Option<Ty> {
        let output = self.closures.closure_sig(c, args)?.output();
        by_move_coroutine(c, output, |t| self.infcx.shallow_resolve(t))
    }

    pub fn fn_sig_of(&self, ty: Ty) -> Option<FnSig> {
        match *ty.kind() {
            TyKind::FnDef(d, args) => Some(self.tcx.fn_sig(d).subst(args)),
            TyKind::FnPtr(sig) => Some(sig),
            TyKind::Closure(c, args) => self.closures.closure_sig(c, args),
            _ => None,
        }
    }

    fn sized_trait(&self) -> Option<DefId> {
        self.lang("sized")
    }

    /// Whether a type parameter is declared to be `Sized`.
    fn is_sized_param(&self, ty: Ty) -> bool {
        self.sized_trait().is_some_and(|sized| {
            let sized = TraitRef::new(sized, Args::from_tys(&[ty]));
            self.evaluate(Predicate::Trait(sized)) == Eval::Holds
        })
    }

    /// `T: Sized` built-in: `None` if not sized (or unknown).
    fn sized_components(&self, ty: Ty) -> Option<Vec<Predicate>> {
        match *ty.kind() {
            TyKind::Str | TyKind::Slice(_) | TyKind::Dynamic(_) | TyKind::Foreign(_) => None,
            TyKind::Param(..) => None,
            // A projection without a value here: `Sized` as its declaration says. Opaque
            // types are `Sized`.
            TyKind::Alias(AliasKind::Projection, a) => {
                self.tcx.assoc_ty_is_sized(a.def).then(Vec::new)
            }
            TyKind::Alias(..) => Some(Vec::new()),
            TyKind::Infer(InferTy::TyVar(_)) => None,
            TyKind::Tuple(ts) => match ts.as_slice().last() {
                Some(&last) => Some(vec![Predicate::Trait(TraitRef::new(
                    self.sized_trait()?,
                    Args::from_tys(&[last]),
                ))]),
                None => Some(Vec::new()),
            },
            TyKind::Adt(d, args) => {
                let adt = self.tcx.adt_def(d);
                // A struct is unsized if its last field is.
                if adt.is_struct()
                    && let Some(last) = adt.variants.first().and_then(|v| v.fields.last())
                {
                    let t = last.ty.subst(args);
                    if t.has_params()
                        || matches!(
                            t.kind(),
                            TyKind::Str
                                | TyKind::Slice(_)
                                | TyKind::Dynamic(_)
                                | TyKind::Adt(..)
                                | TyKind::Tuple(_)
                        )
                    {
                        return Some(vec![Predicate::Trait(TraitRef::new(
                            self.sized_trait()?,
                            Args::from_tys(&[t]),
                        ))]);
                    }
                }
                Some(Vec::new())
            }
            _ => Some(Vec::new()),
        }
    }

    /// `T: Copy`/`Clone` built-in for function types, tuples and closures, as in rustc;
    /// primitives, pointers, shared references, `!` and arrays get theirs from impls in core.
    /// Integer and float variables are built-in too (every candidate type is `Copy`), so
    /// they don't come out ambiguous between the integer types' impls.
    fn copy_components(&self, tr: TraitRef, ty: Ty) -> Option<Vec<Predicate>> {
        let same = |t: Ty| Predicate::Trait(TraitRef::new(tr.def, Args::from_tys(&[t])));
        match *ty.kind() {
            TyKind::Infer(InferTy::IntVar(_) | InferTy::FloatVar(_)) => Some(Vec::new()),
            TyKind::FnDef(..) | TyKind::FnPtr(_) => Some(Vec::new()),
            TyKind::Tuple(ts) => Some(ts.as_slice().iter().map(|&t| same(t)).collect()),
            TyKind::Pat(base, _) => Some(vec![same(base)]),
            TyKind::Closure(c, args) => {
                let upvars = self.closures.closure_upvars(c, args)?;
                Some(upvars.into_iter().map(same).collect())
            }
            _ => None,
        }
    }

    /// Auto traits (`Send`, `Sync`, …) hold if they hold for every component.
    fn auto_trait_components(&self, tr: TraitRef, ty: Ty) -> Option<Vec<Predicate>> {
        if self.is_lang(tr.def, "unpin") && matches!(ty.kind(), TyKind::Coroutine(..)) {
            return None;
        }
        let same = |t: Ty| Predicate::Trait(TraitRef::new(tr.def, Args::from_tys(&[t])));
        match *ty.kind() {
            TyKind::Param(..) | TyKind::Foreign(_) | TyKind::Infer(InferTy::TyVar(_)) => None,
            TyKind::Alias(AliasKind::Projection, _) => None,
            TyKind::Alias(AliasKind::Opaque, a) => {
                let hidden = self.tcx.opaque_hidden_type(a.def, a.index).subst(a.args);
                Some(vec![same(hidden)])
            }
            TyKind::Alias(..) => None,
            TyKind::Dynamic(preds) => {
                if preds
                    .as_slice()
                    .iter()
                    .any(|p| matches!(p, ExistentialPredicate::AutoTrait(d) if *d == tr.def))
                {
                    Some(Vec::new())
                } else {
                    None
                }
            }
            TyKind::Adt(d, args) => {
                let adt = self.tcx.adt_def(d);
                if adt.is_phantom_data {
                    return Some(vec![same(args.ty(0))]);
                }
                Some(
                    adt.variants
                        .iter()
                        .flat_map(|v| v.fields.iter().map(|f| same(f.ty.subst(args))))
                        .collect(),
                )
            }
            TyKind::Tuple(ts) => Some(ts.as_slice().iter().map(|&t| same(t)).collect()),
            TyKind::Array(e, _) | TyKind::Slice(e) | TyKind::Ref(e, _) | TyKind::RawPtr(e, _) => {
                Some(vec![same(e)])
            }
            TyKind::Closure(c, args) => {
                let captures = self.closures.closure_upvars(c, args).unwrap_or_default();
                Some(captures.into_iter().map(same).collect())
            }
            TyKind::Coroutine(c, args) => {
                let mut parts = self.closures.closure_upvars(c, args).unwrap_or_default();
                if let Some(kept) = self.tcx.kept_in_coroutine(c) {
                    parts.extend(kept.iter().map(|ty| ty.subst(args)));
                }
                Some(parts.into_iter().map(same).collect())
            }
            TyKind::Pat(base, _) => Some(vec![same(base)]),
            _ => Some(Vec::new()),
        }
    }

    /// `T: Unsize<U>`: arrays to slices, sized types to `dyn Trait`.
    fn unsize_components(&self, from: Ty, to: Ty) -> Option<Vec<Predicate>> {
        match (*from.kind(), *to.kind()) {
            (TyKind::Array(e, _), TyKind::Slice(e2)) => {
                self.infcx.unify(e, e2).ok().map(|_| Vec::new())
            }
            (TyKind::Dynamic(source), TyKind::Dynamic(target)) => {
                self.unsize_object(from, source, target)
            }
            (TyKind::Adt(d1, a1), TyKind::Adt(d2, a2)) if d1 == d2 => {
                let adt = self.tcx.adt_def(d1);
                if adt.is_box {
                    if a1.len() > 1 && a2.len() > 1 {
                        self.infcx.unify(a1.ty(1), a2.ty(1)).ok()?;
                    }
                    let unsize = self.lang("unsize")?;
                    return Some(vec![Predicate::Trait(TraitRef::new(
                        unsize,
                        Args::from_tys(&[a1.ty(0), a2.ty(0)]),
                    ))]);
                }
                if !adt.is_struct() {
                    return None;
                }
                let v = adt.non_enum_variant();
                let last = v.fields.last()?;
                let last_from = last.ty.subst(a1);
                let last_to = last.ty.subst(a2);
                for f in &v.fields[..v.fields.len() - 1] {
                    let f1 = f.ty.subst(a1);
                    let f2 = f.ty.subst(a2);
                    self.infcx.unify(f1, f2).ok()?;
                }
                let unsize = self.lang("unsize")?;
                Some(vec![Predicate::Trait(TraitRef::new(
                    unsize,
                    Args::from_tys(&[last_from, last_to]),
                ))])
            }
            (_, TyKind::Dynamic(preds)) => {
                let mut nested = Vec::new();
                for t in self.object_traits_for_unsize(from, preds) {
                    nested.push(Predicate::Trait(t));
                }
                for p in preds.as_slice() {
                    if let ExistentialPredicate::Projection { def, args, term } = *p {
                        let mut full = vec![GenericArg::Ty(from)];
                        full.extend_from_slice(args.as_slice());
                        nested.push(Predicate::Projection(
                            AliasTy {
                                def,
                                args: Args::new(&full),
                                index: 0,
                            },
                            term,
                        ));
                    }
                }
                if let Some(sized) = self.sized_trait() {
                    nested.push(Predicate::Trait(TraitRef::new(
                        sized,
                        Args::from_tys(&[from]),
                    )));
                }
                Some(nested)
            }
            _ => None,
        }
    }

    /// `dyn Sub + Send` to `dyn Super`: the target's trait is among those of the source, and
    /// has the associated types the target names.
    fn unsize_object(
        &self,
        from: Ty,
        source: PredList,
        target: PredList,
    ) -> Option<Vec<Predicate>> {
        let traits = self.object_traits(from, source);
        let has_autos = target.as_slice().iter().all(|p| match *p {
            ExistentialPredicate::AutoTrait(def) => traits.iter().any(|tr| tr.def == def),
            _ => true,
        });
        if !has_autos {
            return None;
        }
        let Some((def, args)) = target.principal() else {
            return Some(Vec::new());
        };
        let unify = |tr: &TraitRef| {
            let source_args = Args::new(&tr.args.as_slice()[1..]);
            self.infcx.unify_args(source_args, args).is_ok()
        };
        let mut fits: Vec<TraitRef> = (traits.into_iter())
            .filter(|tr| tr.def == def)
            .map(|tr| self.normalize_trait_ref(tr))
            .filter(|tr| self.infcx.probe(|| unify(tr)))
            .collect();
        fits.dedup();
        // `Super<u8> + Super<u16>` to `Super<_>` says nothing about the `_`.
        if fits.len() == 1 || !fits.is_empty() && !args.has_infer() {
            unify(&fits[0]);
        } else if fits.is_empty() {
            return None;
        }
        let projections = target.as_slice().iter().filter_map(|p| match *p {
            ExistentialPredicate::Projection { def, args, term } => {
                let args = [&[GenericArg::Ty(from)], args.as_slice()].concat();
                let args = Args::new(&args);
                Some(Predicate::Projection(
                    AliasTy {
                        def,
                        args,
                        index: 0,
                    },
                    term,
                ))
            }
            _ => None,
        });
        Some(projections.collect())
    }

    fn object_traits_for_unsize(&self, from: Ty, preds: PredList) -> Vec<TraitRef> {
        let mut out = Vec::new();
        for p in preds.as_slice() {
            match *p {
                ExistentialPredicate::Trait { def, args } => {
                    let mut full = vec![GenericArg::Ty(from)];
                    full.extend_from_slice(args.as_slice());
                    out.push(TraitRef::new(def, Args::new(&full)));
                }
                ExistentialPredicate::AutoTrait(def) => {
                    out.push(TraitRef::new(def, Args::from_tys(&[from])))
                }
                ExistentialPredicate::Projection { .. } => {}
            }
        }
        out
    }

    /// Unifies a bound with a goal. A projection in it that waits for an inference variable
    /// (`take() -> impl Parser<I, <I as Stream>::Slice>`) fits what the goal has in its place,
    /// and leaves that equality to prove.
    fn unify_bound(&self, bound: TraitRef, tr: TraitRef) -> Option<Vec<Predicate>> {
        // Self is the alias the bound is about.
        let (this, rest) = bound.args.as_slice().split_first()?;
        let waits = (rest.iter()).any(|argument| {
            (argument.as_ty()).is_some_and(|ty| ty.has_aliases() && ty.has_infer())
        });
        // What the goal leaves open must not take such a projection for its answer: nothing
        // would normalize it once the variable in it is known.
        if !(waits && tr.args.has_infer())
            && (self.infcx).probe(|| self.infcx.unify_args(bound.args, tr.args).is_ok())
        {
            self.infcx.unify_args(bound.args, tr.args).ok()?;
            return Some(Vec::new());
        }
        if !waits {
            return None;
        }
        let mut waiting = WaitingProjections {
            solver: self,
            obligations: Vec::new(),
        };
        let mut args = vec![*this];
        args.extend_from_slice(crate::fold::fold_args(Args::new(rest), &mut waiting).as_slice());
        self.infcx.unify_args(Args::new(&args), tr.args).ok()?;
        Some(waiting.obligations)
    }

    /// Commits to a candidate: unifies for real; returns its nested obligations (and for
    /// an impl, the impl's arguments).
    fn confirm(&self, tr: TraitRef, c: &Candidate) -> Option<(Vec<Predicate>, Option<Args>)> {
        match c {
            Candidate::Param(p) => self.unify_bound(*p, tr).map(|nested| (nested, None)),
            Candidate::Object(o) => self
                .infcx
                .unify_args(o.args, tr.args)
                .ok()
                .map(|_| (Vec::new(), None)),
            Candidate::Builtin(nested) => Some((nested.clone(), None)),
            Candidate::Impl(imp) => {
                let args = self.fresh_args(*imp);
                let impl_tr = self.tcx.impl_trait_ref(*imp)?.subst(args);
                let mut nested: Vec<Predicate> = Vec::new();
                // An open goal must not take a projection of the header for its answer:
                // `impl<A: IntoIterator> From<(A,)> for Zip<(A::IntoIter,)>`.
                let binds = impl_tr.has_aliases() && tr.args.has_infer();
                if !binds
                    && self
                        .infcx
                        .probe(|| self.infcx.unify_args(impl_tr.args, tr.args).is_ok())
                {
                    let _ = self.infcx.unify_args(impl_tr.args, tr.args);
                } else if impl_tr.has_aliases() {
                    let mut extractor = ExtractProjections {
                        infcx: self.infcx,
                        obligations: Vec::new(),
                    };
                    let extracted_args = crate::fold::fold_args(impl_tr.args, &mut extractor);
                    self.infcx.unify_args(extracted_args, tr.args).ok()?;
                    nested.extend(extractor.obligations);
                } else {
                    return None;
                }
                let preds: Vec<Predicate> = self
                    .tcx
                    .predicates_of(*imp)
                    .iter()
                    .map(|p| p.subst(args))
                    .collect();
                nested.extend(preds);
                Some((nested, Some(args)))
            }
            Candidate::Closure(_) | Candidate::FnPointer => {
                // `F: Fn<Args>`: the arguments tuple must match the signature's inputs.
                let self_ty = self.infcx.shallow_resolve(tr.self_ty());
                let sig = self.fn_sig_of(self_ty)?;
                let inputs: Vec<Ty> = sig
                    .inputs()
                    .iter()
                    .map(|&t| self.infcx.resolve_vars(t))
                    .collect();
                let raw_tuple = Ty::tuple(&inputs);
                let mut nested = Vec::new();
                // `F: AsyncFn<Args>` is `F: Fn<Args>` with a future for its output.
                if self.tcx.async_fn_trait_kind(tr.def).is_some() {
                    nested.push(Predicate::Trait(TraitRef::new(
                        self.tcx.lang_item("future_trait")?,
                        Args::from_tys(&[sig.output()]),
                    )));
                }
                let args_tuple = self.normalize_keep(raw_tuple);
                if let Some(GenericArg::Ty(t)) = tr.args.get(1) {
                    let t = self.normalize_keep(self.infcx.resolve_vars(t));
                    if self.infcx.unify(t, args_tuple).is_err() {
                        let args_tuple_norm = self.normalize(args_tuple, &mut nested);
                        let t_norm = self.normalize(t, &mut nested);
                        self.infcx.unify(t_norm, args_tuple_norm).ok()?;
                    }
                }
                Some((nested, None))
            }
        }
    }

    /// Reveal a trait method's return-position impl Trait through the
    /// selected implementation once its receiver and arguments are concrete.
    /// Without `hidden`, only as far as the implementation's signature tells.
    fn reveal_opaque(&self, alias: AliasTy, hidden: bool) -> Option<Ty> {
        let Some(trait_) = self
            .tcx
            .assoc_container(alias.def)
            .filter(|&def| self.tcx.is_trait(def))
        else {
            return hidden.then(|| {
                self.tcx
                    .opaque_hidden_type(alias.def, alias.index)
                    .subst(alias.args)
            });
        };
        if hidden && alias.args.has_params() || alias.args.has_infer() {
            return None;
        }
        let count = self.tcx.generics_of(trait_).count() as usize;
        let (trait_args, method_args) = alias.args.as_slice().split_at_checked(count)?;
        let tr = TraitRef::new(trait_, Args::new(trait_args));
        let SelectResult::Ok(selection) = self.select(tr) else {
            return None;
        };
        let SelectionKind::Impl { def, args } = selection.kind else {
            return None;
        };
        self.solve_now(selection.nested);
        let args = self.infcx.resolve_args(args);
        if args.has_infer() {
            return None;
        }
        let (method, container_args) = self
            .impl_item(def, args, self.tcx.hir.name(alias.def), true)
            .unwrap_or((alias.def, tr.args));
        if method == alias.def {
            if !hidden {
                return None;
            }
            // A default method uses the hidden type of its own body.
            let hidden = self.tcx.opaque_hidden_type(alias.def, alias.index);
            return (!hidden.is_error()).then(|| hidden.subst(alias.args));
        }
        let mut args = container_args.as_slice().to_vec();
        args.extend_from_slice(method_args);
        let provided = self.tcx.fn_sig(method).output().subst(Args::new(&args));
        self.match_opaque(alias, provided)
    }

    /// What stands for the trait method's `impl Trait` in the type an implementation returns:
    /// `u8` for `Option<impl Copy>` and `Option<u8>`.
    fn match_opaque(&self, alias: AliasTy, provided: Ty) -> Option<Ty> {
        let declared = self.tcx.fn_sig(alias.def).output().subst(alias.args);
        if matches!(declared.kind(), TyKind::Alias(AliasKind::Opaque, a) if *a == alias) {
            return Some(provided);
        }
        let mut opaques = OpaqueVars {
            infcx: self.infcx,
            method: alias.def,
            vars: Vec::new(),
        };
        let mut pending = Vec::new();
        let declared = opaques.fold_ty(declared);
        let declared = self.normalize(declared, &mut pending);
        let provided = self.normalize(provided, &mut pending);
        self.infcx.unify(declared, provided).ok()?;
        // `impl Iterator<Item = impl Copy>`: the inner one shows in the outer one's bounds.
        let mut next = 0;
        while next < opaques.vars.len() && !opaques.vars.iter().any(|v| v.0 == alias.index) {
            let (index, _) = opaques.vars[next];
            next += 1;
            for bound in self.tcx.opaque_bounds(alias.def, index) {
                if let Predicate::Projection(projection, term) = bound.subst(alias.args) {
                    let ty = Ty::new(TyKind::Alias(AliasKind::Projection, projection));
                    let ty = opaques.fold_ty(ty);
                    let ty = self.normalize(ty, &mut pending);
                    let term = opaques.fold_ty(term);
                    self.infcx.unify(ty, term).ok()?;
                }
            }
        }
        self.solve_now(pending);
        let (_, var) = opaques.vars.iter().find(|v| v.0 == alias.index)?;
        let ty = self.infcx.resolve_vars(*var);
        (!ty.has_infer()).then_some(ty)
    }

    /// An item of an impl, or (specialization) of a less specific impl it specializes that
    /// has it: the item, and the arguments of the impl it's in.
    pub fn impl_item(
        &self,
        imp: DefId,
        impl_args: Args,
        name: Symbol,
        value: bool,
    ) -> Option<(DefId, Args)> {
        if let Some(i) = self.tcx.assoc_item(imp, name, value) {
            return Some((i, impl_args));
        }
        let tr = self.tcx.impl_trait_ref(imp)?.subst(impl_args);
        let parents: Vec<DefId> = self
            .tcx
            .trait_impls(tr.def)
            .iter()
            .copied()
            .filter(|&p| {
                p != imp
                    && self.tcx.assoc_item(p, name, value).is_some()
                    && self.tcx.impl_specializes(imp, p)
            })
            .collect();
        // The closest: the parent that specializes the other parents.
        let &p = parents
            .iter()
            .find(|&&a| {
                parents
                    .iter()
                    .all(|&b| a == b || self.tcx.impl_specializes(a, b))
            })
            .or(parents.first())?;
        let p_args = self.fresh_args(p);
        let ptr = self.tcx.impl_trait_ref(p)?.subst(p_args);
        self.infcx.unify_args(ptr.args, tr.args).ok()?;
        Some((
            self.tcx.assoc_item(p, name, value)?,
            self.infcx.resolve_args(p_args),
        ))
    }

    /// The impl and its arguments a successful impl selection used (the confirmation adds a
    /// marker obligation carrying them; see `select_impl`).
    pub fn select_impl(&self, tr: TraitRef) -> Option<(DefId, Args)> {
        let r = self.infcx.commit_if_ok(|| match self.select(tr) {
            SelectResult::Ok(sel) => Ok(sel),
            _ => Err(()),
        });
        let sel = r.ok()?;
        match sel.kind {
            SelectionKind::Impl { def, args } => {
                let mut args = self.infcx.resolve_args(args);
                // What only its bounds say: `B` of `F: FnMut(I::Item) -> B`.
                if args.has_infer() {
                    self.solve_now(sel.nested);
                    args = self.infcx.resolve_args(args);
                }
                Some((def, args))
            }
            _ => None,
        }
    }

    // ---------------------------------------------------------------------------------------
    // Evaluation (does it hold? no side effects)

    pub fn evaluate(&self, p: Predicate) -> Eval {
        // Evaluation is speculative as a whole. Within that probe, successful
        // sibling obligations must share their inferred types (for example a
        // closure's Output equality determines the type of a later Sized goal).
        // Top-level evaluation rolls back every inference effect. A closed
        // ordinary goal in this body's fixed environment is repeatable. Do not
        // reuse ambiguity, inference/opaque/closure queries, or proofs entered
        // from an existing recursive/coinductive context.
        let key = match p {
            Predicate::Trait(tr)
                if self.shared_cache.is_some()
                    && self.nesting.get() == 0
                    && self.auto_stack.borrow().is_empty()
                    && !self.tcx.is_auto_trait(tr.def) =>
            {
                let tr = self.infcx.resolve_trait_ref(tr);
                (tr.args.flags() == 0).then_some(tr)
            }
            _ => None,
        };
        if let Some(key) = key
            && let Some(answer) = self
                .shared_cache
                .unwrap()
                .evaluations
                .borrow()
                .get(&key)
                .copied()
        {
            return answer;
        }
        if let Some(key) = key
            && self.env.preds.is_empty()
            && self.tcx.closed_evaluations.read().unwrap().contains(&key)
        {
            self.shared_cache
                .unwrap()
                .evaluations
                .borrow_mut()
                .insert(key, Eval::Holds);
            return Eval::Holds;
        }
        let answer = self.infcx.probe(|| self.evaluate_depth(p, 0));
        if let Some(key) = key
            && answer != Eval::Ambiguous
        {
            self.shared_cache
                .unwrap()
                .evaluations
                .borrow_mut()
                .insert(key, answer);
            // Empty environments have the same closed facts across bodies.
            // Keep only successful proofs; ambiguity, failure, inference and
            // closure/opaque state never enter the cross-body cache.
            if answer == Eval::Holds && self.env.preds.is_empty() && !self.tcx.dcx.has_errors() {
                self.tcx.closed_evaluations.write().unwrap().insert(key);
            }
        }
        answer
    }

    /// The predicate with what's known of its inference variables, if none are left.
    fn closed(&self, p: Predicate) -> Option<Predicate> {
        Some(match p {
            Predicate::Trait(tr) => {
                let tr = self.infcx.resolve_trait_ref(tr);
                (!tr.args.has_infer()).then_some(Predicate::Trait(tr))?
            }
            Predicate::Projection(alias, ty) => {
                let ty = self.infcx.resolve_vars(ty);
                let args = self.infcx.resolve_args(alias.args);
                (!ty.has_infer() && !args.has_infer())
                    .then_some(Predicate::Projection(AliasTy { args, ..alias }, ty))?
            }
            _ => return None,
        })
    }

    fn evaluate_depth(&self, p: Predicate, depth: u32) -> Eval {
        if matches!(p, Predicate::Trait(tr) if self.tcx.is_auto_trait(tr.def)) {
            return self.evaluate_uncached(p, depth);
        }
        let Some(p) = self.closed(p) else {
            return self.evaluate_open(p, depth);
        };
        if let Some(&answer) = self.answers_about(p).closed.borrow().get(&p) {
            return answer;
        }
        let cycles = self.cycles.get();
        let answer = self.evaluate_uncached(p, depth);
        // It may hold where what it needs isn't being decided.
        if answer == Eval::Fails && self.cycles.get() != cycles && !self.goals.borrow().is_empty() {
            return answer;
        }
        // Inside the proof of an auto trait, an answer can assume what is being proven.
        if answer != Eval::Ambiguous && self.auto_stack.borrow().is_empty() {
            self.answers_about(p).closed.borrow_mut().insert(p, answer);
        }
        answer
    }

    fn resolved(&self, p: Predicate) -> Option<Predicate> {
        match p {
            Predicate::Trait(tr) => Some(Predicate::Trait(self.infcx.resolve_trait_ref(tr))),
            Predicate::Projection(alias, ty) => {
                let args = self.infcx.resolve_args(alias.args);
                let ty = self.infcx.resolve_vars(ty);
                Some(Predicate::Projection(AliasTy { args, ..alias }, ty))
            }
            _ => None,
        }
    }

    /// The answers for the whole body, if nothing more can be found out about the types.
    fn answers_about(&self, goal: Predicate) -> &Answers {
        let settled = goal_flags(goal) & flags::HAS_OPEN_CLOSURE == 0
            && (goal_flags(goal) & flags::NEEDS_CLOSURE_INFO == 0 || !self.infcx.defines_opaques());
        match self.shared_cache {
            Some(cache) if settled => &cache.answers,
            _ => &self.answers,
        }
    }

    /// The goal with what's known of its variables, and with these numbered from 0, if the
    /// answer only depends on that.
    fn open_goal(&self, p: Predicate) -> Option<(Predicate, Predicate, Renumber)> {
        if !self.auto_stack.borrow().is_empty() {
            return None;
        }
        let resolved = self.resolved(p)?;
        // What a type hides in this function is learned too. It isn't part of the goal.
        if goal_flags(resolved) & flags::NEEDS_CLOSURE_INFO != 0 && self.infcx.defines_opaques() {
            return None;
        }
        let mut variables = Renumber::default();
        let goal = crate::fold::fold_predicate(resolved, &mut variables);
        Some((resolved, goal, variables))
    }

    /// Goals with inference variables. The answer only depends on the goal, whichever variables
    /// they are, and so does what they turn out to be if it holds.
    fn evaluate_open(&self, p: Predicate, depth: u32) -> Eval {
        let Some((resolved, goal, mut variables)) = self.open_goal(p) else {
            return self.evaluate_uncached(p, depth);
        };
        // Selection tries less from the third level on.
        let key = (goal, depth.min(2));
        let answers = self.answers_about(goal);
        let known = answers.open.borrow().get(&key).copied();
        if let Some((answer, learned)) = known {
            if learned == goal {
                return answer;
            }
            let learned = crate::fold::fold_predicate(learned, &mut Renamed(&variables));
            let unified = self.infcx.commit_if_ok(|| match (resolved, learned) {
                (Predicate::Trait(a), Predicate::Trait(b)) => self.infcx.unify_args(a.args, b.args),
                (Predicate::Projection(a, x), Predicate::Projection(b, y)) => {
                    self.infcx.unify_args(a.args, b.args)?;
                    self.infcx.unify(x, y)
                }
                _ => unreachable!("a goal and what is learned of it are alike"),
            });
            if unified.is_ok() {
                return answer;
            }
        }
        let gave_up = self.gave_up.get();
        let answer = self.evaluate_uncached(p, depth);
        if self.gave_up.get() == gave_up {
            let learned = match answer {
                Eval::Holds => self.resolved(p).unwrap_or(resolved),
                _ => resolved,
            };
            // Variables that became equal go by the name of one of them.
            for var in &mut variables.types {
                let now = self.infcx.shallow_resolve(Ty::new(TyKind::Infer(*var)));
                if let TyKind::Infer(now) = *now.kind() {
                    *var = now;
                }
            }
            let count = variables.count();
            let learned = crate::fold::fold_predicate(learned, &mut variables);
            // Not if there's something new that isn't known.
            if variables.count() == count {
                (answers.open.borrow_mut()).insert(key, (answer, learned));
            }
        }
        answer
    }

    fn evaluate_uncached(&self, p: Predicate, depth: u32) -> Eval {
        // An ambiguous proof has no inference effects, but is only reusable in the exact same
        // inference state and for what the same goal at the bottom of the stack needs: that
        // one can't hold then either, whatever was assumed on the way. In particular, fresh
        // impl variables from rolled-back probes must never share cached answers with a
        // different speculative branch.
        if self.auto_stack.borrow().is_empty() {
            self.auto_ambiguous.borrow_mut().clear();
        }
        let ambiguous_key = match p {
            Predicate::Trait(tr) if self.tcx.is_auto_trait(tr.def) => {
                let tr = self.infcx.resolve_trait_ref(tr);
                (tr.args.flags() & flags::NEEDS_CLOSURE_INFO == 0).then(|| AmbiguousAutoGoal {
                    goal: tr,
                    state: self.infcx.state(),
                })
            }
            _ => None,
        };
        // `Node<{integer}>: Send` can need itself too.
        let auto_goal = match p {
            Predicate::Trait(tr) if self.tcx.is_auto_trait(tr.def) => {
                Some(self.infcx.resolve_trait_ref(tr))
            }
            _ => None,
        };
        // Variables are this body's, and get reused after a probe.
        let shared = |goal: &TraitRef| self.shared_cache.filter(|_| !goal.args.has_infer());
        if let Some(goal) = auto_goal {
            if shared(&goal).is_some_and(|cache| cache.auto_proven.borrow().contains(&goal)) {
                return Eval::Holds;
            }
            if self.auto_proven_stable.borrow().contains(&goal) {
                return Eval::Holds;
            }
            let dependency = self
                .auto_proven
                .borrow()
                .iter()
                .find(|proof| proof.goal == goal)
                .map(|proof| proof.dependency)
                .or_else(|| {
                    self.auto_stack
                        .borrow()
                        .iter()
                        .position(|proof| proof.goal == goal)
                });
            if let Some(dependency) = dependency {
                // Coinduction is conditional on this ancestor eventually passing.
                self.record_auto_dependency(dependency);
                return Eval::Holds;
            }
        }
        if ambiguous_key
            .as_ref()
            .is_some_and(|key| self.auto_ambiguous.borrow().contains(key))
        {
            return Eval::Ambiguous;
        }
        if let Some(goal) = auto_goal {
            self.auto_stack.borrow_mut().push(AutoProof {
                goal,
                dependency: usize::MAX,
            });
        }
        let proven_before = self.auto_proven.borrow().len();
        let inference_before = auto_goal.map(|_| self.infcx.inference_mark());
        let r = self
            .infcx
            .commit_if_ok(|| match self.evaluate_inner(p, depth) {
                Eval::Holds => Ok(Eval::Holds),
                other => Err(other),
            })
            .unwrap_or_else(|result| result);
        let proof = auto_goal.and_then(|_| self.auto_stack.borrow_mut().pop());
        if r != Eval::Holds {
            // Conditional answers may depend on the failed/ambiguous ancestor.
            self.auto_proven.borrow_mut().truncate(proven_before);
        } else if let Some(proof) = proof {
            self.record_auto_dependency(proof.dependency);
            if proof.goal.args.flags() & flags::NEEDS_CLOSURE_INFO == 0
                && !self.infcx.changed_since(inference_before.unwrap())
            {
                if proof.dependency >= self.auto_stack.borrow().len() {
                    // All cycles used by this successful proof are inside the
                    // proof itself. Its answer survives an enclosing failure.
                    // Keeping independent answers avoids rewalking large Send/
                    // Sync graphs whenever an unrelated projection is unresolved.
                    self.auto_proven_stable.borrow_mut().insert(proof.goal);
                    if let Some(cache) = shared(&proof.goal) {
                        cache.auto_proven.borrow_mut().insert(proof.goal);
                    }
                    // Close the whole coinductive component, not just its root.
                    // These subproofs depended only on ancestors in this proof.
                    let mut stable = self.auto_proven_stable.borrow_mut();
                    for child in self.auto_proven.borrow_mut().drain(proven_before..) {
                        stable.insert(child.goal);
                        if let Some(cache) = shared(&child.goal) {
                            cache.auto_proven.borrow_mut().insert(child.goal);
                        }
                    }
                } else {
                    // A subproof that used this frame also depends on every
                    // ancestor this frame needed. Preserve that transitive
                    // dependency until the enclosing component is proved.
                    for child in &mut self.auto_proven.borrow_mut()[proven_before..] {
                        child.dependency = child.dependency.min(proof.dependency);
                    }
                    self.auto_proven.borrow_mut().push(proof);
                }
            } else {
                self.auto_proven.borrow_mut().truncate(proven_before);
            }
        }
        if r == Eval::Ambiguous
            && let Some(key) = ambiguous_key
        {
            self.auto_ambiguous.borrow_mut().insert(key);
        }
        // `URC_DEBUG_SOLVER=1`: every evaluation, nested by depth.
        if debug_solver() {
            let shown = match p {
                Predicate::Trait(t) => Predicate::Trait(self.infcx.resolve_trait_ref(t)),
                Predicate::Projection(a, t) => Predicate::Projection(
                    AliasTy {
                        args: self.infcx.resolve_args(a.args),
                        ..a
                    },
                    self.infcx.resolve_vars(t),
                ),
                o => o,
            };
            eprintln!(
                "{:indent$}eval {} => {r:?}",
                "",
                pred_to_string(self.tcx, shown),
                indent = self.nesting.get() as usize * 2
            );
        }
        r
    }

    fn record_auto_dependency(&self, dependency: usize) {
        if let Some(parent) = self.auto_stack.borrow_mut().last_mut() {
            parent.dependency = parent.dependency.min(dependency);
        }
    }

    fn evaluate_inner(&self, p: Predicate, depth: u32) -> Eval {
        // In normal form, an alias without inference variables is a type of its own: equal to
        // itself only. One with inference variables may still normalize to anything.
        let waits = |t: Ty| t.has_aliases() && t.has_infer();
        if depth > MAX_DEPTH {
            self.gave_up.set(self.gave_up.get() + 1);
            return Eval::Ambiguous;
        }
        let Some(_nest) = self.nest() else {
            return Eval::Ambiguous;
        };
        match p {
            Predicate::Trait(tr)
                if !self.tcx.is_auto_trait(tr.def) && self.repeats_open_goal(tr) =>
            {
                self.gave_up.set(self.gave_up.get() + 1);
                Eval::Ambiguous
            }
            // What needs itself doesn't hold.
            Predicate::Trait(tr) if self.is_open_goal(tr) => {
                self.gave_up.set(self.gave_up.get() + 1);
                self.cycles.set(self.cycles.get() + 1);
                Eval::Fails
            }
            Predicate::Trait(tr) => match self.select_depth(tr, depth) {
                SelectResult::Ok(sel) => {
                    let _goal = self.open(tr);
                    let mut nested = sel.nested;
                    for _ in 0..4 {
                        let mut progress = false;
                        let mut remaining = Vec::new();
                        for n in nested {
                            match self.evaluate_depth(n, depth + 1) {
                                Eval::Holds => {
                                    progress = true;
                                }
                                Eval::Ambiguous => {
                                    remaining.push(n);
                                }
                                Eval::Fails => {
                                    return Eval::Fails;
                                }
                            }
                        }
                        if remaining.is_empty() {
                            return Eval::Holds;
                        }
                        if !progress {
                            return Eval::Ambiguous;
                        }
                        nested = remaining;
                    }
                    Eval::Ambiguous
                }
                SelectResult::Ambiguous => Eval::Ambiguous,
                SelectResult::Err => Eval::Fails,
            },
            Predicate::Projection(alias, ty) => match self.project(alias) {
                // Both sides in normal form (`<<U as IntoIterator>::IntoIter as Iterator>::Item`
                // is `<U as IntoIterator>::Item`).
                Projected::Normalized(t, nested) => {
                    if !nested.is_empty() {
                        self.solve_now(nested);
                    }
                    let ty = self.normalize_keep(self.infcx.resolve_vars(ty));
                    let t = self.normalize_keep(self.infcx.resolve_vars(t));
                    let differ = matches!((t.kind(), ty.kind()),
                        (TyKind::Tuple(a), TyKind::Tuple(b)) if a.as_slice().len() != b.as_slice().len());
                    if self.infcx.unify(t, ty).is_ok() {
                        Eval::Holds
                    } else if !differ && (waits(t) || waits(ty)) {
                        Eval::Ambiguous
                    } else {
                        Eval::Fails
                    }
                }
                Projected::Rigid => {
                    let a = Ty::new(TyKind::Alias(AliasKind::Projection, alias));
                    let ty = self.normalize_keep(self.infcx.resolve_vars(ty));
                    if self.infcx.unify(a, ty).is_ok() {
                        Eval::Holds
                    } else if waits(self.infcx.resolve_vars(a)) || waits(ty) {
                        Eval::Ambiguous
                    } else {
                        Eval::Fails
                    }
                }
                Projected::Ambiguous => Eval::Ambiguous,
                Projected::Error => Eval::Fails,
            },
            Predicate::NegTrait(_) | Predicate::MaybeSized(_) => Eval::Holds,
        }
    }

    // ---------------------------------------------------------------------------------------
    // Projection

    /// Normalizes one projection `<T as Trait>::Assoc`.
    pub fn project(&self, alias: AliasTy) -> Projected {
        let alias = AliasTy {
            args: self.infcx.resolve_args(alias.args),
            ..alias
        };
        let closed = !alias.args.has_infer();
        let shareable = alias.args.flags()
            & (flags::HAS_INFER | flags::HAS_ERROR | flags::NEEDS_CLOSURE_INFO)
            == 0;
        if shareable
            && let Some(ty) = self
                .shared_cache
                .and_then(|cache| cache.projections.borrow().get(&alias).copied())
        {
            return Projected::Normalized(ty, Vec::new());
        }
        if closed && let Some(answer) = self.projection_cache.borrow().get(&alias) {
            return answer.clone();
        }
        let mut answer = self.project_uncached(alias);
        // `impl<A: P<Out = X>, B: P<Out = Y>, X, Y> P for (A, B) { type Out = (X, Y); }`: what the
        // parts have to be follows from `A` and `B` alone. Found once, it needn't be again at
        // every level that asks, which would take exponentially long.
        if closed && let Projected::Normalized(ty, nested) = &mut answer {
            if self.infcx.resolve_vars(*ty).has_infer() {
                self.solve_now(nested.clone());
            }
            *ty = self.infcx.resolve_vars(*ty);
        }
        if shareable
            && let Some(cache) = self.shared_cache
            && let Projected::Normalized(ty, nested) = &answer
            // Rigid parameters and projections are stable in this body's
            // immutable environment too. Inference and closure/opaque state
            // remain excluded from both the key and answer.
            && ty.flags() & (flags::HAS_INFER | flags::HAS_ERROR | flags::NEEDS_CLOSURE_INFO) == 0
            && nested.is_empty()
        {
            cache.projections.borrow_mut().insert(alias, *ty);
        }
        // Closed answers whose obligations are closed too don't depend on speculative
        // inference state. Reuse them across repeated nested associated types.
        let reusable = match &answer {
            _ if !closed => None,
            Projected::Rigid => Some(Projected::Rigid),
            Projected::Normalized(ty, nested) => {
                let ty = self.infcx.resolve_vars(*ty);
                let nested: Option<Vec<_>> = nested.iter().map(|&p| self.closed(p)).collect();
                (nested.filter(|_| !ty.has_infer())).map(|nested| Projected::Normalized(ty, nested))
            }
            _ => None,
        };
        if let Some(answer) = reusable {
            self.projection_cache.borrow_mut().insert(alias, answer);
        }
        answer
    }

    fn project_uncached(&self, alias: AliasTy) -> Projected {
        let Some(_nest) = self.nest() else {
            return Projected::Ambiguous;
        };
        // `<<Map<I, F> as Iterator>::Item as IntoIterator>::IntoIter`: the arguments first
        // (`<U as IntoIterator>::IntoIter`), so a rigid answer is in normal form too.
        if alias
            .args
            .as_slice()
            .iter()
            .any(|a| a.as_ty().is_some_and(|t| t.has_aliases()))
        {
            let n = self.normalize_trait_ref(TraitRef::new(alias.def, alias.args));
            if n.args != alias.args {
                let normalized = AliasTy {
                    args: n.args,
                    ..alias
                };
                return match self.project(normalized) {
                    Projected::Rigid => Projected::Normalized(
                        Ty::new(TyKind::Alias(AliasKind::Projection, normalized)),
                        Vec::new(),
                    ),
                    other => other,
                };
            }
        }
        let Some(trait_) = self.tcx.assoc_container(alias.def) else {
            return Projected::Error;
        };
        if !self.tcx.is_trait(trait_) {
            return Projected::Error;
        }
        let trait_count = self.tcx.generics_of(trait_).count() as usize;
        let trait_args = alias.args.truncate(trait_count);
        let own_args = &alias.args.as_slice()[trait_count.min(alias.args.len())..];
        let tr = TraitRef::new(trait_, trait_args);
        let self_ty = self.infcx.shallow_resolve(tr.self_ty());
        if self_ty.is_error() {
            return Projected::Normalized(Ty::ERROR, Vec::new());
        }
        // An unknown self type cannot be picked by matching a where-clause.
        // Inferring the input of an unresolved projection from its result
        // would also assume that the associated type is injective.
        if self_ty.is_ty_var() || self.has_unresolved_projection(self_ty) {
            return Projected::Ambiguous;
        }
        // `Assoc<u32> == U` doesn't say that the argument of an `Assoc<?X>` is `u32`.
        let guesses = |a: AliasTy| {
            let own = Args::new(own_args);
            self.infcx.resolve_args(own).has_infer()
                && self.infcx.probe(|| {
                    let open = self.infcx.resolve_args(own);
                    self.infcx.unify_args(a.args, alias.args).is_ok()
                        && self.infcx.resolve_args(own) != open
                })
        };
        // A where-clause `<T as Trait>::Assoc == U`.
        let mut env_projections = Vec::new();
        for p in &self.env.preds {
            if let Predicate::Projection(a, t) = p
                && a.def == alias.def
                && self
                    .infcx
                    .probe(|| self.infcx.unify_args(a.args, alias.args).is_ok())
            {
                let candidate = (*a, *t);
                if !env_projections.contains(&candidate) {
                    env_projections.push(candidate);
                }
            }
        }
        if env_projections.len() > 1 {
            // `&A: IntoIterator<Item = X>` and `&B: IntoIterator<Item = Y>`
            // both fit `&?T` until the call arguments determine ?T. Choosing
            // the first clause here would incorrectly equate A and B.
            return Projected::Ambiguous;
        }
        if let Some((a, t)) = env_projections.pop() {
            if guesses(a) {
                return Projected::Ambiguous;
            }
            let _ = self.infcx.unify_args(a.args, alias.args);
            return Projected::Normalized(t, Vec::new());
        }
        // The associated type of the enclosing implementation is known
        // for its own trait reference, including unevaluated const arguments.
        // A global impl search can be inconclusive on those consts.
        if let Some(owner) = self.env.def
            && let Some(imp) = self.tcx.hir.parent(owner)
            && matches!(
                self.tcx.hir.def_kind(imp),
                urc_hir::DefKind::Impl { of_trait: true }
            )
            && self.tcx.impl_trait_ref(imp) == Some(tr)
            && let Some(item) = self
                .tcx
                .assoc_item(imp, self.tcx.hir.name(alias.def), false)
        {
            let mut args = self.tcx.identity_args(imp).as_slice().to_vec();
            args.extend_from_slice(own_args);
            return Projected::Normalized(
                self.tcx.type_of(item).subst(Args::new(&args)),
                Vec::new(),
            );
        }
        // The self type is itself a projection or opaque type whose declaration fixes this
        // one: `type IntoIter: Iterator<Item = Self::Item>`.
        if let TyKind::Alias(kind @ (AliasKind::Projection | AliasKind::Opaque), outer) =
            *self_ty.kind()
        {
            for p in self.alias_bounds(kind, outer) {
                let Predicate::Projection(mut a, t) = p else {
                    continue;
                };
                if a.def != alias.def {
                    continue;
                }
                let matches = |a: AliasTy| {
                    self.infcx
                        .probe(|| self.infcx.unify_args(a.args, alias.args).is_ok())
                };
                if !matches(a) {
                    // `impl Fn(I::Ty) -> bool` with a known `I`.
                    let trait_args = a.args.truncate(trait_count);
                    let normal = self.normalize_trait_ref(TraitRef::new(tr.def, trait_args));
                    let own_args = &a.args.as_slice()[trait_count..];
                    a.args = Args::new(&[normal.args.as_slice(), own_args].concat());
                }
                if matches(a) {
                    // A declared associated type can promise a projection for
                    // one trait instantiation while the caller has a bound for
                    // another. Do not infer the argument from the first
                    // projection before the enclosing trait is selected.
                    if tr.args.has_infer()
                        && self.env.preds.iter().any(|predicate| {
                            let Predicate::Trait(bound) = predicate else {
                                return false;
                            };
                            bound.def == tr.def
                                && self
                                    .infcx
                                    .probe(|| self.infcx.unify_args(bound.args, tr.args).is_ok())
                                && self.infcx.probe(|| {
                                    self.infcx
                                        .unify_args(bound.args, a.args.truncate(trait_count))
                                        .is_err()
                                })
                        })
                    {
                        continue;
                    }
                    if guesses(a) {
                        return Projected::Ambiguous;
                    }
                    let _ = self.infcx.unify_args(a.args, alias.args);
                    return Projected::Normalized(t, Vec::new());
                }
            }
        }
        // `dyn Trait<Assoc = U>`
        if let TyKind::Dynamic(preds) = *self_ty.kind() {
            for p in preds.as_slice() {
                if let ExistentialPredicate::Projection { def, term, .. } = *p
                    && def == alias.def
                {
                    return Projected::Normalized(term, Vec::new());
                }
            }
            let mut stack = Vec::new();
            for p in preds.as_slice() {
                if let ExistentialPredicate::Trait { def, args } = *p {
                    let mut full_args = Vec::with_capacity(args.len() + 1);
                    full_args.push(GenericArg::Ty(self_ty));
                    full_args.extend(args.as_slice().iter().cloned());
                    stack.push((def, Args::new(&full_args)));
                }
            }
            let mut seen = FxHashSet::default();
            while let Some((trait_def, trait_args)) = stack.pop() {
                if !seen.insert(trait_def) {
                    continue;
                }
                for pred in self.tcx.predicates_of(trait_def).as_slice() {
                    let subst_pred = pred.clone().subst(trait_args);
                    match subst_pred {
                        Predicate::Projection(proj_alias, term) if proj_alias.def == alias.def => {
                            return Projected::Normalized(term, Vec::new());
                        }
                        Predicate::Trait(tr) => {
                            stack.push((tr.def, tr.args));
                        }
                        _ => {}
                    }
                }
            }
        }
        let name = self.tcx.hir.name(alias.def);
        // Built-in associated types.
        if self.tcx.lang_item("fn_once_output") == Some(alias.def) {
            if let TyKind::Closure(c, args) = *self_ty.kind()
                && let Some(coroutine) = self.by_move_output(c, args)
            {
                return Projected::Normalized(coroutine, Vec::new());
            }
            if let Some(sig) = self.fn_sig_of(self_ty) {
                return Projected::Normalized(sig.output(), Vec::new());
            }
        }
        let is = |name| self.tcx.lang_item(name) == Some(alias.def);
        if is("call_ref_future") || is("call_once_future") || is("async_fn_once_output") {
            let by_move = match *self_ty.kind() {
                TyKind::Closure(c, args) if is("call_once_future") => self.by_move_output(c, args),
                _ => None,
            };
            if let Some(future) = by_move.or_else(|| Some(self.fn_sig_of(self_ty)?.output())) {
                let mut nested = Vec::new();
                let ty = if is("async_fn_once_output")
                    && let Some(output) = self.tcx.lang_item("future_output")
                {
                    let output = AliasTy {
                        def: output,
                        args: Args::from_tys(&[future]),
                        index: 0,
                    };
                    Ty::new(TyKind::Alias(AliasKind::Projection, output))
                } else {
                    future
                };
                let ty = self.normalize(ty, &mut nested);
                return Projected::Normalized(ty, nested);
            }
        }
        if self.tcx.lang_item("future_output") == Some(alias.def)
            || (name.as_str() == "Output"
                && self.tcx.lang_item("future_trait") == self.tcx.assoc_container(alias.def))
        {
            if let TyKind::Coroutine(_cref, args) = *self_ty.kind() {
                if let Some(sig) = closure_sig_from_args(args) {
                    return Projected::Normalized(sig.output(), Vec::new());
                }
            }
        }
        // A generator's signature "returns" what it yields.
        if let TyKind::Coroutine(_, args) = *self_ty.kind()
            && name.as_str() == "Item"
            && self.is_coroutine(self_ty, hir::ClosureKind::Gen)
            && let Some(iterator) = self.tcx.lang_item("iterator")
            && self.tcx.assoc_container(alias.def) == Some(iterator)
            && let Some(sig) = closure_sig_from_args(args)
        {
            return Projected::Normalized(sig.output(), Vec::new());
        }
        if self.tcx.lang_item("metadata_type") == Some(alias.def) {
            let mut obligations = Vec::new();
            if let Some(tail) = self.tcx.pointee_tail(self_ty) {
                let normalized = self.normalize(tail, &mut obligations);
                let tail = self.tcx.pointee_tail(normalized).unwrap_or(normalized);
                let meta = match *tail.kind() {
                    TyKind::Slice(_) | TyKind::Str => Some(Ty::USIZE),
                    TyKind::Dynamic(_) => self
                        .tcx
                        .lang_item("dyn_metadata")
                        .map(|d| Ty::adt(d, Args::from_tys(&[tail]))),
                    TyKind::Alias(..) if self.sized_components(tail).is_some() => Some(Ty::UNIT),
                    TyKind::Param(..) if self.is_sized_param(tail) => Some(Ty::UNIT),
                    TyKind::Param(..) | TyKind::Alias(..) | TyKind::Infer(_) | TyKind::Error => {
                        None
                    }
                    _ => Some(Ty::UNIT),
                };
                if let Some(m) = meta {
                    return Projected::Normalized(m, obligations);
                }
            }
        }
        if self.tcx.lang_item("discriminant_type") == Some(alias.def) {
            let d = match *self_ty.kind() {
                TyKind::Adt(def, _) if self.tcx.adt_def(def).is_enum() => {
                    let adt = self.tcx.adt_def(def);
                    Some(adt.repr.int.map_or(Ty::ISIZE, crate::lower_ty::prim_ty))
                }
                TyKind::Param(..) | TyKind::Alias(..) | TyKind::Infer(_) => None,
                _ => Some(Ty::U8),
            };
            if let Some(d) = d {
                return Projected::Normalized(d, Vec::new());
            }
        }
        match self.select(tr) {
            SelectResult::Ok(sel) => match sel.kind {
                SelectionKind::Impl {
                    def: imp,
                    args: impl_args,
                } => {
                    let nested = sel.nested;
                    match self.impl_item(imp, impl_args, name, false) {
                        Some((item, impl_args)) => {
                            let mut args = impl_args.as_slice().to_vec();
                            args.extend_from_slice(own_args);
                            Projected::Normalized(
                                self.tcx.type_of(item).subst(Args::new(&args)),
                                nested,
                            )
                        }
                        None => {
                            // The trait's default.
                            match self.tcx.hir.get_item(alias.def).map(|i| &i.kind) {
                                Some(urc_hir::ItemKind::TyAlias { ty: Some(_), .. }) => {
                                    Projected::Normalized(
                                        self.tcx.type_of(alias.def).subst(alias.args),
                                        nested,
                                    )
                                }
                                _ => Projected::Error,
                            }
                        }
                    }
                }
                SelectionKind::Param => Projected::Rigid,
                _ => Projected::Rigid,
            },
            SelectResult::Ambiguous => {
                if matches!(self_ty.kind(), TyKind::Param(..) | TyKind::Alias(..)) {
                    Projected::Rigid
                } else {
                    Projected::Ambiguous
                }
            }
            SelectResult::Err => {
                if matches!(self_ty.kind(), TyKind::Param(..) | TyKind::Alias(..)) {
                    Projected::Rigid
                } else {
                    Projected::Error
                }
            }
        }
    }

    /// Normalizes every projection in a type that can be. Projections that can't be
    /// decided yet become inference variables with an obligation in `pending`.
    pub fn normalize(&self, ty: Ty, pending: &mut Vec<Predicate>) -> Ty {
        if !ty.can_normalize() {
            return ty;
        }
        let mut n = Normalizer {
            s: self,
            pending,
            depth: 0,
            keep_ambiguous: false,
            reveal: self.reveal,
        };
        n.fold_ty(ty)
    }

    /// Normalizes for code generation: opaque types are their hidden types too.
    pub fn normalize_revealing(&self, ty: Ty, pending: &mut Vec<Predicate>) -> Ty {
        if !ty.can_normalize() {
            return ty;
        }
        let mut n = Normalizer {
            s: self,
            pending,
            depth: 0,
            // Post-type-checking callers cannot retain variables owned by this
            // temporary inference context. Keep unresolved aliases intact.
            keep_ambiguous: true,
            reveal: true,
        };
        n.fold_ty(ty)
    }

    /// A where-clause with the projections in its types normalized where they have a value
    /// (a projection predicate's own projection stays: it's what the predicate defines).
    fn normalize_predicate(&self, p: Predicate, pending: &mut Vec<Predicate>) -> Predicate {
        match p {
            Predicate::Trait(tr) => Predicate::Trait(self.normalize_trait_ref_with(tr, pending)),
            Predicate::Projection(alias, ty) => {
                let a =
                    self.normalize_trait_ref_with(TraitRef::new(alias.def, alias.args), pending);
                let mut n = Normalizer {
                    s: self,
                    pending,
                    depth: 0,
                    keep_ambiguous: true,
                    reveal: self.reveal,
                };
                Predicate::Projection(
                    AliasTy {
                        args: a.args,
                        ..alias
                    },
                    n.fold_ty(ty),
                )
            }
            other => other,
        }
    }

    /// Normalizes the projections in a trait reference that have a value now, leaving the
    /// rest (selection can't register obligations for them).
    fn normalize_trait_ref(&self, tr: TraitRef) -> TraitRef {
        self.normalize_trait_ref_with(tr, &mut Vec::new())
    }

    /// A type with the projections that have a value now normalized (no new variables).
    pub fn normalize_keep(&self, t: Ty) -> Ty {
        if !t.can_normalize() {
            return t;
        }
        let mut pending = Vec::new();
        let mut n = Normalizer {
            s: self,
            pending: &mut pending,
            depth: 0,
            keep_ambiguous: true,
            reveal: self.reveal,
        };
        n.fold_ty(t)
    }

    /// [`Self::normalize_trait_ref`], keeping the obligations the values depend on.
    fn normalize_trait_ref_with(&self, tr: TraitRef, pending: &mut Vec<Predicate>) -> TraitRef {
        if !tr.args.can_normalize() {
            return tr;
        }
        let mut n = Normalizer {
            s: self,
            pending,
            depth: 0,
            keep_ambiguous: true,
            reveal: self.reveal,
        };
        let args = crate::fold::fold_slice(tr.args.as_slice(), |argument| match argument {
            GenericArg::Ty(ty) => GenericArg::Ty(n.fold_ty(ty)),
            GenericArg::Const(value) => GenericArg::Const(n.fold_const(value)),
        })
        .map_or(tr.args, |args| Args::new(&args));
        TraitRef::new(tr.def, args)
    }
}

struct Normalizer<'s, 'a, 'h> {
    s: &'s Solver<'a, 'h>,
    pending: &'s mut Vec<Predicate>,
    depth: u32,
    /// Leave projections without a value as they are (no new variables).
    keep_ambiguous: bool,
    /// Replace opaque types with their hidden types (after type checking).
    reveal: bool,
}

impl TypeFolder for Normalizer<'_, '_, '_> {
    fn fold_const(&mut self, c: Const) -> Const {
        let c = self.s.infcx.shallow_resolve_const(c);
        if !matches!(c.kind(), ConstKind::Unevaluated { .. }) {
            return c;
        }
        self.s
            .infcx
            .eval_const(crate::fold::super_fold_const(c, self))
    }

    fn fold_ty(&mut self, t: Ty) -> Ty {
        let t = self.s.infcx.shallow_resolve(t);
        if !t.can_normalize() {
            return t;
        }
        let t = crate::fold::super_fold_ty(t, self);
        if let TyKind::Alias(AliasKind::Opaque, a) = *t.kind() {
            return self.reveal(a, t);
        }
        if let TyKind::Alias(AliasKind::Projection, alias) = *t.kind() {
            if self.depth > MOST_PROJECTIONS {
                return t;
            }
            match self.s.project(alias) {
                // Without a place for obligations, the value must be fully known now: work
                // out what it depends on (`type Item = B` with `F: FnMut(I::Item) -> B`),
                // else leave the projection.
                Projected::Normalized(n, nested) if self.keep_ambiguous => {
                    if !nested.is_empty() {
                        self.s.solve_now(nested);
                    }
                    // Variables the projection itself had are fine; new ones still open mean
                    // the value isn't known yet.
                    let n = self.s.infcx.resolve_vars(n);
                    if n.has_infer() {
                        let before = ty_vars(self.s.infcx.resolve_vars(t));
                        if ty_vars(n).iter().any(|v| !before.contains(v)) {
                            return t;
                        }
                    }
                    self.depth += 1;
                    let r = self.fold_ty(n);
                    self.depth -= 1;
                    return r;
                }
                Projected::Normalized(n, nested) => {
                    self.pending.extend(nested);
                    self.depth += 1;
                    let r = self.fold_ty(n);
                    self.depth -= 1;
                    return r;
                }
                Projected::Ambiguous if self.keep_ambiguous => return t,
                Projected::Ambiguous => {
                    let v = self.s.infcx.new_ty_var(Span::DUMMY);
                    self.pending.push(Predicate::Projection(alias, v));
                    return v;
                }
                Projected::Rigid => return t,
                Projected::Error => return Ty::ERROR,
            }
        }
        t
    }
}

impl Normalizer<'_, '_, '_> {
    /// What the opaque type `t` hides, in normal form.
    fn reveal(&mut self, alias: AliasTy, t: Ty) -> Ty {
        let key = (alias, self.reveal);
        if let Some(&known) = self.s.revealed.borrow().get(&key) {
            return known;
        }
        let Some(hidden) = self.s.reveal_opaque(alias, self.reveal) else {
            return t;
        };
        // `fn f() -> impl Sized { (f(),) }`
        let depth = self.s.revealing.borrow().len();
        if self.reveal && (depth > 256 || self.s.revealing.borrow().contains(&alias)) {
            self.s.tcx.report_endless_opaque(alias.def);
            return Ty::ERROR;
        } else if depth > 256 {
            return t;
        }
        self.s.revealing.borrow_mut().push(alias);
        self.depth += 1;
        let pending = self.pending.len();
        let revealed = self.fold_ty(hidden);
        self.depth -= 1;
        self.s.revealing.borrow_mut().pop();
        if !alias.args.has_infer() && !revealed.has_infer() && self.pending.len() == pending {
            self.s.revealed.borrow_mut().insert(key, revealed);
        }
        revealed
    }
}

/// Puts inference variables for the `impl Trait` types of a method's return type.
struct OpaqueVars<'a, 'b> {
    infcx: &'a InferCtxt<'b>,
    method: DefId,
    vars: Vec<(u32, Ty)>,
}

impl crate::fold::TypeFolder for OpaqueVars<'_, '_> {
    fn fold_ty(&mut self, t: Ty) -> Ty {
        if let TyKind::Alias(AliasKind::Opaque, alias) = *t.kind()
            && alias.def == self.method
        {
            if let Some((_, var)) = self.vars.iter().find(|v| v.0 == alias.index) {
                return *var;
            }
            let var = self.infcx.new_ty_var(urc_span::Span::DUMMY);
            self.vars.push((alias.index, var));
            return var;
        }
        crate::fold::super_fold_ty(t, self)
    }
}
