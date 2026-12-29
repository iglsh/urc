//! Types, item signatures, trait solving and type checking.
//!
//! [`TyCtxt`] holds the HIR and answers questions about items ("queries": the generics of
//! an item, its type, its where-clauses, an ADT's fields, an impl's trait). Answers are
//! computed on first use and cached per definition, from any thread: type checking runs
//! on all cores, each body independently.

mod check;
pub use check::patterns::reach::unreachable as unreachable_patterns;
pub use check::entry::check_entry;
pub mod collect;
pub mod consteval;
mod flights;
pub mod fold;
pub mod infer;
pub mod intern;
pub mod lower_ty;
pub mod print;
pub mod regions;
pub mod traits;
mod transmute;
pub mod ty;
pub mod typeck;

pub use ty::*;

use std::cell::RefCell;
use std::sync::{Arc, OnceLock, RwLock};
use urc_hir as hir;
use urc_hir::{BodyId, DefId};
use urc_span::{Diag, DiagCtxt, FxHashMap, Symbol};

/// This crate's tables of the whole process.
pub fn image_roots() -> [&'static dyn urc_span::sync::Root; 1] {
    [&ty::INTERNERS]
}

#[derive(Clone, Copy, Default)]
pub struct CommonLangItems {
    pub sized: Option<DefId>,
    pub copy: Option<DefId>,
    pub clone: Option<DefId>,
    pub trivial_clone: Option<DefId>,
    pub meta_sized: Option<DefId>,
    pub pointee_sized: Option<DefId>,
    pub tuple_trait: Option<DefId>,
    pub pointee_trait: Option<DefId>,
    pub discriminant_kind: Option<DefId>,
    pub destruct: Option<DefId>,
    pub fn_ptr_trait: Option<DefId>,
    pub unsize: Option<DefId>,
    pub coerce_unsized: Option<DefId>,
    pub freeze: Option<DefId>,
    pub unpin: Option<DefId>,
    pub bikeshed_guaranteed_no_drop: Option<DefId>,
    pub future_trait: Option<DefId>,
    pub fn_trait: Option<DefId>,
    pub fn_mut: Option<DefId>,
    pub fn_once: Option<DefId>,
    pub fn_once_output: Option<DefId>,
    pub future_output: Option<DefId>,
    pub metadata_type: Option<DefId>,
    pub dyn_metadata: Option<DefId>,
    pub discriminant_type: Option<DefId>,
    pub deref: Option<DefId>,
    pub deref_mut: Option<DefId>,
    pub deref_target: Option<DefId>,
    pub drop: Option<DefId>,
    pub pin: Option<DefId>,
    pub owned_box: Option<DefId>,
}

/// The type-level view of a crate, shared by all threads.
/// Evaluates the scalar constant a body computes, with the compiler's MIR interpreter.
pub type ConstInterpreter =
    Box<dyn Fn(&TyCtxt<'_>, BodyId, Ty, ty::Args) -> Option<u128> + Send + Sync>;

pub struct TyCtxt<'h> {
    paths: Arc<hir::DefinitionPaths>,
    pub hir: &'h hir::Crate,
    pub dcx: &'h DiagCtxt,
    pub pointer_width: u32,
    pub native_c_layout: bool,
    /// Whether the toolchain is a nightly one, which is asked only where it matters.
    pub is_nightly: fn() -> bool,
    pub overflow_checks: bool,
    /// Whether to look for mistakes that make no difference to later stages.
    pub validate: bool,
    /// Also for the standard library when that's compiled along (`URC_CHECK_ALL=std`).
    pub validate_std: bool,
    /// The types that const arguments and array lengths have where they are used, for those
    /// that were come across.
    const_types: urc_span::sync::Mutex<FxHashMap<BodyId, Ty>>,
    pub(crate) known: check::wf::Known,
    pub common_lang: CommonLangItems,
    q: collect::Queries,
    typeck: Vec<OnceLock<Arc<typeck::TypeckResults>>>,
    flights: flights::Flights,
    /// The functions with an opaque type that has itself in it.
    endless_opaques: urc_span::sync::Mutex<urc_span::FxHashSet<DefId>>,
    named_opaque_bodies: FxHashMap<DefId, Vec<BodyId>>,
    /// Where the bodies and impls start that aren't those of a crate this one goes on from.
    first_item: usize,
    first_body: usize,
    first_impl: usize,
    const_values: RwLock<FxHashMap<(BodyId, Ty, Args, bool), Const>>,
    /// For the constants in types (array lengths, const arguments, discriminants) that are
    /// more than the evaluator in `consteval` handles. The driver sets it: the interpreter
    /// needs MIR and layouts, which are built on this crate.
    pub interpreter: Option<ConstInterpreter>,
    /// The constants with values that aren't scalars, as code generation has them.
    pub known_constants: std::sync::OnceLock<Arc<dyn std::any::Any + Send + Sync>>,
    /// The types of what a coroutine keeps while it's suspended, besides its captures. Set
    /// by the driver as well: which these are is only known in MIR.
    pub kept_types: Option<fn(&TyCtxt<'_>, ty::ClosureRef) -> Option<Vec<Ty>>>,
    kept: RwLock<FxHashMap<ty::ClosureRef, Arc<Vec<Ty>>>>,
    /// What the interpreter couldn't evaluate either.
    failed_consts: RwLock<urc_span::FxHashSet<(BodyId, Ty, Args)>>,
    closed_evaluations: RwLock<urc_span::FxHashSet<ty::TraitRef>>,
}

/// The answers of a [`TyCtxt`], without the crate they are about. An answer about a crate's
/// definitions stays true when more crates come after it.
#[derive(Default)]
pub struct Answers {
    paths: Arc<hir::DefinitionPaths>,
    q: collect::Queries,
    typeck: Vec<OnceLock<Arc<typeck::TypeckResults>>>,
    const_values: RwLock<FxHashMap<(BodyId, Ty, Args, bool), Const>>,
    failed_consts: RwLock<urc_span::FxHashSet<(BodyId, Ty, Args)>>,
    closed_evaluations: RwLock<urc_span::FxHashSet<ty::TraitRef>>,
}

impl Answers {
    /// Makes room for the definitions of a crate that goes on from this one.
    pub fn reserve_room(&mut self) {
        self.q.reserve_room();
        self.typeck.reserve_exact(urc_span::ROOM);
        if let Some(paths) = Arc::get_mut(&mut self.paths) {
            paths.reserve_room();
        }
    }
}

thread_local! {
    /// Queries being computed on this thread, to catch cycles (`type A = A;`).
    static ACTIVE: RefCell<Vec<(u8, DefId)>> = const { RefCell::new(Vec::new()) };
    /// Bodies being type checked on this thread. A constant in a type can need another
    /// body's types, which can need that constant.
    static ACTIVE_BODIES: RefCell<Vec<(usize, BodyId)>> = const { RefCell::new(Vec::new()) };
    static QUERIES: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// Counts the cycles met, for results that would be different without one.
    pub(crate) static CYCLES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Counts the questions about coroutines whose bodies weren't checked yet, for answers
    /// that have to be looked at again when they are.
    pub(crate) static UNFINISHED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Coroutines whose kept types are being computed on this thread. What's wrong in them
    /// is reported when they are compiled.
    static ACTIVE_COROUTINES: RefCell<Vec<ty::ClosureRef>> = const { RefCell::new(Vec::new()) };
}

/// A signature query being computed on this thread. Constants that need the interpreter
/// wait until there is none: it uses the types of whole bodies, which use these queries.
pub(crate) struct QueryScope;

impl QueryScope {
    pub(crate) fn enter() -> QueryScope {
        QUERIES.set(QUERIES.get() + 1);
        QueryScope
    }

    pub(crate) fn active() -> bool {
        QUERIES.get() > 0
    }
}

impl Drop for QueryScope {
    fn drop(&mut self) {
        QUERIES.set(QUERIES.get() - 1);
    }
}

impl<'h> TyCtxt<'h> {
    /// The final field that determines metadata for pointers to a DST.
    pub fn pointee_tail(&self, mut ty: Ty) -> Option<Ty> {
        for _ in 0..64 {
            let next = match *ty.kind() {
                TyKind::Adt(def, args) => {
                    let adt = self.adt_def(def);
                    if !adt.is_struct() {
                        return Some(ty);
                    }
                    // There's none in one that's defined by itself.
                    (adt.variants.first()?.fields.last()).map(|field| field.ty.subst(args))
                }
                TyKind::Tuple(fields) => fields.as_slice().last().copied(),
                _ => return Some(ty),
            };
            let Some(next) = next else { return Some(ty) };
            ty = next;
        }
        None
    }

    pub fn new(hir: &'h hir::Crate, dcx: &'h DiagCtxt, pointer_width: u32) -> TyCtxt<'h> {
        Self::resume(Answers::default(), hir, dcx, pointer_width)
    }

    /// Goes on with what was found out about the crate that `hir` extends.
    pub fn resume(
        answers: Answers,
        hir: &'h hir::Crate,
        dcx: &'h DiagCtxt,
        pointer_width: u32,
    ) -> TyCtxt<'h> {
        let Answers {
            mut paths,
            mut q,
            mut typeck,
            const_values,
            failed_consts,
            closed_evaluations,
        } = answers;
        match Arc::get_mut(&mut paths) {
            Some(paths) => hir.extend_definition_paths(paths),
            None => paths = Arc::new(hir.definition_paths()),
        }
        let first_item = q.items();
        let (first_body, first_impl) = (typeck.len(), q.indexed());
        q.extend(hir);
        typeck.resize_with(hir.bodies.len(), OnceLock::new);
        let mut named_opaque_bodies: FxHashMap<DefId, Vec<BodyId>> = FxHashMap::default();
        for item in hir.special.opaque_definers.iter().map(|&def| hir.item(def)) {
            if let hir::ItemKind::Fn(f) = &item.kind
                && let Some(body) = f.body
            {
                for &alias in &item.attrs.define_opaque {
                    named_opaque_bodies.entry(alias).or_default().push(body);
                }
            }
        }
        let namer = paths.clone();
        print::set_namer(Arc::new(move |def| namer.get(def)));
        let get = |s: &str| hir.lang_items.get(&Symbol::intern(s)).copied();
        let common_lang = CommonLangItems {
            sized: get("sized"),
            copy: get("copy"),
            clone: get("clone"),
            trivial_clone: get("trivial_clone"),
            meta_sized: get("meta_sized"),
            pointee_sized: get("pointee_sized"),
            tuple_trait: get("tuple_trait"),
            pointee_trait: get("pointee_trait"),
            discriminant_kind: get("discriminant_kind"),
            destruct: get("destruct"),
            fn_ptr_trait: get("fn_ptr_trait"),
            unsize: get("unsize"),
            coerce_unsized: get("coerce_unsized"),
            freeze: get("freeze"),
            unpin: get("unpin"),
            bikeshed_guaranteed_no_drop: get("bikeshed_guaranteed_no_drop"),
            future_trait: get("future_trait"),
            fn_trait: get("fn"),
            fn_mut: get("fn_mut"),
            fn_once: get("fn_once"),
            fn_once_output: get("fn_once_output"),
            future_output: get("future_output"),
            metadata_type: get("metadata_type"),
            dyn_metadata: get("dyn_metadata"),
            discriminant_type: get("discriminant_type"),
            deref: get("deref"),
            deref_mut: get("deref_mut"),
            deref_target: get("deref_target"),
            drop: get("drop"),
            pin: get("pin"),
            owned_box: get("owned_box"),
        };
        TyCtxt {
            flights: Default::default(),
            endless_opaques: Default::default(),
            paths,
            hir,
            dcx,
            pointer_width,
            native_c_layout: false,
            is_nightly: || false,
            overflow_checks: true,
            validate: false,
            validate_std: false,
            const_types: Default::default(),
            known: Default::default(),
            common_lang,
            q,
            typeck,
            first_item,
            first_body,
            first_impl,
            named_opaque_bodies,
            const_values,
            interpreter: None,
            known_constants: Default::default(),
            kept_types: None,
            kept: RwLock::default(),
            failed_consts,
            closed_evaluations,
        }
    }

    /// What was found out, for a crate that extends this one.
    pub fn into_answers(self) -> Answers {
        print::clear_namer();
        Answers {
            paths: self.paths,
            q: self.q,
            typeck: self.typeck,
            const_values: self.const_values,
            failed_consts: self.failed_consts,
            closed_evaluations: self.closed_evaluations,
        }
    }

    /// What the coroutine keeps while it's suspended, in terms of its owner's parameters.
    pub(crate) fn kept_in_coroutine(&self, c: ty::ClosureRef) -> Option<Arc<Vec<Ty>>> {
        let compute = self.kept_types?;
        if c.body == u32::MAX {
            return None;
        }
        if let Some(kept) = self.kept.read().unwrap().get(&c) {
            return Some(kept.clone());
        }
        let key = (self as *const Self as usize, BodyId(c.body));
        if ACTIVE_BODIES.with(|active| active.borrow().contains(&key))
            || ACTIVE_COROUTINES.with(|active| active.borrow().contains(&c))
        {
            UNFINISHED.set(UNFINISHED.get() + 1);
            return None;
        }
        ACTIVE_COROUTINES.with(|active| active.borrow_mut().push(c));
        let kept = compute(self, c);
        ACTIVE_COROUTINES.with(|active| active.borrow_mut().pop());
        let kept = Arc::new(kept?);
        self.kept.write().unwrap().insert(c, kept.clone());
        Some(kept)
    }

    /// Proves again what depended on coroutines of the body itself, now that it's known what
    /// they keep.
    fn check_coroutines(&self, body: BodyId) {
        let results = self.typeck(body);
        if results.coroutine_obligations.is_empty() || results.tainted_by_errors {
            return;
        }
        let env = traits::ParamEnv::for_item(self, self.hir.body(body).owner);
        let infcx = infer::InferCtxt::new(self);
        let solver = traits::Solver::new(self, &infcx, &env, &traits::NoClosures);
        for &(goal, span) in &results.coroutine_obligations {
            if solver.evaluate(ty::Predicate::Trait(goal)) == traits::Eval::Fails {
                self.emit(self.unsafe_future(goal).span(span, ""));
            }
        }
    }

    /// Whether it's a future or generator, or an opaque type that is one.
    pub(crate) fn is_coroutine(&self, ty: Ty) -> bool {
        match *ty.kind() {
            TyKind::Coroutine(..) => true,
            TyKind::Alias(AliasKind::Opaque, alias) => {
                let hidden = self.opaque_hidden_type(alias.def, alias.index);
                matches!(hidden.kind(), TyKind::Coroutine(..))
            }
            _ => false,
        }
    }

    /// The error for a coroutine that doesn't have an auto trait.
    pub(crate) fn unsafe_future(&self, goal: ty::TraitRef) -> Diag {
        let how = match self.hir.name(goal.def).as_str() {
            "Send" => "sent",
            "Sync" => "shared",
            name => {
                let message = format!(
                    "the trait bound `{}: {name}` is not satisfied",
                    goal.self_ty()
                );
                return Diag::error(message).code("E0277");
            }
        };
        Diag::error(format!("future cannot be {how} between threads safely"))
    }

    pub fn emit(&self, d: Diag) {
        if ACTIVE_COROUTINES.with(|active| !active.borrow().is_empty()) {
            return;
        }
        self.dcx.emit(d);
    }

    #[inline(always)]
    pub fn lang_item(&self, name: &str) -> Option<DefId> {
        match name {
            "sized" => self.common_lang.sized,
            "copy" => self.common_lang.copy,
            "clone" => self.common_lang.clone,
            "trivial_clone" => self.common_lang.trivial_clone,
            "meta_sized" => self.common_lang.meta_sized,
            "pointee_sized" => self.common_lang.pointee_sized,
            "tuple_trait" => self.common_lang.tuple_trait,
            "pointee_trait" => self.common_lang.pointee_trait,
            "discriminant_kind" => self.common_lang.discriminant_kind,
            "destruct" => self.common_lang.destruct,
            "fn_ptr_trait" => self.common_lang.fn_ptr_trait,
            "unsize" => self.common_lang.unsize,
            "coerce_unsized" => self.common_lang.coerce_unsized,
            "freeze" => self.common_lang.freeze,
            "unpin" => self.common_lang.unpin,
            "bikeshed_guaranteed_no_drop" => self.common_lang.bikeshed_guaranteed_no_drop,
            "future_trait" => self.common_lang.future_trait,
            "fn" => self.common_lang.fn_trait,
            "fn_mut" => self.common_lang.fn_mut,
            "fn_once" => self.common_lang.fn_once,
            "fn_once_output" => self.common_lang.fn_once_output,
            "future_output" => self.common_lang.future_output,
            "metadata_type" => self.common_lang.metadata_type,
            "dyn_metadata" => self.common_lang.dyn_metadata,
            "discriminant_type" => self.common_lang.discriminant_type,
            "deref" => self.common_lang.deref,
            "deref_mut" => self.common_lang.deref_mut,
            "deref_target" => self.common_lang.deref_target,
            "drop" => self.common_lang.drop,
            "pin" => self.common_lang.pin,
            "owned_box" => self.common_lang.owned_box,
            _ => self.hir.lang_item(name),
        }
    }

    /// Whether `c` is an `async` body or a generator.
    pub fn coroutine_kind(&self, c: ClosureRef) -> hir::ClosureKind {
        if c.index == u32::MAX || c.body == u32::MAX {
            return hir::ClosureKind::Async;
        }
        self.hir.body(BodyId(c.body)).closures[c.index as usize].kind
    }

    pub fn lang_items(&self) -> &FxHashMap<Symbol, DefId> {
        &self.hir.lang_items
    }

    pub fn def_path(&self, def: DefId) -> String {
        self.paths.get(def)
    }

    /// Runs `f` as query `kind` for `def`, unless that query is already running for it on
    /// this thread (a cycle): then `on_cycle` is the answer.
    pub(crate) fn guarded<T>(
        &self,
        kind: u8,
        def: DefId,
        on_cycle: impl FnOnce() -> T,
        f: impl FnOnce() -> T,
    ) -> T {
        let cyclic = ACTIVE.with(|a| a.borrow().contains(&(kind, def)));
        if cyclic {
            return on_cycle();
        }
        ACTIVE.with(|a| a.borrow_mut().push((kind, def)));
        let _query = QueryScope::enter();
        let r = f();
        ACTIVE.with(|a| a.borrow_mut().pop());
        r
    }

    /// The type-check results of a body (computed on first use).
    pub fn typeck(&self, body: BodyId) -> Arc<typeck::TypeckResults> {
        let results = &self.typeck[body.index()];
        if let Some(results) = results.get() {
            return results.clone();
        }
        let key = (self as *const Self as usize, body);
        let is_active = ACTIVE_BODIES.with(|active| active.borrow().contains(&key));
        let flight = match is_active {
            true => None,
            false => self.flights.enter(body, || results.get().is_some()),
        };
        let Some(_flight) = flight else {
            CYCLES.set(CYCLES.get() + 1);
            return Arc::new(typeck::TypeckResults::unknown(self.hir.body(body)));
        };
        results
            .get_or_init(|| {
                ACTIVE_BODIES.with(|active| active.borrow_mut().push(key));
                // `URC_SLOW_TYPECK=<ms>`: report bodies that take longer (finding blowups).
                static SLOW: std::sync::OnceLock<Option<u128>> = std::sync::OnceLock::new();
                let slow = *SLOW.get_or_init(|| {
                    std::env::var("URC_SLOW_TYPECK")
                        .ok()
                        .and_then(|v| v.parse().ok())
                });
                let start = slow.map(|_| std::time::Instant::now());
                if slow == Some(0) {
                    eprintln!(
                        "urc: type checking `{}` (body {})",
                        self.def_path(self.hir.body(body).owner),
                        body.0
                    );
                }
                let r = Arc::new(typeck::check_body(self, body));
                ACTIVE_BODIES.with(|active| active.borrow_mut().pop());
                if let (Some(ms), Some(start)) = (slow, start) {
                    let took = start.elapsed().as_millis();
                    if took >= ms {
                        let owner = self.hir.body(body).owner;
                        eprintln!(
                            "urc: type checking `{}` took {took} ms",
                            self.def_path(owner)
                        );
                    }
                }
                r
            })
            .clone()
    }

    /// Validate the two coercion impls generated for a transparent pointer.
    fn validate_coerce_pointee(&self) {
        let (Some(marker), Some(coerce), Some(dispatch)) = (
            self.lang_item("coerce_pointee_validated"),
            self.lang_item("coerce_unsized"),
            self.lang_item("dispatch_from_dyn"),
        ) else {
            return;
        };
        let mut wrappers = urc_span::FxHashSet::default();
        let mut coercions = Vec::new();
        for &def in &self.hir.impls[self.first_impl..] {
            if !self.hir.is_checked(def) {
                continue;
            }
            let item = self.hir.item(def);
            let hir::ItemKind::Impl(imp) = &item.kind else {
                continue;
            };
            let Some(hir::Res::Def(_, trait_)) = imp.of_trait.as_ref().map(|tr| tr.path.res) else {
                continue;
            };
            if trait_ != marker && trait_ != coerce && trait_ != dispatch {
                continue;
            }
            let Some(tr) = self.impl_trait_ref(def) else {
                continue;
            };
            if let TyKind::Adt(wrapper, _) = *tr.self_ty().kind() {
                if trait_ == marker {
                    wrappers.insert(wrapper);
                } else {
                    coercions.push((def, wrapper, tr));
                }
            }
        }
        let mut rejected = urc_span::FxHashSet::default();
        for (def, wrapper, tr) in coercions {
            if !wrappers.contains(&wrapper) {
                continue;
            }
            let adt = self.adt_def(wrapper);
            let valid = adt.is_struct()
                && adt.repr.transparent
                && !adt.repr.c
                && !adt.repr.simd
                && adt.repr.int.is_none()
                && adt.repr.align.is_none()
                && adt.repr.packed.is_none()
                && tr.args.get(1).and_then(|arg| arg.as_ty()).is_some_and(|target| {
                    let TyKind::Adt(source_def, source) = *tr.self_ty().kind() else {
                        return false;
                    };
                    let TyKind::Adt(target_def, target) = *target.kind() else {
                        return false;
                    };
                    if source_def != target_def {
                        return false;
                    }
                    let mut fields = adt.variants[0].fields.iter().filter(|field| {
                        !matches!(*field.ty.kind(), TyKind::Adt(d, _) if self.adt_def(d).is_phantom_data)
                    });
                    let Some(field) = fields.next() else {
                        return false;
                    };
                    if fields.next().is_some() {
                        return false;
                    }
                    let from = field.ty.subst(source);
                    let to = field.ty.subst(target);
                    if from == to {
                        return false;
                    }
                    let env = traits::ParamEnv::for_item(self, def);
                    let infcx = infer::InferCtxt::new(self);
                    let solver = traits::Solver::new(self, &infcx, &env, &traits::NoClosures);
                    solver.evaluate(Predicate::Trait(TraitRef::new(
                        tr.def,
                        Args::from_tys(&[from, to]),
                    ))) == traits::Eval::Holds
                });
            if !valid && rejected.insert(wrapper) {
                self.emit(
                    Diag::error(
                        "CoercePointee requires a transparent struct with one coercible field",
                    )
                    .span(self.hir.item(wrapper).span, "invalid pointer wrapper"),
                );
            }
        }
    }

    /// Goes over the bodies of the crates that aren't in the base, on all cores. Const
    /// arguments come last: what's around them tells their types.
    fn for_each_body(&self, f: impl Fn(BodyId, &urc_hir::Body) + Sync) {
        use rayon::prelude::*;
        for arguments in [false, true] {
            let bodies = self.first_body..self.hir.bodies.len();
            let check = |index| {
                let id = BodyId(index as u32);
                let body = self.hir.body(id);
                if (body.kind == urc_hir::BodyKind::AnonConst) == arguments {
                    f(id, body);
                }
            };
            urc_syntax::workers::wide(bodies.len(), || bodies.into_par_iter().for_each(check));
        }
    }

    /// Type-checks every local crate body, on all cores.
    pub fn typeck_all(&self) {
        self.validate_coerce_pointee();
        self.validate_items();
        for &(owner, def, span) in &self.hir.library_uses {
            self.check_stability(owner, def, span);
        }
        self.for_each_body(|id, body| {
            if self.hir.is_checked(body.owner) {
                self.check_coroutines(id);
                self.validate_body(id);
            } else if self.validate_std {
                self.validate_body(id);
            }
        });
        self.validate_named_opaques();
    }

    /// Reports the use of an item of the standard library that takes a feature.
    pub(crate) fn check_stability(&self, owner: DefId, def: DefId, span: urc_span::Span) {
        let Some(feature) = self.hir.missing_feature(owner, def) else {
            return;
        };
        // The compiler's own code and the library's macros may.
        if span.is_dummy() {
            return;
        }
        let expansion = span.ctxt.outer_expn();
        if expansion != urc_span::hygiene::ExpnId::ROOT {
            let staged = Symbol::intern("staged_api");
            let expansion = expansion.data();
            let from = expansion.def_crate as usize;
            if expansion.allow_internal_unstable {
                return;
            }
            if (self.hir.crate_features.get(from)).is_some_and(|enabled| enabled.contains(&staged))
            {
                return;
            }
        }
        self.emit(
            urc_span::Diag::error(format!("use of unstable library feature `{feature}`"))
                .code("E0658")
                .span(span, ""),
        );
    }

    pub(crate) fn report_endless_opaque(&self, def: DefId) {
        if self.endless_opaques.lock().unwrap().insert(def) {
            let span = self.hir.def_spans[def.0 as usize];
            let error = urc_span::Diag::error("cannot resolve opaque type");
            self.emit(error.code("E0720").span(span, "it's part of itself"));
        }
    }

    /// Every defining use of a named opaque alias must agree on one hidden type.
    /// Run after parallel body checking to avoid cross-body query cycles.
    fn validate_named_opaques(&self) {
        let mut hidden_types = FxHashMap::default();
        let mut bodies: Vec<_> = self
            .named_opaque_bodies
            .values()
            .flatten()
            .copied()
            .collect();
        bodies.sort_unstable_by_key(|b| b.0);
        bodies.dedup();
        for body_id in bodies {
            let Some(results) = self.typeck[body_id.index()].get() else {
                continue;
            };
            let body = self.hir.body(body_id);
            if !self.hir.is_checked(body.owner) || results.tainted_by_errors {
                continue;
            }
            for &(key, ty) in &results.opaque_hidden {
                if key.0 == body.owner || ty.has_errors() {
                    continue;
                }
                if let Some(previous) = hidden_types.insert(key, ty) {
                    if previous != ty {
                        self.emit(
                            Diag::error(
                                "concrete type differs from previous defining opaque type use",
                            )
                            .code("E0308")
                            .span(body.span, "conflicting hidden types for this alias"),
                        );
                    }
                }
            }
        }
        // A -> B -> A has no concrete hidden type. Reject it before native
        // normalization needs a concrete layout.
        struct Dependencies(Vec<(DefId, u32)>);
        impl fold::TypeFolder for Dependencies {
            fn fold_ty(&mut self, ty: Ty) -> Ty {
                if let TyKind::Alias(AliasKind::Opaque, alias) = *ty.kind() {
                    self.0.push((alias.def, alias.index));
                }
                if ty.has_aliases() {
                    fold::super_fold_ty(ty, self)
                } else {
                    ty
                }
            }
        }
        let mut dependencies = FxHashMap::default();
        for (&key, &hidden) in &hidden_types {
            let mut collector = Dependencies(Vec::new());
            fold::TypeFolder::fold_ty(&mut collector, hidden);
            dependencies.insert(key, collector.0);
        }
        for &(owner, index) in hidden_types.keys() {
            let key = (owner, index);
            let mut frontier = dependencies[&key].clone();
            let mut visited = urc_span::FxHashSet::default();
            while let Some(dependency) = frontier.pop() {
                if dependency == key {
                    self.emit(
                        Diag::error("cannot resolve opaque type")
                            .code("E0720")
                            .span(self.hir.def_spans[owner.0 as usize], "cyclic hidden type"),
                    );
                    break;
                }
                if visited.insert(dependency)
                    && let Some(nested) = dependencies.get(&dependency)
                {
                    frontier.extend_from_slice(nested);
                }
            }
        }
    }

    /// Observe a producer after every one of its bodies has been checked, while
    /// retaining body-level parallelism for large producers.
    pub fn typeck_all_with_progress(&self, checked: impl Fn(u32, bool) + Sync) {
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        self.validate_coerce_pointee();
        self.validate_items();
        for &(owner, def, span) in &self.hir.library_uses {
            self.check_stability(owner, def, span);
        }
        let mut counts = vec![0; self.hir.checked_crates.len()];
        for body in &self.hir.bodies[self.first_body..] {
            if self.hir.is_checked(body.owner) {
                counts[self.hir.def_krates[body.owner.0 as usize] as usize] += 1;
            }
        }
        for (owner, &count) in counts.iter().enumerate() {
            if count == 0 && self.hir.checked_crates[owner] {
                checked(owner as u32, true);
            }
        }
        let remaining: Vec<_> = counts.into_iter().map(AtomicUsize::new).collect();
        let started: Vec<_> = remaining.iter().map(|_| AtomicBool::new(false)).collect();
        self.for_each_body(|id, body| {
            if self.hir.is_checked(body.owner) {
                let owner = self.hir.def_krates[body.owner.0 as usize];
                if !started[owner as usize].swap(true, Ordering::Relaxed) {
                    checked(owner, false);
                }
                self.check_coroutines(id);
                self.validate_body(id);
                if remaining[owner as usize].fetch_sub(1, Ordering::AcqRel) == 1 {
                    checked(owner, true);
                }
            } else if self.validate_std {
                self.validate_body(id);
            }
        });
        self.validate_named_opaques();
    }
}
