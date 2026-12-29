//! Monomorphization: from the program's roots, every function instance (function and
//! generic arguments) that can run, with trait method calls resolved to impl methods.

use crate::mir::*;
use crate::{build, monomorphize};
use std::sync::Arc;
use urc_hir as hir;
use urc_hir::{BodyId, DefId, DefKind};
use urc_span::sync::Mutex;
use urc_span::{FxHashMap, FxHashSet};
use urc_ty::infer::InferCtxt;
use urc_ty::traits::{NoClosures, ParamEnv, SelectResult, SelectionKind, Solver};
use urc_ty::{Args, ClosureRef, GenericArg, TraitRef, Ty, TyCtxt, TyKind};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum InstanceKind {
    /// A function with a body.
    Item(DefId),
    /// A closure's body.
    Closure(ClosureRef),
    CoroutinePoll(ClosureRef),
    CoroutineDrop(ClosureRef),
    /// A function defined elsewhere (an `extern` block): just a symbol.
    Foreign(DefId),
    /// A compiler intrinsic (`#[rustc_intrinsic]`), expanded at the call.
    Intrinsic(DefId),
    /// A method called through a `dyn` vtable: the trait method.
    Virtual(DefId),
    /// A by-value vtable method receives the concrete self value by address.
    VtableShim(DefId),
    /// `<closure as Fn*>::call*(env, (args…))` (by the trait method): unpacks the argument
    /// tuple and calls the closure's body.
    ClosureCallShim(DefId),
    /// `<fn ptr or fn item as Fn*>::call*(f, (args…))`.
    FnPtrCallShim(DefId),
    /// `Clone::clone` for a type the compiler implements it for (tuples, closures, function
    /// types): a copy, or each field cloned.
    CloneShim,
    /// A captureless closure coerced to a plain function pointer.
    ClosureFnPointerShim,
    /// The methods the compiler implements that turn function pointers into other pointers with
    /// the same bits, or back.
    FnPtrConversionShim(DefId),
    /// What a pointer to a trait method of a `dyn` type points to: calls it through the vtable.
    ReifyShim(DefId),
    /// A call from alloc to the configured GlobalAlloc implementation.
    AllocatorShim {
        function: DefId,
        allocator: Option<DefId>,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Instance {
    pub kind: InstanceKind,
    pub args: Args,
}

impl Instance {
    pub fn item(def: DefId, args: Args) -> Instance {
        Instance {
            kind: InstanceKind::Item(def),
            args,
        }
    }
}

/// Which MIR body an instance runs.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MirKey {
    Body(BodyId),
    Closure(ClosureRef),
    Coroutine(ClosureRef),
}

pub struct MonoCtxt<'a, 'h> {
    owner: Option<u32>,
    pub tcx: &'a TyCtxt<'h>,
    pub overflow_checks: bool,
    /// Whether what's compiled here looks for undefined behaviour, and std's functions their
    /// preconditions.
    pub ub_checks: bool,
    pub panic_abort: bool,
    mir: Mutex<FxHashMap<MirKey, Arc<Body>>>,
    shims: Mutex<FxHashMap<Instance, Arc<Body>>>,
    resolved: urc_span::cache::ShardedCache<(DefId, Args), Instance>,
    coroutines: Mutex<FxHashMap<ClosureRef, Arc<build::coroutine::CoroutineBody>>>,
}

/// What a [`MonoCtxt`] made, for a crate that extends the one it was for.
#[derive(Default)]
pub struct MonoCache {
    mir: Mutex<FxHashMap<MirKey, Arc<Body>>>,
    shims: Mutex<FxHashMap<Instance, Arc<Body>>>,
    resolved: urc_span::cache::ShardedCache<(DefId, Args), Instance>,
    coroutines: Mutex<FxHashMap<ClosureRef, Arc<build::coroutine::CoroutineBody>>>,
}

impl<'a, 'h> MonoCtxt<'a, 'h> {
    pub fn new(tcx: &'a TyCtxt<'h>, overflow_checks: bool) -> Self {
        Self::resume(MonoCache::default(), tcx, overflow_checks)
    }

    /// The options have to be those of the context `cache` is from.
    pub fn resume(cache: MonoCache, tcx: &'a TyCtxt<'h>, overflow_checks: bool) -> Self {
        if !tcx.hir.special.allocators.is_empty() {
            let default = |inst: &Instance| matches!(inst.kind, InstanceKind::AllocatorShim { .. });
            cache.resolved.retain(|_, inst| !default(inst));
        }
        MonoCtxt {
            owner: None,
            tcx,
            overflow_checks,
            ub_checks: false,
            panic_abort: false,
            mir: cache.mir,
            shims: cache.shims,
            resolved: cache.resolved,
            coroutines: cache.coroutines,
        }
    }

    /// Leaves out what's not likely to be asked for again when every function that could be
    /// is compiled.
    pub fn into_small_cache(self) -> MonoCache {
        let tcx = self.tcx;
        let useful = |key: &MirKey| {
            let MirKey::Body(body) = key else { return true };
            let owner = tcx.hir.body(*body).owner;
            let item = tcx.hir.get_item(owner).map(|item| &item.kind);
            // Constants of the program can call them.
            let constant = matches!(item, Some(hir::ItemKind::Fn(f)) if f.sig.is_const);
            constant || !tcx.all_params(owner).is_empty()
        };
        let cache = self.into_cache();
        cache.mir.lock().unwrap().retain(|key, body| {
            // A copy has no room to grow.
            *body = Arc::new(Body::clone(body));
            useful(key)
        });
        cache
    }

    pub fn into_cache(self) -> MonoCache {
        MonoCache {
            mir: self.mir,
            shims: self.shims,
            resolved: self.resolved,
            coroutines: self.coroutines,
        }
    }

    pub fn with_crate(mut self, owner: Option<u32>) -> Self {
        self.owner = owner;
        self
    }

    /// Is the definition in the crate being compiled or in one it depends on?
    pub fn in_crate(&self, def: DefId) -> bool {
        self.owner.is_none_or(|owner| {
            self.tcx.hir.crate_dependencies[owner as usize]
                [self.tcx.hir.def_krates[def.0 as usize] as usize]
        })
    }

    /// The HIR body of a function definition.
    pub fn body_of(&self, def: DefId) -> Option<BodyId> {
        let item = self.tcx.hir.get_item(def)?;
        match &item.kind {
            hir::ItemKind::Fn(f) => f.body,
            hir::ItemKind::Const { body, .. } | hir::ItemKind::Static { body, .. } => *body,
            hir::ItemKind::GlobalAsm(body) => Some(*body),
            _ => None,
        }
    }

    pub fn coroutine_body(&self, c: ClosureRef) -> Arc<build::coroutine::CoroutineBody> {
        if let Some(body) = self.coroutines.lock().unwrap().get(&c) {
            return body.clone();
        }
        let body = Arc::new(build::coroutine::build(
            self.tcx,
            c,
            self.checks_overflow(c.owner, false),
        ));
        self.coroutines
            .lock()
            .unwrap()
            .entry(c)
            .or_insert(body)
            .clone()
    }

    /// Whether arithmetic in `def` is checked: as its crate was compiled, except for what
    /// std leaves to its callers, like `Add::add`. `inherits`: a closure in it that is.
    fn checks_overflow(&self, def: DefId, inherits: bool) -> bool {
        let hir = self.tcx.hir;
        let krate = hir.def_krates[def.0 as usize] as usize;
        match hir.crate_overflow_checks[krate] {
            Some(checks) if checks != self.overflow_checks => {
                let inherits = inherits
                    || hir.get_item(def).is_some_and(|item| {
                        let mut attrs = item.attrs.rustc.iter();
                        attrs.any(|attr| attr.as_str() == "rustc_inherit_overflow_checks")
                    });
                if inherits {
                    self.overflow_checks
                } else {
                    checks
                }
            }
            _ => self.overflow_checks,
        }
    }

    /// Everything there is MIR of so far.
    pub fn bodies(&self) -> Vec<MirKey> {
        self.mir.lock().unwrap().keys().copied().collect()
    }

    /// Whether the crate a function's body is from was compiled with checks for undefined
    /// behaviour.
    pub fn checks_ub(&self, inst: Instance) -> bool {
        let def = match inst.kind {
            InstanceKind::Item(def) => def,
            InstanceKind::Closure(c)
            | InstanceKind::CoroutinePoll(c)
            | InstanceKind::CoroutineDrop(c) => c.owner,
            _ => return false,
        };
        let krate = self.tcx.hir.def_krates[def.0 as usize] as usize;
        self.tcx.hir.crate_ub_checks[krate].unwrap_or(self.ub_checks)
    }

    pub fn mir(&self, key: MirKey) -> Arc<Body> {
        if let MirKey::Coroutine(c) = key {
            return self.coroutine_body(c).body.clone();
        }
        if let Some(b) = self.mir.lock().unwrap().get(&key) {
            return b.clone();
        }
        let body = Arc::new(match key {
            MirKey::Body(b) => {
                let owner = self.tcx.hir.body(b).owner;
                build::build(self.tcx, b, self.checks_overflow(owner, false))
            }
            MirKey::Coroutine(_) => unreachable!(),
            MirKey::Closure(c) => {
                let body = self.tcx.hir.body(BodyId(c.body));
                let inherits = body.closures[c.index as usize].inherits_overflow_checks;
                build::build_closure(self.tcx, c, self.checks_overflow(c.owner, inherits))
            }
        });
        self.mir.lock().unwrap().entry(key).or_insert(body).clone()
    }

    pub fn instance_mir(&self, inst: Instance) -> Option<Arc<Body>> {
        match inst.kind {
            InstanceKind::Item(def) => {
                if let Some(body) = self.body_of(def) {
                    return Some(self.mir(MirKey::Body(body)));
                }
                if let Some(body) = self.shims.lock().unwrap().get(&inst) {
                    return Some(body.clone());
                }
                let body = Arc::new(crate::shim::constructor_shim(self.tcx, def, inst.args)?);
                Some(
                    self.shims
                        .lock()
                        .unwrap()
                        .entry(inst)
                        .or_insert(body)
                        .clone(),
                )
            }
            InstanceKind::CoroutinePoll(c) => Some(self.mir(MirKey::Coroutine(c))),
            InstanceKind::CoroutineDrop(c) => {
                if let Some(body) = self.shims.lock().unwrap().get(&inst) {
                    return Some(body.clone());
                }
                let data = self.coroutine_body(c);
                let layout = crate::layout::LayoutCx::with_mono(self.tcx, self);
                let body = Arc::new(build::coroutine_drop::body(
                    self.tcx, c, &data, inst.args, &layout,
                ));
                Some(
                    self.shims
                        .lock()
                        .unwrap()
                        .entry(inst)
                        .or_insert(body)
                        .clone(),
                )
            }
            InstanceKind::Closure(c) => Some(self.mir(MirKey::Closure(c))),
            InstanceKind::ClosureCallShim(_)
            | InstanceKind::VtableShim(_)
            | InstanceKind::FnPtrCallShim(_)
            | InstanceKind::CloneShim
            | InstanceKind::ClosureFnPointerShim
            | InstanceKind::FnPtrConversionShim(_)
            | InstanceKind::ReifyShim(_)
            | InstanceKind::AllocatorShim { .. } => {
                if let Some(b) = self.shims.lock().unwrap().get(&inst) {
                    return Some(b.clone());
                }
                let body = Arc::new(crate::shim::build_shim(self.tcx, inst)?);
                Some(
                    self.shims
                        .lock()
                        .unwrap()
                        .entry(inst)
                        .or_insert(body)
                        .clone(),
                )
            }
            _ => None,
        }
    }

    /// Does the instance have a MIR body to compile?
    pub fn has_body(&self, inst: Instance) -> bool {
        matches!(
            inst.kind,
            InstanceKind::Item(_)
                | InstanceKind::CoroutineDrop(_)
                | InstanceKind::CoroutinePoll(_)
                | InstanceKind::Closure(_)
                | InstanceKind::ClosureCallShim(_)
                | InstanceKind::VtableShim(_)
                | InstanceKind::FnPtrCallShim(_)
                | InstanceKind::CloneShim
                | InstanceKind::ClosureFnPointerShim
                | InstanceKind::FnPtrConversionShim(_)
                | InstanceKind::ReifyShim(_)
                | InstanceKind::AllocatorShim { .. }
        )
    }

    /// Resolves a call of `def` with (concrete) `args` to what runs.
    pub fn resolve(&self, def: DefId, args: Args) -> Option<Instance> {
        if !args.has_infer()
            && let Some(inst) = self.resolved.get(&(def, args))
        {
            return Some(inst);
        }
        let inst = self.resolve_uncached(def, args)?;
        // Another crate compiled after this one may have another allocator.
        let own = self.owner.is_some() && matches!(inst.kind, InstanceKind::AllocatorShim { .. });
        if !own && !args.has_infer() && !inst.args.has_infer() && !self.tcx.dcx.has_errors() {
            self.resolved.insert((def, args), inst);
        }
        Some(inst)
    }

    /// What a pointer to `def` points to.
    pub fn resolve_pointer(&self, def: DefId, args: Args) -> Option<Instance> {
        let instance = self.resolve(def, args)?;
        Some(match instance.kind {
            InstanceKind::Virtual(method) => Instance {
                kind: InstanceKind::ReifyShim(method),
                args: instance.args,
            },
            _ => instance,
        })
    }

    fn resolve_uncached(&self, def: DefId, args: Args) -> Option<Instance> {
        let tcx = self.tcx;
        // `FnPtr::addr` was split up in Rust 1.101.
        if let Some(GenericArg::Ty(ty)) = args.get(0)
            && matches!(ty.kind(), TyKind::FnPtr(_) | TyKind::FnDef(..))
            && ["fn_ptr_addr", "fn_addr_as_ptr", "fn_ptr_from_ptr"]
                .into_iter()
                .any(|name| tcx.lang_item(name) == Some(def))
        {
            return Some(Instance {
                kind: InstanceKind::FnPtrConversionShim(def),
                args,
            });
        }
        let item = tcx.hir.get_item(def);
        if let Some(it) = item {
            if it.attrs.rustc_intrinsic {
                if uses_intrinsic_fallback(tcx, def, it) {
                    return Some(Instance::item(def, args));
                }
                return Some(Instance {
                    kind: InstanceKind::Intrinsic(def),
                    args,
                });
            }
            if let hir::ItemKind::Fn(f) = &it.kind {
                if f.foreign {
                    if it
                        .attrs
                        .rustc
                        .iter()
                        .any(|attr| attr.as_str() == "rustc_std_internal_symbol")
                    {
                        // The panic runtime and std refer to each other's
                        // internal symbols through foreign declarations. Their
                        // source bodies still need demand-driven emission.
                        let candidates = tcx.hir.special.internal.get(&it.name);
                        let implementations = || {
                            candidates
                                .into_iter()
                                .flatten()
                                .copied()
                                .filter(|&def| self.in_crate(def))
                        };
                        // Both panic runtimes can be there: the strategy picks one.
                        let unwanted = if self.panic_abort {
                            "panic_unwind::"
                        } else {
                            "panic_abort::"
                        };
                        let implementation = implementations()
                            .find(|&def| !tcx.def_path(def).starts_with(unwanted))
                            .or_else(|| implementations().next());
                        if let Some(implementation) = implementation {
                            return Some(Instance::item(implementation, args));
                        }
                    }
                    if matches!(
                        tcx.hir.name(def).as_str(),
                        "__rust_alloc"
                            | "__rust_dealloc"
                            | "__rust_realloc"
                            | "__rust_alloc_zeroed"
                    ) && tcx.def_path(def).starts_with("alloc::alloc::")
                    {
                        let allocators: Vec<_> = tcx
                            .hir
                            .special
                            .allocators
                            .iter()
                            .copied()
                            .filter(|&def| self.in_crate(def))
                            .collect();
                        if allocators.len() > 1 {
                            return None;
                        }
                        return Some(Instance {
                            kind: InstanceKind::AllocatorShim {
                                function: def,
                                allocator: allocators.first().copied(),
                            },
                            args,
                        });
                    }
                    return Some(Instance {
                        kind: InstanceKind::Foreign(def),
                        args,
                    });
                }
                if f.sig.abi == hir::Abi::Other(urc_span::Symbol::intern("rust-intrinsic")) {
                    return Some(Instance {
                        kind: InstanceKind::Intrinsic(def),
                        args,
                    });
                }
            }
        }
        let container = tcx.assoc_container(def);
        let Some(trait_) = container.filter(|&c| tcx.is_trait(c)) else {
            return Some(Instance::item(def, args));
        };
        // A trait method: find the impl for the concrete self type.
        let trait_count = tcx.generics_of(trait_).count() as usize;
        let trait_args = args.truncate(trait_count);
        let own_args = &args.as_slice()[trait_count.min(args.len())..];
        let self_ty = trait_args.ty(0);
        let infcx = InferCtxt::new(tcx);
        let env = ParamEnv::empty();
        let solver = Solver::new(tcx, &infcx, &env, &NoClosures).revealing();
        // A dyn type can also have ordinary impls for unrelated traits, e.g.
        // Display for dyn serde::de::Expected. Only the object's own traits
        // and supertraits dispatch through its vtable.
        if let TyKind::Dynamic(object) = *self_ty.kind()
            && solver
                .object_traits(self_ty, object)
                .iter()
                .any(|tr| tr.def == trait_ && tr.args == trait_args)
        {
            return Some(Instance {
                kind: InstanceKind::Virtual(def),
                args,
            });
        }
        let tr = TraitRef::new(trait_, trait_args);
        match solver.select(tr) {
            SelectResult::Ok(sel) => match sel.kind {
                SelectionKind::Impl {
                    def: imp,
                    args: impl_args,
                } => {
                    // Impl parameters may be fixed only by associated-type
                    // obligations, e.g. Map's B by F::Output. Finish those
                    // constraints before specializing its method body.
                    solver.solve_now(sel.nested);
                    let impl_args = infcx.resolve_args(impl_args);
                    if impl_args.has_infer() {
                        return None;
                    }
                    let name = tcx.hir.name(def);
                    // The impl's method, or (specialization) the one it inherits.
                    match solver.impl_item(imp, impl_args, name, true) {
                        Some((m, impl_args)) => Some(Instance::item(m, impl_args.extend(own_args))),
                        // Not overridden: the trait's default body.
                        None => Some(Instance::item(def, args)),
                    }
                }
                SelectionKind::Closure(_) => match *self_ty.kind() {
                    TyKind::Closure(..) => Some(Instance {
                        kind: InstanceKind::ClosureCallShim(def),
                        args,
                    }),
                    _ => None,
                },
                SelectionKind::FnPointer => Some(Instance {
                    kind: InstanceKind::FnPtrCallShim(def),
                    args,
                }),
                SelectionKind::Builtin => {
                    if let TyKind::Coroutine(c, coroutine_args) = *self_ty.kind()
                        && build::coroutine::resume_method(tcx, c) == Some(def)
                    {
                        return Some(Instance {
                            kind: InstanceKind::CoroutinePoll(c),
                            args: coroutine_args,
                        });
                    }
                    if tcx.lang_item("clone") == Some(trait_) {
                        Some(Instance {
                            kind: InstanceKind::CloneShim,
                            args,
                        })
                    } else {
                        Some(Instance::item(def, args))
                    }
                }
                _ => Some(Instance::item(def, args)),
            },
            _ => None,
        }
    }

    /// Every instance reachable from `roots`.
    pub fn collect(&self, roots: Vec<Instance>) -> (Vec<Instance>, Vec<DefId>) {
        let trace = std::env::var("URC_TRACE_MONO").ok();
        let mut seen: FxHashSet<Instance> = FxHashSet::default();
        let mut statics: Vec<DefId> = Vec::new();
        let mut static_seen = FxHashSet::default();
        let mut work = roots;
        let mut out = Vec::new();
        while let Some(inst) = work.pop() {
            if self.tcx.dcx.has_errors() {
                break;
            }
            if !seen.insert(inst) {
                continue;
            }
            out.push(inst);
            let body = if self.has_body(inst) {
                self.instance_mir(inst)
            } else {
                None
            };
            let Some(body) = body else { continue };
            // Unsupported MIR expressions leave an incomplete body. Do not
            // traverse it or resolve further instances after diagnostics: that
            // both wastes work and can turn the original error into a panic.
            if self.tcx.dcx.has_errors() {
                break;
            }
            let mut visit_const = |c: &Constant, called: bool, work: &mut Vec<Instance>| {
                if let ConstValue::StaticRef(d) = c.kind
                    && static_seen.insert(d)
                {
                    statics.push(d);
                }
                // Ordinary constants contribute only static references here.
                // Normalizing their generic types cannot discover call edges.
                if !called {
                    return;
                }
                let ty = monomorphize(self.tcx, inst.args, c.ty);
                match *ty.kind() {
                    TyKind::FnDef(d, a) if called => {
                        if matches!(self.tcx.hir.def_kind(d), DefKind::Struct | DefKind::Variant) {
                            return;
                        }
                        if let Some(i) = self.resolve(d, a) {
                            if trace
                                .as_ref()
                                .is_some_and(|filter| self.tcx.def_path(d).contains(filter))
                            {
                                let caller = match inst.kind {
                                    InstanceKind::Item(def) => self.tcx.def_path(def),
                                    _ => format!("{:?}", inst.kind),
                                };
                                eprintln!("mono edge: {caller} -> {}", self.tcx.def_path(d));
                            }
                            work.push(i);
                        }
                    }
                    TyKind::Closure(cref, a) if called => {
                        work.push(Instance {
                            kind: InstanceKind::Closure(cref),
                            args: a,
                        });
                    }
                    _ => {}
                }
            };
            for bb in &body.blocks {
                for s in &bb.stmts {
                    if let StatementKind::Assign(_, rv) = &s.kind {
                        for_each_operand(rv, &mut |o| {
                            if let Operand::Constant(c) = o {
                                visit_const(c, false, &mut work);
                            }
                        });
                        if let Rvalue::Cast(
                            CastKind::ClosureFnPointer | CastKind::ReifyFnPointer,
                            op,
                            _,
                        ) = rv
                        {
                            let ty = self.operand_ty(&body, op, inst.args);
                            match *ty.kind() {
                                TyKind::Closure(cref, a) => work.push(Instance {
                                    kind: InstanceKind::Closure(cref),
                                    args: a,
                                }),
                                TyKind::FnDef(d, a) => {
                                    if let Some(inst) = self.resolve_pointer(d, a) {
                                        work.push(inst);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                if let Some(t) = &bb.terminator
                    && let TerminatorKind::Call { func, args, .. } = &t.kind
                {
                    match func {
                        Operand::Constant(c) => visit_const(c, true, &mut work),
                        op => {
                            let ty = self.operand_ty(&body, op, inst.args);
                            match *ty.kind() {
                                TyKind::Closure(cref, a) => work.push(Instance {
                                    kind: InstanceKind::Closure(cref),
                                    args: a,
                                }),
                                TyKind::FnDef(d, a) => {
                                    if let Some(inst) = self.resolve(d, a) {
                                        work.push(inst);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    for a in args {
                        if let Operand::Constant(c) = a {
                            visit_const(c, false, &mut work);
                        }
                    }
                }
            }
        }
        (out, statics)
    }

    pub fn operand_ty(&self, body: &Body, op: &Operand, args: Args) -> Ty {
        match op {
            Operand::Constant(c) => monomorphize(self.tcx, args, c.ty),
            Operand::Copy(p) | Operand::Move(p) => {
                monomorphize(self.tcx, args, place_ty(self.tcx, body, p))
            }
        }
    }
}

/// Use core's reference implementations where their Rust bodies provide the
/// complete semantics and URC has no architecture-specific lowering.
pub fn uses_intrinsic_fallback(tcx: &TyCtxt<'_>, def: DefId, item: &hir::Item) -> bool {
    matches!(&item.kind, hir::ItemKind::Fn(f) if f.body.is_some())
        && matches!(
            tcx.def_path(def).as_str(),
            "core::intrinsics::unchecked_funnel_shl"
                | "core::intrinsics::unchecked_funnel_shr"
                | "core::intrinsics::carryless_mul"
                | "core::intrinsics::integer_min"
                | "core::intrinsics::integer_max"
        )
}

/// The type of a place in a (generic) body.
pub fn place_ty(tcx: &TyCtxt<'_>, body: &Body, p: &Place) -> Ty {
    let mut t = body.local_ty(p.local);
    for e in &p.projection {
        t = projection_ty(tcx, t, e);
    }
    t
}

pub fn projection_ty(tcx: &TyCtxt<'_>, t: Ty, e: &PlaceElem) -> Ty {
    match e {
        PlaceElem::Deref => match *t.kind() {
            TyKind::Ref(inner, _) | TyKind::RawPtr(inner, _) => inner,
            TyKind::Adt(d, args) if tcx.adt_def(d).is_box => args.ty(0),
            _ => Ty::ERROR,
        },
        PlaceElem::Field(_, ty) => *ty,
        PlaceElem::Index(_) | PlaceElem::ConstantIndex { .. } => {
            t.builtin_index().unwrap_or(Ty::ERROR)
        }
        PlaceElem::Subslice { from, to, from_end } => match *t.kind() {
            TyKind::Array(e, n) if !from_end => {
                let len = n.try_to_usize().unwrap_or(0);
                Ty::array(e, urc_ty::Const::from_usize(len.saturating_sub(from + to)))
            }
            TyKind::Array(e, _) | TyKind::Slice(e) => Ty::slice(e),
            _ => Ty::ERROR,
        },
        PlaceElem::Downcast(_) => t,
    }
}

pub fn for_each_operand(rv: &Rvalue, f: &mut dyn FnMut(&Operand)) {
    match rv {
        Rvalue::Use(o) | Rvalue::Repeat(o, _) | Rvalue::Cast(_, o, _) | Rvalue::UnaryOp(_, o) => {
            f(o)
        }
        Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) | Rvalue::BytesEq(a, b) => {
            f(a);
            f(b);
        }
        Rvalue::Aggregate(_, ops) => ops.iter().for_each(f),
        Rvalue::Select(ops) => ops.iter().for_each(f),
        _ => {}
    }
}

/// Whether a function is part of what programs may well use. Not all that `f16` and `f128` have
/// is implemented.
fn is_common(path: &str) -> bool {
    let within = |prefix: &&str| path.starts_with(*prefix);
    ["std::", "alloc::"].iter().any(within) && !["std::f16::", "std::f128::"].iter().any(within)
}

/// What to compile of the standard library ahead of the programs that use it: the start of a
/// program, and every function of `alloc` and `std` without generic arguments.
pub fn library_roots(tcx: &TyCtxt<'_>) -> Vec<Instance> {
    let start = tcx.lang_item("start");
    let mut out: Vec<_> = start
        .map(|def| Instance::item(def, Args::from_tys(&[Ty::UNIT])))
        .into_iter()
        .collect();
    for item in tcx.hir.items.iter().flatten() {
        if let hir::ItemKind::Fn(f) = &item.kind
            && f.body.is_some()
            && !f.foreign
            && !item.attrs.rustc_intrinsic
            && !item.attrs.naked
            && is_common(&tcx.def_path(item.def))
            && tcx.all_params(item.def).is_empty()
            // An impl with unmet where-clauses has methods nothing can call.
            && tcx.predicates_of(item.def).is_empty()
        {
            out.push(Instance::item(item.def, Args::EMPTY));
        }
    }
    out
}

/// The program's roots: `main` for binaries, and every function that must exist by name
/// (`#[no_mangle]`, `#[export_name]`).
pub fn roots(tcx: &TyCtxt<'_>, mcx: &MonoCtxt<'_, '_>) -> Vec<Instance> {
    roots_for_crate(tcx, mcx, None)
}

pub fn roots_for_crate(
    tcx: &TyCtxt<'_>,
    mcx: &MonoCtxt<'_, '_>,
    owner: Option<u32>,
) -> Vec<Instance> {
    let mut out = Vec::new();
    for &def in &tcx.hir.special.exported {
        if let Some(owner) = owner
            && !tcx.hir.crate_dependencies[owner as usize]
                [tcx.hir.def_krates[def.0 as usize] as usize]
        {
            continue;
        }
        if tcx.generics_of(def).count() == 0 {
            out.push(Instance::item(def, Args::EMPTY));
        }
    }
    let no_main = owner.map_or(tcx.hir.no_main, |id| tcx.hir.crate_no_main[id as usize]);
    let entry = owner.map_or(tcx.hir.entry, |id| tcx.hir.crate_entries[id as usize]);
    if !no_main
        && let Some(main) = entry
        && mcx.body_of(main).is_some()
    {
        out.push(Instance::item(main, Args::EMPTY));
    }
    out
}
