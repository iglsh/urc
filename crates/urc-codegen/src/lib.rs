//! Code generation: shared MIR emission, native AArch64/x86-64 instructions,
//! Mach-O/ELF objects and target-aware linking.

mod aarch64;
mod checks;
mod constant;
mod dynamic;
pub mod elf;
pub mod func;
mod homes;
mod inline;
mod inline_asm;
mod intrinsics;
pub mod link;
mod machine;
pub mod macho;
mod mangle;
mod neon;
mod prebuilt;
mod scalar;
mod type_id;
mod unwind;
mod vector;
pub mod x86_64;

pub use prebuilt::{Cache, Prebuilt};

use elf::{Object, Section, SymKind, Symbol};
use prebuilt::NodeKind;
use urc_hir as hir;
use urc_hir::DefId;
use urc_mir::layout::LayoutCx;
use urc_mir::mono::{Instance, InstanceKind, MonoCtxt};
pub(crate) use urc_span::Symbol as Name;
use urc_span::sync::Mutex;
use urc_span::target::{Arch, Target};
use urc_span::{FxHashMap, FxHashSet};
use urc_syntax::workers;
use urc_ty::{Abi, Args, Const, ConstKind, Ty, TyCtxt, TyKind};
use x86_64::asm::{Reloc, RelocKind};

/// See [`TyCtxt::kept_types`].
pub use urc_mir::build::coroutine::kept_types;

/// The evaluator for constants in types; see [`TyCtxt::interpreter`].
pub fn const_interpreter(target: &Target) -> urc_ty::ConstInterpreter {
    let target = target.clone();
    Box::new(move |tcx, body, ty, args| {
        let mcx = MonoCtxt::new(tcx, true);
        let cx = CodegenCx::new(tcx, &mcx, &target);
        let value = cx.const_body_image(body, ty, args);
        // `URC_DEBUG_CONST=<owner>` also prints the MIR.
        if let Err(error) = &value
            && std::env::var_os("URC_DEBUG_CONST").is_some()
        {
            let owner = tcx.def_path(tcx.hir.body(body).owner);
            eprintln!("constant in `{owner}`: {error}");
        }
        value.ok()?.bits()
    })
}

/// Computes the constants of the crates being compiled, used or not, to find those that
/// can't be.
pub fn check_constants(tcx: &TyCtxt<'_>, target: &Target) {
    use rayon::prelude::*;
    // Functions check what the program's do; the constants themselves always do.
    let mcx = MonoCtxt::new(tcx, tcx.overflow_checks);
    let bodies: Vec<_> = tcx.validated_constants().collect();
    if bodies.is_empty() {
        return;
    }
    let slow = std::env::var("URC_SLOW_TYPECK").ok();
    let slow: Option<u128> = slow.and_then(|ms| ms.parse().ok());
    let span_of = |body| {
        let of = tcx.hir.body(body);
        match of.kind {
            hir::BodyKind::AnonConst => of.expr(of.value).span,
            _ => tcx.hir.span(of.owner),
        }
    };
    let known = std::sync::Arc::new(constant::KnownConstants::default());
    let _ = tcx.known_constants.set(known);
    let compute = |bodies: &[_]| {
        let cx = CodegenCx::new(tcx, &mcx, target);
        let mut found = Vec::new();
        for &body in bodies {
            constant::failure::forget();
            let value = tcx.hir.body(body).value;
            let ty = tcx.constant_type(body);
            // What isn't supported is for where the constant is used.
            let start = std::time::Instant::now();
            let (result, muted) = urc_span::muted(|| cx.compute(body, value, ty));
            // `URC_SLOW_TYPECK=<ms>` reports slow constants as well.
            if slow.is_some_and(|ms| start.elapsed().as_millis() >= ms) {
                let owner = tcx.def_path(tcx.hir.body(body).owner);
                eprintln!("urc: {:?} to evaluate `{owner}`", start.elapsed());
            }
            // `URC_DEBUG_CHECK=1` says what isn't supported.
            if let Err(error) = &result
                && std::env::var_os("URC_DEBUG_CHECK").is_some()
            {
                let owner = tcx.def_path(tcx.hir.body(body).owner);
                eprintln!("CONST {owner}: {error}");
            }
            if let Ok(value) = &result
                && let Some(message) = cx.invalid_value(value, ty)
            {
                found.push((body, (span_of(body), message)));
                continue;
            }
            if let Ok(value) = &result
                && let Some(bits) = value.bits()
            {
                tcx.know_constant(body, ty, bits);
            }
            if let Err(error) = &result
                && !muted
            {
                let failure = constant::failure::take().or_else(|| {
                    let message = constant::failure::meaning(error)?;
                    Some((span_of(body), message.to_owned()))
                });
                found.extend(failure.map(|failure| (body, failure)));
            }
        }
        found
    };
    let found: Vec<_> = workers::wide(bodies.len(), || {
        let share = bodies.len().div_ceil(rayon::current_num_threads().max(1));
        let shares = bodies.par_chunks(share.clamp(1, 64));
        shares.flat_map_iter(compute).collect()
    });
    let mut seen = FxHashSet::default();
    for (body, (span, message)) in found {
        // One that another needs fails for both.
        let span = outermost(span);
        if !seen.insert(span) {
            continue;
        }
        let owner = tcx.hir.body(body).owner;
        let label = match tcx.hir.get_item(owner).map(|item| &item.kind) {
            Some(hir::ItemKind::Const { .. } | hir::ItemKind::Static { .. })
                if tcx.hir.body(body).kind != hir::BodyKind::AnonConst =>
            {
                format!("evaluation of `{}` failed here", tcx.hir.name(owner))
            }
            _ => "evaluation of this constant failed here".to_owned(),
        };
        tcx.emit(
            urc_span::Diag::error(message)
                .code("E0080")
                .span(span, label),
        );
    }
}

/// Where the macro was called that something is from, if it's another crate's.
fn outermost(mut span: urc_span::Span) -> urc_span::Span {
    for _ in 0..64 {
        let outer = span.ctxt.outer_expn();
        if outer == urc_span::hygiene::ExpnId::ROOT {
            break;
        }
        let origin = outer.data().call_site;
        if origin.is_dummy() || origin == span {
            break;
        }
        span = origin;
    }
    span
}

/// The statics that code or constants refer to.
#[derive(Default)]
struct RequestedStatics {
    /// Those that weren't looked at yet.
    queue: FxHashSet<DefId>,
    symbols: FxHashMap<DefId, Name>,
    named: FxHashMap<Name, DefId>,
}

impl RequestedStatics {
    fn push(&mut self, def: DefId) {
        self.queue.insert(def);
    }

    fn named(&self, symbol: Name) -> Option<DefId> {
        self.named.get(&symbol).copied()
    }
}

pub struct CodegenCx<'a, 'h> {
    pub target: &'a Target,
    pub tcx: &'a TyCtxt<'h>,
    pub mcx: &'a MonoCtxt<'a, 'h>,
    pub lcx: LayoutCx<'a, 'h>,
    /// Fixed-budget local optimization; no whole-program optimizer is built.
    release: bool,
    panic_abort: bool,
    /// The symbol of the personality function, if panics unwind.
    personality: std::sync::OnceLock<Option<Name>>,
    /// Whether something calls the stub that catches panics.
    catches: std::sync::atomic::AtomicBool,
    lift_stats: Mutex<hyprlift::Statistics>,
    finals: Mutex<FxHashMap<Instance, inline::Final>>,
    prebuilt: Prebuilt,
    rodata: Mutex<Rodata>,
    symbols: urc_span::cache::ShardedCache<Instance, Name>,
    /// Instances code generation found it needs that collection didn't (panic functions).
    requested: Mutex<Vec<Instance>>,
    requested_statics: Mutex<RequestedStatics>,
    done: Mutex<Vec<Instance>>,
    constants: Mutex<constant::Pool>,
    known: Option<std::sync::Arc<constant::KnownConstants>>,
    exchange: Mutex<constant::Exchange>,
    /// The constants that functions need and that can't be computed.
    failures: Mutex<Vec<constant::failure::Failed>>,
    vtables: Mutex<Named<(Ty, urc_ty::PredList), VTable>>,
    drop_glues: Mutex<Named<(Ty, bool), ((Ty, bool), Name)>>,
    type_ids: type_id::TypeIds,
    pub(crate) assembly: Mutex<inline_asm::Assembly>,
    /// Whether another crate is compiled after this one, with the same options.
    keep: bool,
    finished: Mutex<Option<prebuilt::Finished>>,
}

/// Things known by symbol, and those that aren't in the object yet.
#[derive(Default)]
struct Named<K, V> {
    names: FxHashMap<K, Name>,
    new: Vec<V>,
}

#[derive(Default)]
struct Rodata {
    names: FxHashMap<Vec<u8>, Name>,
    indices: FxHashMap<Name, usize>,
    bytes: Vec<u8>,
    /// Name, offset and size of what `bytes` has.
    new: Vec<(Name, u64, u64)>,
}

pub(crate) struct VTable {
    name: Name,
    size: u64,
    align: u64,
    methods: Vec<Name>,
    upcasts: Vec<Name>,
    drop: Option<Name>,
}

impl Rodata {
    fn add(&mut self, name: Name, bytes: &[u8]) {
        while self.bytes.len() % 8 != 0 {
            self.bytes.push(0);
        }
        let offset = self.bytes.len() as u64;
        self.bytes.extend_from_slice(bytes);
        self.indices.insert(name, self.new.len());
        self.new.push((name, offset, bytes.len() as u64));
    }

    /// The bytes with a name, unless they were there before this crate.
    fn get(&self, name: Name) -> Option<&[u8]> {
        let (_, offset, size) = self.new[*self.indices.get(&name)?];
        self.bytes.get(offset as usize..(offset + size) as usize)
    }
}

impl VTable {
    fn references(&self) -> impl Iterator<Item = Name> + '_ {
        let symbols = self.drop.iter().chain(&self.methods).chain(&self.upcasts);
        symbols.copied()
    }

    fn emit(&self, obj: &mut Object, defined: &mut FxHashSet<Name>) {
        while obj.data.len() % 8 != 0 {
            obj.data.push(0);
        }
        let start = obj.data.len() as u64;
        let word = |obj: &mut Object, value: u64, symbol: Option<&Name>| {
            let offset = obj.data.len() as u64;
            obj.data.extend_from_slice(&value.to_le_bytes());
            if let Some(symbol) = symbol {
                let reloc = Reloc {
                    offset,
                    symbol: *symbol,
                    kind: RelocKind::Abs64,
                    addend: 0,
                };
                obj.relocs.push((Section::Data, reloc));
            }
        };
        word(obj, 0, self.drop.as_ref());
        word(obj, self.size, None);
        word(obj, self.align, None);
        for symbol in self.methods.iter().chain(&self.upcasts) {
            word(obj, 0, Some(symbol));
        }
        defined.insert(self.name);
        obj.symbols.push(Symbol {
            name: self.name,
            section: Section::Data,
            offset: start,
            size: obj.data.len() as u64 - start,
            global: false,
            kind: SymKind::Object,
        });
    }
}

/// The calls of drop glue.
struct Steps {
    /// Whether there are several: a panic then waits in `SLOT` until all of them ran.
    exception: bool,
    sites: Vec<unwind::Site>,
}

impl Steps {
    const SLOT: i32 = -24;

    fn call(&mut self, a: &mut machine::Asm, callee: Name) {
        if !self.exception {
            return a.call_sym(callee);
        }
        let [start, end, pad] = std::array::from_fn(|_| a.new_label());
        a.bind(start);
        a.call_sym(callee);
        a.bind(end);
        self.sites.push(unwind::Site {
            start,
            end,
            pad,
            action: unwind::Action::Cleanup,
        });
    }
}

impl<'a, 'h> CodegenCx<'a, 'h> {
    pub fn new(tcx: &'a TyCtxt<'h>, mcx: &'a MonoCtxt<'a, 'h>, target: &'a Target) -> Self {
        Self::resume(Cache::default(), tcx, mcx, target)
    }

    /// Goes on with what was made for the crate this one extends, for the same target and with
    /// the same options.
    pub fn resume(
        cache: Cache,
        tcx: &'a TyCtxt<'h>,
        mcx: &'a MonoCtxt<'a, 'h>,
        target: &'a Target,
    ) -> Self {
        fn named<K, V>(names: FxHashMap<K, Name>) -> Mutex<Named<K, V>> {
            let new = Vec::new();
            Mutex::new(Named { names, new })
        }
        CodegenCx {
            target,
            tcx,
            mcx,
            lcx: LayoutCx::resume(cache.layouts, tcx, mcx),
            release: false,
            panic_abort: false,
            personality: std::sync::OnceLock::new(),
            catches: std::sync::atomic::AtomicBool::new(false),
            lift_stats: Mutex::new(hyprlift::Statistics::default()),
            finals: Mutex::default(),
            prebuilt: cache.prebuilt,
            rodata: Mutex::new(Rodata {
                names: cache.rodata,
                ..Rodata::default()
            }),
            symbols: cache.symbols,
            requested: Mutex::new(Vec::new()),
            requested_statics: Mutex::default(),
            done: Mutex::new(Vec::new()),
            constants: Mutex::new(cache.constants),
            known: (tcx.known_constants.get()).and_then(|known| known.clone().downcast().ok()),
            exchange: Mutex::default(),
            failures: Mutex::default(),
            vtables: named(cache.vtables),
            drop_glues: named(cache.drop_glues),
            type_ids: cache.type_ids.resume(),
            assembly: Mutex::default(),
            keep: false,
            finished: Mutex::default(),
        }
    }

    /// Has [`codegen`] leave what [`Self::into_cache`] needs.
    pub fn with_reuse(mut self, reuse: bool) -> Self {
        self.keep = reuse;
        self
    }

    /// What [`codegen`] made machine code for.
    pub fn take_compiled(&self) -> Vec<Instance> {
        std::mem::take(&mut self.done.lock().unwrap())
    }

    pub fn with_opt_level(mut self, level: &str) -> Self {
        self.release = level != "0";
        self
    }

    pub fn with_panic_abort(mut self, abort: bool) -> Self {
        self.panic_abort = abort;
        self
    }

    pub fn optimization_statistics(&self) -> hyprlift::Statistics {
        *self.lift_stats.lock().unwrap()
    }

    /// A function of the bundled std that the compiler calls.
    fn hook(&self, path: &str) -> Option<DefId> {
        let mut hooks = self.tcx.hir.special.hooks.iter().copied();
        hooks.find(|&def| self.tcx.def_path(def) == path)
    }

    pub fn request(&self, inst: Instance) {
        self.requested.lock().unwrap().push(inst);
    }

    pub fn resolve(&self, def: DefId, args: Args) -> Option<Instance> {
        self.mcx.resolve(def, args)
    }

    pub fn resolve_pointer(&self, def: DefId, args: Args) -> Option<Instance> {
        self.mcx.resolve_pointer(def, args)
    }

    /// The linker-visible name of an instance.
    pub fn symbol_for(&self, inst: Instance) -> Name {
        if let Some(s) = self.symbols.get(&inst) {
            return s;
        }
        let s = mangle::symbol_name(self.tcx, inst);
        self.symbols.insert(inst, s.clone());
        s
    }

    pub(crate) fn tracked_definition(&self, inst: Instance) -> Option<urc_span::Span> {
        let def = match inst.kind {
            InstanceKind::Item(def) | InstanceKind::VtableShim(def) => def,
            _ => return None,
        };
        let item = self.tcx.hir.get_item(def)?;
        let hir::ItemKind::Fn(function) = &item.kind else {
            return None;
        };
        if self.tcx.lang_item("panic_location").is_none() || self.tcx.fn_sig(def).abi != Abi::Rust {
            return None;
        }
        let inherited = || {
            function
                .container
                .and_then(|container| self.tcx.impl_trait_ref(container))
                .and_then(|tr| self.tcx.assoc_item(tr.def, item.name, true))
                .and_then(|method| self.tcx.hir.get_item(method))
                .is_some_and(|method| method.attrs.track_caller)
        };
        (item.attrs.track_caller || inherited()).then_some(function.sig_span)
    }

    /// Does the instance's symbol need to be visible outside this object?
    pub fn is_exported(&self, inst: Instance) -> bool {
        match inst.kind {
            // hyprlnk wants a global personality routine, and rustc's is one.
            InstanceKind::Item(d) if self.tcx.lang_item("eh_personality") == Some(d) => true,
            InstanceKind::Item(d) => self.tcx.hir.get_item(d).is_some_and(|i| {
                i.attrs.no_mangle
                    || i.attrs.export_name.is_some()
                    || i.attrs
                        .rustc
                        .iter()
                        .any(|attr| attr.as_str() == "rustc_std_internal_symbol")
            }),
            _ => false,
        }
    }

    /// Whether a panic must not leave the function.
    pub(crate) fn nounwind(&self, inst: Instance) -> bool {
        let InstanceKind::Item(def) = inst.kind else {
            return false;
        };
        matches!(self.tcx.fn_sig(def).abi, Abi::C | Abi::System)
            || self.tcx.hir.get_item(def).is_some_and(|item| {
                let mut attrs = item.attrs.rustc.iter();
                attrs.any(|attr| attr.as_str() == "rustc_nounwind")
            })
    }

    pub fn instance_abi(&self, inst: Instance) -> Abi {
        match inst.kind {
            InstanceKind::Item(d) | InstanceKind::Foreign(d) => self.tcx.fn_sig(d).abi,
            _ => Abi::Rust,
        }
    }

    /// A symbol for bytes in read-only data (deduplicated).
    pub fn rodata_symbol(&self, bytes: &[u8]) -> Name {
        let mut rodata = self.rodata.lock().unwrap();
        if let Some(name) = rodata.names.get(bytes) {
            return *name;
        }
        let name = Name::from(format!(".Lurc.rodata.{}", rodata.names.len()));
        rodata.names.insert(bytes.to_vec(), name);
        rodata.add(name, bytes);
        name
    }

    /// Has a static be there, and gives its symbol.
    pub(crate) fn request_static(&self, def: DefId) -> Name {
        let mut statics = self.requested_statics.lock().unwrap();
        statics.push(def);
        if let Some(&symbol) = statics.symbols.get(&def) {
            return symbol;
        }
        let symbol = self.static_symbol(def);
        statics.symbols.insert(def, symbol);
        statics.named.insert(symbol, def);
        symbol
    }

    pub fn static_symbol(&self, def: DefId) -> Name {
        mangle::static_symbol(self.tcx, def)
    }

    pub(crate) fn is_thread_local(&self, def: DefId) -> bool {
        let item = self.tcx.hir.get_item(def);
        item.is_some_and(|item| item.attrs.thread_local)
    }

    pub fn type_id(&self, ty: Ty) -> Result<u128, String> {
        self.type_ids.get(self, ty)
    }

    /// Whether `bytes` are the contents a reference to `pointee` leads to.
    pub(crate) fn holds_bytes(&self, pointee: Ty, bytes: &[u8]) -> bool {
        match *pointee.kind() {
            TyKind::Str => true,
            TyKind::Slice(element) | TyKind::Array(element, _) => {
                self.byte_array_compatible(element, bytes)
            }
            _ => false,
        }
    }

    pub(crate) fn byte_array_compatible(&self, element: Ty, bytes: &[u8]) -> bool {
        if element == Ty::U8 {
            return true;
        }
        let TyKind::Adt(def, _) = *element.kind() else {
            return false;
        };
        let adt = self.tcx.adt_def(def);
        if !adt.is_enum()
            || adt.repr.int.map(urc_ty::lower_ty::prim_ty) != Some(Ty::U8)
            || adt
                .variants
                .iter()
                .any(|variant| !variant.fields.is_empty())
        {
            return false;
        }
        let discriminants = self.lcx.discriminants(&adt);
        bytes
            .iter()
            .all(|&byte| discriminants.contains(&(byte as i128)))
    }

    pub fn vtable_symbol(&self, ty: Ty, object: urc_ty::PredList) -> Result<Name, String> {
        if let Some(name) = self.vtables.lock().unwrap().names.get(&(ty, object)) {
            return Ok(*name);
        }
        let drop = self.needs_drop(ty).then(|| self.drop_glue_symbol(ty));
        let layout = self
            .lcx
            .layout_of(ty)
            .map_err(|e| format!("vtable layout: {e:?}"))?;
        let mut methods = Vec::new();
        for (def, args) in urc_mir::vtable::methods(self.tcx, ty, object) {
            let mut inst = self.resolve(def, args).ok_or_else(|| {
                format!("can't resolve vtable method `{}`", self.tcx.def_path(def))
            })?;
            if self.tcx.fn_sig(def).subst(args).inputs().first() == Some(&ty) {
                inst = Instance {
                    kind: InstanceKind::VtableShim(def),
                    args,
                };
            }
            self.request(inst);
            let symbol = self.symbol_for(inst);
            methods.push(
                if self.tracked_definition(Instance::item(def, args)).is_some() {
                    mangle::tracked_symbol(symbol)
                } else {
                    symbol
                },
            );
        }
        let upcasts = urc_mir::vtable::upcasts(self.tcx, object)
            .into_iter()
            .map(|object| self.vtable_symbol(ty, object))
            .collect::<Result<Vec<_>, _>>()?;
        let mut tables = self.vtables.lock().unwrap();
        let name = Name::from(format!(".Lurc.vtable.{}", tables.names.len()));
        // Another thread can have been faster.
        if let Some(name) = tables.names.get(&(ty, object)) {
            return Ok(*name);
        }
        tables.names.insert((ty, object), name);
        tables.new.push(VTable {
            name,
            size: layout.size,
            align: layout.align,
            methods,
            upcasts,
            drop,
        });
        Ok(name)
    }

    pub fn drop_glue_symbol(&self, ty: Ty) -> Name {
        self.drop_glue_symbol_for(ty, false)
    }

    pub(crate) fn drop_glue_symbol_for(&self, ty: Ty, shallow: bool) -> Name {
        let mut glues = self.drop_glues.lock().unwrap();
        let key = (ty, shallow);
        if let Some(name) = glues.names.get(&key) {
            return *name;
        }
        let name = Name::from(format!(".Lurc.drop.{}", glues.names.len()));
        glues.names.insert(key, name);
        glues.new.push((key, name));
        name
    }

    fn explicit_drop(&self, ty: Ty) -> Result<Option<Instance>, String> {
        let TyKind::Adt(def, _) = *ty.kind() else {
            return Ok(None);
        };
        let Some(drop_trait) = self.tcx.lang_item("drop") else {
            return Ok(None);
        };
        if !self.tcx.has_drop_impl(def) {
            return Ok(None);
        }
        let method = self
            .tcx
            .assoc_items(drop_trait)
            .iter()
            .copied()
            .find(|&item| self.tcx.hir.name(item).as_str() == "drop")
            .ok_or("Drop trait has no drop method")?;
        let inst = self
            .resolve(method, Args::from_tys(&[ty]))
            .ok_or_else(|| format!("can't resolve Drop::drop for `{ty}`"))?;
        Ok(Some(inst))
    }

    /// Whether dropping a value can take more than one call: a panic in one of them must not
    /// keep the others from running.
    fn several_drops(&self, ty: Ty, shallow: bool) -> Result<bool, String> {
        let count = |tys: &mut dyn Iterator<Item = Ty>| tys.filter(|&t| self.needs_drop(t)).count();
        Ok(match *ty.kind() {
            TyKind::Adt(def, args) => {
                let adt = self.tcx.adt_def(def);
                let own = usize::from(self.tcx.has_drop_impl(def))
                    + usize::from(!shallow && adt.is_box && self.needs_drop(args.ty(0)));
                let fields = adt.variants.iter().map(|variant| {
                    count(
                        &mut variant
                            .fields
                            .iter()
                            .map(|f| urc_mir::normalize_erasing(self.tcx, f.ty.subst(args))),
                    )
                });
                own + fields.max().unwrap_or(0) > 1
            }
            TyKind::Tuple(ts) => count(&mut ts.as_slice().iter().copied()) > 1,
            TyKind::Closure(_, args) => {
                let upvars = urc_ty::traits::closure_upvars_from_args(args).unwrap_or_default();
                count(&mut upvars.into_iter()) > 1
            }
            TyKind::Array(_, len) => self.eval_const(len)? > 1,
            TyKind::Slice(_) => true,
            _ => false,
        })
    }

    /// The end of drop glue: returns, or continues the panic one of the steps left. The pads
    /// remember it and go on with the next step.
    fn finish_steps(
        &self,
        a: &mut machine::Asm,
        steps: Steps,
        argument: machine::Reg,
    ) -> Vec<unwind::Site> {
        use machine::{Cond, Reg, Size, mem};
        if !steps.exception {
            a.epilogue();
            return Vec::new();
        }
        let slot = mem(Reg::Rbp, Steps::SLOT);
        let [resume, terminate] = [a.new_label(), a.new_label()];
        a.load(Size::B64, argument, slot);
        a.test_rr(Size::B64, argument, argument);
        a.jcc(Cond::Ne, resume);
        a.epilogue();
        a.bind(resume);
        a.call_sym(unwind::RESUME);
        a.ud2();
        for site in &steps.sites {
            a.bind(site.pad);
            a.load(Size::B64, Reg::Rcx, slot);
            a.test_rr(Size::B64, Reg::Rcx, Reg::Rcx);
            a.jcc(Cond::Ne, terminate);
            a.store(Size::B64, slot, Reg::Rax);
            a.jmp(site.end);
        }
        a.bind(terminate);
        self.terminate(a, "panic_in_cleanup");
        steps.sites
    }

    fn compile_drop_glue(
        &self,
        ty: Ty,
        shallow: bool,
        symbol: Name,
    ) -> Result<func::CompiledFn, String> {
        if shallow && !matches!(ty.kind(), TyKind::Adt(def, _) if self.tcx.adt_def(*def).is_box) {
            return Err(format!("shallow drop of non-Box type `{ty}`"));
        }
        use machine::{Asm, Reg, Size, mem};
        let mut a = Asm::new(self.target.arch);
        let frame = a.prologue();
        let mut steps = Steps {
            exception: self.unwinding() && self.several_drops(ty, shallow)?,
            sites: Vec::new(),
        };
        if steps.exception {
            a.store_imm(Size::B64, mem(Reg::Rbp, Steps::SLOT), 0);
        }
        let arg = if self.target.arch == Arch::Aarch64 {
            Reg::Rax
        } else {
            Reg::Rdi
        };
        let metadata_arg = if self.target.arch == Arch::Aarch64 {
            Reg::Rdx
        } else {
            Reg::Rsi
        };
        let wide = self.lcx.pointee_metadata(ty).is_some();
        // Preserve the incoming pointer across calls to Drop::drop and field glue.
        a.store(Size::B64, mem(Reg::Rbp, -8), arg);
        if wide {
            a.store(Size::B64, mem(Reg::Rbp, -16), metadata_arg);
        }
        let call_at =
            |a: &mut Asm, steps: &mut Steps, offset: i32, callee: Name, metadata: bool| {
                a.load(Size::B64, arg, mem(Reg::Rbp, -8));
                if offset != 0 {
                    a.alu_ri(machine::Alu::Add, Size::B64, arg, offset);
                }
                if metadata {
                    a.load(Size::B64, metadata_arg, mem(Reg::Rbp, -16));
                }
                steps.call(a, callee);
            };
        if let TyKind::Adt(def, args) = *ty.kind()
            && !shallow
            && self.tcx.adt_def(def).is_box
            && self.needs_drop(args.ty(0))
        {
            // Box's library Drop implementation frees its allocation. The
            // pointee's destructor must run first, including trait objects.
            let pointee = args.ty(0);
            let symbol = self.drop_glue_symbol(pointee);
            a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, -8));
            if self.lcx.pointee_metadata(pointee).is_some() {
                a.load(Size::B64, metadata_arg, mem(Reg::Rcx, 8));
            }
            a.load(Size::B64, arg, mem(Reg::Rcx, 0));
            steps.call(&mut a, symbol);
        }
        if let Some(inst) = self.explicit_drop(ty)? {
            self.request(inst);
            call_at(&mut a, &mut steps, 0, self.symbol_for(inst), wide);
        }
        match *ty.kind() {
            TyKind::Adt(def, args) => {
                let adt = self.tcx.adt_def(def);
                if !adt.is_manually_drop && !adt.is_union() {
                    let layout = self
                        .lcx
                        .layout_of(ty)
                        .map_err(|e| format!("drop layout: {e:?}"))?;
                    let done = a.new_label();
                    let discrs = urc_mir::discriminants(self.tcx, &adt);
                    for (variant_index, variant) in adt.variants.iter().enumerate() {
                        use urc_mir::layout::{TagEncoding, Variants};
                        let next = a.new_label();
                        let variant_layout = match &layout.variants {
                            Variants::Single { index } => {
                                if *index as usize != variant_index {
                                    continue;
                                }
                                layout.clone()
                            }
                            Variants::Multiple {
                                tag,
                                encoding,
                                tag_offset,
                                variants,
                            } => {
                                let bytes = tag.prim.size(8);
                                let mask = u64::MAX >> (64 - bytes.min(8) * 8);
                                a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, -8));
                                if bytes == 16 {
                                    let high = mem(Reg::Rcx, *tag_offset as i32 + 8);
                                    a.load(Size::B64, Reg::R8, high);
                                }
                                a.load_zx(
                                    Size::from_bytes(bytes),
                                    Reg::Rcx,
                                    mem(Reg::Rcx, *tag_offset as i32),
                                );
                                // The upper half of a 16-byte tag must match as well.
                                let expect_high = |a: &mut machine::Asm, value: u128| {
                                    if bytes == 16 {
                                        a.mov_ri(Reg::Rdx, (value >> 64) as u64);
                                        a.alu_rr(machine::Alu::Cmp, Size::B64, Reg::R8, Reg::Rdx);
                                        a.jcc(machine::Cond::Ne, next);
                                    }
                                };
                                match encoding {
                                    TagEncoding::Direct => {
                                        expect_high(&mut a, discrs[variant_index] as u128);
                                        a.mov_ri(Reg::Rdx, discrs[variant_index] as u64 & mask);
                                        a.alu_rr(machine::Alu::Cmp, Size::B64, Reg::Rcx, Reg::Rdx);
                                        a.jcc(machine::Cond::Ne, next);
                                    }
                                    TagEncoding::Niche {
                                        untagged,
                                        variants_start,
                                        variants_end,
                                        niche_start,
                                    } => {
                                        if variant_index as u32 == *untagged {
                                            a.mov_ri(Reg::Rdx, *niche_start as u64);
                                            a.alu_rr(
                                                machine::Alu::Sub,
                                                Size::B64,
                                                Reg::Rcx,
                                                Reg::Rdx,
                                            );
                                            if mask != u64::MAX {
                                                a.mov_ri(Reg::Rdx, mask);
                                                a.alu_rr(
                                                    machine::Alu::And,
                                                    Size::B64,
                                                    Reg::Rcx,
                                                    Reg::Rdx,
                                                );
                                            }
                                            let matches = a.new_label();
                                            if bytes == 16 {
                                                a.mov_ri(Reg::Rdx, (niche_start >> 64) as u64);
                                                a.alu_rr(
                                                    machine::Alu::Sbb,
                                                    Size::B64,
                                                    Reg::R8,
                                                    Reg::Rdx,
                                                );
                                                a.alu_ri(machine::Alu::Cmp, Size::B64, Reg::R8, 0);
                                                a.jcc(machine::Cond::Ne, matches);
                                            }
                                            a.mov_ri(
                                                Reg::Rdx,
                                                (variants_end - variants_start) as u64,
                                            );
                                            a.alu_rr(
                                                machine::Alu::Cmp,
                                                Size::B64,
                                                Reg::Rcx,
                                                Reg::Rdx,
                                            );
                                            a.jcc(machine::Cond::Be, next);
                                            a.bind(matches);
                                        } else if (*variants_start..=*variants_end)
                                            .contains(&(variant_index as u32))
                                        {
                                            let value = niche_start.wrapping_add(
                                                variant_index as u128 - *variants_start as u128,
                                            );
                                            expect_high(&mut a, value);
                                            a.mov_ri(Reg::Rdx, value as u64 & mask);
                                            a.alu_rr(
                                                machine::Alu::Cmp,
                                                Size::B64,
                                                Reg::Rcx,
                                                Reg::Rdx,
                                            );
                                            a.jcc(machine::Cond::Ne, next);
                                        } else {
                                            continue;
                                        }
                                    }
                                }
                                variants[variant_index].clone()
                            }
                        };
                        for (i, field) in variant.fields.iter().enumerate() {
                            let field_ty =
                                urc_mir::normalize_erasing(self.tcx, field.ty.subst(args));
                            if self.needs_drop(field_ty) {
                                let dynamic = variant_layout.field_offset(i) != 0
                                    && self.lcx.pointee_metadata(field_ty).is_some_and(
                                        |metadata| {
                                            matches!(
                                                metadata.prim,
                                                urc_mir::layout::Primitive::Pointer
                                            )
                                        },
                                    );
                                let field_symbol = self.drop_glue_symbol(field_ty);
                                if dynamic {
                                    a.load(Size::B64, Reg::Rdx, mem(Reg::Rbp, -16));
                                    self.dynamic_align(&mut a, field_ty, Reg::Rdx)?;
                                    Self::cap_dynamic_align(&mut a, adt.repr.packed);
                                    a.mov_ri(Reg::R8, variant_layout.field_offset(i));
                                    Self::align_field_offset(&mut a, Reg::R8);
                                    a.load(Size::B64, arg, mem(Reg::Rbp, -8));
                                    a.alu_rr(machine::Alu::Add, Size::B64, arg, Reg::R8);
                                    a.load(Size::B64, metadata_arg, mem(Reg::Rbp, -16));
                                    steps.call(&mut a, field_symbol);
                                    continue;
                                }
                                call_at(
                                    &mut a,
                                    &mut steps,
                                    variant_layout.field_offset(i) as i32,
                                    field_symbol,
                                    self.lcx.pointee_metadata(field_ty).is_some(),
                                );
                            }
                        }
                        if matches!(layout.variants, Variants::Multiple { .. }) {
                            a.jmp(done);
                        }
                        a.bind(next);
                    }
                    a.bind(done);
                }
            }
            TyKind::Coroutine(c, args) => {
                let inst = Instance {
                    kind: InstanceKind::CoroutineDrop(c),
                    args,
                };
                self.request(inst);
                call_at(&mut a, &mut steps, 0, self.symbol_for(inst), false);
            }
            TyKind::Tuple(_) | TyKind::Closure(..) => {
                let fields = match *ty.kind() {
                    TyKind::Tuple(ts) => ts.as_slice().to_vec(),
                    TyKind::Closure(_, args) => urc_ty::traits::closure_upvars_from_args(args)
                        .ok_or("closure drop glue without capture types")?,
                    _ => unreachable!(),
                };
                let layout = self
                    .lcx
                    .layout_of(ty)
                    .map_err(|e| format!("drop layout: {e:?}"))?;
                for (i, &field_ty) in fields.iter().enumerate() {
                    if self.needs_drop(field_ty) {
                        let field_symbol = self.drop_glue_symbol(field_ty);
                        call_at(
                            &mut a,
                            &mut steps,
                            layout.field_offset(i) as i32,
                            field_symbol,
                            self.lcx.pointee_metadata(field_ty).is_some(),
                        );
                    }
                }
            }
            TyKind::Array(element, _) | TyKind::Slice(element) => {
                if self.needs_drop(element) {
                    if let TyKind::Array(_, len) = *ty.kind() {
                        let count = u64::try_from(self.eval_const(len)?)
                            .map_err(|_| "drop array length overflow")?;
                        a.mov_ri(Reg::Rcx, count);
                        a.store(Size::B64, mem(Reg::Rbp, -16), Reg::Rcx);
                    }
                    let layout = self
                        .lcx
                        .layout_of(element)
                        .map_err(|e| format!("drop element layout: {e:?}"))?;
                    let stride = layout.size.next_multiple_of(layout.align);
                    let callee = self.drop_glue_symbol(element);
                    let next = a.new_label();
                    let done = a.new_label();
                    a.bind(next);
                    a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, -16));
                    a.test_rr(Size::B64, Reg::Rcx, Reg::Rcx);
                    a.jcc(machine::Cond::E, done);
                    a.load(Size::B64, arg, mem(Reg::Rbp, -8));
                    steps.call(&mut a, callee);
                    a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, -16));
                    a.alu_ri(machine::Alu::Sub, Size::B64, Reg::Rcx, 1);
                    a.store(Size::B64, mem(Reg::Rbp, -16), Reg::Rcx);
                    if stride != 0 {
                        a.load(Size::B64, arg, mem(Reg::Rbp, -8));
                        a.mov_ri(Reg::Rcx, stride);
                        a.alu_rr(machine::Alu::Add, Size::B64, arg, Reg::Rcx);
                        a.store(Size::B64, mem(Reg::Rbp, -8), arg);
                    }
                    a.jmp(next);
                    a.bind(done);
                }
            }
            TyKind::Dynamic(_) => {
                let done = a.new_label();
                a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, -16));
                a.load(Size::B64, Reg::Rcx, mem(Reg::Rcx, 0));
                a.test_rr(Size::B64, Reg::Rcx, Reg::Rcx);
                a.jcc(machine::Cond::E, done);
                a.load(Size::B64, arg, mem(Reg::Rbp, -8));
                a.call_r(Reg::Rcx);
                a.bind(done);
            }
            _ => return Err(format!("drop glue for `{ty}` isn't supported yet")),
        }
        a.patch_frame(frame, 32);
        let sites = self.finish_steps(&mut a, steps, arg);
        a.finish();
        let unwind = self
            .unwinding()
            .then(|| unwind::call_sites(&a, &sites, a.len()));
        let (code, relocs) = a.parts();
        Ok(func::CompiledFn {
            symbol,
            code,
            relocs,
            global: false,
            unwind,
            saved: (0, 0),
        })
    }

    pub fn eval_const(&self, c: Const) -> Result<u128, String> {
        if c.ty() == Ty::USIZE {
            return self
                .lcx
                .eval_len(c)
                .map(u128::from)
                .ok_or_else(|| "a usize constant urc can't evaluate yet".to_string());
        }
        match c.kind() {
            ConstKind::Value(v) => Ok(v),
            ConstKind::Unevaluated { body, args, .. } => {
                let body = hir::BodyId(body);
                let r = self.eval_const_body(body, c.ty(), args);
                r.try_to_bits().ok_or_else(|| {
                    let owner = self.tcx.def_path(self.tcx.hir.body(body).owner);
                    format!(
                        "could not evaluate constant `{owner}` with arguments {:?}",
                        args.as_slice(),
                    )
                })
            }
            _ => Err("a generic constant without arguments".into()),
        }
    }

    /// Target field offsets shared by native emission and const interpretation.
    pub(crate) fn offset_of(
        &self,
        container: Ty,
        steps: &[(u32, u32, Ty)],
        args: Args,
    ) -> Result<u64, String> {
        let mono = |ty| urc_mir::monomorphize(self.tcx, args, ty);
        let layout = |ty| {
            self.lcx
                .layout_of(mono(ty))
                .map_err(|e| format!("offset_of layout: {e:?}"))
        };
        let mut current = layout(container)?;
        let mut offset = 0u64;
        for &(variant, field, ty) in steps {
            let fields = match &current.variants {
                urc_mir::layout::Variants::Multiple { variants, .. } => variants
                    .get(variant as usize)
                    .ok_or("offset_of variant out of range")?,
                _ => &current,
            };
            offset = offset
                .checked_add(fields.field_offset(field as usize))
                .ok_or("offset_of overflow")?;
            current = layout(ty)?;
        }
        Ok(offset)
    }

    fn eval_const_body(&self, body: hir::BodyId, ty: Ty, args: Args) -> Const {
        self.tcx.eval_const_body_with_layout(body, ty, args, &|ty| {
            self.lcx
                .layout_of(ty)
                .ok()
                .map(|layout| (layout.size as u128, layout.align as u128))
        })
    }

    pub fn eval_const_item(&self, def: DefId, args: Args, ty: Ty) -> Result<u128, String> {
        if self.tcx.hir.name(def).as_str() == "ZERO"
            && self
                .tcx
                .def_path(def)
                .starts_with("core::core_arch::simd::")
            && let TyKind::Adt(vector, vector_args) = *ty.kind()
            && self.tcx.def_path(vector) == "core::core_arch::simd::Simd"
            && matches!(
                vector_args.ty(0).kind(),
                TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
            )
            && self.lcx.layout_of(ty).is_ok_and(|layout| layout.size <= 16)
        {
            return Ok(0);
        }
        if self.tcx.hir.name(def).as_str() == "ZERO"
            && self
                .tcx
                .def_path(def)
                .starts_with("core::num::niche_types::")
            && let Some(imp) = self.tcx.assoc_container(def)
            && matches!(self.tcx.hir.def_kind(imp), hir::DefKind::Impl { .. })
            && self
                .tcx
                .def_path(match *self.tcx.type_of(imp).subst(args).kind() {
                    TyKind::Adt(d, _) => d,
                    _ => return Err("niche ZERO on a non-ADT".into()),
                })
                == "core::num::niche_types::Nanoseconds"
        {
            return Ok(0);
        }
        if self.tcx.hir.name(def).as_str() == "MIN_POSITIVE"
            && matches!(self.tcx.def_path(def).as_str(),path if path.starts_with("core::f32::")||path.starts_with("core::f64::"))
            && let Some(imp) = self.tcx.assoc_container(def)
            && matches!(self.tcx.hir.def_kind(imp), hir::DefKind::Impl { .. })
        {
            return match self.tcx.type_of(imp).subst(args).kind() {
                TyKind::Float(hir::FloatTy::F32) => Ok(f32::MIN_POSITIVE.to_bits() as u128),
                TyKind::Float(hir::FloatTy::F64) => Ok(f64::MIN_POSITIVE.to_bits() as u128),
                _ => Err("MIN_POSITIVE on a non-float impl".into()),
            };
        }
        if self.tcx.hir.name(def).as_str() == "BITS"
            && self.tcx.def_path(def).starts_with("core::num::")
            && let Some(imp) = self.tcx.assoc_container(def)
            && matches!(self.tcx.hir.def_kind(imp), hir::DefKind::Impl { .. })
        {
            let owner = self.tcx.type_of(imp).subst(args);
            if owner.is_integral() {
                return Ok(urc_ty::consteval::int_bits(owner, self.tcx.pointer_width) as u128);
            }
        }
        for (lang, align) in [("mem_size_const", false), ("mem_align_const", true)] {
            if self.tcx.lang_item(lang) == Some(def) {
                let l = self
                    .lcx
                    .layout_of(args.ty(0))
                    .map_err(|e| format!("constant layout: {e:?}"))?;
                return Ok(if align { l.align } else { l.size } as u128);
            }
        }
        if matches!(
            self.tcx.hir.name(def).as_str(),
            "IS_ZST" | "MAX_SLICE_LEN" | "LAYOUT" | "ALIGNMENT"
        ) && let Some(container) = self
            .tcx
            .lang_item("mem_size_const")
            .and_then(|d| self.tcx.assoc_container(d))
            && self.tcx.assoc_container(def) == Some(container)
        {
            let l = self
                .lcx
                .layout_of(args.ty(0))
                .map_err(|e| format!("constant layout: {e:?}"))?;
            if self.tcx.hir.name(def).as_str() == "LAYOUT" {
                let TyKind::Adt(layout_def, _) = *ty.kind() else {
                    return Err("layout constant without a Layout type".into());
                };
                if self.tcx.lang_item("alloc_layout") != Some(layout_def) {
                    return Err("layout constant without the alloc_layout lang item".into());
                }
                let layout = self
                    .lcx
                    .layout_of(ty)
                    .map_err(|e| format!("constant layout: {e:?}"))?;
                if layout.size > 16 {
                    return Err("Layout constant larger than 128 bits".into());
                }
                let fields = &self.tcx.adt_def(layout_def).variants[0].fields;
                let mut bits = 0u128;
                for (index, field) in fields.iter().enumerate() {
                    let value = match field.name.as_str() {
                        "size" => l.size,
                        "align" => l.align,
                        _ => return Err("unknown Layout constant field".into()),
                    };
                    bits |= (value as u128) << (layout.field_offset(index) * 8);
                }
                return Ok(bits);
            }
            if self.tcx.hir.name(def).as_str() == "ALIGNMENT" {
                let TyKind::Adt(alignment, _) = *ty.kind() else {
                    return Err("alignment constant without an Alignment type".into());
                };
                if self.tcx.def_path(alignment) != "core::mem::alignment::Alignment" {
                    return Err("alignment constant without core Alignment type".into());
                }
                return Ok(l.align as u128);
            }
            return Ok(if self.tcx.hir.name(def).as_str() == "IS_ZST" {
                (l.size == 0) as u128
            } else if l.size == 0 {
                (1u128 << self.tcx.pointer_width) - 1
            } else {
                ((1u128 << (self.tcx.pointer_width - 1)) - 1) / (l.size as u128)
            });
        }
        let item = self
            .tcx
            .hir
            .get_item(def)
            .ok_or("constant without a definition")?;
        let hir::ItemKind::Const { body: Some(b), .. } = &item.kind else {
            return Err(format!(
                "the constant `{}` has no value",
                self.tcx.def_path(def)
            ));
        };
        let c = self.eval_const_body(*b, ty, args);
        c.try_to_bits().ok_or_else(|| {
            format!(
                "urc can't evaluate the constant `{}` yet",
                self.tcx.def_path(def)
            )
        })
    }

    /// Does dropping a value of this type run code?
    pub fn needs_drop(&self, t: Ty) -> bool {
        self.lcx.needs_drop(t)
    }

    /// Whether memory that `mem::uninitialized` filled with ones is accepted as a value: as in
    /// rustc, not everything that is invalid is found.
    pub fn uninit_valid(&self, ty: Ty) -> Result<bool, String> {
        use urc_mir::layout::Abi as LayoutAbi;
        let layout = |ty| (self.lcx.layout_of(ty)).map_err(|e| format!("validity: {e:?}"));
        let pointer = self.tcx.pointer_width as u64 / 8;
        let holds_ones = |s: urc_mir::layout::Scalar| {
            let ones = u128::from_ne_bytes([1; 16]) >> (128 - 8 * s.prim.size(pointer));
            if s.start <= s.end {
                (s.start..=s.end).contains(&ones)
            } else {
                ones >= s.start || ones <= s.end
            }
        };
        let own = layout(ty)?;
        let fits = match own.abi {
            LayoutAbi::Uninhabited => false,
            LayoutAbi::Scalar(s) => holds_ones(s),
            LayoutAbi::ScalarPair(a, b) => holds_ones(a) && holds_ones(b),
            _ => true,
        };
        let fields: Vec<Ty> = match *ty.kind() {
            _ if !fits => return Ok(false),
            // Such an address is that of nothing larger than a byte.
            TyKind::Ref(to, _) => {
                return Ok(match *to.kind() {
                    TyKind::Str => true,
                    TyKind::Slice(element) => layout(element)?.align == 1,
                    TyKind::Dynamic(_) => false,
                    _ => layout(to)?.size == 0 && layout(to)?.align == 1,
                });
            }
            TyKind::Adt(def, args) if self.tcx.adt_def(def).is_struct() => {
                let adt = self.tcx.adt_def(def);
                let fields = adt.non_enum_variant().fields.iter();
                fields
                    .map(|field| urc_mir::normalize_erasing(self.tcx, field.ty.subst(args)))
                    .collect()
            }
            TyKind::Tuple(fields) => fields.as_slice().to_vec(),
            TyKind::Array(element, len) if self.eval_const(len)? != 0 => vec![element],
            _ => Vec::new(),
        };
        for field in fields {
            if !self.uninit_valid(field)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether the all-zero representation is valid, including fields that
    /// don't determine an aggregate's ABI (for example a reference in a struct).
    pub fn zero_valid(&self, ty: Ty) -> Result<bool, String> {
        use urc_mir::layout::{Abi as LayoutAbi, TagEncoding, Variants};
        let layout = self
            .lcx
            .layout_of(ty)
            .map_err(|e| format!("zero validity: {e:?}"))?;
        if matches!(layout.abi, LayoutAbi::Uninhabited) {
            return Ok(false);
        }
        if let TyKind::Adt(def, args) = *ty.kind() {
            let adt = self.tcx.adt_def(def);
            // Unions have no active field whose validity must be checked.
            if adt.is_union() {
                return Ok(true);
            }
            if adt.is_enum() {
                let variant = match &layout.variants {
                    Variants::Single { index } => *index as usize,
                    Variants::Multiple {
                        encoding: TagEncoding::Direct,
                        ..
                    } => {
                        let Some(index) = self.lcx.discriminants(&adt).iter().position(|&d| d == 0)
                        else {
                            return Ok(false);
                        };
                        index
                    }
                    Variants::Multiple {
                        tag,
                        encoding:
                            TagEncoding::Niche {
                                untagged,
                                variants_start,
                                variants_end,
                                niche_start,
                            },
                        ..
                    } => {
                        let bits = tag.prim.size(self.tcx.pointer_width as u64 / 8) * 8;
                        let mask = if bits == 128 {
                            u128::MAX
                        } else {
                            (1u128 << bits) - 1
                        };
                        let offset = 0u128.wrapping_sub(*niche_start) & mask;
                        if offset <= (*variants_end - *variants_start) as u128 {
                            (*variants_start as u128 + offset) as usize
                        } else {
                            *untagged as usize
                        }
                    }
                };
                for field in &adt.variants[variant].fields {
                    if !self
                        .zero_valid(urc_mir::normalize_erasing(self.tcx, field.ty.subst(args)))?
                    {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
        }
        let scalar_valid = |s: urc_mir::layout::Scalar| s.start == 0 || s.start > s.end;
        match layout.abi {
            LayoutAbi::Scalar(s) if !scalar_valid(s) => return Ok(false),
            LayoutAbi::ScalarPair(a, b) if !scalar_valid(a) || !scalar_valid(b) => {
                return Ok(false);
            }
            _ => {}
        }
        let fields: Vec<Ty> = match *ty.kind() {
            TyKind::Adt(def, args) => self
                .tcx
                .adt_def(def)
                .non_enum_variant()
                .fields
                .iter()
                .map(|field| urc_mir::normalize_erasing(self.tcx, field.ty.subst(args)))
                .collect(),
            TyKind::Tuple(fields) => fields.as_slice().to_vec(),
            TyKind::Array(element, len) => {
                return if self.eval_const(len)? == 0 {
                    Ok(true)
                } else {
                    self.zero_valid(element)
                };
            }
            TyKind::Closure(_, args) => urc_ty::traits::closure_upvars_from_args(args)
                .ok_or("zero validity of a closure without capture types")?,
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::RawPtr(..)
            | TyKind::Ref(..)
            | TyKind::FnDef(..)
            | TyKind::FnPtr(_)
            | TyKind::Pat(..) => return Ok(true),
            _ => return Err(format!("zero validity of `{ty}` isn't supported yet")),
        };
        for field in fields {
            if !self.zero_valid(field)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// The result of code generation: an object file's bytes.
pub struct CodegenOutput {
    pub object: Vec<u8>,
    /// Inline assembly, for the system assembler to make a second object of.
    pub assembly: Option<String>,
    pub errors: Vec<String>,
}

fn instance_path(tcx: &TyCtxt<'_>, inst: Instance) -> String {
    match inst.kind {
        InstanceKind::Item(def) => tcx.def_path(def),
        InstanceKind::Closure(closure) => {
            format!("a closure in {}", tcx.def_path(closure.owner))
        }
        _ => format!("{inst:?}"),
    }
}

fn codegen_failure(
    cx: &CodegenCx<'_, '_>,
    errors: Vec<Option<(Instance, String)>>,
) -> CodegenOutput {
    // Those are why, and say more.
    let mut failed = std::mem::take(&mut *cx.failures.lock().unwrap());
    failed.sort_by_key(|failed| (failed.span.lo, failed.of.clone()));
    let mut seen = FxHashSet::default();
    for failed in &failed {
        if seen.insert((failed.span, failed.of.clone())) {
            let label = format!("evaluation of `{}` failed here", failed.of);
            let error = urc_span::Diag::error(failed.message.clone()).code("E0080");
            cx.tcx.emit(error.span(failed.span, label));
        }
    }
    let errors = errors.into_iter().filter(|_| failed.is_empty());
    let mut errors: Vec<_> = errors
        .flatten()
        .map(|(inst, message)| {
            let name = instance_path(cx.tcx, inst);
            format!("{name}: {message}")
        })
        .collect();
    errors.sort();
    errors.dedup();
    CodegenOutput {
        object: Vec::new(),
        assembly: None,
        errors,
    }
}

enum Failure {
    Functions(Vec<Option<(Instance, String)>>),
    Other(String),
}

/// How many functions deep an instantiation goes before it counts as endless, if the types get
/// ever deeper as well.
const RECURSION_LIMIT: u32 = 128;
/// How many types the arguments of an instance can consist of.
const TYPE_LIMIT: u32 = 1 << 22;

/// Demand-driven emission: compiles what is requested, then what that requests, until
/// nothing is missing.
struct Emission<'c, 'a, 'h> {
    cx: &'c CodegenCx<'a, 'h>,
    compiled: Vec<func::CompiledFn>,
    static_images: FxHashMap<DefId, constant::Image>,
    done: FxHashSet<Instance>,
    statics_done: FxHashSet<DefId>,
    /// What the program needs of what was compiled ahead, in the order it was found.
    reached: Vec<u32>,
    reached_set: FxHashSet<u32>,
    /// The constant allocations that something refers to. Const execution takes the addresses
    /// of temporary locals: the others aren't part of the program.
    constants: FxHashSet<usize>,
    /// How many of `compiled` and of the new vtables have been searched for references.
    searched: (usize, usize),
    /// The functions that couldn't be compiled, and why.
    failed: Vec<Option<(Instance, String)>>,
}

impl<'c, 'a, 'h> Emission<'c, 'a, 'h> {
    fn new(cx: &'c CodegenCx<'a, 'h>) -> Self {
        Emission {
            cx,
            compiled: Vec::new(),
            static_images: FxHashMap::default(),
            done: FxHashSet::default(),
            statics_done: FxHashSet::default(),
            reached: Vec::new(),
            reached_set: FxHashSet::default(),
            constants: FxHashSet::default(),
            searched: (0, 0),
            failed: Vec::new(),
        }
    }

    fn request(&self, instances: impl IntoIterator<Item = Instance>) {
        self.cx.requested.lock().unwrap().extend(instances);
    }

    /// The function and, if it has one, its wrapper for callers that don't pass a location.
    fn compile(&self, inst: Instance) -> Result<Vec<func::CompiledFn>, Option<String>> {
        let cx = self.cx;
        let body = cx.mcx.instance_mir(inst);
        if cx.tcx.dcx.has_errors() {
            return Err(None);
        }
        let function = func::FnGen::new(cx, inst, body.ok_or("no body".to_string())?);
        let Some((asm, operands)) = function.naked_asm() else {
            let body = cx.final_body(inst);
            if cx.tcx.dcx.has_errors() {
                return Err(None);
            }
            let (body, wrapper) = func::FnGen::new(cx, inst, body?).compile()?;
            return Ok(std::iter::once(body).chain(wrapper).collect());
        };
        let symbol = cx.symbol_for(inst);
        function.emit_naked(&asm, &operands, symbol, cx.is_exported(inst))?;
        Ok(Vec::new())
    }

    fn compile_all(&mut self, list: &[Instance]) -> Result<(), Failure> {
        use rayon::prelude::*;
        use std::sync::atomic::{AtomicUsize, Ordering};
        // Enough errors to see what is wrong; compiling on is of no use then.
        let failed = AtomicUsize::new(0);
        let compile = |&inst: &Instance| {
            if self.cx.tcx.dcx.has_errors() || failed.load(Ordering::Relaxed) >= 20 {
                return Err(None);
            }
            self.compile(inst).map_err(|error| {
                failed.fetch_add(1, Ordering::Relaxed);
                error.map(|error| (inst, error))
            })
        };
        let results: Vec<_> = workers::wide(list.len(), || list.par_iter().map(compile).collect());
        if results.iter().any(Result::is_err) {
            let errors = results.iter().filter_map(|result| result.as_ref().err());
            self.failed.extend(errors.cloned());
            // Constants that can't be computed don't keep others from being found.
            let is_bad = |failed: &Option<_>| failed.is_none();
            let known = self.cx.failures.lock().unwrap().len();
            if known == 0 || known >= 20 || self.failed.iter().any(is_bad) {
                return Err(Failure::Functions(std::mem::take(&mut self.failed)));
            }
        }
        self.compiled
            .extend(results.into_iter().flatten().flatten());
        Ok(())
    }

    fn requested_functions(&mut self) -> Vec<Instance> {
        let mut requested = std::mem::take(&mut *self.cx.requested.lock().unwrap());
        requested.retain(|&inst| self.done.insert(inst) && self.cx.mcx.has_body(inst));
        requested
    }

    fn requested_statics(&mut self) -> Vec<DefId> {
        let queue = std::mem::take(&mut self.cx.requested_statics.lock().unwrap().queue);
        let mut statics: Vec<_> = queue.into_iter().collect();
        statics.retain(|&def| self.statics_done.insert(def));
        statics.sort_unstable();
        statics
    }

    /// The initial value of a static, unless it is defined elsewhere.
    fn static_image(&self, def: DefId) -> Result<Option<constant::Image>, String> {
        match self.cx.tcx.hir.get_item(def).map(|item| &item.kind) {
            Some(hir::ItemKind::Static { foreign: true, .. }) => Ok(None),
            Some(hir::ItemKind::Static {
                body: Some(body), ..
            }) => {
                let ty = self.cx.tcx.type_of(def);
                let image = self.cx.const_body_image(*body, ty, Args::EMPTY);
                image.map(Some)
            }
            _ => Err("static has no initializer".into()),
        }
    }

    fn run(&mut self) -> Result<(), Failure> {
        use rayon::prelude::*;
        let cx = self.cx;
        let limit = cx.tcx.hir.recursion_limit.max(RECURSION_LIMIT);
        for round in 0.. {
            let statics = self.requested_statics();
            let mut requested = self.requested_functions();
            let endless = requested.iter().filter(|inst| {
                let extent = inst.args.extent();
                extent.size > TYPE_LIMIT || round > limit && extent.depth > limit
            });
            if let Some(path) = endless.map(|&inst| instance_path(cx.tcx, inst)).min() {
                return Err(Failure::Other(format!(
                    "reached the recursion limit while instantiating `{path}`"
                )));
            }
            let glues = std::mem::take(&mut cx.drop_glues.lock().unwrap().new);
            if statics.is_empty() && requested.is_empty() && glues.is_empty() {
                break;
            }
            let mut new = Vec::new();
            for def in statics {
                if !cx.prebuilt.is_empty()
                    && let Some(node) = cx.prebuilt.find(cx.static_symbol(def))
                    && matches!(cx.prebuilt.nodes[node as usize].kind, NodeKind::Static(..))
                {
                    self.reach(node);
                } else {
                    new.push(def);
                }
            }
            let image = |&def: &DefId| self.static_image(def);
            let images: Vec<_> = workers::wide(new.len(), || new.par_iter().map(image).collect());
            for (def, image) in new.into_iter().zip(images) {
                match image {
                    Ok(Some(image)) => {
                        self.search_image(&image);
                        self.static_images.insert(def, image);
                    }
                    Ok(None) => {}
                    Err(error) => {
                        let path = cx.tcx.def_path(def);
                        return Err(Failure::Other(format!("static `{path}`: {error}")));
                    }
                }
            }
            if !cx.prebuilt.is_empty() {
                requested.retain(|&inst| {
                    let node = cx.prebuilt.function(cx.symbol_for(inst));
                    node.inspect(|&node| self.reach(node)).is_none()
                });
            }
            self.compile_all(&requested)?;
            let mut new = Vec::new();
            for (glue, name) in glues {
                match cx.prebuilt.function(name) {
                    Some(node) => self.reach(node),
                    None => new.push((glue, name)),
                }
            }
            let compile = |&((ty, shallow), name): &_| cx.compile_drop_glue(ty, shallow, name);
            let glues: Vec<_> = workers::wide(new.len(), || new.par_iter().map(compile).collect());
            for glue in glues {
                self.compiled.push(glue.map_err(Failure::Other)?);
            }
            self.search();
        }
        if !self.failed.is_empty() {
            return Err(Failure::Functions(std::mem::take(&mut self.failed)));
        }
        if cx.catches.load(std::sync::atomic::Ordering::Relaxed)
            && cx.prebuilt.find(unwind::CATCH.into()).is_none()
        {
            self.compiled.push(cx.compile_catch());
        }
        Ok(())
    }

    /// Finds what the new functions and vtables refer to.
    fn search(&mut self) {
        let compiled = std::mem::take(&mut self.compiled);
        for function in &compiled[self.searched.0..] {
            for reloc in &function.relocs {
                self.search_symbol(reloc.symbol);
            }
        }
        self.searched.0 = compiled.len();
        self.compiled = compiled;
        if self.cx.prebuilt.is_empty() {
            return;
        }
        let tables = &self.cx.vtables;
        let symbols: Vec<Name> = tables.lock().unwrap().new[self.searched.1..]
            .iter()
            .inspect(|_| self.searched.1 += 1)
            .flat_map(|table| table.references())
            .collect();
        for symbol in symbols {
            self.search_symbol(symbol);
        }
    }

    fn search_image(&mut self, image: &constant::Image) {
        for reloc in &image.relocs {
            self.search_symbol(reloc.symbol);
        }
    }

    fn search_symbol(&mut self, symbol: Name) {
        let index = self.cx.constants.lock().unwrap().index_of(symbol);
        if let Some(index) = index {
            self.search_constant(index);
        } else if let Some(node) = self.cx.prebuilt.find(symbol) {
            self.reach(node);
        }
    }

    fn search_constant(&mut self, index: usize) {
        if self.constants.insert(index) {
            let relocs = {
                let pool = self.cx.constants.lock().unwrap();
                pool.entries[index].1.relocs.clone()
            };
            for reloc in relocs {
                self.search_symbol(reloc.symbol);
            }
        }
    }

    fn reach(&mut self, node: u32) {
        let cx = self.cx;
        let mut work = vec![node];
        while let Some(node) = work.pop() {
            if !self.reached_set.insert(node) {
                continue;
            }
            self.reached.push(node);
            work.extend_from_slice(cx.prebuilt.edges(node));
            match &cx.prebuilt.nodes[node as usize].kind {
                NodeKind::Constant(index) => {
                    self.constants.insert(*index);
                }
                // A crate can refer to what another one exports without depending on it. This
                // one may have something else of that name.
                NodeKind::Missing(Instance {
                    kind: InstanceKind::Item(def),
                    ..
                })
                | NodeKind::MissingStatic(def)
                    if !cx.mcx.in_crate(*def) => {}
                NodeKind::Missing(inst) => {
                    let inst = match inst.kind {
                        InstanceKind::AllocatorShim { function, .. } => {
                            cx.resolve(function, inst.args).unwrap_or(*inst)
                        }
                        _ => *inst,
                    };
                    cx.request(inst);
                }
                NodeKind::MissingStatic(def) => cx.requested_statics.lock().unwrap().push(*def),
                NodeKind::MissingGlue(ty, shallow, name) => {
                    let glue = ((*ty, *shallow), *name);
                    cx.drop_glues.lock().unwrap().new.push(glue);
                }
                _ => {}
            }
        }
    }
}

/// Compiles the program from its roots. There is no eager transitive MIR collection barrier,
/// and a function removed by hyprlift creates no requests.
pub fn codegen(
    cx: &CodegenCx<'_, '_>,
    instances: &[Instance],
    statics: &[DefId],
    c_main: Option<Instance>,
) -> CodegenOutput {
    let runtime_start = c_main.and_then(|main| {
        let InstanceKind::Item(def) = main.kind else {
            return None;
        };
        let result = cx.tcx.fn_sig(def).subst(main.args).output();
        let def = cx
            .hook("std::rt::__urc_run_main")
            .or_else(|| cx.tcx.lang_item("start"))?;
        let start = Instance::item(def, Args::from_tys(&[result]));
        cx.request(start);
        Some(start)
    });
    if runtime_start.is_some()
        && let Some(Instance {
            kind: InstanceKind::Item(def),
            args,
        }) = c_main
    {
        let signature = cx.tcx.fn_sig(def).subst(args);
        if !signature.inputs().is_empty()
            || signature.unsafe_
            || signature.c_variadic
            || signature.abi != Abi::Rust
            || !cx.tcx.all_params(def).is_empty()
        {
            return CodegenOutput { object: Vec::new(), assembly: None, errors: vec![
                "invalid `main` signature: expected a safe, non-generic Rust function without arguments".into()
            ] };
        }
    }
    let mut emission = Emission::new(cx);
    emission.request(instances.iter().copied());
    if let Err(error) = inline_asm::global_asm(cx) {
        return codegen_failure(cx, vec![Some((instances[0], error))]);
    }
    cx.requested_statics.lock().unwrap().queue.extend(statics);
    if let Err(errors) = emission.run() {
        return match errors {
            Failure::Functions(errors) => codegen_failure(cx, errors),
            Failure::Other(error) => CodegenOutput {
                object: Vec::new(),
                assembly: None,
                errors: vec![error],
            },
        };
    }
    let Emission {
        mut compiled,
        static_images,
        reached,
        constants: live,
        done,
        ..
    } = emission;
    // Small images keep one-instruction calls. Large arm64 images can place
    // callees or import stubs beyond BL's range, so extend their calls before
    // function concatenation; all symbol/relocation offsets then follow the
    // ordinary object assembly path. Leave headroom for linker-created data.
    let prebuilt_functions = || reached.iter().filter_map(|&node| cx.prebuilt.code(node));
    let prebuilt_code: usize = prebuilt_functions().map(|f| f.code.len() + 15).sum();
    let extended_calls = cx.target.arch == Arch::Aarch64
        && compiled
            .iter()
            .map(|function| function.code.len() + 15)
            .sum::<usize>()
            + prebuilt_code
            >= 64 * 1024 * 1024;
    // Assembly isn't kept, and which functions have some isn't known.
    let keep = cx.keep && !extended_calls && cx.assembly.lock().unwrap().len() == 0;
    let mut finished = keep.then(|| prebuilt::Finished::new(cx, &done, &static_images));
    *cx.done.lock().unwrap() = done.into_iter().collect();
    if extended_calls {
        compiled.extend(prebuilt_functions().map(|function| function.to_owned()));
        // C runtime objects follow this object's text at link time. Keep the
        // explicitly exported Rust runtime entry points beside that boundary,
        // so their C callers do not branch across the entire Rust image.
        compiled.sort_by_key(|function| function.global);
        use rayon::prelude::*;
        let failed = workers::wide(compiled.len(), || {
            compiled.par_iter_mut().find_map_first(|function| {
                aarch64::extend_call_range(&mut function.code, &mut function.relocs)
                    .err()
                    .map(|error| format!("{}: {error}", function.symbol))
            })
        });
        if let Some(error) = failed {
            return CodegenOutput {
                object: Vec::new(),
                assembly: None,
                errors: vec![error],
            };
        }
    }
    let mut obj = Object {
        text_align: 16,
        data_align: 16,
        rodata_align: 16,
        ..Object::default()
    };
    let errors = Vec::new();
    let mut defined: FxHashSet<Name> = FxHashSet::default();
    let mut text_relocs: Vec<Reloc> = Vec::new();
    let mut add_fn = |obj: &mut Object, f: func::FnView<'_>, text_relocs: &mut Vec<Reloc>| {
        while obj.text.len() % 16 != 0 {
            obj.text.push(0xCC);
        }
        let off = obj.text.len() as u64;
        obj.text.extend_from_slice(f.code);
        if let Some(sites) = f.unwind {
            let data = (!sites.is_empty()).then(|| {
                while !obj.language_data.len().is_multiple_of(4) {
                    obj.language_data.push(0);
                }
                let at = obj.language_data.len() as u64;
                unwind::language_data(sites, &mut obj.language_data);
                at
            });
            obj.frames.push(elf::Frame {
                offset: off,
                size: f.code.len() as u64,
                data,
                saved: f.saved,
            });
        }
        for r in f.relocs {
            let mut r = r.clone();
            r.offset += off;
            text_relocs.push(r);
        }
        defined.insert(f.symbol);
        obj.symbols.push(Symbol {
            name: f.symbol,
            section: Section::Text,
            offset: off,
            size: f.code.len() as u64,
            global: f.global,
            kind: SymKind::Func,
        });
    };
    for function in &compiled {
        add_fn(&mut obj, function.view(), &mut text_relocs);
    }
    if !extended_calls {
        for function in prebuilt_functions() {
            add_fn(&mut obj, function, &mut text_relocs);
        }
    }
    // `main` for C runtimes, calling the Rust `main`.
    if let Some(main) = c_main {
        let target = cx.symbol_for(main);
        let mut a = machine::Asm::new(cx.target.arch);
        use x86_64::asm::Reg;
        let frame = a.prologue();
        a.patch_frame(frame, 0);
        if let Some(initializer) = cx.hook("std::env::__urc_init_args") {
            // argc/argv are already in the platform's C argument registers;
            // the entry prologue leaves them intact on both supported ISAs.
            a.call_sym(cx.symbol_for(Instance::item(initializer, Args::EMPTY)));
        }
        if let Some(start) = runtime_start {
            // Let typed Rust MIR call main with its real return ABI, report
            // Termination and perform runtime cleanup. Large aggregate main
            // results cannot be called as if they returned unit.
            let argument = if cx.target.arch == Arch::Aarch64 {
                Reg::Rax
            } else {
                Reg::Rdi
            };
            if let InstanceKind::Item(def) = start.kind
                && cx.tcx.lang_item("start") == Some(def)
            {
                // lang_start(main, argc, argv, sigpipe). Move the incoming C
                // arguments right before placing the function pointer in arg0.
                if cx.target.arch == Arch::Aarch64 {
                    a.mov_rr(machine::Size::B64, Reg::Rdi, Reg::Rdx);
                    a.sx_rr(machine::Size::B32, Reg::Rdx, Reg::Rax);
                    a.mov_ri(Reg::Rsi, 0);
                } else {
                    a.mov_rr(machine::Size::B64, Reg::Rdx, Reg::Rsi);
                    a.sx_rr(machine::Size::B32, Reg::Rsi, Reg::Rdi);
                    a.mov_ri(Reg::Rcx, 0);
                }
            }
            a.lea_rip(argument, target, 0);
            a.call_sym(cx.symbol_for(start));
        } else {
            a.call_sym(target);
            a.mov_ri(Reg::Rax, 0);
        }
        a.epilogue();
        a.finish();
        let (mut code, mut relocs) = a.parts();
        if extended_calls {
            if let Err(error) = aarch64::extend_call_range(&mut code, &mut relocs) {
                return CodegenOutput {
                    object: Vec::new(),
                    assembly: None,
                    errors: vec![error],
                };
            }
        }
        add_fn(
            &mut obj,
            func::CompiledFn {
                symbol: "main".into(),
                code,
                relocs,
                global: true,
                unwind: cx.unwinding().then(Vec::new),
                saved: (0, 0),
            }
            .view(),
            &mut text_relocs,
        );
    }
    // Initializers are evaluated before the instance fixed point: a relocation
    // can be the only reference keeping a function or another static alive.
    let mut static_images: Vec<_> = static_images.into_iter().collect();
    static_images.sort_by_key(|(def, _)| *def);
    let prebuilt_nodes = || {
        let nodes = reached.iter();
        nodes.map(|&node| &cx.prebuilt.nodes[node as usize].kind)
    };
    let prebuilt_statics = prebuilt_nodes().filter_map(|kind| match kind {
        NodeKind::Static(def, image) => Some((*def, image.clone())),
        _ => None,
    });
    for (def, value) in static_images.into_iter().chain(prebuilt_statics) {
        let name = cx.static_symbol(def);
        if defined.contains(&name) {
            continue;
        }
        if cx.is_thread_local(def) {
            value.emit_thread_local(name, &mut obj, &mut defined, cx.target.os == "macos");
        } else {
            value.emit(name, &mut obj, &mut defined);
        }
    }
    let mut pool = cx.constants.lock().unwrap();
    let mut live: Vec<_> = live.into_iter().collect();
    live.sort_unstable();
    for index in live {
        let (name, value) = &mut pool.entries[index];
        let (name, value) = (*name, value.clone());
        std::sync::Arc::unwrap_or_clone(value).emit(name, &mut obj, &mut defined);
    }
    drop(pool);
    let mut rodata = std::mem::take(&mut *cx.rodata.lock().unwrap());
    if let Some(finished) = &mut finished {
        finished.rodata = Rodata {
            names: std::mem::take(&mut rodata.names),
            bytes: rodata.bytes.clone(),
            new: rodata.new.clone(),
            indices: FxHashMap::default(),
        };
    }
    let mut tables = std::mem::take(&mut cx.vtables.lock().unwrap().new);
    tables.sort_unstable_by(|a, b| a.name.cmp(&b.name));
    for table in &tables {
        table.emit(&mut obj, &mut defined);
    }
    for kind in prebuilt_nodes() {
        match kind {
            NodeKind::Rodata(name, bytes) => rodata.add(*name, cx.prebuilt.rodata(*bytes)),
            NodeKind::VTable(table) => table.emit(&mut obj, &mut defined),
            _ => {}
        }
    }
    obj.rodata = rodata.bytes;
    for (name, offset, size) in rodata.new {
        defined.insert(name);
        obj.symbols.push(Symbol {
            name,
            section: Section::Rodata,
            offset,
            size,
            global: false,
            kind: SymKind::Object,
        });
    }
    if let Some(mut finished) = finished {
        finished.functions = compiled;
        finished.vtables = tables;
        *cx.finished.lock().unwrap() = Some(finished);
    }
    if obj.frames.iter().any(|frame| frame.data.is_some()) {
        obj.personality = cx.personality();
    }
    let assembly = cx.assembly.lock().unwrap();
    for symbol in &mut obj.symbols {
        symbol.global |= assembly.referenced.contains(&symbol.name);
    }
    // Everything referenced but not defined here: undefined (the linker finds it).
    let mut undefined: Vec<Name> = text_relocs
        .iter()
        .map(|r| r.symbol)
        .chain(obj.relocs.iter().map(|(_, r)| r.symbol))
        .chain(obj.personality)
        .filter(|s| !defined.contains(s))
        .collect();
    undefined.sort_unstable_by_key(|name| name.as_str());
    undefined.dedup();
    for s in undefined {
        obj.symbols.push(Symbol {
            name: s,
            section: Section::Undef,
            offset: 0,
            size: 0,
            global: true,
            kind: SymKind::NoType,
        });
    }
    obj.relocs
        .extend(text_relocs.into_iter().map(|r| (Section::Text, r)));
    let _ = RelocKind::Abs64;
    CodegenOutput {
        object: if cx.target.os == "macos" {
            macho::write(&obj, cx.target.arch)
        } else {
            obj.write()
        },
        assembly: assembly.finish(cx.target),
        errors,
    }
}

pub fn supports_target(target: &Target) -> bool {
    matches!(
        (target.arch, target.os.as_str()),
        (Arch::X86_64, "linux" | "macos") | (Arch::Aarch64, "macos")
    )
}
