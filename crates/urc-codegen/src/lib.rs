//! Code generation: shared MIR emission, native AArch64/x86-64 instructions,
//! Mach-O/ELF objects and target-aware linking.

mod aarch64;
mod constant;
mod dynamic;
pub mod elf;
pub mod func;
mod inline_asm;
mod intrinsics;
pub mod link;
mod machine;
pub mod macho;
mod mangle;
mod type_id;
mod unwind;
pub mod x86_64;

use elf::{Object, Section, SymKind, Symbol};
use std::sync::Mutex;
use urc_hir as hir;
use urc_hir::DefId;
use urc_mir::layout::LayoutCx;
use urc_mir::mono::{Instance, InstanceKind, MonoCtxt};
use urc_span::target::{Arch, Target};
use urc_span::{FxHashMap, FxHashSet};
use urc_ty::{Abi, Args, Const, ConstKind, Ty, TyCtxt, TyKind};
use x86_64::asm::{Reloc, RelocKind};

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

pub struct CodegenCx<'a, 'h> {
    pub target: &'a Target,
    pub tcx: &'a TyCtxt<'h>,
    pub mcx: &'a MonoCtxt<'a, 'h>,
    pub lcx: LayoutCx<'a, 'h>,
    /// Fixed-budget local optimization; no whole-program optimizer is built.
    release: bool,
    panic_abort: bool,
    /// The symbol of the personality function, if panics unwind.
    personality: std::sync::OnceLock<Option<String>>,
    /// Whether something calls the stub that catches panics.
    catches: std::sync::atomic::AtomicBool,
    lift_stats: Mutex<hyprlift::Statistics>,
    rodata: Mutex<(Vec<u8>, FxHashMap<Vec<u8>, String>, Vec<(String, u64, u64)>)>,
    symbols: urc_span::cache::ShardedCache<Instance, String>,
    /// Instances code generation found it needs that collection didn't (panic functions).
    requested: Mutex<Vec<Instance>>,
    requested_statics: Mutex<Vec<DefId>>,
    constants: Mutex<constant::Pool>,
    vtables: Mutex<FxHashMap<(Ty, urc_ty::PredList), VTable>>,
    drop_glues: Mutex<FxHashMap<(Ty, bool), String>>,
    type_ids: type_id::TypeIds,
    pub(crate) assembly: Mutex<inline_asm::Assembly>,
}

struct VTable {
    name: String,
    size: u64,
    align: u64,
    methods: Vec<String>,
    upcasts: Vec<String>,
    drop: Option<String>,
}

/// The calls of drop glue.
struct Steps {
    /// Whether there are several: a panic then waits in `SLOT` until all of them ran.
    exception: bool,
    sites: Vec<unwind::Site>,
}

impl Steps {
    const SLOT: i32 = -24;

    fn call(&mut self, a: &mut machine::Asm, callee: &str) {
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
        CodegenCx {
            target,
            tcx,
            mcx,
            lcx: LayoutCx::with_mono(tcx, mcx),
            release: false,
            panic_abort: false,
            personality: std::sync::OnceLock::new(),
            catches: std::sync::atomic::AtomicBool::new(false),
            lift_stats: Mutex::new(hyprlift::Statistics::default()),
            rodata: Mutex::new((Vec::new(), FxHashMap::default(), Vec::new())),
            symbols: Default::default(),
            requested: Mutex::new(Vec::new()),
            requested_statics: Mutex::new(Vec::new()),
            constants: Mutex::new(constant::Pool::default()),
            vtables: Mutex::new(FxHashMap::default()),
            drop_glues: Mutex::new(FxHashMap::default()),
            type_ids: type_id::TypeIds::default(),
            assembly: Mutex::default(),
        }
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

    pub fn request(&self, inst: Instance) {
        self.requested.lock().unwrap().push(inst);
    }

    pub fn resolve(&self, def: DefId, args: Args) -> Option<Instance> {
        self.mcx.resolve(def, args)
    }

    /// The linker-visible name of an instance.
    pub fn symbol_for(&self, inst: Instance) -> String {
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
    pub fn rodata_symbol(&self, bytes: &[u8]) -> String {
        let mut g = self.rodata.lock().unwrap();
        if let Some(s) = g.1.get(bytes) {
            return s.clone();
        }
        let name = format!(".Lurc.rodata.{}", g.1.len());
        while g.0.len() % 8 != 0 {
            g.0.push(0);
        }
        let off = g.0.len() as u64;
        g.0.extend_from_slice(bytes);
        g.1.insert(bytes.to_vec(), name.clone());
        g.2.push((name.clone(), off, bytes.len() as u64));
        name
    }

    pub fn static_symbol(&self, def: DefId) -> String {
        mangle::static_symbol(self.tcx, def)
    }

    pub(crate) fn is_thread_local(&self, def: DefId) -> bool {
        let item = self.tcx.hir.get_item(def);
        item.is_some_and(|item| item.attrs.thread_local)
    }

    pub fn type_id(&self, ty: Ty) -> Result<u128, String> {
        self.type_ids.get(self, ty)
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

    pub fn vtable_symbol(&self, ty: Ty, object: urc_ty::PredList) -> Result<String, String> {
        if let Some(table) = self.vtables.lock().unwrap().get(&(ty, object)) {
            return Ok(table.name.clone());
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
                    func::tracked_symbol(&symbol)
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
        let name = format!(".Lurc.vtable.{}", tables.len());
        let table = tables.entry((ty, object)).or_insert(VTable {
            name,
            size: layout.size,
            align: layout.align,
            methods,
            upcasts,
            drop,
        });
        Ok(table.name.clone())
    }

    pub fn drop_glue_symbol(&self, ty: Ty) -> String {
        self.drop_glue_symbol_for(ty, false)
    }

    pub(crate) fn drop_glue_symbol_for(&self, ty: Ty, shallow: bool) -> String {
        let mut glues = self.drop_glues.lock().unwrap();
        if let Some(name) = glues.get(&(ty, shallow)) {
            return name.clone();
        }
        let name = format!(".Lurc.drop.{}", glues.len());
        glues.insert((ty, shallow), name.clone());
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
        symbol: String,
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
            |a: &mut Asm, steps: &mut Steps, offset: i32, callee: &str, metadata: bool| {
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
            steps.call(&mut a, &symbol);
        }
        if let Some(inst) = self.explicit_drop(ty)? {
            self.request(inst);
            call_at(&mut a, &mut steps, 0, &self.symbol_for(inst), wide);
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
                                if bytes > 8 {
                                    return Err(
                                        "drop glue for 128-bit enum tags isn't supported yet"
                                            .into(),
                                    );
                                }
                                let mask = u64::MAX >> (64 - bytes * 8);
                                a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, -8));
                                a.load_zx(
                                    Size::from_bytes(bytes),
                                    Reg::Rcx,
                                    mem(Reg::Rcx, *tag_offset as i32),
                                );
                                match encoding {
                                    TagEncoding::Direct => {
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
                                        } else if (*variants_start..=*variants_end)
                                            .contains(&(variant_index as u32))
                                        {
                                            let value = niche_start.wrapping_add(
                                                variant_index as u128 - *variants_start as u128,
                                            );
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
                                    steps.call(&mut a, &field_symbol);
                                    continue;
                                }
                                call_at(
                                    &mut a,
                                    &mut steps,
                                    variant_layout.field_offset(i) as i32,
                                    &field_symbol,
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
                call_at(&mut a, &mut steps, 0, &self.symbol_for(inst), false);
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
                            &field_symbol,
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
                    steps.call(&mut a, &callee);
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

fn codegen_failure(
    cx: &CodegenCx<'_, '_>,
    errors: Vec<Option<(Instance, String)>>,
) -> CodegenOutput {
    let mut errors: Vec<_> = errors
        .into_iter()
        .flatten()
        .map(|(inst, message)| {
            let name = match inst.kind {
                InstanceKind::Item(d) => cx.tcx.def_path(d),
                InstanceKind::Closure(c) => format!("a closure in {}", cx.tcx.def_path(c.owner)),
                _ => format!("{inst:?}"),
            };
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

/// Demand-driven emission. Start with roots, then drain function, static and
/// drop-glue requests made by emitted code. There is no eager transitive MIR
/// collection barrier, and a function removed by hyprlift creates no requests.
pub fn codegen(
    cx: &CodegenCx<'_, '_>,
    instances: &[Instance],
    statics: &[DefId],
    c_main: Option<Instance>,
) -> CodegenOutput {
    use rayon::prelude::*;
    let runtime_start = c_main.and_then(|main| {
        let InstanceKind::Item(def) = main.kind else {
            return None;
        };
        let result = cx.tcx.fn_sig(def).subst(main.args).output();
        let bundled = cx.tcx.hir.items.iter().flatten().find(|item| {
            item.name.as_str() == "__urc_run_main"
                && cx.tcx.def_path(item.def) == "std::rt::__urc_run_main"
        });
        let def = bundled
            .map(|item| item.def)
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
    let compile_all =
        |list: &[Instance]| -> Result<Vec<func::CompiledFn>, Vec<Option<(Instance, String)>>> {
            // Enough errors to see what is wrong; compiling on is of no use then.
            let failed = std::sync::atomic::AtomicUsize::new(0);
            let results: Vec<_> = list
                .par_iter()
                .filter(|i| cx.mcx.has_body(**i))
                .map(|&inst| {
                    if cx.tcx.dcx.has_errors()
                        || failed.load(std::sync::atomic::Ordering::Relaxed) >= 20
                    {
                        return Err(None);
                    }
                    let compiled = match cx.mcx.instance_mir(inst) {
                        _ if cx.tcx.dcx.has_errors() => return Err(None),
                        None => Err("no body".to_string()),
                        Some(body) => {
                            let function = func::FnGen::new(cx, inst, body);
                            match function.naked_asm() {
                                Some((asm, operands)) => function
                                    .emit_naked(
                                        &asm,
                                        &operands,
                                        cx.symbol_for(inst),
                                        cx.is_exported(inst),
                                    )
                                    .map(|()| None),
                                None => function.compile().map(Some),
                            }
                        }
                    };
                    compiled.map_err(|e| {
                        failed.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        Some((inst, e))
                    })
                })
                .collect();
            if results.iter().any(Result::is_err) {
                return Err(results.into_iter().filter_map(Result::err).collect());
            }
            Ok(results
                .into_iter()
                .filter_map(Result::ok)
                .flatten()
                .flat_map(|(body, wrapper)| std::iter::once(body).chain(wrapper))
                .collect())
        };
    // After a backend error, don't compile thousands of unusable functions, drain
    // their late requests, or assemble an object that cannot be linked.
    let mut done = FxHashSet::default();
    let roots: Vec<_> = instances
        .iter()
        .copied()
        .filter(|i| done.insert(*i))
        .collect();
    let mut compiled = match compile_all(&roots) {
        Ok(functions) => functions,
        Err(error) => return codegen_failure(cx, error),
    };
    if let Err(error) = inline_asm::global_asm(cx) {
        return codegen_failure(cx, vec![Some((instances[0], error))]);
    }
    let mut all_statics: FxHashSet<DefId> = statics.iter().copied().collect();
    // Reserve every root before emission so recursion and repeated requests
    // cannot schedule it twice. The same set lives through every frontier.
    let mut glues_done = FxHashSet::default();
    let mut static_images = FxHashMap::default();
    let mut statics_done = FxHashSet::default();
    loop {
        all_statics.extend(std::mem::take(&mut *cx.requested_statics.lock().unwrap()));
        let mut pending_statics: Vec<_> = all_statics
            .iter()
            .copied()
            .filter(|def| !statics_done.contains(def))
            .collect();
        pending_statics.sort();
        let has_statics = !pending_statics.is_empty();
        for def in pending_statics {
            statics_done.insert(def);
            let item = cx.tcx.hir.get_item(def);
            if let Some(hir::Item {
                kind: hir::ItemKind::Static { foreign: true, .. },
                ..
            }) = item
            {
                continue;
            }
            let value = match item.map(|item| &item.kind) {
                Some(hir::ItemKind::Static {
                    body: Some(body), ..
                }) => cx.const_body_image(*body, cx.tcx.type_of(def), Args::EMPTY),
                _ => Err("static has no initializer".into()),
            };
            match value {
                Ok(value) => {
                    static_images.insert(def, value);
                }
                Err(error) => {
                    return CodegenOutput {
                        object: Vec::new(),
                        assembly: None,
                        errors: vec![format!("static `{}`: {error}", cx.tcx.def_path(def))],
                    };
                }
            }
        }
        let requested: Vec<Instance> = std::mem::take(&mut *cx.requested.lock().unwrap())
            .into_iter()
            .filter(|i| !done.contains(i))
            .collect();
        let has_requested = !requested.is_empty();
        if has_requested {
            let more: Vec<Instance> = requested.into_iter().filter(|i| done.insert(*i)).collect();
            match compile_all(&more) {
                Ok(functions) => compiled.extend(functions),
                Err(error) => return codegen_failure(cx, error),
            };
        }
        let glues: Vec<_> = cx
            .drop_glues
            .lock()
            .unwrap()
            .iter()
            .filter(|(ty, _)| !glues_done.contains(*ty))
            .map(|(&ty, name)| (ty, name.clone()))
            .collect();
        if !has_requested
            && !has_statics
            && glues.is_empty()
            && cx.requested_statics.lock().unwrap().is_empty()
        {
            break;
        }
        for ((ty, shallow), name) in glues {
            glues_done.insert((ty, shallow));
            match cx.compile_drop_glue(ty, shallow, name) {
                Ok(function) => compiled.push(function),
                Err(error) => {
                    return CodegenOutput {
                        object: Vec::new(),
                        assembly: None,
                        errors: vec![error],
                    };
                }
            }
        }
    }
    if cx.catches.load(std::sync::atomic::Ordering::Relaxed) {
        compiled.push(cx.compile_catch());
    }
    // Small images keep one-instruction calls. Large arm64 images can place
    // callees or import stubs beyond BL's range, so extend their calls before
    // function concatenation; all symbol/relocation offsets then follow the
    // ordinary object assembly path. Leave headroom for linker-created data.
    let extended_calls = cx.target.arch == Arch::Aarch64
        && compiled
            .iter()
            .map(|function| function.code.len() + 15)
            .sum::<usize>()
            >= 64 * 1024 * 1024;
    if extended_calls {
        // C runtime objects follow this object's text at link time. Keep the
        // explicitly exported Rust runtime entry points beside that boundary,
        // so their C callers do not branch across the entire Rust image.
        compiled.sort_by_key(|function| function.global);
        for function in &mut compiled {
            if let Err(error) = aarch64::extend_call_range(&mut function.code, &mut function.relocs)
            {
                return CodegenOutput {
                    object: Vec::new(),
                    assembly: None,
                    errors: vec![format!("{}: {error}", function.symbol)],
                };
            }
        }
    }
    let mut obj = Object {
        text_align: 16,
        data_align: 16,
        rodata_align: 16,
        ..Object::default()
    };
    let errors = Vec::new();
    let mut defined: FxHashMap<String, ()> = FxHashMap::default();
    let mut text_relocs: Vec<Reloc> = Vec::new();
    let mut add_fn = |obj: &mut Object, f: func::CompiledFn, text_relocs: &mut Vec<Reloc>| {
        while obj.text.len() % 16 != 0 {
            obj.text.push(0xCC);
        }
        let off = obj.text.len() as u64;
        obj.text.extend_from_slice(&f.code);
        if let Some(sites) = &f.unwind {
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
            });
        }
        for mut r in f.relocs {
            r.offset += off;
            text_relocs.push(r);
        }
        defined.insert(f.symbol.clone(), ());
        obj.symbols.push(Symbol {
            name: f.symbol,
            section: Section::Text,
            offset: off,
            size: f.code.len() as u64,
            global: f.global,
            kind: SymKind::Func,
        });
    };
    for function in compiled {
        add_fn(&mut obj, function, &mut text_relocs);
    }
    // `main` for C runtimes, calling the Rust `main`.
    if let Some(main) = c_main {
        let target = cx.symbol_for(main);
        let mut a = machine::Asm::new(cx.target.arch);
        use x86_64::asm::Reg;
        let frame = a.prologue();
        a.patch_frame(frame, 0);
        if let Some(initializer) = cx.tcx.hir.items.iter().flatten().find(|item| {
            item.name.as_str() == "__urc_init_args"
                && cx.tcx.def_path(item.def) == "std::env::__urc_init_args"
        }) {
            // argc/argv are already in the platform's C argument registers;
            // the entry prologue leaves them intact on both supported ISAs.
            a.call_sym(&cx.symbol_for(Instance::item(initializer.def, Args::EMPTY)));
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
            a.lea_rip(argument, &target, 0);
            a.call_sym(&cx.symbol_for(start));
        } else {
            a.call_sym(&target);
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
            x86_64::func::CompiledFn {
                symbol: "main".into(),
                code,
                relocs,
                global: true,
                unwind: cx.unwinding().then(Vec::new),
            },
            &mut text_relocs,
        );
    }
    // Initializers are evaluated before the instance fixed point: a relocation
    // can be the only reference keeping a function or another static alive.
    let mut static_images: Vec<_> = static_images.into_iter().collect();
    static_images.sort_by_key(|(def, _)| *def);
    let allocations = std::mem::take(&mut cx.constants.lock().unwrap().entries);
    let allocation_index: FxHashMap<_, _> = allocations
        .iter()
        .enumerate()
        .map(|(index, (name, _))| (name.as_str(), index))
        .collect();
    // Const execution takes addresses of temporary locals. Only allocations
    // reachable from machine code or a static initializer belong in the object.
    let mut work: Vec<_> = text_relocs
        .iter()
        .map(|reloc| reloc.symbol.clone())
        .chain(
            static_images
                .iter()
                .flat_map(|(_, image)| image.relocs.iter().map(|reloc| reloc.symbol.clone())),
        )
        .collect();
    let mut live = FxHashSet::default();
    while let Some(symbol) = work.pop() {
        if let Some(&index) = allocation_index.get(symbol.as_str())
            && live.insert(index)
        {
            work.extend(
                allocations[index]
                    .1
                    .relocs
                    .iter()
                    .map(|reloc| reloc.symbol.clone()),
            );
        }
    }
    drop(allocation_index);
    for (def, value) in static_images {
        let name = cx.static_symbol(def);
        if defined.contains_key(&name) {
            continue;
        }
        if cx.is_thread_local(def) {
            value.emit_thread_local(name, &mut obj, &mut defined, cx.target.os == "macos");
        } else {
            value.emit(name, &mut obj, &mut defined);
        }
    }
    for (index, (name, value)) in allocations.into_iter().enumerate() {
        if live.contains(&index) {
            value.emit(name, &mut obj, &mut defined);
        }
    }
    let rodata = cx.rodata.lock().unwrap();
    obj.rodata = rodata.0.clone();
    for (name, off, size) in &rodata.2 {
        defined.insert(name.clone(), ());
        obj.symbols.push(Symbol {
            name: name.clone(),
            section: Section::Rodata,
            offset: *off,
            size: *size,
            global: false,
            kind: SymKind::Object,
        });
    }
    for table in cx.vtables.lock().unwrap().values() {
        while obj.data.len() % 8 != 0 {
            obj.data.push(0);
        }
        let off = obj.data.len() as u64;
        let drop_offset = obj.data.len() as u64;
        obj.data.extend_from_slice(&0u64.to_le_bytes());
        if let Some(symbol) = &table.drop {
            obj.relocs.push((
                Section::Data,
                Reloc {
                    offset: drop_offset,
                    symbol: symbol.clone(),
                    kind: RelocKind::Abs64,
                    addend: 0,
                },
            ));
        }
        obj.data.extend_from_slice(&table.size.to_le_bytes());
        obj.data.extend_from_slice(&table.align.to_le_bytes());
        for method in &table.methods {
            let offset = obj.data.len() as u64;
            obj.data.extend_from_slice(&0u64.to_le_bytes());
            obj.relocs.push((
                Section::Data,
                Reloc {
                    offset,
                    symbol: method.clone(),
                    kind: RelocKind::Abs64,
                    addend: 0,
                },
            ));
        }
        for symbol in &table.upcasts {
            let offset = obj.data.len() as u64;
            obj.data.extend_from_slice(&0u64.to_le_bytes());
            obj.relocs.push((
                Section::Data,
                Reloc {
                    offset,
                    symbol: symbol.clone(),
                    kind: RelocKind::Abs64,
                    addend: 0,
                },
            ));
        }
        defined.insert(table.name.clone(), ());
        obj.symbols.push(Symbol {
            name: table.name.clone(),
            section: Section::Data,
            offset: off,
            size: obj.data.len() as u64 - off,
            global: false,
            kind: SymKind::Object,
        });
    }
    if obj.frames.iter().any(|frame| frame.data.is_some()) {
        obj.personality = cx.personality().map(str::to_owned);
    }
    let assembly = cx.assembly.lock().unwrap();
    for symbol in &mut obj.symbols {
        symbol.global |= assembly.referenced.contains(&symbol.name);
    }
    // Everything referenced but not defined here: undefined (the linker finds it).
    let mut undefined: Vec<String> = text_relocs
        .iter()
        .map(|r| r.symbol.clone())
        .chain(obj.relocs.iter().map(|(_, r)| r.symbol.clone()))
        .chain(obj.personality.clone())
        .filter(|s| !defined.contains_key(s))
        .collect();
    undefined.sort();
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
