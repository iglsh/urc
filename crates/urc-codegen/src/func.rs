//! Compiling a MIR instance through the shared stack-based machine emitter.
//!
//! Every local lives in a stack slot; each statement loads what it needs into scratch
//! registers, computes, and stores. That is the code an unoptimized build gets anyway, and it
//! comes out of a single pass over the MIR.
//!
//! Register discipline: destination places are addressed through r11 (r10 holds a wide
//! pointer's metadata, r9 is scratch); source places through rsi (rdi metadata, r8
//! scratch); arithmetic uses rax, rcx, rdx and xmm0/xmm1. Call arguments are first copied to
//! frame temporaries, then loaded into the argument registers all at once.

use crate::CodegenCx;
use crate::homes::{self, Home};
use crate::machine::*;
use crate::mangle::tracked_symbol;
use crate::scalar::{ArgReg, Held};
use crate::x86_64::abi::{PassMode, RegClass, classify_c, classify_rust};
use std::cell::RefCell;
use std::sync::Arc;
use urc_hir::DefKind;
use urc_mir::layout::{Abi, Layout, LayoutError, TagEncoding, Variants};
use urc_mir::mir::*;
use urc_mir::mono::{Instance, InstanceKind};
use urc_mir::visit::{self, PlaceUse};
use urc_span::Span;
use urc_span::Symbol as Name;
use urc_ty::{Abi as FnAbi, Ty, TyKind};

#[derive(Clone, Copy, Debug)]
pub(crate) enum Loc {
    /// In registers. [`FnGen::shadow`] has room for it in the frame.
    Home(Home),
    Stack(i32),
    /// The return place when it's the caller's memory: the pointer is in this slot.
    Indirect(i32),
    /// Somewhere in an area of the frame, for alignments the frame itself doesn't have.
    Aligned(i32, u64),
    Zst,
}

#[derive(Clone, Copy, Debug)]
enum Base {
    Rbp,
    Reg(Reg),
}

/// A place: its address (`base + disp`), type and layout, and for unsized places the
/// metadata (in a register).
#[derive(Clone, Debug)]
pub(crate) struct PlaceRef {
    base: Base,
    disp: i32,
    ty: Ty,
    layout: Arc<Layout>,
    meta: Option<Reg>,
}

impl PlaceRef {
    /// The offset of a field of a tuple.
    pub(crate) fn layout_field(&self, field: usize) -> i32 {
        self.layout.field_offset(field) as i32
    }

    pub(crate) fn layout_size(&self) -> u64 {
        self.layout.size
    }

    pub(crate) fn mem(&self, extra: i32) -> Mem {
        let base = match self.base {
            Base::Rbp => Reg::Rbp,
            Base::Reg(r) => r,
        };
        mem(base, self.disp + extra)
    }
}

/// Which registers a place computation may use.
#[derive(Clone, Copy)]
pub(crate) struct Regs {
    addr: Reg,
    meta: Reg,
    scratch: Reg,
    /// Whether the place is going to be written.
    write: bool,
}

pub(crate) const DEST: Regs = Regs {
    addr: Reg::R11,
    meta: Reg::R10,
    scratch: Reg::R9,
    write: true,
};
pub(crate) const SRC: Regs = Regs {
    addr: Reg::Rsi,
    meta: Reg::Rdi,
    scratch: Reg::R8,
    write: false,
};

/// How far the stack is aligned in every function.
const STACK_ALIGN: u64 = 16;

const GPR_ARGS: [Reg; 6] = [Reg::Rdi, Reg::Rsi, Reg::Rdx, Reg::Rcx, Reg::R8, Reg::R9];

#[derive(Clone)]
pub struct CompiledFn {
    pub symbol: Name,
    pub code: Vec<u8>,
    pub relocs: Vec<Reloc>,
    pub global: bool,
    /// `None` for code without a frame of its own.
    pub unwind: Option<crate::unwind::Unwind>,
    /// How many pairs of registers it saves, and of floating-point registers.
    pub saved: (u8, u8),
}

/// A [`CompiledFn`], or one from the prebuilt library.
#[derive(Clone, Copy)]
pub(crate) struct FnView<'a> {
    pub symbol: Name,
    pub code: &'a [u8],
    pub relocs: &'a [Reloc],
    pub global: bool,
    pub unwind: Option<&'a [crate::unwind::CallSite]>,
    pub saved: (u8, u8),
}

impl CompiledFn {
    pub(crate) fn view(&self) -> FnView<'_> {
        FnView {
            symbol: self.symbol,
            code: &self.code,
            relocs: &self.relocs,
            global: self.global,
            unwind: self.unwind.as_deref(),
            saved: self.saved,
        }
    }
}

impl FnView<'_> {
    pub(crate) fn to_owned(self) -> CompiledFn {
        CompiledFn {
            symbol: self.symbol,
            code: self.code.to_vec(),
            relocs: self.relocs.to_vec(),
            global: self.global,
            unwind: self.unwind.map(<[_]>::to_vec),
            saved: self.saved,
        }
    }
}

pub(crate) struct FnGen<'c, 'a, 'h> {
    pub(crate) cx: &'c CodegenCx<'a, 'h>,
    inst: Instance,
    pub(crate) body: Arc<Body>,
    pub(crate) a: Asm,
    pub(crate) loc: Vec<Loc>,
    pub(crate) tys: Vec<Ty>,
    labels: Vec<Label>,
    pub(crate) frame: i32,
    max_frame: i32,
    frame_patch: usize,
    max_outgoing: u32,
    ret_mode: PassMode,
    c_abi: bool,
    caller_slot: Option<i32>,
    /// The exception being unwound, while cleaning up.
    exception_slot: i32,
    /// Where the calls from a place on unwind to. `None` lets a panic pass.
    regions: Vec<(Label, Option<Unwind>)>,
    /// That of the current block.
    scope: Scope,
    /// The block whose code follows.
    pub(crate) next_block: usize,
    /// The part of the frame that statements can't reuse.
    pub(crate) locals_frame: i32,
    /// Where locals that live in registers go when something needs them in memory.
    pub(crate) shadows: Vec<Option<i32>>,
    /// Those whose shadow has the newer value.
    pub(crate) dirty: Vec<Local>,
    /// How often each local is read as a whole, and its second field.
    pub(crate) reads: Vec<[u32; 2]>,
    /// Failed assertions, to be emitted after everything else.
    pub(crate) cold: Vec<(Label, Terminator, Scope)>,
    saved: (u8, u8),
    mono_types: RefCell<urc_span::FxHashMap<Ty, Ty>>,
}

/// Bytes of locals. Twice as many still fit in an offset.
const MAX_FRAME: i32 = 0x3fff_0000;

fn align_up(x: i32, a: i32) -> i32 {
    (x + a - 1) / a * a
}

impl<'c, 'a, 'h> FnGen<'c, 'a, 'h> {
    pub(crate) fn new(cx: &'c CodegenCx<'a, 'h>, inst: Instance, body: Arc<Body>) -> Self {
        FnGen {
            cx,
            inst,
            body,
            a: Asm::new(cx.target.arch),
            loc: Vec::new(),
            tys: Vec::new(),
            labels: Vec::new(),
            frame: 0,
            max_frame: 0,
            frame_patch: 0,
            max_outgoing: 0,
            ret_mode: PassMode::Ignore,
            c_abi: false,
            caller_slot: None,
            exception_slot: 0,
            regions: Vec::new(),
            scope: Scope::default(),
            next_block: 0,
            locals_frame: 0,
            shadows: Vec::new(),
            dirty: Vec::new(),
            reads: Vec::new(),
            cold: Vec::new(),
            saved: (0, 0),
            mono_types: RefCell::new(urc_span::FxHashMap::default()),
        }
    }

    pub(crate) fn mono(&self, t: Ty) -> Ty {
        // Place projections repeatedly carry the same generic aggregate and
        // associated types. Normalize each template once for this instance.
        // Concrete non-projection types already need no substitution work.
        if !t.has_params() && !t.has_aliases() {
            return t;
        }
        if let Some(result) = self.mono_types.borrow().get(&t) {
            return *result;
        }
        let result = urc_mir::monomorphize(self.cx.tcx, self.inst.args, t);
        self.mono_types.borrow_mut().insert(t, result);
        result
    }

    pub(crate) fn layout(&self, t: Ty) -> Result<Arc<Layout>, String> {
        self.cx.lcx.layout_of(t).map_err(|error| match error {
            LayoutError::Endless(ty) => {
                format!("cycle detected when computing layout of `{ty}`")
            }
            _ => format!("can't lay out `{t}`: {error:?}"),
        })
    }

    pub(crate) fn alloc(&mut self, size: u64, align: u64) -> i32 {
        let align = align.clamp(1, STACK_ALIGN) as i32;
        // Functions with more are refused in the end.
        let size = size.clamp(1, MAX_FRAME as u64) as i32;
        self.frame = align_up((self.frame + size).min(MAX_FRAME), align);
        self.max_frame = self.max_frame.max(self.frame);
        -self.frame
    }

    fn add_slot(&mut self, ty: Ty) -> Result<(), String> {
        let layout = self.layout(ty)?;
        let loc = if layout.size == 0 {
            Loc::Zst
        } else if layout.align > STACK_ALIGN {
            let size = layout.size + layout.align - STACK_ALIGN;
            Loc::Aligned(self.alloc(size, STACK_ALIGN), layout.align)
        } else {
            Loc::Stack(self.alloc(layout.size, layout.align))
        };
        self.loc.push(loc);
        Ok(())
    }

    /// The first address in a [`Loc::Aligned`] area with its alignment.
    fn aligned_address(&mut self, to: Reg, area: i32, align: u64) {
        let past = (align - STACK_ALIGN) as i32;
        self.a.lea(to, mem(Reg::Rbp, area + past));
        self.a.alu_ri(Alu::And, Size::B64, to, -(align as i32));
    }

    /// Gives the body's newest local its type and place.
    pub(crate) fn add_local(&mut self, ty: Ty) -> Result<(), String> {
        self.tys.push(ty);
        self.add_slot(ty)
    }

    fn arm(&self) -> bool {
        self.cx.target.arch == urc_span::target::Arch::Aarch64
    }

    pub(crate) fn block_label(&self, block: BasicBlock) -> Label {
        self.labels[block.index()]
    }

    pub(crate) fn arg_regs(&self) -> &'static [Reg] {
        if self.arm() {
            &[
                Reg::Rax,
                Reg::Rdx,
                Reg::Rdi,
                Reg::Rsi,
                Reg::R8,
                Reg::R9,
                Reg::R10,
                Reg::R11,
            ]
        } else {
            &GPR_ARGS
        }
    }

    fn classify_abi(&self, ty: Ty, l: &Arc<Layout>, c: bool) -> PassMode {
        if !c {
            return classify_rust(l);
        }
        if !self.arm() {
            return classify_c(&self.cx.lcx, ty, l);
        }
        if l.size == 0 {
            PassMode::Ignore
        } else if let Some(fields) = self.hfa(ty) {
            PassMode::Direct(vec![RegClass::Sse; fields.len()])
        } else if l.size <= 16 {
            PassMode::Direct(vec![RegClass::Int; l.size.div_ceil(8) as usize])
        } else {
            PassMode::Indirect
        }
    }

    fn classify(&self, ty: Ty, l: &Arc<Layout>) -> PassMode {
        self.classify_abi(ty, l, self.c_abi)
    }

    fn hfa(&self, ty: Ty) -> Option<Vec<(i32, u64)>> {
        fn walk(
            cx: &FnGen<'_, '_, '_>,
            ty: Ty,
            base: i32,
            out: &mut Vec<(i32, u64)>,
        ) -> Option<()> {
            let l = cx.layout(ty).ok()?;
            if l.size == 0 {
                return Some(());
            }
            match *ty.kind() {
                TyKind::Float(urc_hir::FloatTy::F32 | urc_hir::FloatTy::F64) => {
                    out.push((base, l.size))
                }
                TyKind::Adt(def, args) => {
                    let adt = cx.cx.tcx.adt_def(def);
                    if !adt.is_struct() {
                        return None;
                    }
                    for (i, field) in adt.non_enum_variant().fields.iter().enumerate() {
                        walk(
                            cx,
                            urc_mir::normalize_erasing(cx.cx.tcx, field.ty.subst(args)),
                            base + l.field_offset(i) as i32,
                            out,
                        )?;
                    }
                }
                TyKind::Array(element, n) => {
                    let n = n.try_to_bits()?;
                    if n > 4 {
                        return None;
                    }
                    for i in 0..n {
                        walk(cx, element, base + l.field_offset(i as usize) as i32, out)?;
                    }
                }
                _ => return None,
            }
            if out.len() > 4 { None } else { Some(()) }
        }
        let mut out = Vec::new();
        walk(self, ty, 0, &mut out)?;
        (!out.is_empty() && out.iter().all(|(_, size)| *size == out[0].1)).then_some(out)
    }

    fn piece(&self, ty: Ty, l: &Arc<Layout>, k: usize, n: usize, c: bool) -> (i32, u64) {
        if c && self.arm() {
            if let Some(fields) = self.hfa(ty) {
                return fields[k];
            }
            let off = k as u64 * 8;
            return (off as i32, (l.size - off).min(8));
        }
        self.eightbyte(l, k, n)
    }

    fn stack_align(&self, l: &Layout, c: bool, variadic: bool) -> i32 {
        if self.arm() && c && !variadic {
            l.align.clamp(1, 16) as i32
        } else {
            8
        }
    }
    fn stack_size(&self, size: u64, c: bool, variadic: bool) -> i32 {
        if self.arm() && c && !variadic {
            size as i32
        } else {
            align_up(size as i32, 8)
        }
    }

    // ---------------------------------------------------------------------------------------
    // The function

    pub(crate) fn compile(mut self) -> Result<(CompiledFn, Option<CompiledFn>), String> {
        for constant in &self.body.required {
            self.cx.check_constant(constant)?;
        }
        self.c_abi = self.cx.instance_abi(self.inst).uses_c_calling_convention();
        let unwinding = self.cx.unwinding();
        let nounwind = unwinding && self.cx.nounwind(self.inst);
        if let Ok(filter) = std::env::var("URC_DEBUG_MONO") {
            let owner = match self.inst.kind {
                InstanceKind::Item(d) => Some(d),
                InstanceKind::Closure(c) => Some(c.owner),
                _ => None,
            };
            if let Some(owner) = owner {
                let path = self.cx.tcx.def_path(owner);
                if path.contains(&filter) {
                    eprintln!(
                        "mono {} {path}: {:?}",
                        self.cx.symbol_for(self.inst),
                        self.inst.args.as_slice()
                    );
                }
            }
        }
        let body = self.body.clone();
        let symbol = self.cx.symbol_for(self.inst);
        let global = self.cx.is_exported(self.inst);
        for l in &body.locals {
            let t = self.mono(l.ty);
            self.tys.push(t);
        }
        self.count_reads(&body);
        let layouts = self
            .tys
            .iter()
            .enumerate()
            .map(|(i, &ty)| {
                self.layout(ty)
                    .map_err(|error| format!("local _{i}: {error}"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let homes = if self.arm() {
            homes::assign(&body, &self.tys, &layouts)
        } else {
            homes::Homes::default()
        };
        self.shadows = vec![None; self.tys.len()];
        self.saved = (homes.saved as u8, homes.saved_floats as u8);
        // Prologue; the frame size is patched in at the end.
        self.frame_patch = self.a.prologue();
        self.frame = 16 * (homes.saved + homes.saved_floats) as i32;
        self.max_frame = self.frame;
        self.a.save_registers(self.saved);
        let tracked = self.cx.tracked_definition(self.inst);
        if tracked.is_some() {
            let slot = self.alloc(8, 8);
            self.a
                .store(Size::B64, mem(Reg::Rbp, slot), self.caller_register());
            self.caller_slot = Some(slot);
        }
        let cleans = |block: &BasicBlockData| matches!(block.scope.unwind, Unwind::Cleanup(_));
        if body.blocks.iter().any(cleans) {
            self.exception_slot = self.alloc(8, 8);
        }
        // Slots.
        let ret_layout = self.layout(self.tys[0])?;
        self.ret_mode = self.classify(self.tys[0], &ret_layout);
        if self.ret_mode == PassMode::Stack {
            self.ret_mode = PassMode::Indirect;
        }
        for (i, &t) in self.tys.clone().iter().enumerate() {
            if i == 0 && self.ret_mode == PassMode::Indirect {
                let slot = self.alloc(8, 8);
                self.loc.push(Loc::Indirect(slot));
            } else if let Some(&Some(home)) = homes.of.get(i) {
                self.loc.push(Loc::Home(home));
            } else {
                self.add_slot(t)?;
            }
        }
        self.locals_frame = self.frame;
        self.receive_arguments(&body)?;
        // Blocks.
        self.labels = (0..body.blocks.len()).map(|_| self.a.new_label()).collect();
        for (i, bb) in body.blocks.iter().enumerate() {
            let label = self.labels[i];
            self.a.bind(label);
            self.next_block = i + 1;
            self.scope = bb.scope;
            let may_unwind = bb.terminator.as_ref().is_some_and(|t| t.kind.may_unwind());
            if may_unwind {
                self.enter_region(label, bb.scope.unwind);
            }
            let last = bb.stmts.len().wrapping_sub(1);
            let mut fused = false;
            for (at, s) in bb.stmts.iter().enumerate() {
                // MIR locals own all values that survive a statement. Emitter
                // spills, aggregate copies and call snapshots can reuse space.
                self.frame = self.locals_frame;
                if at == last && self.arm() && self.fused_end(bb)? {
                    fused = true;
                    break;
                }
                self.statement(s)
                    .map_err(|error| format!("bb{i}, {:?}: {error}", s.kind))?;
            }
            self.frame = self.locals_frame;
            if fused {
                continue;
            }
            if let Some(t) = &bb.terminator {
                self.terminator(t)
                    .map_err(|error| format!("bb{i}, {:?}: {error}", t.kind))?;
            } else {
                self.a.ud2();
            }
        }
        for (label, terminator, scope) in std::mem::take(&mut self.cold) {
            self.a.bind(label);
            self.scope = scope;
            self.enter_region(label, scope.unwind);
            self.frame = self.locals_frame;
            if let TerminatorKind::Assert { msg, .. } = &terminator.kind {
                self.panic_for(msg, terminator.span)?;
            }
        }
        let sites = self.landing_pads(nounwind);
        if self.max_frame > MAX_FRAME - self.max_outgoing as i32 {
            return Err("its local variables are too big for the stack".into());
        }
        let frame = align_up(self.max_frame + self.max_outgoing as i32, 16);
        self.a.shorten(frame);
        self.a.finish();
        let unwind = unwinding.then(|| crate::unwind::call_sites(&self.a, &sites, self.a.len()));
        let guard = match &*self.cx.target.os {
            "macos" if self.arm() => 16384,
            _ => 4096,
        };
        if frame > guard {
            self.a.probe_frame(self.frame_patch, frame);
        } else {
            self.a.patch_frame(self.frame_patch, frame);
        }
        let (entry, wrapper) = if let Some(span) = tracked {
            let entry = tracked_symbol(symbol);
            let caller = self.cx.caller_location_image(span)?;
            let mut thunk = Asm::new(self.cx.target.arch);
            thunk.lea_rip(self.caller_register(), caller.relocs[0].symbol, 0);
            let target = if self.arm() { Reg::Rbx } else { Reg::R11 };
            thunk.lea_rip(target, entry, 0);
            thunk.jmp_r(target);
            let (code, relocs) = thunk.parts();
            (
                entry,
                Some(CompiledFn {
                    symbol,
                    code,
                    relocs,
                    global,
                    unwind: None,
                    saved: (0, 0),
                }),
            )
        } else {
            (symbol, None)
        };
        let saved = self.saved;
        let (code, relocs) = self.a.parts();
        Ok((
            CompiledFn {
                symbol: entry,
                code,
                relocs,
                global: global && wrapper.is_none(),
                unwind,
                saved,
            },
            wrapper,
        ))
    }

    /// Has panics of the calls from here on go somewhere else.
    fn enter_region(&mut self, from: Label, unwind: Unwind) {
        let last = self.regions.last().map(|(_, last)| *last);
        if last != Some(Some(unwind)) {
            self.regions.push((from, Some(unwind)));
        }
    }

    fn count_reads(&mut self, body: &Body) {
        let mut reads = vec![[0; 2]; body.locals.len()];
        let mut count = |place: &Place, usage: PlaceUse| {
            if usage != PlaceUse::Write || place.projection.contains(&PlaceElem::Deref) {
                let second = matches!(place.projection.as_slice(), [PlaceElem::Field(1, _)]);
                let first = matches!(place.projection.as_slice(), [PlaceElem::Field(0, _), ..]);
                let reads = &mut reads[place.local.index()];
                reads[usize::from(second)] += u32::from(!first);
            }
            for element in &place.projection {
                if let PlaceElem::Index(local) = element {
                    reads[local.index()][0] += 1;
                }
            }
        };
        for block in &body.blocks {
            for statement in &block.stmts {
                visit::statement_places(statement, &mut count);
            }
            if let Some(terminator) = &block.terminator {
                visit::terminator_places(&terminator.kind, &mut count);
            }
        }
        reads[0][0] += 1;
        self.reads = reads;
    }

    /// Puts the arguments where their locals are.
    fn receive_arguments(&mut self, body: &Body) -> Result<(), String> {
        let registers = self.arg_regs().len();
        let mut gpr = 0usize;
        let mut xmm = 0usize;
        let mut stack_off = 16i32;
        if let Loc::Indirect(slot) = self.loc[0] {
            let pointer = if self.arm() {
                Reg::R12
            } else {
                gpr = 1;
                self.arg_regs()[0]
            };
            self.a.store(Size::B64, mem(Reg::Rbp, slot), pointer);
        }
        // Copying memory needs registers that can have arguments: that comes last.
        enum Source {
            Stack(i32),
            Pointer(i32),
            StackPointer(i32),
        }
        let mut copies = Vec::new();
        for i in 1..=body.arg_count {
            let t = self.tys[i];
            let l = self.layout(t)?;
            let mode = self.classify(t, &l);
            if matches!(self.loc[i], Loc::Zst | Loc::Indirect(_)) {
                continue;
            }
            match mode {
                PassMode::Ignore => {}
                PassMode::Direct(classes) => {
                    let ng = classes.iter().filter(|c| **c == RegClass::Int).count();
                    let nx = classes.len() - ng;
                    if gpr + ng > registers || xmm + nx > 8 {
                        stack_off = align_up(stack_off, self.stack_align(&l, self.c_abi, false));
                        copies.push((i, Source::Stack(stack_off), l.size));
                        stack_off += self.stack_size(l.size, self.c_abi, false);
                        if self.arm() {
                            if gpr + ng > registers {
                                gpr = registers;
                            }
                            if xmm + nx > 8 {
                                xmm = 8;
                            }
                        }
                        continue;
                    }
                    let mut pieces = Vec::with_capacity(classes.len());
                    for (k, c) in classes.iter().enumerate() {
                        let (offset, size) = self.piece(t, &l, k, classes.len(), self.c_abi);
                        let from = match c {
                            RegClass::Int => {
                                gpr += 1;
                                ArgReg::Int(self.arg_regs()[gpr - 1])
                            }
                            RegClass::Sse => {
                                xmm += 1;
                                ArgReg::Float(Xmm(xmm as u8 - 1))
                            }
                        };
                        pieces.push((offset, size, from));
                    }
                    self.receive_pieces(Local(i as u32), &pieces);
                }
                PassMode::Indirect => {
                    if gpr < registers {
                        let slot = self.alloc(8, 8);
                        let pointer = self.arg_regs()[gpr];
                        self.a.store(Size::B64, mem(Reg::Rbp, slot), pointer);
                        gpr += 1;
                        copies.push((i, Source::Pointer(slot), l.size));
                    } else {
                        stack_off = align_up(stack_off, 8);
                        copies.push((i, Source::StackPointer(stack_off), l.size));
                        stack_off += 8;
                    }
                }
                PassMode::Stack => {
                    stack_off = align_up(stack_off, self.stack_align(&l, self.c_abi, false));
                    copies.push((i, Source::Stack(stack_off), l.size));
                    stack_off += self.stack_size(l.size, self.c_abi, false);
                }
            }
        }
        for (local, source, size) in copies {
            let from = match source {
                Source::Stack(offset) => mem(Reg::Rbp, offset),
                Source::Pointer(slot) | Source::StackPointer(slot) => {
                    self.a.load(Size::B64, Reg::Rsi, mem(Reg::Rbp, slot));
                    mem(Reg::Rsi, 0)
                }
            };
            let local = Local(local as u32);
            let to = match self.loc[local.index()] {
                Loc::Home(home) => self.shadow(local, home, true),
                Loc::Stack(to) => to,
                Loc::Aligned(area, align) => {
                    self.aligned_address(Reg::Rdi, area, align);
                    self.copy_mem(mem(Reg::Rdi, 0), from, size);
                    continue;
                }
                _ => continue,
            };
            self.copy_mem(mem(Reg::Rbp, to), from, size);
            self.settle();
        }
        Ok(())
    }

    /// Stores a value that is in registers piece by piece.
    fn receive_pieces(&mut self, local: Local, pieces: &[(i32, u64, ArgReg)]) {
        let slot = match self.loc[local.index()] {
            Loc::Home(home) => {
                let mut held = true;
                for &(offset, size, from) in pieces {
                    held &= self.receive(home, offset, size, from);
                }
                if held {
                    return;
                }
                self.shadow(local, home, true)
            }
            Loc::Stack(slot) => slot,
            _ => return,
        };
        for &(offset, size, from) in pieces {
            let to = mem(Reg::Rbp, slot + offset);
            match from {
                ArgReg::Int(reg) => self.store_sized(to, reg, size),
                ArgReg::Float(x) => self.a.store_f(size == 8, to, x),
            }
        }
        self.settle();
    }

    /// The landing pads of the calls: cleanup blocks, or for a function that can't unwind the
    /// end of the program, which it also is when the cleanup itself panics.
    fn landing_pads(&mut self, nounwind: bool) -> Vec<crate::unwind::Site> {
        use crate::unwind::{Action, Site};
        let mut regions = std::mem::take(&mut self.regions);
        let end = self.a.new_label();
        self.a.bind(end);
        regions.push((end, None));
        let mut pads: Vec<(Unwind, Label)> = Vec::new();
        let mut sites = Vec::new();
        for pair in regions.windows(2) {
            let [(start, unwind), (end, _)] = pair else {
                unreachable!()
            };
            let Some(unwind) = *unwind else { continue };
            if unwind == Unwind::Continue && !nounwind {
                continue;
            }
            let known = pads.iter().find(|(known, _)| *known == unwind);
            let pad = match known {
                Some((_, pad)) => *pad,
                None => {
                    let pad = self.a.new_label();
                    self.a.bind(pad);
                    match unwind {
                        Unwind::Cleanup(entry) => {
                            let slot = mem(Reg::Rbp, self.exception_slot);
                            self.a.store(Size::B64, slot, Reg::Rax);
                            self.a.jmp(self.labels[entry.index()]);
                        }
                        Unwind::Continue => {
                            self.cx.terminate(&mut self.a, "panic_cannot_unwind");
                        }
                        Unwind::Terminate => {
                            self.cx.terminate(&mut self.a, "panic_in_cleanup");
                        }
                    }
                    pads.push((unwind, pad));
                    pad
                }
            };
            sites.push(Site {
                start: *start,
                end: *end,
                pad,
                action: match unwind {
                    Unwind::Cleanup(_) => Action::Cleanup,
                    _ => Action::Terminate,
                },
            });
        }
        sites
    }

    // The Rust-only location argument is passed outside the normal argument
    // register bank. Reified function pointers still use the ordinary ABI.
    fn caller_register(&self) -> Reg {
        if self.arm() { Reg::Rcx } else { Reg::R10 }
    }

    fn load_caller_location(&mut self, reg: Reg, span: Span) -> Result<(), String> {
        let span = match self.scope.caller {
            Caller::Own => span,
            Caller::Call(span) => span,
            Caller::Function => {
                let slot = self.caller_slot.ok_or("function without a caller")?;
                self.a.load(Size::B64, reg, mem(Reg::Rbp, slot));
                return Ok(());
            }
        };
        let location = self.cx.caller_location_image(span)?;
        self.a.lea_rip(reg, location.relocs[0].symbol, 0);
        Ok(())
    }

    /// The offset and size of the `k`-th of `n` register pieces of a value passed in
    /// registers. A scalar pair in two registers has one scalar in each, even when both fit
    /// one eightbyte (urc's Rust convention).
    fn eightbyte(&self, l: &Arc<Layout>, k: usize, n: usize) -> (i32, u64) {
        match l.abi {
            Abi::ScalarPair(a, b) if n == 2 => {
                if k == 0 {
                    (0, a.prim.size(8))
                } else {
                    (l.pair_b_offset(8) as i32, b.prim.size(8))
                }
            }
            Abi::Scalar(s) => (k as i32 * 8, s.prim.size(8).min(8)),
            _ => {
                let off = k as u64 * 8;
                (off as i32, (l.size - off).min(8))
            }
        }
    }

    // ---------------------------------------------------------------------------------------
    // Memory helpers

    pub(crate) fn store_sized(&mut self, m: Mem, r: Reg, size: u64) {
        match size {
            0 => {}
            1 => self.a.store(Size::B8, m, r),
            2 => self.a.store(Size::B16, m, r),
            4 => self.a.store(Size::B32, m, r),
            8 => self.a.store(Size::B64, m, r),
            3 | 5 | 6 | 7 => {
                // Odd sizes (packed pairs): byte by byte from a copy.
                self.a.mov_rr(Size::B64, Reg::Rcx, r);
                for i in 0..size as i32 {
                    self.a.store(
                        Size::B8,
                        Mem {
                            disp: m.disp + i,
                            ..m
                        },
                        Reg::Rcx,
                    );
                    self.a.shift_ri(Shift::Shr, Size::B64, Reg::Rcx, 8);
                }
            }
            _ => self.a.store(Size::B64, m, r),
        }
    }

    pub(crate) fn load_sized(&mut self, r: Reg, m: Mem, size: u64) {
        match size {
            1 => self.a.load_zx(Size::B8, r, m),
            2 => self.a.load_zx(Size::B16, r, m),
            4 => self.a.load(Size::B32, r, m),
            _ => self.a.load(Size::B64, r, m),
        }
    }

    /// Copies `size` bytes; clobbers rax and private machine scratch registers
    /// (and rcx/rsi/rdi for large copies).
    pub(crate) fn copy_mem(&mut self, dst: Mem, src: Mem, size: u64) {
        if size > 128 {
            self.a.lea(Reg::Rax, src);
            self.a.push(Reg::Rsi);
            self.a.push(Reg::Rdi);
            self.a.lea(
                Reg::Rdi,
                Mem {
                    disp: dst.disp
                        + if dst.base == Reg::Rsp {
                            2 * self.a.push_bytes()
                        } else {
                            0
                        },
                    ..dst
                },
            );
            self.a.mov_rr(Size::B64, Reg::Rsi, Reg::Rax);
            self.a.mov_ri(Reg::Rcx, size);
            self.a.rep_movsb();
            self.a.pop(Reg::Rdi);
            self.a.pop(Reg::Rsi);
            return;
        }
        let mut off = 0i32;
        let mut left = size;
        while left >= 16 {
            self.a.copy_128(
                Mem {
                    disp: dst.disp + off,
                    ..dst
                },
                Mem {
                    disp: src.disp + off,
                    ..src
                },
            );
            off += 16;
            left -= 16;
        }
        for (chunk, s) in [
            (8u64, Size::B64),
            (4, Size::B32),
            (2, Size::B16),
            (1, Size::B8),
        ] {
            while left >= chunk {
                self.a.load(
                    s,
                    Reg::Rax,
                    Mem {
                        disp: src.disp + off,
                        ..src
                    },
                );
                self.a.store(
                    s,
                    Mem {
                        disp: dst.disp + off,
                        ..dst
                    },
                    Reg::Rax,
                );
                off += chunk as i32;
                left -= chunk;
            }
        }
    }

    // ---------------------------------------------------------------------------------------
    // Places

    pub(crate) fn place(&mut self, p: &Place, regs: Regs) -> Result<PlaceRef, String> {
        let ty = self.tys[p.local.index()];
        let layout = self.layout(ty)?;
        let mut projection = p.projection.as_slice();
        let loc = self.loc[p.local.index()];
        let mut pr = match loc {
            Loc::Home(home) => {
                let deref = projection.iter().position(|e| *e == PlaceElem::Deref);
                let pointer = deref.and_then(|at| self.held_pointer(p.local, &projection[..at]));
                if let (Some(at), Some((base, meta))) = (deref, pointer) {
                    let ty = match projection[..at].last() {
                        None => ty,
                        Some(PlaceElem::Field(_, ty)) => self.mono(*ty),
                        Some(_) => return Err("dereference of a variant".into()),
                    };
                    let pointee = self.pointee(ty)?;
                    projection = &projection[at + 1..];
                    if let Some(meta) = meta {
                        // Taking a subslice changes it.
                        self.a.mov_rr(Size::B64, regs.meta, meta);
                    }
                    PlaceRef {
                        base: Base::Reg(base),
                        disp: 0,
                        ty: pointee,
                        layout: self.layout(pointee)?,
                        meta: meta.map(|_| regs.meta),
                    }
                } else {
                    PlaceRef {
                        base: Base::Rbp,
                        disp: self.shadow(p.local, home, regs.write && deref.is_none()),
                        ty,
                        layout,
                        meta: None,
                    }
                }
            }
            Loc::Stack(off) => PlaceRef {
                base: Base::Rbp,
                disp: off,
                ty,
                layout,
                meta: None,
            },
            Loc::Zst => PlaceRef {
                base: Base::Rbp,
                disp: 0,
                ty,
                layout,
                meta: None,
            },
            Loc::Indirect(_) | Loc::Aligned(..) => {
                match loc {
                    Loc::Aligned(area, align) => self.aligned_address(regs.addr, area, align),
                    Loc::Indirect(slot) => self.a.load(Size::B64, regs.addr, mem(Reg::Rbp, slot)),
                    _ => unreachable!(),
                }
                PlaceRef {
                    base: Base::Reg(regs.addr),
                    disp: 0,
                    ty,
                    layout,
                    meta: None,
                }
            }
        };
        let mut downcast: Option<u32> = None;
        for e in projection {
            match e {
                PlaceElem::Deref => {
                    let pointee = self.pointee(pr.ty)?;
                    let pl = self.layout(pointee)?;
                    let fat = self.cx.lcx.pointee_metadata(pointee).is_some();
                    if fat {
                        self.a.load(Size::B64, regs.meta, pr.mem(8));
                    }
                    self.a.load(Size::B64, regs.addr, pr.mem(0));
                    pr = PlaceRef {
                        base: Base::Reg(regs.addr),
                        disp: 0,
                        ty: pointee,
                        layout: pl,
                        meta: if fat { Some(regs.meta) } else { None },
                    };
                    downcast = None;
                }
                PlaceElem::Field(i, fty) => {
                    let fty = self.mono(*fty);
                    let container = match downcast {
                        Some(v) => self.cx.lcx.variant_layout(&pr.layout, v),
                        None => pr.layout.clone(),
                    };
                    let off = container.field_offset(*i as usize) as i32;
                    let fl = self.layout(fty)?;
                    let dynamic =
                        off != 0
                            && pr.meta.is_some()
                            && self.cx.lcx.pointee_metadata(fty).is_some_and(|m| {
                                matches!(m.prim, urc_mir::layout::Primitive::Pointer)
                            });
                    let off = if dynamic {
                        // Keep arithmetic results live while computing a
                        // destination place; the alignment helper uses rax/rcx.
                        let saved = self.alloc(16, 8);
                        self.a.store(Size::B64, mem(Reg::Rbp, saved), Reg::Rax);
                        self.a.store(Size::B64, mem(Reg::Rbp, saved + 8), Reg::Rcx);
                        self.cx.dynamic_align(&mut self.a, fty, pr.meta.unwrap())?;
                        let packed = match *pr.ty.kind() {
                            TyKind::Adt(d, _) => self.cx.tcx.adt_def(d).repr.packed,
                            _ => None,
                        };
                        CodegenCx::cap_dynamic_align(&mut self.a, packed);
                        self.a.mov_ri(regs.scratch, off as u64);
                        CodegenCx::align_field_offset(&mut self.a, regs.scratch);
                        self.make_reg_based(&mut pr, regs);
                        self.a.alu_rr(Alu::Add, Size::B64, regs.addr, regs.scratch);
                        self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, saved));
                        self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, saved + 8));
                        0
                    } else {
                        off
                    };
                    pr = PlaceRef {
                        base: pr.base,
                        disp: pr.disp + off,
                        ty: fty,
                        layout: fl,
                        // Metadata belongs only to an unsized tail. Borrowing
                        // an ordinary field of a DST must produce a thin pointer.
                        meta: self.cx.lcx.pointee_metadata(fty).and(pr.meta),
                    };
                    downcast = None;
                }
                PlaceElem::Downcast(v) => downcast = Some(*v),
                PlaceElem::Index(idx) => {
                    let elem = pr
                        .ty
                        .builtin_index()
                        .ok_or_else(|| format!("index into `{}`", pr.ty))?;
                    let el = self.layout(elem)?;
                    let stride = el.size.next_multiple_of(el.align) as i32;
                    let index = match self.loc[idx.index()] {
                        Loc::Home(Home::One(part)) => part.reg,
                        Loc::Stack(slot) => {
                            self.a.load(Size::B64, regs.scratch, mem(Reg::Rbp, slot));
                            regs.scratch
                        }
                        _ => return Err("index local without a slot".into()),
                    };
                    if self.arm() && stride.count_ones() == 1 {
                        let base = match pr.base {
                            Base::Reg(base) => base,
                            Base::Rbp => {
                                self.make_reg_based(&mut pr, regs);
                                regs.addr
                            }
                        };
                        let shift = stride.trailing_zeros();
                        self.arm_asm().add_shifted(regs.addr, base, index, shift);
                    } else {
                        self.make_reg_based(&mut pr, regs);
                        if index != regs.scratch {
                            self.a.mov_rr(Size::B64, regs.scratch, index);
                        }
                        if stride != 1 {
                            self.mul_imm(regs.scratch, stride);
                        }
                        self.a.alu_rr(Alu::Add, Size::B64, regs.addr, regs.scratch);
                    }
                    pr = PlaceRef {
                        base: Base::Reg(regs.addr),
                        disp: pr.disp,
                        ty: elem,
                        layout: el,
                        meta: None,
                    };
                }
                PlaceElem::ConstantIndex {
                    offset, from_end, ..
                } => {
                    let elem = pr
                        .ty
                        .builtin_index()
                        .ok_or_else(|| format!("index into `{}`", pr.ty))?;
                    let el = self.layout(elem)?;
                    let stride = el.size.next_multiple_of(el.align) as i32;
                    if *from_end {
                        // `len - offset`
                        let Some(meta) = pr.meta else {
                            return Err("from-end index without a length".into());
                        };
                        self.make_reg_based(&mut pr, regs);
                        self.a.mov_rr(Size::B64, regs.scratch, meta);
                        self.a
                            .alu_ri(Alu::Sub, Size::B64, regs.scratch, *offset as i32);
                        if stride != 1 {
                            self.mul_imm(regs.scratch, stride);
                        }
                        self.a.alu_rr(Alu::Add, Size::B64, regs.addr, regs.scratch);
                    } else {
                        pr.disp += *offset as i32 * stride;
                    }
                    pr = PlaceRef {
                        base: pr.base,
                        disp: pr.disp,
                        ty: elem,
                        layout: el,
                        meta: None,
                    };
                }
                PlaceElem::Subslice { from, to, from_end } => {
                    let elem = pr
                        .ty
                        .builtin_index()
                        .ok_or_else(|| format!("subslice of `{}`", pr.ty))?;
                    let el = self.layout(elem)?;
                    let stride = el.size.next_multiple_of(el.align) as i32;
                    pr.disp += *from as i32 * stride;
                    if *from_end {
                        if let Some(meta) = pr.meta {
                            self.a
                                .alu_ri(Alu::Sub, Size::B64, meta, (*from + *to) as i32);
                        }
                        let t = Ty::slice(elem);
                        let l = self.layout(t)?;
                        pr = PlaceRef {
                            ty: t,
                            layout: l,
                            ..pr
                        };
                    } else {
                        let t = urc_mir::mono::projection_ty(self.cx.tcx, pr.ty, e);
                        let l = self.layout(t)?;
                        pr = PlaceRef {
                            ty: t,
                            layout: l,
                            ..pr
                        };
                    }
                }
            }
        }
        if let Some(v) = downcast {
            pr.layout = self.cx.lcx.variant_layout(&pr.layout, v);
        }
        Ok(pr)
    }

    fn pointee(&self, ty: Ty) -> Result<Ty, String> {
        match *ty.kind() {
            TyKind::Ref(t, _) | TyKind::RawPtr(t, _) => Ok(t),
            TyKind::Adt(_, args) => Ok(args.ty(0)),
            _ => Err(format!("deref of `{ty}`")),
        }
    }

    fn make_reg_based(&mut self, pr: &mut PlaceRef, regs: Regs) {
        match pr.base {
            Base::Rbp => {
                self.a.lea(regs.addr, mem(Reg::Rbp, pr.disp));
                pr.base = Base::Reg(regs.addr);
                pr.disp = 0;
            }
            Base::Reg(r) => {
                if pr.disp != 0 || r != regs.addr {
                    self.a.lea(regs.addr, pr.mem(0));
                    pr.base = Base::Reg(regs.addr);
                    pr.disp = 0;
                }
            }
        }
    }

    /// `r *= imm` without touching other registers.
    fn mul_imm(&mut self, r: Reg, imm: i32) {
        if imm.count_ones() == 1 {
            self.a
                .shift_ri(Shift::Shl, Size::B64, r, imm.trailing_zeros() as u8);
        } else {
            self.a.imul_rri(r, r, imm);
        }
    }

    // ---------------------------------------------------------------------------------------
    // Operands

    pub(crate) fn operand_ty(&self, op: &Operand) -> Ty {
        match op {
            Operand::Constant(c) => self.mono(c.ty),
            Operand::Copy(p) | Operand::Move(p) => {
                self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, p))
            }
        }
    }

    /// A by-value dyn receiver is an unsized place. Its erased data address
    /// and metadata are separate from the value stored at that address.
    fn store_virtual_receiver(&mut self, slot: i32, op: &Operand) -> Result<(), String> {
        if matches!(self.operand_ty(op).kind(), TyKind::Dynamic(_)) {
            let place = op.place().ok_or("dynamic receiver is not a place")?;
            let source = self.place(place, SRC)?;
            let metadata = source.meta.ok_or("dynamic receiver has no vtable")?;
            self.a.lea(Reg::Rax, source.mem(0));
            self.a.store(Size::B64, mem(Reg::Rbp, slot), Reg::Rax);
            self.a.store(Size::B64, mem(Reg::Rbp, slot + 8), metadata);
        } else {
            if self.layout(self.operand_ty(op))?.size != 16 {
                return Err("virtual receiver is not a wide pointer".into());
            }
            self.store_operand(mem(Reg::Rbp, slot), op, 16)?;
        }
        Ok(())
    }

    /// Stores an operand's value at `dst` (whose type matches).
    pub(crate) fn store_operand(
        &mut self,
        dst: Mem,
        op: &Operand,
        size: u64,
    ) -> Result<(), String> {
        if size == 0 {
            return Ok(());
        }
        match op {
            Operand::Copy(p) | Operand::Move(p) => {
                if let Loc::Home(home) = self.loc[p.local.index()] {
                    match self.held(p) {
                        Some(Held::Int(part)) => {
                            self.a.store(Size::from_bytes(part.size), dst, part.reg);
                            return Ok(());
                        }
                        Some(Held::Float(x, double)) => {
                            self.a.store_f(double, dst, x);
                            return Ok(());
                        }
                        None if p.is_local() => {
                            self.store_home(dst, home);
                            return Ok(());
                        }
                        None => {}
                    }
                }
                let src = self.place(p, SRC)?;
                let size = size.min(src.layout.size.max(size));
                self.copy_mem(dst, src.mem(0), size);
            }
            Operand::Constant(c) => self.store_constant(dst, c, size)?,
        }
        Ok(())
    }

    fn store_constant(&mut self, dst: Mem, c: &Constant, size: u64) -> Result<(), String> {
        let ty = self.mono(c.ty);
        match &c.kind {
            ConstValue::ZeroSized => {}
            ConstValue::Scalar(v) => self.store_imm(dst, *v, size),
            ConstValue::Bytes(bytes) => {
                let sym = self.cx.rodata_symbol(bytes);
                self.a.lea_rip(Reg::Rax, sym, 0);
                self.a.store(Size::B64, dst, Reg::Rax);
                // `&str`, `&[u8]`, `&CStr` (with its NUL): the length too. `&[u8; N]` is thin.
                if size >= 16 {
                    self.a.mov_ri(Reg::Rax, bytes.len() as u64);
                    self.a.store(
                        Size::B64,
                        Mem {
                            disp: dst.disp + 8,
                            ..dst
                        },
                        Reg::Rax,
                    );
                }
            }
            ConstValue::StaticRef(d) => {
                let sym = self.cx.request_static(*d);
                if self.cx.is_thread_local(*d) {
                    self.a.thread_local(sym, self.cx.target.os == "macos");
                } else {
                    self.a.lea_rip(Reg::Rax, sym, 0);
                }
                self.a.store(Size::B64, dst, Reg::Rax);
            }
            ConstValue::Item(d, args) => {
                if let TyKind::Array(element, _) = *ty.kind()
                    && let Some(urc_hir::Item {
                        kind:
                            urc_hir::ItemKind::Const {
                                body: Some(body), ..
                            },
                        ..
                    }) = self.cx.tcx.hir.get_item(*d)
                {
                    let element_size = self.layout(element)?.size;
                    if let Some(bytes) = self.cx.tcx.const_array_data(
                        *body,
                        element,
                        args.subst(self.inst.args),
                        element_size,
                    ) && bytes.len() as u64 == size
                    {
                        for (i, chunk) in bytes.chunks(8).enumerate() {
                            let mut word = [0u8; 8];
                            word[..chunk.len()].copy_from_slice(chunk);
                            self.store_imm(
                                Mem {
                                    disp: dst.disp + i as i32 * 8,
                                    ..dst
                                },
                                u64::from_le_bytes(word) as u128,
                                chunk.len() as u64,
                            );
                        }
                        return Ok(());
                    }
                }
                if let Some(urc_hir::Item {
                    kind:
                        urc_hir::ItemKind::Const {
                            body: Some(body), ..
                        },
                    ..
                }) = self.cx.tcx.hir.get_item(*d)
                    && let Some(bytes) = self.cx.tcx.const_byte_data(*body)
                {
                    match ty.kind() {
                        TyKind::Ref(pointee, _) if self.cx.holds_bytes(*pointee, &bytes) => {
                            return self.store_constant(
                                dst,
                                &Constant {
                                    ty,
                                    kind: ConstValue::Bytes(bytes.into()),
                                },
                                size,
                            );
                        }
                        TyKind::Array(t, _)
                            if self.cx.byte_array_compatible(*t, &bytes)
                                && bytes.len() as u64 == size =>
                        {
                            for (i, chunk) in bytes.chunks(8).enumerate() {
                                let mut word = [0u8; 8];
                                word[..chunk.len()].copy_from_slice(chunk);
                                self.store_imm(
                                    Mem {
                                        disp: dst.disp + i as i32 * 8,
                                        ..dst
                                    },
                                    u64::from_le_bytes(word) as u128,
                                    chunk.len() as u64,
                                );
                            }
                            return Ok(());
                        }
                        _ => {}
                    }
                }
                let args = args.subst(self.inst.args);
                // A trait's associated constant: the impl's value.
                let (d, args) = match self.cx.resolve(*d, args) {
                    Some(Instance {
                        kind: InstanceKind::Item(m),
                        args,
                    }) => (m, args),
                    _ => (*d, args),
                };
                let image = self.cx.const_item_image(d, args, ty)?;
                if image.bytes.len() as u64 != size {
                    return Err("constant initializer size mismatch".into());
                }
                if let Some(bits) = image.bits() {
                    self.store_imm(dst, bits, size);
                } else {
                    let symbol = self.cx.const_item_symbol(d, args, ty, image);
                    self.a.lea_rip(Reg::Rsi, symbol, 0);
                    self.copy_mem(
                        dst,
                        Mem {
                            base: Reg::Rsi,
                            disp: 0,
                        },
                        size,
                    );
                }
            }
            ConstValue::Unevaluated(k) => {
                let k = k.subst(self.inst.args);
                let v = self.cx.eval_const(k)?;
                self.store_imm(dst, v, size);
            }
            ConstValue::Expr(..) | ConstValue::FieldDefault(..) => {
                let image = self
                    .cx
                    .inline_const_image(&c.kind, ty)?
                    .ok_or("inline constant without a value")?;
                if image.bytes.len() as u64 != size {
                    return Err("inline constant size mismatch".into());
                }
                if let Some(bits) = image.bits() {
                    self.store_imm(dst, bits, size);
                } else {
                    let symbol = self.cx.intern_const_image(image);
                    self.a.lea_rip(Reg::Rsi, symbol, 0);
                    self.copy_mem(dst, mem(Reg::Rsi, 0), size);
                }
            }
        }
        Ok(())
    }

    fn store_imm(&mut self, dst: Mem, v: u128, size: u64) {
        let mut off = 0i32;
        let mut left = size;
        let mut val = v;
        while left > 0 {
            let chunk = if left >= 8 {
                8
            } else if left >= 4 {
                4
            } else if left >= 2 {
                2
            } else {
                1
            };
            let piece = (val
                & if chunk == 8 {
                    u64::MAX as u128
                } else {
                    (1u128 << (chunk * 8)) - 1
                }) as u64;
            let m = Mem {
                disp: dst.disp + off,
                ..dst
            };
            if chunk == 8 && !(piece as i64 >= i32::MIN as i64 && piece as i64 <= i32::MAX as i64) {
                self.a.mov_ri(Reg::Rax, piece);
                self.a.store(Size::B64, m, Reg::Rax);
            } else {
                self.a.store_imm(Size::from_bytes(chunk), m, piece as i32);
            }
            off += chunk as i32;
            left -= chunk;
            val = if chunk >= 16 { 0 } else { val >> (chunk * 8) };
        }
    }

    /// Loads a scalar operand (≤ 8 bytes) into a register, extended to 64 bits by the
    /// type's signedness.
    pub(crate) fn load_scalar(&mut self, op: &Operand, r: Reg) -> Result<Ty, String> {
        let ty = self.operand_ty(op);
        let size = self.layout(ty)?.size;
        let signed = ty.is_signed();
        match op {
            Operand::Constant(c) => match &c.kind {
                ConstValue::Scalar(v) => {
                    let v = if signed {
                        urc_ty::consteval::sext(*v, ty, self.cx.tcx.pointer_width) as u64
                    } else {
                        *v as u64
                    };
                    self.a.mov_ri(r, v);
                }
                ConstValue::ZeroSized => self.a.mov_ri(r, 0),
                _ => {
                    let slot = self.alloc(size.max(8), 8);
                    self.store_constant(mem(Reg::Rbp, slot), c, size)?;
                    self.load_ext(r, mem(Reg::Rbp, slot), size, signed);
                }
            },
            Operand::Copy(p) | Operand::Move(p) => {
                if let Some(held) = self.held(p) {
                    self.load_held(r, held, signed);
                    return Ok(ty);
                }
                let src = self.place(p, SRC)?;
                self.load_ext(r, src.mem(0), size, signed);
            }
        }
        Ok(ty)
    }

    pub(crate) fn load_ext(&mut self, r: Reg, m: Mem, size: u64, signed: bool) {
        match (size, signed) {
            (0, _) => self.a.mov_ri(r, 0),
            (1, false) => self.a.load_zx(Size::B8, r, m),
            (2, false) => self.a.load_zx(Size::B16, r, m),
            (4, false) => self.a.load(Size::B32, r, m),
            (1, true) => self.a.load_sx(Size::B8, r, m),
            (2, true) => self.a.load_sx(Size::B16, r, m),
            (4, true) => self.a.load_sx(Size::B32, r, m),
            _ => self.a.load(Size::B64, r, m),
        }
    }

    pub(crate) fn load_float(&mut self, op: &Operand, x: Xmm) -> Result<bool, String> {
        let ty = self.operand_ty(op);
        if !matches!(ty, Ty::F32 | Ty::F64) {
            return Err(format!("unsupported floating-point operand `{ty}`"));
        }
        let double = matches!(ty.kind(), TyKind::Float(urc_hir::FloatTy::F64));
        match op {
            Operand::Constant(_) => {
                let v = self.constant_bits(op)?;
                self.a.mov_ri(Reg::Rax, v as u64);
                self.a.movq_to_xmm(double, x, Reg::Rax);
            }
            Operand::Copy(p) | Operand::Move(p) => {
                if let Some(held) = self.held(p) {
                    match held {
                        Held::Float(from, _) if from == x => {}
                        Held::Float(from, _) => self.arm_asm().mov_f(double, x, from),
                        Held::Int(part) => self.a.movq_to_xmm(double, x, part.reg),
                    }
                    return Ok(double);
                }
                let src = self.place(p, SRC)?;
                self.a.load_f(double, x, src.mem(0));
            }
        }
        Ok(double)
    }

    // ---------------------------------------------------------------------------------------
    // Statements

    fn statement(&mut self, s: &Statement) -> Result<(), String> {
        match &s.kind {
            StatementKind::Assign(p, rv) => self.assign(p, rv)?,
            StatementKind::SetDiscriminant(p, v) => {
                let d = self.place(p, DEST)?;
                self.write_tag(&d, *v)?;
            }
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {}
        }
        self.settle();
        Ok(())
    }

    /// Stores a scalar result to its destination.
    pub(crate) fn store_result(&mut self, p: &Place, size: u64) -> Result<(), String> {
        if size == 0 {
            return Ok(());
        }
        if let Some(held) = self.held(p) {
            self.store_held(held, Reg::Rax);
            return Ok(());
        }
        let d = self.place(p, DEST)?;
        self.store_sized(d.mem(0), Reg::Rax, size.min(8));
        Ok(())
    }

    pub(crate) fn assign(&mut self, p: &Place, rv: &Rvalue) -> Result<(), String> {
        let dty = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, p));
        let dl = self.layout(dty)?;
        if dl.size == 0 && !matches!(rv, Rvalue::Aggregate(..)) {
            return Ok(());
        }
        match rv {
            Rvalue::Use(op) => {
                if self.arm() && self.copy_held(p, op)? {
                    return Ok(());
                }
                // Source first (rsi), then the destination (r11): both stay live for the copy.
                match op {
                    Operand::Copy(sp) | Operand::Move(sp) => {
                        let src = self.place(sp, SRC)?;
                        let d = self.place(p, DEST)?;
                        self.copy_mem(d.mem(0), src.mem(0), dl.size);
                    }
                    Operand::Constant(c) => {
                        let d = self.place(p, DEST)?;
                        self.store_constant(d.mem(0), c, dl.size)?;
                    }
                }
                Ok(())
            }
            Rvalue::BinaryOp(op, a, b) => self.binary(p, *op, a, b, dl.size, false),
            Rvalue::BytesEq(a, b) => self.bytes_eq(p, a, b),
            Rvalue::CheckedBinaryOp(op, a, b) => self.binary(p, *op, a, b, dl.size, true),
            Rvalue::UnaryOp(op, a) => self.unary(p, *op, a, dty),
            Rvalue::Cast(kind, a, to) => self.cast(p, *kind, a, self.mono(*to)),
            Rvalue::Ref(_, sp) | Rvalue::RawPtr(_, sp) => {
                let src = self.place(sp, SRC)?;
                if let (Loc::Home(home), true) = (self.loc[p.local.index()], p.is_local()) {
                    match (home, src.meta) {
                        (Home::One(part), None) => {
                            self.a.lea(part.reg, src.mem(0));
                            return Ok(());
                        }
                        // The source's base is not in the way: writes come after all reads.
                        (Home::Two(a, b), Some(meta)) => {
                            self.a.lea(a.reg, src.mem(0));
                            self.a.mov_rr(Size::B64, b.reg, meta);
                            return Ok(());
                        }
                        _ => {}
                    }
                }
                self.a.lea(Reg::Rax, src.mem(0));
                if let Some(meta) = src.meta {
                    self.a.mov_rr(Size::B64, Reg::Rdx, meta);
                }
                let d = self.place(p, DEST)?;
                self.a.store(Size::B64, d.mem(0), Reg::Rax);
                if src.meta.is_some() {
                    self.a.store(Size::B64, d.mem(8), Reg::Rdx);
                }
                Ok(())
            }
            Rvalue::Len(sp) => {
                let src = self.place(sp, SRC)?;
                match (*src.ty.kind(), src.meta) {
                    (TyKind::Array(_, n), _) => {
                        let n = self.cx.eval_const(n)?;
                        self.a.mov_ri(Reg::Rax, n as u64);
                    }
                    (_, Some(meta)) => self.a.mov_rr(Size::B64, Reg::Rax, meta),
                    _ => return Err("length of a place without one".into()),
                }
                self.store_result(p, 8)
            }
            Rvalue::Discriminant(sp) => {
                if self.arm() && self.scalar_discriminant(p, sp, dl.size)? {
                    return Ok(());
                }
                let src = self.place(sp, SRC)?;
                self.read_discriminant(&src)?;
                self.store_discriminant(p, dl.size)
            }
            Rvalue::Aggregate(kind, ops) => {
                let plain = match kind {
                    AggregateKind::Tuple
                    | AggregateKind::Closure(..)
                    | AggregateKind::RawPtr(..) => true,
                    AggregateKind::Adt(def, .., active) => {
                        active.is_none() && self.cx.tcx.adt_def(*def).is_struct()
                    }
                    _ => false,
                };
                if plain && self.arm() && self.aggregate_held(p, ops, &dl)? {
                    return Ok(());
                }
                self.aggregate(p, kind, ops, &dl)
            }
            Rvalue::Repeat(op, n) => {
                let n = self.cx.eval_const(n.subst(self.inst.args))? as u64;
                let elem_ty = self.operand_ty(op);
                let el = self.layout(elem_ty)?;
                let stride = el.size.next_multiple_of(el.align);
                // Evaluate once into a temporary, then copy it into each element.
                let tmp = self.alloc(el.size, el.align);
                self.store_operand(mem(Reg::Rbp, tmp), op, el.size)?;
                if n == 0 || el.size == 0 {
                    return Ok(());
                }

                let d = self.place(p, DEST)?;
                self.copy_mem(d.mem(0), mem(Reg::Rbp, tmp), el.size);
                if stride == el.size {
                    // Copy initialized prefixes in successively larger blocks. This keeps
                    // lowering and generated code logarithmic for large packed arrays.
                    let mut initialized = 1;
                    while initialized < n {
                        let count = initialized.min(n - initialized);
                        self.copy_mem(
                            d.mem((initialized * stride) as i32),
                            d.mem(0),
                            count * stride,
                        );
                        initialized += count;
                    }
                } else {
                    // Padding bytes may be uninitialized, so only copy the value bytes.
                    for i in 1..n {
                        self.copy_mem(d.mem((i * stride) as i32), mem(Reg::Rbp, tmp), el.size);
                    }
                }
                Ok(())
            }
            Rvalue::SizeOf(t) | Rvalue::AlignOf(t) => {
                let l = self.layout(self.mono(*t))?;
                let v = if matches!(rv, Rvalue::SizeOf(_)) {
                    l.size
                } else {
                    l.align
                };
                self.a.mov_ri(Reg::Rax, v);
                self.store_result(p, dl.size)
            }
            Rvalue::OffsetOf(container, steps) => {
                let off = self.cx.offset_of(*container, steps, self.inst.args)?;
                self.a.mov_ri(Reg::Rax, off);
                self.store_result(p, dl.size)
            }
            Rvalue::CopyForDeref(sp) => {
                let src = self.place(sp, SRC)?;
                let d = self.place(p, DEST)?;
                self.copy_mem(d.mem(0), src.mem(0), dl.size);
                Ok(())
            }
        }
    }

    fn bytes_eq(&mut self, dest: &Place, a: &Operand, b: &Operand) -> Result<(), String> {
        let mut slots = Vec::new();
        for op in [a, b] {
            let ty = self.operand_ty(op);
            // Simplified MIR may name the raw pointer a reference was made from.
            let (TyKind::Ref(inner, _) | TyKind::RawPtr(inner, _)) = *ty.kind() else {
                return Err("byte comparison requires pointers".into());
            };
            let slot = self.alloc(16, 8);
            let size = self.layout(ty)?.size;
            self.store_operand(mem(Reg::Rbp, slot), op, size)?;
            match inner.kind() {
                TyKind::Array(t, n) if *t == Ty::U8 => {
                    self.a.mov_ri(Reg::Rax, self.cx.eval_const(*n)? as u64);
                    self.a.store(Size::B64, mem(Reg::Rbp, slot + 8), Reg::Rax);
                }
                TyKind::Slice(t) if *t == Ty::U8 => {}
                TyKind::Str => {}
                _ => return Err("byte comparison requires strings or byte arrays/slices".into()),
            }
            slots.push(slot);
        }
        let no = self.a.new_label();
        let yes = self.a.new_label();
        let end = self.a.new_label();
        self.a
            .load(Size::B64, Reg::Rax, mem(Reg::Rbp, slots[0] + 8));
        self.a
            .load(Size::B64, Reg::Rcx, mem(Reg::Rbp, slots[1] + 8));
        self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rax, Reg::Rcx);
        self.a.jcc(Cond::Ne, no);
        self.a.test_rr(Size::B64, Reg::Rax, Reg::Rax);
        self.a.jcc(Cond::E, yes);
        self.a
            .load(Size::B64, self.arg_regs()[0], mem(Reg::Rbp, slots[0]));
        self.a
            .load(Size::B64, self.arg_regs()[1], mem(Reg::Rbp, slots[1]));
        self.a
            .load(Size::B64, self.arg_regs()[2], mem(Reg::Rbp, slots[0] + 8));
        self.a.call_sym(Name::intern("memcmp"));
        self.a.test_rr(Size::B32, Reg::Rax, Reg::Rax);
        self.a.jcc(Cond::E, yes);
        self.a.bind(no);
        self.a.mov_ri(Reg::Rax, 0);
        self.a.jmp(end);
        self.a.bind(yes);
        self.a.mov_ri(Reg::Rax, 1);
        self.a.bind(end);
        self.store_result(dest, 1)
    }

    fn binary(
        &mut self,
        p: &Place,
        op: BinOp,
        a: &Operand,
        b: &Operand,
        dsize: u64,
        checked: bool,
    ) -> Result<(), String> {
        let ty = self.operand_ty(a);
        if self.arm() {
            let done = if checked {
                self.scalar_checked(p, op, a, b)?
            } else {
                self.scalar_binary(p, op, a, b)?
            };
            if done {
                return Ok(());
            }
        }
        if ty.is_float() {
            if !matches!(ty, Ty::F32 | Ty::F64) {
                return Err(format!("unsupported floating-point operation on `{ty}`"));
            }
            let double = self.load_float(a, Xmm(0))?;
            self.load_float(b, Xmm(1))?;
            if op == BinOp::Rem {
                self.a.call_sym(if double { "fmod" } else { "fmodf" });
                let d = self.place(p, DEST)?;
                self.a.store_f(double, d.mem(0), Xmm(0));
                return Ok(());
            }
            let code = match op {
                BinOp::Add => Some(0x58),
                BinOp::Mul => Some(0x59),
                BinOp::Sub => Some(0x5C),
                BinOp::Div => Some(0x5E),
                _ => None,
            };
            if let Some(code) = code {
                self.a.fp_op(code, double, Xmm(0), Xmm(1));
                let d = self.place(p, DEST)?;
                self.a.store_f(double, d.mem(0), Xmm(0));
                return Ok(());
            }
            // Comparisons: `ucomisd`; NaN compares false (parity flag set).
            let (x, y, cond) = match op {
                BinOp::Eq => (0, 1, Cond::E),
                BinOp::Ne => (0, 1, Cond::Ne),
                BinOp::Lt => (1, 0, Cond::A),
                BinOp::Le => (1, 0, Cond::Ae),
                BinOp::Gt => (0, 1, Cond::A),
                BinOp::Ge => (0, 1, Cond::Ae),
                _ => return Err(format!("float operation {op:?}")),
            };
            self.a.ucomi(double, Xmm(x), Xmm(y));
            self.a.setcc(cond, Reg::Rax);
            self.a
                .setcc(if op == BinOp::Ne { Cond::P } else { Cond::Np }, Reg::Rcx);
            if op == BinOp::Ne {
                self.a.alu_rr(Alu::Or, Size::B8, Reg::Rax, Reg::Rcx);
            } else {
                self.a.alu_rr(Alu::And, Size::B8, Reg::Rax, Reg::Rcx);
            }
            self.a.zx_rr(Size::B8, Reg::Rax, Reg::Rax);
            return self.store_result(p, 1);
        }
        let size = self.layout(ty)?.size;
        if size > 8 {
            if size == 16 && op.is_comparison() {
                let lhs = self.alloc(16, 16);
                let rhs = self.alloc(16, 16);
                self.store_operand(mem(Reg::Rbp, lhs), a, 16)?;
                self.store_operand(mem(Reg::Rbp, rhs), b, 16)?;
                // Integers compare their high halves first, wide pointers their addresses.
                let (first, second) = if ty.is_integral() { (8, 0) } else { (0, 8) };
                let yes = self.a.new_label();
                let no = self.a.new_label();
                let end = self.a.new_label();
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, lhs + first));
                self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, rhs + first));
                self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rax, Reg::Rcx);
                let less = if ty.is_signed() { Cond::L } else { Cond::B };
                let greater = if ty.is_signed() { Cond::G } else { Cond::A };
                match op {
                    BinOp::Eq => self.a.jcc(Cond::Ne, no),
                    BinOp::Ne => self.a.jcc(Cond::Ne, yes),
                    BinOp::Lt | BinOp::Le => {
                        self.a.jcc(less, yes);
                        self.a.jcc(greater, no);
                    }
                    _ => {
                        self.a.jcc(greater, yes);
                        self.a.jcc(less, no);
                    }
                }
                self.a
                    .load(Size::B64, Reg::Rax, mem(Reg::Rbp, lhs + second));
                self.a
                    .load(Size::B64, Reg::Rcx, mem(Reg::Rbp, rhs + second));
                self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rax, Reg::Rcx);
                let condition = match op {
                    BinOp::Eq => Cond::E,
                    BinOp::Ne => Cond::Ne,
                    BinOp::Lt => Cond::B,
                    BinOp::Le => Cond::Be,
                    BinOp::Gt => Cond::A,
                    _ => Cond::Ae,
                };
                self.a.jcc(condition, yes);
                self.a.bind(no);
                self.a.mov_ri(Reg::Rax, 0);
                self.a.jmp(end);
                self.a.bind(yes);
                self.a.mov_ri(Reg::Rax, 1);
                self.a.bind(end);
                return self.store_result(p, 1);
            }
            if size == 16 && ty.is_integral() {
                return self.binary128(p, op, a, b, checked);
            }
            return Err(format!(
                "128-bit integer operations aren't supported yet (`{ty}`)"
            ));
        }
        let signed = ty.is_signed();
        self.load_scalar(a, Reg::Rax)?;
        self.a.push(Reg::Rax);
        self.load_scalar(b, Reg::Rcx)?;
        self.a.pop(Reg::Rax);
        let width = Size::from_bytes(size);
        let op_size = if size == 8 { Size::B64 } else { Size::B32 };
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul if checked => {
                let alu = match op {
                    BinOp::Add => Some(Alu::Add),
                    BinOp::Sub => Some(Alu::Sub),
                    _ => None,
                };
                if size >= 4 {
                    let s = if size == 8 { Size::B64 } else { Size::B32 };
                    match alu {
                        Some(alu) => self.a.alu_rr(alu, s, Reg::Rax, Reg::Rcx),
                        None if signed => self.a.imul_rr(s, Reg::Rax, Reg::Rcx),
                        None => self.a.mul(s, Reg::Rcx),
                    }
                    let cond = if signed || alu.is_none() {
                        Cond::O
                    } else {
                        Cond::B
                    };
                    self.a.setcc(cond, Reg::Rdx);
                } else {
                    // 8- and 16-bit: compute wide, check the result fits.
                    match alu {
                        Some(alu) => self.a.alu_rr(alu, Size::B64, Reg::Rax, Reg::Rcx),
                        None => self.a.imul_rr(Size::B64, Reg::Rax, Reg::Rcx),
                    }
                    if signed {
                        self.a.sx_rr(width, Reg::Rcx, Reg::Rax);
                    } else {
                        self.a.zx_rr(width, Reg::Rcx, Reg::Rax);
                    }
                    self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rcx, Reg::Rax);
                    self.a.setcc(Cond::Ne, Reg::Rdx);
                }
                let d = self.place(p, DEST)?;
                self.store_sized(d.mem(0), Reg::Rax, size);
                let flag_off = d.layout.field_offset(1) as i32;
                self.a.store(Size::B8, d.mem(flag_off), Reg::Rdx);
                let _ = dsize;
                return Ok(());
            }
            BinOp::Add => self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::Rcx),
            BinOp::Sub => self.a.alu_rr(Alu::Sub, Size::B64, Reg::Rax, Reg::Rcx),
            BinOp::Mul => self.a.mul_low(Size::B64, Reg::Rax, Reg::Rcx),
            BinOp::BitAnd => self.a.alu_rr(Alu::And, Size::B64, Reg::Rax, Reg::Rcx),
            BinOp::BitOr => self.a.alu_rr(Alu::Or, Size::B64, Reg::Rax, Reg::Rcx),
            BinOp::BitXor => self.a.alu_rr(Alu::Xor, Size::B64, Reg::Rax, Reg::Rcx),
            BinOp::Div | BinOp::Rem => {
                if signed {
                    self.a.sign_extend_ax(op_size);
                    self.a.idiv(op_size, Reg::Rcx);
                } else {
                    self.a.alu_rr(Alu::Xor, Size::B32, Reg::Rdx, Reg::Rdx);
                    self.a.div(op_size, Reg::Rcx);
                }
                if op == BinOp::Rem {
                    self.a.mov_rr(Size::B64, Reg::Rax, Reg::Rdx);
                }
            }
            BinOp::Shl | BinOp::Shr => {
                let bits = (size * 8) as i32;
                if checked {
                    self.a.alu_ri(Alu::Cmp, Size::B64, Reg::Rcx, bits);
                    self.a.setcc(Cond::Ae, Reg::Rdx);
                }
                self.a.alu_ri(Alu::And, Size::B32, Reg::Rcx, bits - 1);
                let sh = match (op, signed) {
                    (BinOp::Shl, _) => Shift::Shl,
                    (_, true) => Shift::Sar,
                    _ => Shift::Shr,
                };
                self.a.shift_cl(sh, Size::B64, Reg::Rax);
                if checked {
                    let d = self.place(p, DEST)?;
                    self.store_sized(d.mem(0), Reg::Rax, size);
                    let flag_off = d.layout.field_offset(1) as i32;
                    self.a.store(Size::B8, d.mem(flag_off), Reg::Rdx);
                    return Ok(());
                }
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rax, Reg::Rcx);
                let cond = match (op, signed) {
                    (BinOp::Eq, _) => Cond::E,
                    (BinOp::Ne, _) => Cond::Ne,
                    (BinOp::Lt, true) => Cond::L,
                    (BinOp::Le, true) => Cond::Le,
                    (BinOp::Gt, true) => Cond::G,
                    (BinOp::Ge, true) => Cond::Ge,
                    (BinOp::Lt, false) => Cond::B,
                    (BinOp::Le, false) => Cond::Be,
                    (BinOp::Gt, false) => Cond::A,
                    _ => Cond::Ae,
                };
                self.a.setcc(cond, Reg::Rax);
                self.a.zx_rr(Size::B8, Reg::Rax, Reg::Rax);
                return self.store_result(p, 1);
            }
            BinOp::Offset => {
                let pointee = match *ty.kind() {
                    TyKind::RawPtr(t, _) | TyKind::Ref(t, _) => t,
                    _ => Ty::U8,
                };
                let l = self.layout(pointee)?;
                let stride = l.size.next_multiple_of(l.align) as i32;
                if stride != 1 {
                    self.a.push(Reg::Rax);
                    self.mul_imm(Reg::Rcx, stride);
                    self.a.pop(Reg::Rax);
                }
                self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::Rcx);
            }
            BinOp::Cmp => {
                // -1, 0, 1 as `i8`.
                self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rax, Reg::Rcx);
                self.a
                    .setcc(if signed { Cond::G } else { Cond::A }, Reg::Rax);
                self.a
                    .setcc(if signed { Cond::L } else { Cond::B }, Reg::Rcx);
                self.a.alu_rr(Alu::Sub, Size::B8, Reg::Rax, Reg::Rcx);
                return self.store_result(p, 1);
            }
        }
        self.store_result(p, size)
    }

    /// Compute a two-limb operation in Rax:Rdx and leave its flags live.
    fn alu128(&mut self, lhs: i32, rhs: i32, low: Alu, high: Alu) {
        self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, lhs));
        self.a.load(Size::B64, Reg::Rdx, mem(Reg::Rbp, lhs + 8));
        self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, rhs));
        self.a.load(Size::B64, Reg::Rsi, mem(Reg::Rbp, rhs + 8));
        self.a.alu_rr(low, Size::B64, Reg::Rax, Reg::Rcx);
        self.a.alu_rr(high, Size::B64, Reg::Rdx, Reg::Rsi);
    }

    fn binary128(
        &mut self,
        p: &Place,
        op: BinOp,
        a: &Operand,
        b: &Operand,
        checked: bool,
    ) -> Result<(), String> {
        let signed = self.operand_ty(a).is_signed();
        let lhs = self.alloc(16, 16);
        let rhs = self.alloc(16, 16);
        let result = self.alloc(32, 16);
        let overflow = self.alloc(8, 8);
        self.store_operand(mem(Reg::Rbp, lhs), a, 16)?;
        let shifting = matches!(op, BinOp::Shl | BinOp::Shr);
        let rhs_size = if shifting {
            self.layout(self.operand_ty(b))?.size
        } else {
            16
        };
        self.store_operand(mem(Reg::Rbp, rhs), b, rhs_size)?;
        if checked
            && !matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl | BinOp::Shr
            )
        {
            return Err(format!("checked 128-bit operation {op:?}"));
        }
        match op {
            BinOp::Add | BinOp::Sub | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let low = match op {
                    BinOp::Add => Alu::Add,
                    BinOp::Sub => Alu::Sub,
                    BinOp::BitAnd => Alu::And,
                    BinOp::BitOr => Alu::Or,
                    _ => Alu::Xor,
                };
                let high = match op {
                    BinOp::Add => Alu::Adc,
                    BinOp::Sub => Alu::Sbb,
                    _ => low,
                };
                self.alu128(lhs, rhs, low, high);
                if checked {
                    self.a
                        .setcc(if signed { Cond::O } else { Cond::B }, Reg::Rcx);
                    self.a.store(Size::B8, mem(Reg::Rbp, overflow), Reg::Rcx);
                }
                self.a.store(Size::B64, mem(Reg::Rbp, result), Reg::Rax);
                self.a.store(Size::B64, mem(Reg::Rbp, result + 8), Reg::Rdx);
            }
            BinOp::Mul => {
                // Schoolbook multiplication in 64-bit limbs. Checked operations
                // keep all 256 product bits; wrapping multiplication needs two limbs.
                self.store_imm(mem(Reg::Rbp, result), 0, 32);
                for (i, j) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
                    if !checked && i + j >= 2 {
                        continue;
                    }
                    self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, lhs + i * 8));
                    self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, rhs + j * 8));
                    self.a.mul(Size::B64, Reg::Rcx);
                    let limb = i + j;
                    self.a
                        .load(Size::B64, Reg::R8, mem(Reg::Rbp, result + limb * 8));
                    self.a.alu_rr(Alu::Add, Size::B64, Reg::R8, Reg::Rax);
                    self.a
                        .store(Size::B64, mem(Reg::Rbp, result + limb * 8), Reg::R8);
                    if checked || limb == 0 {
                        self.a
                            .load(Size::B64, Reg::R8, mem(Reg::Rbp, result + (limb + 1) * 8));
                        self.a.alu_rr(Alu::Adc, Size::B64, Reg::R8, Reg::Rdx);
                        self.a
                            .store(Size::B64, mem(Reg::Rbp, result + (limb + 1) * 8), Reg::R8);
                        self.a.mov_ri(Reg::Rcx, 0);
                        for carry in (limb + 2)..if checked { 4 } else { 2 } {
                            self.a
                                .load(Size::B64, Reg::R8, mem(Reg::Rbp, result + carry * 8));
                            self.a.alu_rr(Alu::Adc, Size::B64, Reg::R8, Reg::Rcx);
                            self.a
                                .store(Size::B64, mem(Reg::Rbp, result + carry * 8), Reg::R8);
                        }
                    }
                }
                if checked {
                    if signed {
                        // Convert the unsigned 256-bit product to the signed
                        // product by subtracting the other operand above bit 127.
                        for (value, other) in [(lhs, rhs), (rhs, lhs)] {
                            let positive = self.a.new_label();
                            self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, value + 8));
                            self.a.alu_ri(Alu::Cmp, Size::B64, Reg::Rax, 0);
                            self.a.jcc(Cond::Ge, positive);
                            self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, result + 16));
                            self.a.load(Size::B64, Reg::Rdx, mem(Reg::Rbp, result + 24));
                            self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, other));
                            self.a.load(Size::B64, Reg::Rsi, mem(Reg::Rbp, other + 8));
                            self.a.alu_rr(Alu::Sub, Size::B64, Reg::Rax, Reg::Rcx);
                            self.a.alu_rr(Alu::Sbb, Size::B64, Reg::Rdx, Reg::Rsi);
                            self.a
                                .store(Size::B64, mem(Reg::Rbp, result + 16), Reg::Rax);
                            self.a
                                .store(Size::B64, mem(Reg::Rbp, result + 24), Reg::Rdx);
                            self.a.bind(positive);
                        }
                        self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, result + 8));
                        self.a.shift_ri(Shift::Sar, Size::B64, Reg::Rax, 63);
                    } else {
                        self.a.mov_ri(Reg::Rax, 0);
                    }
                    self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, result + 16));
                    self.a.load(Size::B64, Reg::Rdx, mem(Reg::Rbp, result + 24));
                    self.a.alu_rr(Alu::Xor, Size::B64, Reg::Rcx, Reg::Rax);
                    self.a.alu_rr(Alu::Xor, Size::B64, Reg::Rdx, Reg::Rax);
                    self.a.alu_rr(Alu::Or, Size::B64, Reg::Rcx, Reg::Rdx);
                    self.a.test_rr(Size::B64, Reg::Rcx, Reg::Rcx);
                    self.a.setcc(Cond::Ne, Reg::Rax);
                    self.a.store(Size::B8, mem(Reg::Rbp, overflow), Reg::Rax);
                }
            }
            BinOp::Div | BinOp::Rem => {
                let registers = self.arg_regs();
                for (reg, slot) in registers.iter().take(4).zip([lhs, lhs + 8, rhs, rhs + 8]) {
                    self.a.load(Size::B64, *reg, mem(Reg::Rbp, slot));
                }
                let helper = match (op, signed) {
                    (BinOp::Div, true) => "__divti3",
                    (BinOp::Div, false) => "__udivti3",
                    (_, true) => "__modti3",
                    (_, false) => "__umodti3",
                };
                self.a.call_sym(helper);
                self.a.store(Size::B64, mem(Reg::Rbp, result), Reg::Rax);
                self.a.store(Size::B64, mem(Reg::Rbp, result + 8), Reg::Rdx);
            }
            BinOp::Shl | BinOp::Shr => {
                self.load_scalar(b, Reg::Rcx)?;
                if checked {
                    self.a.alu_ri(Alu::Cmp, Size::B64, Reg::Rcx, 128);
                    self.a.setcc(Cond::Ae, Reg::R8);
                    if rhs_size == 16 {
                        self.a.load(Size::B64, Reg::Rdx, mem(Reg::Rbp, rhs + 8));
                        self.a.test_rr(Size::B64, Reg::Rdx, Reg::Rdx);
                        self.a.setcc(Cond::Ne, Reg::R9);
                        self.a.alu_rr(Alu::Or, Size::B8, Reg::R8, Reg::R9);
                    }
                    self.a.store(Size::B8, mem(Reg::Rbp, overflow), Reg::R8);
                }
                self.a.alu_ri(Alu::And, Size::B64, Reg::Rcx, 127);
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, lhs));
                self.a.load(Size::B64, Reg::Rdx, mem(Reg::Rbp, lhs + 8));
                let done = self.a.new_label();
                let large = self.a.new_label();
                self.a.test_rr(Size::B64, Reg::Rcx, Reg::Rcx);
                self.a.jcc(Cond::E, done);
                self.a.alu_ri(Alu::Cmp, Size::B64, Reg::Rcx, 64);
                self.a.jcc(Cond::Ae, large);
                self.a.mov_rr(Size::B64, Reg::R9, Reg::Rcx);
                let right = if signed { Shift::Sar } else { Shift::Shr };
                self.a.mov_rr(
                    Size::B64,
                    Reg::R8,
                    if op == BinOp::Shl { Reg::Rax } else { Reg::Rdx },
                );
                self.a.shift_cl(
                    if op == BinOp::Shl {
                        Shift::Shl
                    } else {
                        Shift::Shr
                    },
                    Size::B64,
                    Reg::Rax,
                );
                self.a.shift_cl(
                    if op == BinOp::Shl { Shift::Shl } else { right },
                    Size::B64,
                    Reg::Rdx,
                );
                self.a.mov_ri(Reg::Rcx, 64);
                self.a.alu_rr(Alu::Sub, Size::B64, Reg::Rcx, Reg::R9);
                self.a.shift_cl(
                    if op == BinOp::Shl {
                        Shift::Shr
                    } else {
                        Shift::Shl
                    },
                    Size::B64,
                    Reg::R8,
                );
                self.a.alu_rr(
                    Alu::Or,
                    Size::B64,
                    if op == BinOp::Shl { Reg::Rdx } else { Reg::Rax },
                    Reg::R8,
                );
                self.a.jmp(done);
                self.a.bind(large);
                self.a.alu_ri(Alu::Sub, Size::B64, Reg::Rcx, 64);
                if op == BinOp::Shl {
                    self.a.mov_rr(Size::B64, Reg::Rdx, Reg::Rax);
                    self.a.shift_cl(Shift::Shl, Size::B64, Reg::Rdx);
                    self.a.mov_ri(Reg::Rax, 0);
                } else {
                    self.a.mov_rr(Size::B64, Reg::Rax, Reg::Rdx);
                    self.a.shift_cl(right, Size::B64, Reg::Rax);
                    if signed {
                        self.a.shift_ri(Shift::Sar, Size::B64, Reg::Rdx, 63);
                    } else {
                        self.a.mov_ri(Reg::Rdx, 0);
                    }
                }
                self.a.bind(done);
                self.a.store(Size::B64, mem(Reg::Rbp, result), Reg::Rax);
                self.a.store(Size::B64, mem(Reg::Rbp, result + 8), Reg::Rdx);
            }
            BinOp::Cmp => {
                let low = self.a.new_label();
                let done = self.a.new_label();
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, lhs + 8));
                self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, rhs + 8));
                self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rax, Reg::Rcx);
                self.a.jcc(Cond::E, low);
                self.a
                    .setcc(if signed { Cond::G } else { Cond::A }, Reg::R8);
                self.a
                    .setcc(if signed { Cond::L } else { Cond::B }, Reg::R9);
                self.a.jmp(done);
                self.a.bind(low);
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, lhs));
                self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, rhs));
                self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rax, Reg::Rcx);
                self.a.setcc(Cond::A, Reg::R8);
                self.a.setcc(Cond::B, Reg::R9);
                self.a.bind(done);
                self.a.mov_rr(Size::B64, Reg::Rax, Reg::R8);
                self.a.alu_rr(Alu::Sub, Size::B8, Reg::Rax, Reg::R9);
                return self.store_result(p, 1);
            }
            _ => return Err(format!("128-bit operation {op:?} isn't supported yet")),
        }
        let d = self.place(p, DEST)?;
        self.copy_mem(d.mem(0), mem(Reg::Rbp, result), 16);
        if checked {
            self.a.load(Size::B8, Reg::Rax, mem(Reg::Rbp, overflow));
            self.a
                .store(Size::B8, d.mem(d.layout.field_offset(1) as i32), Reg::Rax);
        }
        Ok(())
    }

    fn unary(&mut self, p: &Place, op: UnOp, a: &Operand, ty: Ty) -> Result<(), String> {
        if ty.is_float() {
            let double = self.load_float(a, Xmm(0))?;
            if op == UnOp::Neg {
                // Flip the sign bit.
                self.a.movq_from_xmm(double, Reg::Rax, Xmm(0));
                self.a
                    .mov_ri(Reg::Rcx, if double { 1u64 << 63 } else { 1u64 << 31 });
                self.a.alu_rr(Alu::Xor, Size::B64, Reg::Rax, Reg::Rcx);
                return self.store_result(p, if double { 8 } else { 4 });
            }
            return Err("`!` on a float".into());
        }
        if op == UnOp::PtrMetadata {
            let (Operand::Copy(sp) | Operand::Move(sp)) = a else {
                return Err("metadata of a constant".into());
            };
            if let (Loc::Home(Home::Two(_, metadata)), true) =
                (self.loc[sp.local.index()], sp.is_local())
            {
                self.a.mov_rr(Size::B64, Reg::Rax, metadata.reg);
                return self.store_result(p, 8);
            }
            let src = self.place(sp, SRC)?;
            self.a.load(Size::B64, Reg::Rax, src.mem(8));
            return self.store_result(p, 8);
        }
        let size = self.layout(ty)?.size;
        if size == 16 && ty.is_integral() {
            let value = self.alloc(16, 16);
            self.store_operand(mem(Reg::Rbp, value), a, 16)?;
            self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, value));
            self.a.load(Size::B64, Reg::Rdx, mem(Reg::Rbp, value + 8));
            match op {
                UnOp::Not => {
                    self.a.not(Size::B64, Reg::Rax);
                    self.a.not(Size::B64, Reg::Rdx);
                }
                UnOp::Neg => {
                    self.a.mov_rr(Size::B64, Reg::Rcx, Reg::Rax);
                    self.a.mov_rr(Size::B64, Reg::Rsi, Reg::Rdx);
                    self.a.mov_ri(Reg::Rax, 0);
                    self.a.mov_ri(Reg::Rdx, 0);
                    self.a.alu_rr(Alu::Sub, Size::B64, Reg::Rax, Reg::Rcx);
                    self.a.alu_rr(Alu::Sbb, Size::B64, Reg::Rdx, Reg::Rsi);
                }
                _ => return Err(format!("128-bit unary operation {op:?}")),
            }
            self.a.store(Size::B64, mem(Reg::Rbp, value), Reg::Rax);
            self.a.store(Size::B64, mem(Reg::Rbp, value + 8), Reg::Rdx);
            let d = self.place(p, DEST)?;
            self.copy_mem(d.mem(0), mem(Reg::Rbp, value), 16);
            return Ok(());
        }
        self.load_scalar(a, Reg::Rax)?;
        match op {
            UnOp::Neg => self.a.neg(Size::B64, Reg::Rax),
            UnOp::Not if ty == Ty::BOOL => self.a.alu_ri(Alu::Xor, Size::B64, Reg::Rax, 1),
            UnOp::Not => self.a.not(Size::B64, Reg::Rax),
            UnOp::PtrMetadata => unreachable!(),
        }
        self.store_result(p, size)
    }

    fn cast(&mut self, p: &Place, kind: CastKind, a: &Operand, to: Ty) -> Result<(), String> {
        let from = self.operand_ty(a);
        let tl = self.layout(to)?;
        if self.arm() && self.scalar_cast(p, kind, a, &tl)? {
            return Ok(());
        }
        match kind {
            CastKind::IntToInt | CastKind::PtrToAddr | CastKind::AddrToPtr => {
                let fl = self.layout(from)?;
                // An enum's storage is not its discriminant. Extract the tag
                // before widening, including sign extension of negative tags.
                if let TyKind::Adt(..) = from.kind() {
                    let src = match a {
                        Operand::Copy(sp) | Operand::Move(sp) => self.place(sp, SRC)?,
                        Operand::Constant(_) => {
                            let slot = self.alloc(fl.size, fl.align);
                            self.store_operand(mem(Reg::Rbp, slot), a, fl.size)?;
                            PlaceRef {
                                base: Base::Rbp,
                                disp: slot,
                                ty: from,
                                layout: fl.clone(),
                                meta: None,
                            }
                        }
                    };
                    self.read_discriminant(&src)?;
                    self.store_discriminant(p, tl.size)?;
                    return Ok(());
                }
                if fl.size > 8 || tl.size > 8 {
                    if !(from.is_integral() || matches!(from, Ty::BOOL | Ty::CHAR))
                        || !to.is_integral()
                    {
                        return Err("wide non-integer cast".into());
                    }
                    let slot = self.alloc(16, 16);
                    if fl.size > 8 {
                        self.store_operand(mem(Reg::Rbp, slot), a, 16)?;
                    } else {
                        self.load_scalar(a, Reg::Rax)?;
                        self.a.store(Size::B64, mem(Reg::Rbp, slot), Reg::Rax);
                        if from.is_signed() {
                            self.a.shift_ri(Shift::Sar, Size::B64, Reg::Rax, 63);
                        } else {
                            self.a.mov_ri(Reg::Rax, 0);
                        }
                        self.a.store(Size::B64, mem(Reg::Rbp, slot + 8), Reg::Rax);
                    }
                    let d = self.place(p, DEST)?;
                    self.copy_mem(d.mem(0), mem(Reg::Rbp, slot), tl.size);
                    return Ok(());
                }
                self.load_scalar(a, Reg::Rax)?;
                self.store_result(p, tl.size)
            }
            CastKind::IntToFloat => {
                let source_size = self.layout(from)?.size;
                if source_size == 16 || (source_size == 8 && !from.is_signed()) {
                    let slot = self.alloc(source_size, 16);
                    self.store_operand(mem(Reg::Rbp, slot), a, source_size)?;
                    for (index, &reg) in self
                        .arg_regs()
                        .iter()
                        .take((source_size / 8) as usize)
                        .enumerate()
                    {
                        self.a
                            .load(Size::B64, reg, mem(Reg::Rbp, slot + index as i32 * 8));
                    }
                    let helper = match (source_size, from.is_signed(), tl.size) {
                        (16, true, 8) => "__floattidf",
                        (16, false, 8) => "__floatuntidf",
                        (16, true, 4) => "__floattisf",
                        (16, false, 4) => "__floatuntisf",
                        (8, false, 8) => "__floatundidf",
                        (8, false, 4) => "__floatundisf",
                        _ => return Err("unsupported wide integer-to-float cast".into()),
                    };
                    self.a.call_sym(helper);
                    let d = self.place(p, DEST)?;
                    self.a.store_f(tl.size == 8, d.mem(0), Xmm(0));
                    return Ok(());
                }
                self.load_scalar(a, Reg::Rax)?;
                let double = tl.size == 8;
                self.a.cvt_int_to_f(double, true, Xmm(0), Reg::Rax);
                let d = self.place(p, DEST)?;
                self.a.store_f(double, d.mem(0), Xmm(0));
                Ok(())
            }
            CastKind::FloatToInt => {
                let double = self.load_float(a, Xmm(0))?;
                let bits = tl.size * 8;
                let signed = to.is_signed();
                let result = self.alloc(tl.size, tl.align);
                let zero = self.a.new_label();
                let lower = self.a.new_label();
                let upper = self.a.new_label();
                let store = self.a.new_label();
                // Rust's `as` is saturating, including NaN -> zero. Compare
                // against powers of two, which are exact in both float formats.
                self.a.ucomi(double, Xmm(0), Xmm(0));
                self.a.jcc(Cond::P, zero);
                let limit = 2_f64.powi((bits - signed as u64) as i32);
                let float_bits = |n: f64| {
                    if double {
                        n.to_bits()
                    } else {
                        (n as f32).to_bits() as u64
                    }
                };
                self.a
                    .mov_ri(Reg::Rax, float_bits(if signed { -limit } else { 0.0 }));
                self.a.movq_to_xmm(double, Xmm(1), Reg::Rax);
                self.a.ucomi(double, Xmm(0), Xmm(1));
                self.a.jcc(Cond::Be, lower);
                self.a.mov_ri(Reg::Rax, float_bits(limit));
                self.a.movq_to_xmm(double, Xmm(1), Reg::Rax);
                self.a.ucomi(double, Xmm(0), Xmm(1));
                self.a.jcc(Cond::Ae, upper);
                if bits == 128 {
                    self.a.call_sym(match (double, signed) {
                        (true, true) => "__fixdfti",
                        (true, false) => "__fixunsdfti",
                        (false, true) => "__fixsfti",
                        (false, false) => "__fixunssfti",
                    });
                } else if bits == 64 && !signed {
                    let small = self.a.new_label();
                    self.a.mov_ri(Reg::Rax, float_bits(2_f64.powi(63)));
                    self.a.movq_to_xmm(double, Xmm(1), Reg::Rax);
                    self.a.ucomi(double, Xmm(0), Xmm(1));
                    self.a.jcc(Cond::B, small);
                    self.a.fp_op(0x5c, double, Xmm(0), Xmm(1));
                    self.a.cvt_f_to_int(double, true, Reg::Rax, Xmm(0));
                    self.a.mov_ri(Reg::Rcx, 1 << 63);
                    self.a.alu_rr(Alu::Or, Size::B64, Reg::Rax, Reg::Rcx);
                    self.a.jmp(store);
                    self.a.bind(small);
                    self.a.cvt_f_to_int(double, true, Reg::Rax, Xmm(0));
                } else {
                    self.a.cvt_f_to_int(double, true, Reg::Rax, Xmm(0));
                }
                self.a.jmp(store);
                self.a.bind(lower);
                let min = if signed { 1_u128 << (bits - 1) } else { 0 };
                self.a.mov_ri(Reg::Rax, min as u64);
                self.a.mov_ri(Reg::Rdx, (min >> 64) as u64);
                self.a.jmp(store);
                self.a.bind(upper);
                let max = u128::MAX >> (128 - bits + signed as u64);
                self.a.mov_ri(Reg::Rax, max as u64);
                self.a.mov_ri(Reg::Rdx, (max >> 64) as u64);
                self.a.jmp(store);
                self.a.bind(zero);
                self.a.mov_ri(Reg::Rax, 0);
                self.a.mov_ri(Reg::Rdx, 0);
                self.a.bind(store);
                if bits == 128 {
                    self.a.store(Size::B64, mem(Reg::Rbp, result), Reg::Rax);
                    self.a.store(Size::B64, mem(Reg::Rbp, result + 8), Reg::Rdx);
                } else {
                    self.store_sized(mem(Reg::Rbp, result), Reg::Rax, tl.size);
                }
                let d = self.place(p, DEST)?;
                self.copy_mem(d.mem(0), mem(Reg::Rbp, result), tl.size);
                Ok(())
            }
            CastKind::FloatToFloat => {
                let double = self.load_float(a, Xmm(0))?;
                self.a.cvt_f_f(!double, Xmm(0), Xmm(0));
                let d = self.place(p, DEST)?;
                self.a.store_f(!double, d.mem(0), Xmm(0));
                Ok(())
            }
            CastKind::PtrToPtr | CastKind::Transmute => {
                // Wide to thin keeps the data pointer; same size copies.
                let fl = self.layout(from)?;
                let n = tl.size.min(fl.size);
                let tmp = self.alloc(fl.size, fl.align.max(1));
                self.store_operand(mem(Reg::Rbp, tmp), a, fl.size)?;
                let d = self.place(p, DEST)?;
                self.copy_mem(d.mem(0), mem(Reg::Rbp, tmp), n);
                Ok(())
            }
            CastKind::ReifyFnPointer => {
                let TyKind::FnDef(def, args) = *from.kind() else {
                    return Err(format!("reify `{from}`"));
                };
                let inst = self
                    .cx
                    .resolve_pointer(def, args)
                    .ok_or_else(|| format!("can't resolve `{}`", self.cx.tcx.def_path(def)))?;
                let sym = self.cx.symbol_for(inst);
                self.cx.request(inst);
                self.a.lea_rip(Reg::Rax, sym, 0);
                self.store_result(p, 8)
            }
            CastKind::ClosureFnPointer => {
                if !matches!(from.kind(), TyKind::Closure(..))
                    || !matches!(to.kind(), TyKind::FnPtr(_))
                {
                    return Err(format!(
                        "closure function-pointer cast from `{from}` to `{to}`"
                    ));
                }
                let inst = Instance {
                    kind: InstanceKind::ClosureFnPointerShim,
                    args: urc_ty::Args::from_tys(&[from, to]),
                };
                self.cx.request(inst);
                self.a.lea_rip(Reg::Rax, self.cx.symbol_for(inst), 0);
                self.store_result(p, 8)
            }
            CastKind::Unsize => self.unsize(p, a, from, to),
        }
    }

    fn unsize(&mut self, p: &Place, a: &Operand, from: Ty, to: Ty) -> Result<(), String> {
        let from_layout = self.layout(from)?;
        let to_layout = self.layout(to)?;
        let src = self.alloc(from_layout.size, from_layout.align);
        self.store_operand(mem(Reg::Rbp, src), a, from_layout.size)?;
        let dst = self.alloc(to_layout.size, to_layout.align);
        self.unsize_value(mem(Reg::Rbp, dst), mem(Reg::Rbp, src), from, to)?;
        let d = self.place(p, DEST)?;
        self.copy_mem(d.mem(0), mem(Reg::Rbp, dst), to_layout.size);
        Ok(())
    }

    /// Coerce a pointer, or a struct containing one, from a saved source value.
    /// The struct case handles Box/Unique/NonNull and preserves unchanged fields
    /// (including a nonzero-sized allocator) at their destination offsets.
    fn unsize_value(&mut self, dst: Mem, src: Mem, from: Ty, to: Ty) -> Result<(), String> {
        if from == to {
            let size = self.layout(from)?.size;
            self.copy_mem(dst, src, size);
            return Ok(());
        }
        let from_base = if let TyKind::Pat(base, _) = *from.kind() {
            base
        } else {
            from
        };
        let to_base = if let TyKind::Pat(base, _) = *to.kind() {
            base
        } else {
            to
        };
        if from_base != from || to_base != to {
            return self.unsize_value(dst, src, from_base, to_base);
        }
        if let (TyKind::Adt(f, fa), TyKind::Adt(t, ta)) = (*from.kind(), *to.kind())
            && f == t
        {
            let adt = self.cx.tcx.adt_def(f);
            if !adt.is_struct() {
                return Err(format!("unsizing a non-struct `{from}`"));
            }
            let fl = self.layout(from)?;
            let tl = self.layout(to)?;
            for (i, field) in adt.non_enum_variant().fields.iter().enumerate() {
                let field_from = self.mono(field.ty.subst(fa));
                let field_to = self.mono(field.ty.subst(ta));
                if self.layout(field_to)?.size == 0 {
                    continue;
                }
                self.unsize_value(
                    Mem {
                        disp: dst.disp + tl.field_offset(i) as i32,
                        ..dst
                    },
                    Mem {
                        disp: src.disp + fl.field_offset(i) as i32,
                        ..src
                    },
                    field_from,
                    field_to,
                )?;
            }
            return Ok(());
        }
        let (mut src_pointee, mut dst_pointee) = match (*from.kind(), *to.kind()) {
            (
                TyKind::Ref(f, _) | TyKind::RawPtr(f, _),
                TyKind::Ref(t, _) | TyKind::RawPtr(t, _),
            ) => (f, t),
            _ => return Err(format!("unsizing `{from}` to `{to}` isn't supported yet")),
        };
        // Struct unsizing carries the metadata of its final field, while the
        // data pointer continues to address the whole struct.
        for _ in 0..64 {
            let (TyKind::Adt(src, sa), TyKind::Adt(dst, da)) =
                (*src_pointee.kind(), *dst_pointee.kind())
            else {
                break;
            };
            if src != dst {
                break;
            }
            let adt = self.cx.tcx.adt_def(src);
            if !adt.is_struct() {
                break;
            }
            let Some(field) = adt.non_enum_variant().fields.last() else {
                break;
            };
            let s = self.mono(field.ty.subst(sa));
            let d = self.mono(field.ty.subst(da));
            if s == src_pointee || d == dst_pointee {
                break;
            }
            src_pointee = s;
            dst_pointee = d;
        }
        if let (TyKind::Dynamic(src_object), TyKind::Dynamic(dst_object)) =
            (*src_pointee.kind(), *dst_pointee.kind())
        {
            let original: Vec<_> = src_object
                .as_slice()
                .iter()
                .filter(|p| !matches!(p, urc_ty::ExistentialPredicate::AutoTrait(_)))
                .collect();
            let target: Vec<_> = dst_object
                .as_slice()
                .iter()
                .filter(|p| !matches!(p, urc_ty::ExistentialPredicate::AutoTrait(_)))
                .collect();
            // Without a principal trait only the head of the table is used, which all have.
            let removes_only_auto_traits = (original == target || target.is_empty())
                && dst_object
                    .as_slice()
                    .iter()
                    .filter(|p| matches!(p, urc_ty::ExistentialPredicate::AutoTrait(_)))
                    .all(|p| target.is_empty() || src_object.as_slice().contains(p));
            if removes_only_auto_traits {
                self.copy_mem(dst, src, 16);
                return Ok(());
            }
            if let Some(index) = urc_mir::vtable::upcasts(self.cx.tcx, src_object)
                .iter()
                .position(|object| object.principal() == dst_object.principal())
            {
                let slot = urc_mir::vtable::HEADER_WORDS
                    + urc_mir::vtable::methods(self.cx.tcx, src_pointee, src_object).len()
                    + index;
                self.a.load(Size::B64, Reg::Rax, src);
                self.a.store(Size::B64, dst, Reg::Rax);
                self.a.load(
                    Size::B64,
                    Reg::Rax,
                    Mem {
                        disp: src.disp + 8,
                        ..src
                    },
                );
                self.a
                    .load(Size::B64, Reg::Rax, mem(Reg::Rax, (slot * 8) as i32));
                self.a.store(
                    Size::B64,
                    Mem {
                        disp: dst.disp + 8,
                        ..dst
                    },
                    Reg::Rax,
                );
                return Ok(());
            }
        }
        self.a.load(Size::B64, Reg::Rax, src);
        self.a.store(Size::B64, dst, Reg::Rax);
        match (*src_pointee.kind(), *dst_pointee.kind()) {
            (TyKind::Array(_, n), TyKind::Slice(_)) => {
                self.a.mov_ri(Reg::Rax, self.cx.eval_const(n)? as u64);
            }
            (_, TyKind::Dynamic(object)) if !matches!(src_pointee.kind(), TyKind::Dynamic(_)) => {
                let symbol = self.cx.vtable_symbol(src_pointee, object)?;
                self.a.lea_rip(Reg::Rax, symbol, 0);
            }
            _ => {
                return Err(format!(
                    "unsizing to `{dst_pointee}` isn't supported yet (trait objects)"
                ));
            }
        }
        self.a.store(
            Size::B64,
            Mem {
                disp: dst.disp + 8,
                ..dst
            },
            Reg::Rax,
        );
        Ok(())
    }

    // ---------------------------------------------------------------------------------------
    // Enums

    /// Stores the discriminant in rdx:rax into a place of `size` bytes.
    fn store_discriminant(&mut self, p: &Place, size: u64) -> Result<(), String> {
        if size <= 8 {
            return self.store_result(p, size);
        }
        let slot = self.alloc(16, 16);
        self.a.store(Size::B64, mem(Reg::Rbp, slot), Reg::Rax);
        self.a.store(Size::B64, mem(Reg::Rbp, slot + 8), Reg::Rdx);
        let d = self.place(p, DEST)?;
        self.copy_mem(d.mem(0), mem(Reg::Rbp, slot), 16);
        Ok(())
    }

    /// Reads an enum's discriminant into rdx:rax, extended as its type is signed or not.
    fn read_discriminant(&mut self, src: &PlaceRef) -> Result<(), String> {
        let ty = src.ty;
        let TyKind::Adt(d, _) = *ty.kind() else {
            self.a.mov_ri(Reg::Rax, 0);
            self.a.mov_ri(Reg::Rdx, 0);
            return Ok(());
        };
        let adt = self.cx.tcx.adt_def(d);
        let wide_type = urc_mir::discriminant_ty(&adt);
        let discrs = urc_mir::discriminants(self.cx.tcx, &adt);
        match &src.layout.variants {
            Variants::Single { index } => {
                let v = discrs.get(*index as usize).copied().unwrap_or(0);
                self.a.mov_ri(Reg::Rax, v as u64);
                self.a.mov_ri(Reg::Rdx, (v >> 64) as u64);
            }
            Variants::Multiple {
                tag,
                encoding,
                tag_offset,
                ..
            } => {
                let size = tag.prim.size(8);
                if size == 16 {
                    let high = src.mem(*tag_offset as i32 + 8);
                    self.a.load(Size::B64, Reg::Rdx, high);
                }
                let signed = matches!(tag.prim, urc_mir::layout::Primitive::Int(_, true));
                self.load_ext(Reg::Rax, src.mem(*tag_offset as i32), size, signed);
                match encoding {
                    TagEncoding::Direct if size == 16 => {}
                    TagEncoding::Direct => self.extend_discriminant(wide_type),
                    TagEncoding::Niche {
                        untagged,
                        variants_start,
                        variants_end,
                        niche_start,
                    } => {
                        // `tag - niche_start` in range: a niche variant; otherwise the
                        // untagged one.
                        let mask = if size >= 8 {
                            u64::MAX
                        } else {
                            (1u64 << (size * 8)) - 1
                        };
                        self.a.mov_ri(Reg::Rcx, *niche_start as u64);
                        self.a.alu_rr(Alu::Sub, Size::B64, Reg::Rax, Reg::Rcx);
                        if mask != u64::MAX {
                            self.a.mov_ri(Reg::Rcx, mask);
                            self.a.alu_rr(Alu::And, Size::B64, Reg::Rax, Reg::Rcx);
                        }
                        if size == 16 {
                            // A difference with a high half is out of every range.
                            self.a.mov_ri(Reg::Rcx, (*niche_start >> 64) as u64);
                            self.a.alu_rr(Alu::Sbb, Size::B64, Reg::Rdx, Reg::Rcx);
                            self.a.mov_ri(Reg::Rcx, u64::MAX);
                            self.a.alu_ri(Alu::Cmp, Size::B64, Reg::Rdx, 0);
                            self.a.cmov(Cond::Ne, Reg::Rax, Reg::Rcx);
                        }
                        // Compute the niche result before the comparison: ADD
                        // must not overwrite the flags consumed by CMOV/CSEL.
                        self.a.mov_rr(Size::B64, Reg::Rdx, Reg::Rax);
                        self.a
                            .alu_ri(Alu::Add, Size::B64, Reg::Rdx, *variants_start as i32);
                        let range = (variants_end - variants_start) as u64;
                        self.a.mov_ri(Reg::Rcx, range);
                        self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rax, Reg::Rcx);
                        self.a.mov_ri(
                            Reg::Rax,
                            discrs.get(*untagged as usize).copied().unwrap_or(0) as u64,
                        );
                        self.a.cmov(Cond::Be, Reg::Rax, Reg::Rdx);
                        self.extend_discriminant(wide_type);
                    }
                }
            }
        }
        Ok(())
    }

    /// Extends the discriminant in rax into rdx.
    fn extend_discriminant(&mut self, ty: Ty) {
        if ty.is_signed() {
            self.a.mov_rr(Size::B64, Reg::Rdx, Reg::Rax);
            self.a.shift_ri(Shift::Sar, Size::B64, Reg::Rdx, 63);
        } else {
            self.a.mov_ri(Reg::Rdx, 0);
        }
    }

    /// Writes the tag for variant `v` of the enum at `d`.
    fn write_tag(&mut self, d: &PlaceRef, v: u32) -> Result<(), String> {
        let TyKind::Adt(def, _) = *d.ty.kind() else {
            return Ok(());
        };
        let full = self.layout(d.ty)?;
        let Variants::Multiple {
            tag,
            encoding,
            tag_offset,
            ..
        } = &full.variants
        else {
            return Ok(());
        };
        let size = tag.prim.size(8);
        let value = match encoding {
            TagEncoding::Direct => {
                let adt = self.cx.tcx.adt_def(def);
                let discrs = urc_mir::discriminants(self.cx.tcx, &adt);
                discrs.get(v as usize).copied().unwrap_or(0) as u128
            }
            TagEncoding::Niche {
                untagged,
                variants_start,
                niche_start,
                ..
            } => {
                if v == *untagged {
                    return Ok(());
                }
                niche_start.wrapping_add((v - variants_start) as u128)
            }
        };
        let mask = if size >= 16 {
            u128::MAX
        } else {
            (1u128 << (size * 8)) - 1
        };
        self.store_imm(d.mem(*tag_offset as i32), value & mask, size);
        Ok(())
    }

    fn aggregate(
        &mut self,
        p: &Place,
        kind: &AggregateKind,
        ops: &[Operand],
        dl: &Arc<Layout>,
    ) -> Result<(), String> {
        match kind {
            AggregateKind::Adt(def, v, _, active) => {
                let adt = self.cx.tcx.adt_def(*def);
                let vl = self.cx.lcx.variant_layout(dl, *v);
                for (i, op) in ops.iter().enumerate() {
                    let field = active.map_or(i, |f| f as usize);
                    let off = if adt.is_union() {
                        0
                    } else {
                        vl.field_offset(field) as i32
                    };
                    let ft = self.operand_ty(op);
                    let size = self.layout(ft)?.size;
                    let tmp = self.alloc(size, 8);
                    self.store_operand(mem(Reg::Rbp, tmp), op, size)?;
                    let d = self.place(p, DEST)?;
                    self.copy_mem(d.mem(off), mem(Reg::Rbp, tmp), size);
                }
                if adt.is_enum() {
                    let d = self.place(p, DEST)?;
                    self.write_tag(&d, *v)?;
                }
                Ok(())
            }
            AggregateKind::Array(elem) => {
                let el = self.layout(self.mono(*elem))?;
                let stride = el.size.next_multiple_of(el.align) as i32;
                for (i, op) in ops.iter().enumerate() {
                    let tmp = self.alloc(el.size, el.align);
                    self.store_operand(mem(Reg::Rbp, tmp), op, el.size)?;
                    let d = self.place(p, DEST)?;
                    self.copy_mem(d.mem(i as i32 * stride), mem(Reg::Rbp, tmp), el.size);
                }
                Ok(())
            }
            AggregateKind::Coroutine(c, args) => {
                for (i, op) in ops.iter().enumerate() {
                    let size = self.layout(self.operand_ty(op))?.size;
                    let tmp = self.alloc(size, 8);
                    self.store_operand(mem(Reg::Rbp, tmp), op, size)?;
                    let d = self.place(p, DEST)?;
                    self.copy_mem(d.mem(dl.field_offset(i) as i32), mem(Reg::Rbp, tmp), size);
                }
                let body = self.cx.lcx.coroutine_body(*c);
                let d = self.place(p, DEST)?;
                let size = self.layout(body.fields[body.captures])?.size;
                self.store_imm(d.mem(dl.field_offset(body.captures) as i32), 0, size);
                for (i, node) in body.drops.iter().enumerate() {
                    if !node.tracked {
                        continue;
                    }
                    self.store_imm(
                        d.mem(dl.field_offset(body.captures + 1 + body.saved + i) as i32),
                        u128::from(i < body.captures),
                        1,
                    );
                }
                let _ = args;
                Ok(())
            }
            AggregateKind::Tuple | AggregateKind::Closure(..) | AggregateKind::RawPtr(..) => {
                for (i, op) in ops.iter().enumerate() {
                    let off = dl.field_offset(i) as i32;
                    let ft = self.operand_ty(op);
                    let size = self.layout(ft)?.size;
                    let tmp = self.alloc(size, 8);
                    self.store_operand(mem(Reg::Rbp, tmp), op, size)?;
                    let d = self.place(p, DEST)?;
                    self.copy_mem(d.mem(off), mem(Reg::Rbp, tmp), size);
                }
                Ok(())
            }
        }
    }

    // ---------------------------------------------------------------------------------------
    // Terminators

    pub(crate) fn jump(&mut self, target: BasicBlock) {
        if target.index() != self.next_block {
            self.a.jmp(self.labels[target.index()]);
        }
    }

    fn terminator(&mut self, t: &Terminator) -> Result<(), String> {
        match &t.kind {
            TerminatorKind::Goto(b) => self.jump(*b),
            TerminatorKind::SwitchInt {
                discr,
                targets,
                otherwise,
            } => {
                let ty = self.operand_ty(discr);
                if self.layout(ty)?.size == 16 {
                    let slot = self.alloc(16, 16);
                    self.store_operand(mem(Reg::Rbp, slot), discr, 16)?;
                    self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, slot));
                    self.a.load(Size::B64, Reg::Rdx, mem(Reg::Rbp, slot + 8));
                    for (v, b) in targets {
                        let next = self.a.new_label();
                        self.a.mov_ri(Reg::Rcx, *v as u64);
                        self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rax, Reg::Rcx);
                        self.a.jcc(Cond::Ne, next);
                        self.a.mov_ri(Reg::Rcx, (*v >> 64) as u64);
                        self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rdx, Reg::Rcx);
                        let l = self.labels[b.index()];
                        self.a.jcc(Cond::E, l);
                        self.a.bind(next);
                    }
                    self.jump(*otherwise);
                    return Ok(());
                }
                let value = if self.arm() {
                    self.int(discr, Reg::Rax)?
                } else {
                    self.load_scalar(discr, Reg::Rax)?;
                    Reg::Rax
                };
                for (i, (v, b)) in targets.iter().enumerate() {
                    let v = if ty.is_signed() {
                        urc_ty::consteval::sext(*v, ty, self.cx.tcx.pointer_width) as i64
                    } else {
                        *v as i64
                    };
                    if v >= i32::MIN as i64 && v <= i32::MAX as i64 {
                        self.a.alu_ri(Alu::Cmp, Size::B64, value, v as i32);
                    } else {
                        self.a.mov_ri(Reg::Rcx, v as u64);
                        self.a.alu_rr(Alu::Cmp, Size::B64, value, Reg::Rcx);
                    }
                    if self.arm() && i + 1 == targets.len() {
                        self.branch(Cond::E, *b, *otherwise);
                        return Ok(());
                    }
                    let l = self.labels[b.index()];
                    self.a.jcc(Cond::E, l);
                }
                self.jump(*otherwise);
            }
            TerminatorKind::Return => self.ret()?,
            TerminatorKind::Unreachable => self.a.ud2(),
            TerminatorKind::Resume if self.cx.nounwind(self.inst) => {
                self.cx.terminate(&mut self.a, "panic_cannot_unwind");
            }
            TerminatorKind::Resume => {
                let argument = self.arg_regs()[0];
                self.a
                    .load(Size::B64, argument, mem(Reg::Rbp, self.exception_slot));
                let before = self.a.new_label();
                self.a.bind(before);
                self.regions.push((before, None));
                self.a.call_sym(crate::unwind::RESUME);
                self.a.ud2();
            }
            TerminatorKind::Terminate => {
                self.cx.terminate(&mut self.a, "panic_in_cleanup");
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
            } => {
                self.call(func, args, destination, t.span)?;
                self.settle();
                match target {
                    Some(b) => self.jump(*b),
                    None => self.a.ud2(),
                }
            }
            TerminatorKind::Drop {
                place,
                target,
                shallow,
            } => {
                let ty = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, place));
                if self.cx.needs_drop(ty) {
                    let mut pr = self.place(place, DEST)?;
                    if pr.meta.is_none() && self.packing(place) < pr.layout.align {
                        // `drop` gets a reference: an aligned one, to a copy.
                        let slot = self.alloc(pr.layout.size, pr.layout.align);
                        self.copy_mem(mem(Reg::Rbp, slot), pr.mem(0), pr.layout.size);
                        (pr.base, pr.disp) = (Base::Rbp, slot);
                    }
                    let arg = self.arg_regs()[0];
                    if matches!(ty.kind(), TyKind::Dynamic(_)) {
                        let meta = pr.meta.ok_or("dynamic drop without a vtable")?;
                        self.a.load(Size::B64, Reg::Rcx, mem(meta, 0));
                        let done = self.a.new_label();
                        self.a.test_rr(Size::B64, Reg::Rcx, Reg::Rcx);
                        self.a.jcc(Cond::E, done);
                        self.a.lea(arg, pr.mem(0));
                        self.a.call_r(Reg::Rcx);
                        self.a.bind(done);
                    } else {
                        let symbol = self.cx.drop_glue_symbol_for(ty, *shallow);
                        self.a.lea(arg, pr.mem(0));
                        if let Some(metadata) = pr.meta {
                            self.a.mov_rr(Size::B64, self.arg_regs()[1], metadata);
                        }
                        self.a.call_sym(symbol);
                    }
                }
                self.jump(*target);
            }
            TerminatorKind::Assert {
                cond,
                expected,
                msg,
                target,
            } => {
                self.load_scalar(cond, Reg::Rax)?;
                self.a.test_rr(Size::B8, Reg::Rax, Reg::Rax);
                if self.arm() {
                    let fail = self.a.new_label();
                    self.a.jcc(if *expected { Cond::E } else { Cond::Ne }, fail);
                    self.cold.push((fail, t.clone(), self.scope));
                    self.jump(*target);
                    return Ok(());
                }
                let l = self.labels[target.index()];
                self.a.jcc(if *expected { Cond::Ne } else { Cond::E }, l);
                self.panic_for(msg, t.span)?;
            }
            TerminatorKind::InlineAsm {
                asm,
                operands,
                destination,
                labels,
            } => self.inline_asm(asm, operands, *destination, labels)?,
        }
        Ok(())
    }

    /// Where an argument that can't go to registers is in the frame.
    fn argument_memory(
        &mut self,
        slot: Option<i32>,
        operand: &Operand,
        layout: &Layout,
    ) -> Result<i32, String> {
        match slot {
            Some(slot) => Ok(slot),
            None => self.argument_slot(operand, layout),
        }
    }

    /// A copy of an argument in the frame.
    fn argument_slot(&mut self, operand: &Operand, layout: &Layout) -> Result<i32, String> {
        let slot = self.alloc(layout.size.max(8), layout.align.max(8));
        self.store_operand(mem(Reg::Rbp, slot), operand, layout.size)?;
        Ok(slot)
    }

    /// A failed assertion: the core panic function for it if there is one, else a trap.
    fn panic_for(&mut self, msg: &AssertKind, span: Span) -> Result<(), String> {
        let name = match msg {
            AssertKind::BoundsCheck { .. } => "panic_bounds_check",
            AssertKind::Overflow(BinOp::Add) => "panic_const_add_overflow",
            AssertKind::Overflow(BinOp::Sub) => "panic_const_sub_overflow",
            AssertKind::Overflow(BinOp::Mul) => "panic_const_mul_overflow",
            AssertKind::Overflow(BinOp::Div) => "panic_const_div_overflow",
            AssertKind::Overflow(BinOp::Rem) => "panic_const_rem_overflow",
            AssertKind::Overflow(BinOp::Shl) => "panic_const_shl_overflow",
            AssertKind::Overflow(BinOp::Shr) => "panic_const_shr_overflow",
            AssertKind::OverflowNeg => "panic_const_neg_overflow",
            AssertKind::DivisionByZero => "panic_const_div_by_zero",
            AssertKind::RemainderByZero => "panic_const_rem_by_zero",
            AssertKind::ResumedAfterReturn => "panic_const_async_fn_resumed",
            AssertKind::ResumedAfterPanic => "panic_const_async_fn_resumed_panic",
            AssertKind::MisalignedPointerDereference { .. } => {
                "panic_misaligned_pointer_dereference"
            }
            AssertKind::NullPointerDereference => "panic_null_pointer_dereference",
            AssertKind::NullReferenceConstructed => "panic_null_reference_constructed",
            AssertKind::InvalidEnumConstruction(_) => "panic_invalid_enum_construction",
            AssertKind::Overflow(_) => "",
        };
        let name = match self.cx.tcx.lang_item(name) {
            // Before Rust 1.100 these were the same.
            None if matches!(msg, AssertKind::NullReferenceConstructed) => {
                "panic_null_pointer_dereference"
            }
            _ => name,
        };
        let Some(def) = self.cx.tcx.lang_item(name).filter(|&d| {
            self.cx.tcx.hir.def_kind(d) == DefKind::Fn && self.cx.tcx.generics_of(d).count() == 0
        }) else {
            self.a.ud2();
            return Ok(());
        };
        let inst = Instance::item(def, urc_ty::Args::EMPTY);
        let mut sym = self.cx.symbol_for(inst);
        self.cx.request(inst);
        let arguments = match msg {
            AssertKind::BoundsCheck { len, index } => Some((index, len)),
            AssertKind::MisalignedPointerDereference { required, found } => Some((required, found)),
            _ => None,
        };
        if let Some((first, second)) = arguments {
            self.load_scalar(first, Reg::Rax)?;
            self.a.push(Reg::Rax);
            self.load_scalar(second, self.arg_regs()[1])?;
            self.a.pop(self.arg_regs()[0]);
        }
        if let AssertKind::InvalidEnumConstruction(tag) = msg {
            let slot = self.alloc(16, 16);
            self.store_operand(mem(Reg::Rbp, slot), tag, 16)?;
            for (i, half) in [slot, slot + 8].into_iter().enumerate() {
                (self.a).load(Size::B64, self.arg_regs()[i], mem(Reg::Rbp, half));
            }
        }
        if self.cx.tracked_definition(inst).is_some() {
            self.load_caller_location(self.caller_register(), span)?;
            sym = tracked_symbol(sym);
        }
        self.a.call_sym(sym);
        self.a.ud2();
        Ok(())
    }

    fn ret(&mut self) -> Result<(), String> {
        match self.ret_mode.clone() {
            PassMode::Ignore => {}
            PassMode::Direct(classes) => {
                let l = self.layout(self.tys[0])?;
                if let Loc::Home(_) = self.loc[0] {
                    let mut gpr = [Reg::Rax, Reg::Rdx].into_iter();
                    let mut xmm = 0;
                    let value = Operand::Copy(Place::ret());
                    let pieces: Vec<_> = (0..classes.len())
                        .map(|k| self.piece(self.tys[0], &l, k, classes.len(), self.c_abi))
                        .collect();
                    if pieces
                        .iter()
                        .all(|&(offset, size)| self.has_piece(offset, size))
                    {
                        for (&(offset, size), class) in pieces.iter().zip(&classes) {
                            match class {
                                RegClass::Int => {
                                    let r = gpr.next().unwrap();
                                    self.load_direct(&value, offset, size, ArgReg::Int(r))?;
                                    if self.c_abi && self.tys[0].is_signed() && size < 4 {
                                        self.a.sx_rr(Size::from_bytes(size), r, r);
                                    }
                                }
                                RegClass::Sse => {
                                    let x = ArgReg::Float(Xmm(xmm));
                                    self.load_direct(&value, offset, size, x)?;
                                    xmm += 1;
                                }
                            }
                        }
                        self.leave();
                        return Ok(());
                    }
                }
                let off = match self.loc[0] {
                    Loc::Stack(off) => off,
                    Loc::Home(home) => self.shadow(Local::RETURN, home, false),
                    _ => return Err("return slot".into()),
                };
                let mut gpr = [Reg::Rax, Reg::Rdx].into_iter();
                let mut xmm = 0u8;
                for (k, c) in classes.iter().enumerate() {
                    let (o, size) = self.piece(self.tys[0], &l, k, classes.len(), self.c_abi);
                    match c {
                        RegClass::Int => {
                            let r = gpr.next().unwrap();
                            self.load_sized(r, mem(Reg::Rbp, off + o), size);
                            if self.c_abi && self.tys[0].is_signed() && size < 4 {
                                self.a.sx_rr(Size::from_bytes(size), r, r);
                            }
                        }
                        RegClass::Sse => {
                            self.a.load_f(size == 8, Xmm(xmm), mem(Reg::Rbp, off + o));
                            xmm += 1;
                        }
                    }
                }
            }
            PassMode::Indirect | PassMode::Stack => {
                if let Loc::Indirect(slot) = self.loc[0] {
                    self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, slot));
                }
            }
        }
        self.leave();
        Ok(())
    }

    /// Whether the return value has a register with just this piece.
    fn has_piece(&self, offset: i32, size: u64) -> bool {
        let fits = |part: homes::Part| (part.offset, part.size) == (offset, size);
        match self.loc[0] {
            Loc::Home(Home::One(a)) => fits(a),
            Loc::Home(Home::Two(a, b)) => fits(a) || fits(b),
            Loc::Home(Home::Float(_, double)) => (offset, size) == (0, if double { 8 } else { 4 }),
            _ => false,
        }
    }

    /// The alignment that is left of a place in packed structs.
    fn packing(&self, place: &Place) -> u64 {
        let mut ty = self.tys[place.local.index()];
        let mut align = u64::MAX;
        for projection in &place.projection {
            if *projection == PlaceElem::Deref {
                align = u64::MAX;
            } else if let TyKind::Adt(def, _) = *ty.kind()
                && let Some(packed) = self.cx.tcx.adt_def(def).repr.packed
            {
                align = align.min(packed);
            }
            ty = self.mono(urc_mir::mono::projection_ty(self.cx.tcx, ty, projection));
        }
        align
    }

    fn leave(&mut self) {
        self.a.restore_registers(self.saved);
        self.a.epilogue();
    }

    fn call(
        &mut self,
        func: &Operand,
        args: &[Operand],
        dest: &Place,
        span: Span,
    ) -> Result<(), String> {
        let fty = self.operand_ty(func);
        enum Target {
            Sym(Name),
            Tracked(Name),
            Ptr,
            Virtual { index: usize, tracked: bool },
        }
        let (target, sig_abi, c_variadic, fixed_count) = match *fty.kind() {
            TyKind::FnDef(def, fargs) => {
                if matches!(
                    self.cx.tcx.hir.name(def).as_str(),
                    "__rust_no_alloc_shim_is_unstable_v2" | "__rust_alloc_error_handler"
                ) && self.cx.tcx.def_path(def).starts_with("alloc::alloc::")
                {
                    if self.cx.tcx.hir.name(def).as_str() == "__rust_alloc_error_handler" {
                        self.a.call_sym(Name::intern("abort"));
                        self.a.ud2();
                    }
                    return Ok(());
                }
                if self.cx.tcx.lang_item("drop_glue") == Some(def) {
                    let ty = fargs.ty(0);
                    if self.cx.needs_drop(ty) {
                        if matches!(ty.kind(), TyKind::Dynamic(_)) {
                            let slot = self.alloc(16, 8);
                            self.store_operand(mem(Reg::Rbp, slot), &args[0], 16)?;
                            self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, slot + 8));
                            self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rcx, 0));
                            let done = self.a.new_label();
                            self.a.test_rr(Size::B64, Reg::Rcx, Reg::Rcx);
                            self.a.jcc(Cond::E, done);
                            self.a
                                .load(Size::B64, self.arg_regs()[0], mem(Reg::Rbp, slot));
                            self.a.call_r(Reg::Rcx);
                            self.a.bind(done);
                        } else {
                            if self.layout(self.operand_ty(&args[0]))?.size == 16 {
                                let pointer = self.alloc(16, 8);
                                self.store_operand(mem(Reg::Rbp, pointer), &args[0], 16)?;
                                self.a
                                    .load(Size::B64, self.arg_regs()[0], mem(Reg::Rbp, pointer));
                                self.a.load(
                                    Size::B64,
                                    self.arg_regs()[1],
                                    mem(Reg::Rbp, pointer + 8),
                                );
                            } else {
                                self.load_scalar(&args[0], self.arg_regs()[0])?;
                            }
                            self.a.call_sym(self.cx.drop_glue_symbol(ty));
                        }
                    }
                    return Ok(());
                }
                let Some(mut inst) = self.cx.resolve(def, fargs) else {
                    if std::env::var_os("URC_DEBUG_MONO").is_some() {
                        eprintln!(
                            "unresolved mono call: {} {:?}, in {:?}",
                            self.cx.tcx.def_path(def),
                            fargs.as_slice(),
                            self.inst
                        );
                        eprintln!("instance arguments: {:?}", self.inst.args.as_slice());
                        for arg in fargs.as_slice() {
                            if let Some(t) = arg.as_ty() {
                                if let TyKind::Closure(_, a) = *t.kind() {
                                    eprintln!(
                                        "closure args: {:?}, signature {:?}",
                                        a.as_slice(),
                                        urc_ty::traits::closure_sig_from_args(a)
                                    );
                                }
                            }
                        }
                    }
                    return Err(format!(
                        "can't resolve the call to `{}` with {:?}",
                        self.cx.tcx.def_path(def),
                        fargs.as_slice()
                    ));
                };
                if let InstanceKind::Intrinsic(d) = inst.kind {
                    let name = self.cx.tcx.hir.name(d);
                    if !crate::intrinsics::uses_library_body(name.as_str()) {
                        return self.intrinsic_named(name.as_str(), d, inst.args, args, dest, span);
                    }
                    inst.kind = InstanceKind::Item(d);
                }
                if let InstanceKind::Foreign(_) = inst.kind {
                    let symbol = self.cx.symbol_for(inst);
                    match symbol.as_str() {
                        "llvm.aarch64.crc32b"
                        | "llvm.aarch64.crc32h"
                        | "llvm.aarch64.crc32w"
                        | "llvm.aarch64.crc32x"
                        | "llvm.aarch64.crc32cb"
                        | "llvm.aarch64.crc32ch"
                        | "llvm.aarch64.crc32cw"
                        | "llvm.aarch64.crc32cx" => {
                            let bytes = match symbol.as_str().as_bytes().last() {
                                Some(b'b') => 1,
                                Some(b'h') => 2,
                                Some(b'w') => 4,
                                _ => 8,
                            };
                            let output =
                                self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                            if !self.arm()
                                || args.len() != 2
                                || self.layout(output)?.size != 4
                                || self.layout(self.operand_ty(&args[0]))?.size != 4
                                || self.layout(self.operand_ty(&args[1]))?.size
                                    != if bytes == 8 { 8 } else { 4 }
                            {
                                return Err("invalid ARM CRC intrinsic signature".into());
                            }
                            let accumulator = self.alloc(8, 8);
                            self.load_scalar(&args[0], Reg::Rax)?;
                            self.a
                                .store(Size::B64, mem(Reg::Rbp, accumulator), Reg::Rax);
                            self.load_scalar(&args[1], Reg::Rdx)?;
                            self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, accumulator));
                            let Asm::Arm(a) = &mut self.a else {
                                unreachable!()
                            };
                            a.crc32(
                                Reg::Rax,
                                Reg::Rax,
                                Reg::Rdx,
                                bytes,
                                symbol.as_str().starts_with("llvm.aarch64.crc32c"),
                            );
                            return self.store_result(dest, 4);
                        }
                        "llvm.aarch64.crypto.sha1c"
                        | "llvm.aarch64.crypto.sha1h"
                        | "llvm.aarch64.crypto.sha1m"
                        | "llvm.aarch64.crypto.sha1p"
                        | "llvm.aarch64.crypto.sha1su0"
                        | "llvm.aarch64.crypto.sha1su1"
                        | "llvm.aarch64.crypto.sha256h"
                        | "llvm.aarch64.crypto.sha256h2"
                        | "llvm.aarch64.crypto.sha256su0"
                        | "llvm.aarch64.crypto.sha256su1"
                        | "llvm.aarch64.crypto.sha512h"
                        | "llvm.aarch64.crypto.sha512h2"
                        | "llvm.aarch64.crypto.sha512su0"
                        | "llvm.aarch64.crypto.sha512su1"
                        | "llvm.aarch64.neon.addp.v2i32"
                        | "llvm.aarch64.neon.uaddlp.v4i32.v8i16"
                        | "llvm.aarch64.neon.uaddlp.v8i16.v16i8"
                        | "llvm.aarch64.neon.tbl1.v16i8"
                        | "llvm.aarch64.neon.pmull64" => {
                            let (size, count, instruction) = match symbol.as_str() {
                                "llvm.aarch64.crypto.sha1c" => (16, 3, 0x5e1d03fe),
                                "llvm.aarch64.crypto.sha1h" => (4, 1, 0x5e280bde),
                                "llvm.aarch64.crypto.sha1m" => (16, 3, 0x5e1d23fe),
                                "llvm.aarch64.crypto.sha1p" => (16, 3, 0x5e1d13fe),
                                "llvm.aarch64.crypto.sha1su0" => (16, 3, 0x5e1d33fe),
                                "llvm.aarch64.crypto.sha1su1" => (16, 2, 0x5e281bfe),
                                "llvm.aarch64.crypto.sha256h" => (16, 3, 0x5e1d43fe),
                                "llvm.aarch64.crypto.sha256h2" => (16, 3, 0x5e1d53fe),
                                "llvm.aarch64.crypto.sha256su0" => (16, 2, 0x5e282bfe),
                                "llvm.aarch64.crypto.sha256su1" => (16, 3, 0x5e1d63fe),
                                "llvm.aarch64.crypto.sha512h" => (16, 3, 0xce7d83fe),
                                "llvm.aarch64.crypto.sha512h2" => (16, 3, 0xce7d87fe),
                                "llvm.aarch64.crypto.sha512su0" => (16, 2, 0xcec083fe),
                                "llvm.aarch64.crypto.sha512su1" => (16, 3, 0xce7d8bfe),
                                "llvm.aarch64.neon.addp.v2i32" => (8, 2, 0x0ebfbfde),
                                "llvm.aarch64.neon.uaddlp.v4i32.v8i16" => (16, 1, 0x6e602bde),
                                "llvm.aarch64.neon.tbl1.v16i8" => (16, 2, 0x4e1f03de),
                                "llvm.aarch64.neon.pmull64" => (16, 2, 0x0effe3de),
                                _ => (16, 1, 0x6e202bde),
                            };
                            let input_size = |index: usize| match symbol.as_str() {
                                "llvm.aarch64.neon.pmull64" => 8,
                                // The hash's fifth word.
                                "llvm.aarch64.crypto.sha1c"
                                | "llvm.aarch64.crypto.sha1m"
                                | "llvm.aarch64.crypto.sha1p"
                                    if index == 1 =>
                                {
                                    4
                                }
                                _ => size,
                            };
                            let output_ty =
                                self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                            if !self.arm()
                                || args.len() != count
                                || self.layout(output_ty)?.size != size
                                || args.iter().enumerate().any(|(index, arg)| {
                                    !self
                                        .layout(self.operand_ty(arg))
                                        .is_ok_and(|layout| layout.size == input_size(index))
                                })
                            {
                                return Err("invalid ARM NEON intrinsic signature".into());
                            }
                            let mut sources = Vec::with_capacity(count);
                            for (index, argument) in args.iter().enumerate() {
                                let bytes = input_size(index);
                                let slot = self.alloc(bytes, 16);
                                self.store_operand(mem(Reg::Rbp, slot), argument, bytes)?;
                                sources.push((mem(Reg::Rbp, slot), bytes));
                            }
                            let result = self.alloc(size, 16);
                            let Asm::Arm(a) = &mut self.a else {
                                unreachable!()
                            };
                            a.neon_operation(mem(Reg::Rbp, result), &sources, size, instruction);
                            let destination = self.place(dest, DEST)?;
                            self.copy_mem(destination.mem(0), mem(Reg::Rbp, result), size);
                            return Ok(());
                        }
                        "llvm.aarch64.neon.sqdmulh.v2i32"
                        | "llvm.aarch64.neon.sqdmulh.v4i32"
                        | "llvm.aarch64.neon.sqdmulh.v8i16"
                        | "llvm.aarch64.neon.umaxp.v16i8" => {
                            let (size, opcode) = match symbol.as_str() {
                                "llvm.aarch64.neon.sqdmulh.v2i32" => (8, 0x0ea0b400),
                                "llvm.aarch64.neon.sqdmulh.v4i32" => (16, 0x4ea0b400),
                                "llvm.aarch64.neon.sqdmulh.v8i16" => (16, 0x4e60b400),
                                _ => (16, 0x6e20a400),
                            };
                            let output_ty =
                                self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                            if !self.arm()
                                || args.len() != 2
                                || self.layout(output_ty)?.size != size
                                || args.iter().any(|arg| {
                                    !self
                                        .layout(self.operand_ty(arg))
                                        .is_ok_and(|layout| layout.size == size)
                                })
                            {
                                return Err("invalid ARM NEON binary intrinsic signature".into());
                            }
                            let left = self.alloc(size, 16);
                            let right = self.alloc(size, 16);
                            let result = self.alloc(size, 16);
                            self.store_operand(mem(Reg::Rbp, left), &args[0], size)?;
                            self.store_operand(mem(Reg::Rbp, right), &args[1], size)?;
                            let Asm::Arm(a) = &mut self.a else {
                                unreachable!()
                            };
                            a.neon_binary(
                                mem(Reg::Rbp, result),
                                mem(Reg::Rbp, left),
                                mem(Reg::Rbp, right),
                                size,
                                opcode,
                            );
                            let destination = self.place(dest, DEST)?;
                            self.copy_mem(destination.mem(0), mem(Reg::Rbp, result), size);
                            return Ok(());
                        }
                        "llvm.aarch64.isb" | "llvm.aarch64.dmb" | "llvm.aarch64.dsb" => {
                            if args.len() != 1 {
                                return Err("ARM barrier requires one constant domain".into());
                            }
                            let domain = self.constant_bits(&args[0])?;
                            if !matches!(domain, 1..=3 | 5..=7 | 9..=11 | 13..=15)
                                || (symbol == "llvm.aarch64.isb" && domain != 15)
                            {
                                return Err("invalid ARM barrier domain".into());
                            }
                            let Asm::Arm(a) = &mut self.a else {
                                return Err("ARM barrier on a non-ARM target".into());
                            };
                            let opcode = match symbol.as_str() {
                                "llvm.aarch64.isb" => 0xd50330df,
                                "llvm.aarch64.dmb" => 0xd50330bf,
                                _ => 0xd503309f,
                            };
                            a.barrier(opcode, domain as u8);
                            return Ok(());
                        }
                        "llvm.x86.sse2.pause" if args.is_empty() => {
                            let Asm::X86(a) = &mut self.a else {
                                return Err("x86 PAUSE on a non-x86 target".into());
                            };
                            a.code.extend_from_slice(&[0xf3, 0x90]);
                            return Ok(());
                        }
                        _ => {}
                    }
                }
                let target = if let InstanceKind::Virtual(method) = inst.kind {
                    let self_ty = inst.args.ty(0);
                    let TyKind::Dynamic(object) = *self_ty.kind() else {
                        return Err("virtual method without a trait object".into());
                    };
                    let slot = urc_mir::vtable::slot(self.cx.tcx, object, method, inst.args)
                        .ok_or_else(|| {
                            format!(
                                "method `{}` is not callable through `{self_ty}`",
                                self.cx.tcx.def_path(method)
                            )
                        })?;
                    Target::Virtual {
                        index: slot,
                        tracked: self
                            .cx
                            .tracked_definition(Instance::item(method, fargs))
                            .is_some(),
                    }
                } else {
                    self.cx.request(inst);
                    let symbol = self.cx.symbol_for(inst);
                    if self.cx.tracked_definition(inst).is_some() {
                        Target::Tracked(tracked_symbol(symbol))
                    } else {
                        Target::Sym(symbol)
                    }
                };
                let sig = self.cx.tcx.fn_sig(def);
                (target, sig.abi, sig.c_variadic, sig.inputs().len())
            }
            TyKind::Closure(c, cargs) => {
                let inst = Instance {
                    kind: InstanceKind::Closure(c),
                    args: cargs,
                };
                self.cx.request(inst);
                (
                    Target::Sym(self.cx.symbol_for(inst)),
                    FnAbi::Rust,
                    false,
                    args.len(),
                )
            }
            TyKind::FnPtr(sig) => (Target::Ptr, sig.abi, sig.c_variadic, sig.inputs().len()),
            _ => return Err(format!("call of `{fty}`")),
        };
        let c_abi = sig_abi.uses_c_calling_convention();
        let dty = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
        let dl = self.layout(dty)?;
        let mut ret_mode = self.classify_abi(dty, &dl, c_abi);
        if ret_mode == PassMode::Stack {
            ret_mode = PassMode::Indirect;
        }
        // 1. Every argument into a frame temporary (the function pointer too).
        let receiver_slot = if matches!(target, Target::Virtual { .. }) {
            let receiver = args.first().ok_or("virtual call without a receiver")?;
            let s = self.alloc(16, 8);
            self.store_virtual_receiver(s, receiver)?;
            Some(s)
        } else {
            None
        };
        let fptr_slot = if let Target::Virtual { index, .. } = target {
            let s = receiver_slot.unwrap();
            self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, s + 8));
            self.a.load(
                Size::B64,
                Reg::Rax,
                mem(
                    Reg::Rax,
                    ((urc_mir::vtable::HEADER_WORDS + index) * 8) as i32,
                ),
            );
            // Keep the data address for the argument and reuse the metadata
            // slot for the function address. Evaluate the receiver only once.
            self.a.store(Size::B64, mem(Reg::Rbp, s + 8), Reg::Rax);
            Some(s + 8)
        } else if matches!(target, Target::Ptr) {
            let s = self.alloc(8, 8);
            self.store_operand(mem(Reg::Rbp, s), func, 8)?;
            Some(s)
        } else {
            None
        };
        // Those that are at hand already go to their registers directly.
        let mut temps: Vec<(Option<i32>, Arc<Layout>, Ty)> = Vec::with_capacity(args.len());
        for (index, a) in args.iter().enumerate() {
            // The implementation takes &Concrete; the vtable pointer stays at
            // the call site, and only the receiver's data pointer is passed.
            let t = if index == 0 && matches!(target, Target::Virtual { .. }) {
                Ty::ptr(Ty::UNIT, urc_hir::Mutability::Mut)
            } else {
                self.operand_ty(a)
            };
            let l = self.layout(t)?;
            if index == 0
                && let Some(slot) = receiver_slot
            {
                temps.push((Some(slot), l, t));
                continue;
            }
            let direct = match self.classify_abi(t, &l, c_abi) {
                PassMode::Direct(classes) if self.arm() && self.is_direct(a) => {
                    let n = classes.len();
                    (0..n).all(|k| {
                        let (offset, size) = self.piece(t, &l, k, n, c_abi);
                        self.holds_piece(a, offset, size)
                    })
                }
                _ => false,
            };
            if direct {
                temps.push((None, l, t));
                continue;
            }
            let slot = self.argument_slot(a, &l)?;
            temps.push((Some(slot), l, t));
        }
        // 2. The return place's address, for indirect returns.
        let ret_ptr_slot = if ret_mode == PassMode::Indirect {
            let d = self.place(dest, DEST)?;
            self.a.lea(Reg::Rax, d.mem(0));
            let s = self.alloc(8, 8);
            self.a.store(Size::B64, mem(Reg::Rbp, s), Reg::Rax);
            Some(s)
        } else {
            None
        };
        // 3. Registers and stack arguments.
        let mut gpr = 0usize;
        let mut xmm = 0u8;
        let mut stack: Vec<(i32, u64, i32, bool)> = Vec::new();
        let mut loads: Vec<(RegClass, u8, i32, u64, bool)> = Vec::new();
        let mut direct: Vec<(ArgReg, &Operand, i32, u64, bool)> = Vec::new();
        if let Some(s) = ret_ptr_slot {
            if !self.arm() {
                loads.push((RegClass::Int, 0, s, 8, false));
                gpr = 1;
            }
        }
        let mut indirect_ptrs: Vec<(u8, i32)> = Vec::new();
        for (i, (slot, l, t)) in temps.iter().enumerate() {
            let variadic = self.arm() && c_abi && c_variadic && i >= fixed_count;
            let alignment = self.stack_align(l, c_abi, variadic);
            if variadic {
                stack.push((
                    self.argument_memory(*slot, &args[i], l)?,
                    l.size,
                    alignment,
                    true,
                ));
                continue;
            }
            let mode = self.classify_abi(*t, l, c_abi);
            match mode {
                PassMode::Ignore => {}
                PassMode::Direct(classes) => {
                    let ng = classes.iter().filter(|c| **c == RegClass::Int).count();
                    let nx = classes.len() - ng;
                    if gpr + ng > self.arg_regs().len() || xmm as usize + nx > 8 {
                        stack.push((
                            self.argument_memory(*slot, &args[i], l)?,
                            l.size,
                            alignment,
                            false,
                        ));
                        if self.arm() {
                            if gpr + ng > self.arg_regs().len() {
                                gpr = self.arg_regs().len();
                            }
                            if xmm as usize + nx > 8 {
                                xmm = 8;
                            }
                        }
                        continue;
                    }
                    for (k, c) in classes.iter().enumerate() {
                        let (o, size) = self.piece(*t, l, k, classes.len(), c_abi);
                        let Some(slot) = slot else {
                            let signed = self.arm() && c_abi && t.is_signed() && size < 4;
                            let to = match c {
                                RegClass::Int => {
                                    gpr += 1;
                                    ArgReg::Int(self.arg_regs()[gpr - 1])
                                }
                                RegClass::Sse => {
                                    xmm += 1;
                                    ArgReg::Float(Xmm(xmm - 1))
                                }
                            };
                            direct.push((to, &args[i], o, size, signed));
                            continue;
                        };
                        match c {
                            RegClass::Int => {
                                loads.push((
                                    RegClass::Int,
                                    gpr as u8,
                                    slot + o,
                                    size,
                                    self.arm() && c_abi && t.is_signed() && size < 4,
                                ));
                                gpr += 1;
                            }
                            RegClass::Sse => {
                                loads.push((RegClass::Sse, xmm, slot + o, size, false));
                                xmm += 1;
                            }
                        }
                    }
                }
                PassMode::Indirect => {
                    let slot = self.argument_memory(*slot, &args[i], l)?;
                    if gpr < self.arg_regs().len() {
                        indirect_ptrs.push((gpr as u8, slot));
                        gpr += 1;
                    } else {
                        stack.push((-slot, 0, 8, false));
                    }
                }
                PassMode::Stack => stack.push((
                    self.argument_memory(*slot, &args[i], l)?,
                    l.size,
                    alignment,
                    false,
                )),
            }
        }
        // Stack arguments go at [rsp], [rsp + 8], … in order.
        let mut out_off = 0i32;
        for (slot, size, alignment, variadic) in &stack {
            out_off = align_up(out_off, *alignment);
            if *size == 0 {
                // An indirect argument that didn't fit in registers: its address.
                self.a.lea(Reg::Rax, mem(Reg::Rbp, -*slot));
                self.a.store(Size::B64, mem(Reg::Rsp, out_off), Reg::Rax);
                out_off += 8;
            } else {
                self.copy_mem(mem(Reg::Rsp, out_off), mem(Reg::Rbp, *slot), *size);
                out_off += self.stack_size(*size, c_abi, *variadic);
            }
        }
        self.max_outgoing = self.max_outgoing.max(out_off as u32);
        for (class, idx, off, size, signed) in loads {
            match class {
                RegClass::Int => {
                    let reg = self.arg_regs()[idx as usize];
                    self.load_sized(reg, mem(Reg::Rbp, off), size);
                    if signed {
                        self.a.sx_rr(Size::from_bytes(size), reg, reg);
                    }
                }
                RegClass::Sse => self.a.load_f(size == 8, Xmm(idx), mem(Reg::Rbp, off)),
            }
        }
        for (to, operand, offset, size, signed) in direct {
            self.load_direct(operand, offset, size, to)?;
            if signed && let ArgReg::Int(reg) = to {
                self.a.sx_rr(Size::from_bytes(size), reg, reg);
            }
        }
        for (idx, slot) in indirect_ptrs {
            self.a
                .lea(self.arg_regs()[idx as usize], mem(Reg::Rbp, slot));
        }
        if self.arm()
            && let Some(slot) = ret_ptr_slot
        {
            self.a.load(Size::B64, Reg::R12, mem(Reg::Rbp, slot));
        }
        if c_variadic && !self.arm() {
            self.a.mov_ri(Reg::Rax, xmm as u64);
        }
        // 4. The call.
        match target {
            Target::Sym(s) => self.a.call_sym(s),
            Target::Tracked(s) => {
                self.load_caller_location(self.caller_register(), span)?;
                self.a.call_sym(s);
            }
            Target::Ptr | Target::Virtual { .. } => {
                if matches!(target, Target::Virtual { tracked: true, .. }) {
                    self.load_caller_location(self.caller_register(), span)?;
                }
                let reg = if self.arm() { Reg::Rbx } else { Reg::R11 };
                self.a
                    .load(Size::B64, reg, mem(Reg::Rbp, fptr_slot.unwrap()));
                self.a.call_r(reg);
            }
        }
        // 5. The result.
        if let PassMode::Direct(classes) = &ret_mode
            && dest.is_local()
            && matches!(self.loc[dest.local.index()], Loc::Stack(_) | Loc::Home(_))
        {
            let mut g = [Reg::Rax, Reg::Rdx].into_iter();
            let mut x = 0u8;
            let mut pieces = Vec::with_capacity(classes.len());
            for (k, c) in classes.iter().enumerate() {
                let (offset, size) = self.piece(dty, &dl, k, classes.len(), c_abi);
                let from = match c {
                    RegClass::Int => ArgReg::Int(g.next().unwrap()),
                    RegClass::Sse => {
                        x += 1;
                        ArgReg::Float(Xmm(x - 1))
                    }
                };
                pieces.push((offset, size, from));
            }
            self.receive_pieces(dest.local, &pieces);
            return Ok(());
        }
        if let PassMode::Direct(classes) = ret_mode {
            // Save the return registers while the destination is addressed.
            let tmp = self.alloc(classes.len() as u64 * 8, 16);
            let mut g = [Reg::Rax, Reg::Rdx].into_iter();
            let mut x = 0u8;
            for (k, c) in classes.iter().enumerate() {
                match c {
                    RegClass::Int => self.a.store(
                        Size::B64,
                        mem(Reg::Rbp, tmp + k as i32 * 8),
                        g.next().unwrap(),
                    ),
                    RegClass::Sse => {
                        self.a
                            .store_f(true, mem(Reg::Rbp, tmp + k as i32 * 8), Xmm(x));
                        x += 1;
                    }
                }
            }
            let d = self.place(dest, DEST)?;
            for k in 0..classes.len() {
                let (o, size) = self.piece(dty, &dl, k, classes.len(), c_abi);
                self.a
                    .load(Size::B64, Reg::Rax, mem(Reg::Rbp, tmp + k as i32 * 8));
                self.store_sized(d.mem(o), Reg::Rax, size);
            }
        }
        Ok(())
    }

    /// Compute a saturating operation on Rax and Rcx, leaving the result in Rax.
    /// Signed operands must already be sign-extended to the register width.
    fn saturating_integer(&mut self, size: u64, signed: bool, add: bool) {
        self.a.mov_rr(Size::B64, Reg::R8, Reg::Rax);
        let alu = if add { Alu::Add } else { Alu::Sub };
        if size >= 4 {
            self.a
                .alu_rr(alu, Size::from_bytes(size), Reg::Rax, Reg::Rcx);
            self.a
                .setcc(if signed { Cond::O } else { Cond::B }, Reg::Rdx);
        } else {
            self.a.alu_rr(alu, Size::B64, Reg::Rax, Reg::Rcx);
            if signed {
                self.a.sx_rr(Size::from_bytes(size), Reg::Rcx, Reg::Rax);
            } else {
                self.a.zx_rr(Size::from_bytes(size), Reg::Rcx, Reg::Rax);
            }
            self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rcx, Reg::Rax);
            self.a.setcc(Cond::Ne, Reg::Rdx);
        }
        let done = self.a.new_label();
        self.a.test_rr(Size::B8, Reg::Rdx, Reg::Rdx);
        self.a.jcc(Cond::E, done);
        let bits = size * 8;
        if signed {
            let negative = self.a.new_label();
            self.a.test_rr(Size::B64, Reg::R8, Reg::R8);
            self.a.jcc(Cond::L, negative);
            self.a.mov_ri(Reg::Rax, (1u64 << (bits - 1)) - 1);
            self.a.jmp(done);
            self.a.bind(negative);
            self.a.mov_ri(Reg::Rax, 1u64 << (bits - 1));
        } else {
            self.a
                .mov_ri(Reg::Rax, if add { u64::MAX >> (64 - bits) } else { 0 });
        }
        self.a.bind(done);
    }

    fn saturating_integer128(
        &mut self,
        dest: &Place,
        args: &[Operand],
        signed: bool,
        add: bool,
    ) -> Result<(), String> {
        let lhs = self.alloc(16, 16);
        let rhs = self.alloc(16, 16);
        self.store_operand(mem(Reg::Rbp, lhs), &args[0], 16)?;
        self.store_operand(mem(Reg::Rbp, rhs), &args[1], 16)?;
        let (low, high) = if add {
            (Alu::Add, Alu::Adc)
        } else {
            (Alu::Sub, Alu::Sbb)
        };
        self.alu128(lhs, rhs, low, high);
        let done = self.a.new_label();
        self.a.jcc(if signed { Cond::No } else { Cond::Ae }, done);
        if signed {
            // For either operation, the original left operand's sign selects
            // the bound when the signed result overflows.
            let negative = self.a.new_label();
            self.a.load(Size::B64, Reg::R8, mem(Reg::Rbp, lhs + 8));
            self.a.test_rr(Size::B64, Reg::R8, Reg::R8);
            self.a.jcc(Cond::L, negative);
            self.a.mov_ri(Reg::Rax, u64::MAX);
            self.a.mov_ri(Reg::Rdx, i64::MAX as u64);
            self.a.jmp(done);
            self.a.bind(negative);
            self.a.mov_ri(Reg::Rax, 0);
            self.a.mov_ri(Reg::Rdx, 1 << 63);
        } else {
            let bound = if add { u64::MAX } else { 0 };
            self.a.mov_ri(Reg::Rax, bound);
            self.a.mov_ri(Reg::Rdx, bound);
        }
        self.a.bind(done);
        self.a.store(Size::B64, mem(Reg::Rbp, lhs), Reg::Rax);
        self.a.store(Size::B64, mem(Reg::Rbp, lhs + 8), Reg::Rdx);
        let output = self.place(dest, DEST)?;
        self.copy_mem(output.mem(0), mem(Reg::Rbp, lhs), 16);
        Ok(())
    }

    pub(crate) fn simd_shape(&self, ty: Ty) -> Result<(Ty, u64, u64), String> {
        if let TyKind::Adt(def, args) = *ty.kind() {
            let adt = self.cx.tcx.adt_def(def);
            if adt.repr.simd && adt.non_enum_variant().fields.len() == 1 {
                let field = self.mono(adt.non_enum_variant().fields[0].ty.subst(args));
                if let TyKind::Array(element, count) = *field.kind() {
                    let count = self.cx.eval_const(count)? as u64;
                    let size = self.layout(element)?.size;
                    if matches!(size, 1 | 2 | 4 | 8)
                        && count > 0
                        && count <= 64
                        && self.layout(ty)?.size == size * count
                    {
                        return Ok((element, count, size));
                    }
                }
            }
        }
        Err(format!("unsupported SIMD layout `{ty}`"))
    }

    /// Constant-required intrinsics accept literals, const items and inline consts.
    pub(crate) fn constant_bits(&self, operand: &Operand) -> Result<u128, String> {
        let Operand::Constant(c) = operand else {
            return Err("intrinsic argument must be constant".into());
        };
        match &c.kind {
            ConstValue::Scalar(bits) => Ok(*bits),
            ConstValue::Unevaluated(value) => self.cx.eval_const(value.subst(self.inst.args)),
            ConstValue::Expr(body, expr, args) => self
                .cx
                .const_expr_image(*body, *expr, c.ty, args.unwrap_or(self.inst.args))?
                .bits()
                .ok_or_else(|| "non-scalar intrinsic constant".into()),
            ConstValue::Item(def, args) => {
                let args = args.subst(self.inst.args);
                let (def, args) = match self.cx.resolve(*def, args) {
                    Some(Instance {
                        kind: InstanceKind::Item(def),
                        args,
                    }) => (def, args),
                    _ => (*def, args),
                };
                self.cx
                    .const_item_image(def, args, self.mono(c.ty))?
                    .bits()
                    .ok_or_else(|| "non-scalar intrinsic constant".into())
            }
            _ => Err("intrinsic argument must be constant".into()),
        }
    }

    /// Size in Rax, alignment in Rdx. A DST struct inherits its metadata
    /// from the last field; each enclosing prefix is aligned to the tail's
    /// actual alignment (which can come from a trait-object vtable).
    fn carrying_mul_add128(&mut self, args: &[Operand], dest: &Place) -> Result<(), String> {
        let mut slots = Vec::new();
        for arg in args {
            if self.operand_ty(arg) != Ty::U128 {
                return Err("u128 carrying multiplication needs four u128 operands".into());
            }
            let slot = self.alloc(16, 16);
            self.store_operand(mem(Reg::Rbp, slot), arg, 16)?;
            slots.push(slot);
        }
        let result = self.alloc(32, 16);
        self.store_imm(mem(Reg::Rbp, result), 0, 32);
        for (i, j) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
            self.a
                .load(Size::B64, Reg::Rax, mem(Reg::Rbp, slots[0] + i * 8));
            self.a
                .load(Size::B64, Reg::Rcx, mem(Reg::Rbp, slots[1] + j * 8));
            self.a.mul(Size::B64, Reg::Rcx);
            let limb = i + j;
            self.a
                .load(Size::B64, Reg::R8, mem(Reg::Rbp, result + limb * 8));
            self.a.alu_rr(Alu::Add, Size::B64, Reg::R8, Reg::Rax);
            self.a
                .store(Size::B64, mem(Reg::Rbp, result + limb * 8), Reg::R8);
            self.a
                .load(Size::B64, Reg::R8, mem(Reg::Rbp, result + (limb + 1) * 8));
            self.a.alu_rr(Alu::Adc, Size::B64, Reg::R8, Reg::Rdx);
            self.a
                .store(Size::B64, mem(Reg::Rbp, result + (limb + 1) * 8), Reg::R8);
            self.a.mov_ri(Reg::Rcx, 0);
            for carry in limb + 2..4 {
                self.a
                    .load(Size::B64, Reg::R8, mem(Reg::Rbp, result + carry * 8));
                self.a.alu_rr(Alu::Adc, Size::B64, Reg::R8, Reg::Rcx);
                self.a
                    .store(Size::B64, mem(Reg::Rbp, result + carry * 8), Reg::R8);
            }
        }
        for slot in &slots[2..] {
            self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, result));
            self.a.load(Size::B64, Reg::Rdx, mem(Reg::Rbp, result + 8));
            self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, *slot));
            self.a.load(Size::B64, Reg::Rsi, mem(Reg::Rbp, *slot + 8));
            self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::Rcx);
            self.a.alu_rr(Alu::Adc, Size::B64, Reg::Rdx, Reg::Rsi);
            self.a.store(Size::B64, mem(Reg::Rbp, result), Reg::Rax);
            self.a.store(Size::B64, mem(Reg::Rbp, result + 8), Reg::Rdx);
            self.a.mov_ri(Reg::Rcx, 0);
            for limb in 2..4 {
                self.a
                    .load(Size::B64, Reg::R8, mem(Reg::Rbp, result + limb * 8));
                self.a.alu_rr(Alu::Adc, Size::B64, Reg::R8, Reg::Rcx);
                self.a
                    .store(Size::B64, mem(Reg::Rbp, result + limb * 8), Reg::R8);
            }
        }
        let output = self.place(dest, DEST)?;
        self.copy_mem(output.mem(0), mem(Reg::Rbp, result), 32);
        Ok(())
    }

    fn dynamic_layout(&mut self, ty: Ty, metadata: i32) -> Result<(), String> {
        let layout = self.layout(ty)?;
        if !matches!(layout.abi, Abi::Aggregate { sized: false }) {
            self.a.mov_ri(Reg::Rax, layout.size);
            self.a.mov_ri(Reg::Rdx, layout.align);
            return Ok(());
        }
        let tail = match *ty.kind() {
            TyKind::Slice(element) => {
                let element = self.layout(element)?;
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, metadata));
                self.a.mov_ri(Reg::Rcx, element.size);
                self.a.imul_rr(Size::B64, Reg::Rax, Reg::Rcx);
                self.a.mov_ri(Reg::Rdx, element.align);
                return Ok(());
            }
            TyKind::Str => {
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, metadata));
                self.a.mov_ri(Reg::Rdx, 1);
                return Ok(());
            }
            TyKind::Dynamic(_) => {
                self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, metadata));
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rcx, 8));
                self.a.load(Size::B64, Reg::Rdx, mem(Reg::Rcx, 16));
                return Ok(());
            }
            TyKind::Adt(def, args) => {
                let adt = self.cx.tcx.adt_def(def);
                let fields = &adt.non_enum_variant().fields;
                let Some(last) = fields.last() else {
                    return Err(format!("unsized struct `{ty}` has no tail"));
                };
                (
                    self.mono(last.ty.subst(args)),
                    fields.len() - 1,
                    adt.repr.packed,
                )
            }
            TyKind::Tuple(types) => {
                let Some(last) = types.as_slice().last() else {
                    return Err("unsized empty tuple".into());
                };
                (*last, types.as_slice().len() - 1, None)
            }
            _ => {
                return Err(format!(
                    "dynamic size/alignment of `{ty}` isn't supported yet"
                ));
            }
        };
        self.dynamic_layout(tail.0, metadata)?;
        if let Some(packed) = tail.2 {
            let capped = self.a.new_label();
            self.a.mov_ri(Reg::Rcx, packed);
            self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rdx, Reg::Rcx);
            self.a.jcc(Cond::Be, capped);
            self.a.mov_ri(Reg::Rdx, packed);
            self.a.bind(capped);
        }
        let size = self.alloc(8, 8);
        self.a.store(Size::B64, mem(Reg::Rbp, size), Reg::Rax);
        self.a.mov_ri(Reg::Rax, layout.field_offset(tail.1));
        self.align_dynamic();
        self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, size));
        self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::Rcx);
        let aligned = self.a.new_label();
        self.a.mov_ri(Reg::Rcx, layout.align);
        self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rdx, Reg::Rcx);
        self.a.jcc(Cond::Ae, aligned);
        self.a.mov_ri(Reg::Rdx, layout.align);
        self.a.bind(aligned);
        self.align_dynamic();
        Ok(())
    }
    fn align_dynamic(&mut self) {
        self.a.mov_rr(Size::B64, Reg::Rcx, Reg::Rdx);
        self.a.alu_ri(Alu::Sub, Size::B64, Reg::Rcx, 1);
        self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::Rcx);
        self.a.mov_rr(Size::B64, Reg::Rcx, Reg::Rdx);
        self.a.neg(Size::B64, Reg::Rcx);
        self.a.alu_rr(Alu::And, Size::B64, Reg::Rax, Reg::Rcx);
    }

    /// Portable SWAR population count, with the operand and result in rax.
    fn population_count(&mut self) {
        self.a.mov_rr(Size::B64, Reg::Rdx, Reg::Rax);
        self.a.shift_ri(Shift::Shr, Size::B64, Reg::Rdx, 1);
        self.a.mov_ri(Reg::Rcx, 0x5555555555555555);
        self.a.alu_rr(Alu::And, Size::B64, Reg::Rdx, Reg::Rcx);
        self.a.alu_rr(Alu::Sub, Size::B64, Reg::Rax, Reg::Rdx);
        self.a.mov_rr(Size::B64, Reg::Rdx, Reg::Rax);
        self.a.shift_ri(Shift::Shr, Size::B64, Reg::Rdx, 2);
        self.a.mov_ri(Reg::Rcx, 0x3333333333333333);
        self.a.alu_rr(Alu::And, Size::B64, Reg::Rax, Reg::Rcx);
        self.a.alu_rr(Alu::And, Size::B64, Reg::Rdx, Reg::Rcx);
        self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::Rdx);
        self.a.mov_rr(Size::B64, Reg::Rdx, Reg::Rax);
        self.a.shift_ri(Shift::Shr, Size::B64, Reg::Rdx, 4);
        self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::Rdx);
        self.a.mov_ri(Reg::Rcx, 0x0f0f0f0f0f0f0f0f);
        self.a.alu_rr(Alu::And, Size::B64, Reg::Rax, Reg::Rcx);
        self.a.mov_ri(Reg::Rcx, 0x0101010101010101);
        self.a.imul_rr(Size::B64, Reg::Rax, Reg::Rcx);
        self.a.shift_ri(Shift::Shr, Size::B64, Reg::Rax, 56);
    }

    /// Round IEEE-754 bits in rax without depending on the FP rounding mode,
    /// optional CPU instructions or a particular libm version.
    fn round_ties_even(&mut self, double: bool) {
        let (fraction, sign, half, one) = if double {
            (52, 1 << 63, 0.5f64.to_bits(), 1.0f64.to_bits())
        } else {
            (
                23,
                1 << 31,
                0.5f32.to_bits() as u64,
                1.0f32.to_bits() as u64,
            )
        };
        let fractional = self.a.new_label();
        let zero = self.a.new_label();
        let restore_sign = self.a.new_label();

        self.a.mov_ri(Reg::Rdx, sign);
        self.a.alu_rr(Alu::And, Size::B64, Reg::Rdx, Reg::Rax);
        self.a.mov_ri(Reg::Rcx, !sign);
        self.a.alu_rr(Alu::And, Size::B64, Reg::Rax, Reg::Rcx);
        self.a.mov_ri(Reg::Rcx, one);
        self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rax, Reg::Rcx);
        self.a.jcc(Cond::Ae, fractional);

        // Magnitudes at or below 0.5 become zero. The rest become one.
        self.a.mov_ri(Reg::Rcx, half);
        self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rax, Reg::Rcx);
        self.a.jcc(Cond::Be, zero);
        self.a.mov_ri(Reg::Rax, one);
        self.a.jmp(restore_sign);
        self.a.bind(zero);
        self.a.mov_ri(Reg::Rax, 0);
        self.a.jmp(restore_sign);

        self.a.bind(fractional);
        // Integers above the fractional range, infinities and NaNs pass through.
        self.a.mov_rr(Size::B64, Reg::Rcx, Reg::Rax);
        self.a.shift_ri(Shift::Shr, Size::B64, Reg::Rcx, fraction);
        let integer_exponent = (one >> fraction) as i32 + i32::from(fraction);
        self.a
            .alu_ri(Alu::Cmp, Size::B64, Reg::Rcx, integer_exponent);
        self.a.jcc(Cond::Ae, restore_sign);
        self.a.neg(Size::B64, Reg::Rcx);
        self.a
            .alu_ri(Alu::Add, Size::B64, Reg::Rcx, integer_exponent);

        // Add half a unit minus one, plus the retained integer's low bit.
        // This carries into the integer on a tie only when it is odd.
        self.a.mov_rr(Size::B64, Reg::R8, Reg::Rax);
        self.a.shift_cl(Shift::Shr, Size::B64, Reg::R8);
        self.a.alu_ri(Alu::And, Size::B64, Reg::R8, 1);
        self.a.mov_ri(Reg::R9, 1);
        self.a.shift_cl(Shift::Shl, Size::B64, Reg::R9);
        self.a.mov_rr(Size::B64, Reg::Rcx, Reg::R9);
        self.a.shift_ri(Shift::Shr, Size::B64, Reg::Rcx, 1);
        self.a.alu_ri(Alu::Sub, Size::B64, Reg::Rcx, 1);
        self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::Rcx);
        self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::R8);
        self.a.neg(Size::B64, Reg::R9);
        self.a.alu_rr(Alu::And, Size::B64, Reg::Rax, Reg::R9);

        self.a.bind(restore_sign);
        self.a.alu_rr(Alu::Or, Size::B64, Reg::Rax, Reg::Rdx);
    }

    pub(crate) fn intrinsic_named(
        &mut self,
        name: &str,
        def: urc_hir::DefId,
        iargs: urc_ty::Args,
        args: &[Operand],
        dest: &Place,
        span: Span,
    ) -> Result<(), String> {
        let function = name
            .strip_suffix("f32")
            .or_else(|| name.strip_suffix("f64"))
            .unwrap_or(name);
        let function = if function == "powf" { "pow" } else { function };
        if matches!(
            function,
            "sqrt"
                | "sin"
                | "cos"
                | "pow"
                | "exp"
                | "exp2"
                | "log"
                | "log10"
                | "log2"
                | "fma"
                | "floor"
                | "ceil"
                | "trunc"
                | "round"
        ) {
            // Scalar libm arguments and the result use the platform FP registers.
            let double = self.load_float(&args[0], Xmm(0))?;
            for (index, operand) in args.iter().enumerate().skip(1) {
                self.load_float(operand, Xmm(index as u8))?;
            }
            self.a
                .call_sym(format!("{function}{}", if double { "" } else { "f" }));
            let d = self.place(dest, DEST)?;
            self.a.store_f(double, d.mem(0), Xmm(0));
            return Ok(());
        }
        match name {
            "round_ties_even" | "round_ties_even_f32" | "round_ties_even_f64" => {
                let double = self.load_float(&args[0], Xmm(0))?;
                self.a.movq_from_xmm(double, Reg::Rax, Xmm(0));
                self.round_ties_even(double);
                self.a.movq_to_xmm(double, Xmm(0), Reg::Rax);
                let d = self.place(dest, DEST)?;
                self.a.store_f(double, d.mem(0), Xmm(0));
                Ok(())
            }
            "powi" | "powif32" | "powif64" => {
                let double = self.load_float(&args[0], Xmm(0))?;
                self.load_scalar(&args[1], Reg::Rax)?;
                // Widen before taking the absolute value, including i32::MIN.
                self.a.sx_rr(Size::B32, Reg::Rax, Reg::Rax);
                self.a.mov_rr(Size::B64, Reg::Rdx, Reg::Rax);
                let positive = self.a.new_label();
                let head = self.a.new_label();
                let square = self.a.new_label();
                let reciprocal = self.a.new_label();
                let done = self.a.new_label();
                self.a.test_rr(Size::B64, Reg::Rax, Reg::Rax);
                self.a.jcc(Cond::Ge, positive);
                self.a.mov_ri(Reg::Rcx, 0);
                self.a.alu_rr(Alu::Sub, Size::B64, Reg::Rcx, Reg::Rax);
                self.a.mov_rr(Size::B64, Reg::Rax, Reg::Rcx);
                self.a.bind(positive);
                let one = if double {
                    1.0f64.to_bits()
                } else {
                    1.0f32.to_bits() as u64
                };
                self.a.mov_ri(Reg::Rcx, one);
                self.a.movq_to_xmm(double, Xmm(1), Reg::Rcx);
                // Exponentiation by squaring, as used by compiler-rt's powi
                // helpers. At most 32 iterations, with the reciprocal last.
                self.a.bind(head);
                self.a.test_rr(Size::B64, Reg::Rax, Reg::Rax);
                self.a.jcc(Cond::E, reciprocal);
                self.a.mov_rr(Size::B64, Reg::Rcx, Reg::Rax);
                self.a.alu_ri(Alu::And, Size::B64, Reg::Rcx, 1);
                self.a.jcc(Cond::E, square);
                self.a.fp_op(0x59, double, Xmm(1), Xmm(0));
                self.a.bind(square);
                self.a.shift_ri(Shift::Shr, Size::B64, Reg::Rax, 1);
                self.a.test_rr(Size::B64, Reg::Rax, Reg::Rax);
                self.a.jcc(Cond::E, reciprocal);
                self.a.fp_op(0x59, double, Xmm(0), Xmm(0));
                self.a.jmp(head);
                self.a.bind(reciprocal);
                self.a.test_rr(Size::B64, Reg::Rdx, Reg::Rdx);
                self.a.jcc(Cond::Ge, done);
                self.a.mov_ri(Reg::Rax, one);
                self.a.movq_to_xmm(double, Xmm(0), Reg::Rax);
                self.a.fp_op(0x5e, double, Xmm(0), Xmm(1));
                self.a.movq_from_xmm(double, Reg::Rax, Xmm(0));
                self.a.movq_to_xmm(double, Xmm(1), Reg::Rax);
                self.a.bind(done);
                let d = self.place(dest, DEST)?;
                self.a.store_f(double, d.mem(0), Xmm(1));
                Ok(())
            }
            "needs_drop" => {
                self.a
                    .mov_ri(Reg::Rax, self.cx.needs_drop(iargs.ty(0)) as u64);
                self.store_result(dest, 1)
            }
            "type_name" => {
                let value = self.cx.type_name_image(iargs.ty(0))?;
                let symbol = self.cx.intern_const_image(value);
                let d = self.place(dest, DEST)?;
                self.a.lea_rip(Reg::Rsi, symbol, 0);
                self.copy_mem(d.mem(0), mem(Reg::Rsi, 0), 16);
                Ok(())
            }
            "copysignf32" | "copysignf64" => {
                let double = self.load_float(&args[0], Xmm(0))?;
                self.load_float(&args[1], Xmm(1))?;
                self.a.movq_from_xmm(double, Reg::Rax, Xmm(0));
                self.a.movq_from_xmm(double, Reg::Rdx, Xmm(1));
                let sign = if double { 1_u64 << 63 } else { 1_u64 << 31 };
                self.a.mov_ri(Reg::Rcx, sign - 1);
                self.a.alu_rr(Alu::And, Size::B64, Reg::Rax, Reg::Rcx);
                self.a.mov_ri(Reg::Rcx, sign);
                self.a.alu_rr(Alu::And, Size::B64, Reg::Rdx, Reg::Rcx);
                self.a.alu_rr(Alu::Or, Size::B64, Reg::Rax, Reg::Rdx);
                self.a.movq_to_xmm(double, Xmm(0), Reg::Rax);
                let d = self.place(dest, DEST)?;
                self.a.store_f(double, d.mem(0), Xmm(0));
                Ok(())
            }
            "fabs" => {
                let double = self.load_float(&args[0], Xmm(0))?;
                self.a.movq_from_xmm(double, Reg::Rax, Xmm(0));
                self.a.mov_ri(
                    Reg::Rcx,
                    if double {
                        0x7fffffffffffffff
                    } else {
                        0x7fffffff
                    },
                );
                self.a.alu_rr(Alu::And, Size::B64, Reg::Rax, Reg::Rcx);
                self.a.movq_to_xmm(double, Xmm(0), Reg::Rax);
                let d = self.place(dest, DEST)?;
                self.a.store_f(double, d.mem(0), Xmm(0));
                Ok(())
            }
            "minimum_number_nsz_f32"
            | "minimum_number_nsz_f64"
            | "maximum_number_nsz_f32"
            | "maximum_number_nsz_f64" => {
                let double = self.load_float(&args[0], Xmm(0))?;
                self.load_float(&args[1], Xmm(1))?;
                let right = self.a.new_label();
                let left = self.a.new_label();
                let done = self.a.new_label();
                // Ignore a single NaN; either zero is allowed for an equal pair.
                self.a.ucomi(double, Xmm(0), Xmm(0));
                self.a.jcc(Cond::P, right);
                self.a.ucomi(double, Xmm(1), Xmm(0));
                self.a.jcc(Cond::P, left);
                self.a.jcc(
                    if name.starts_with("maximum") {
                        Cond::Ae
                    } else {
                        Cond::Be
                    },
                    right,
                );
                self.a.bind(left);
                let d = self.place(dest, DEST)?;
                self.a.store_f(double, d.mem(0), Xmm(0));
                self.a.jmp(done);
                self.a.bind(right);
                let d = self.place(dest, DEST)?;
                self.a.store_f(double, d.mem(0), Xmm(1));
                self.a.bind(done);
                Ok(())
            }
            "simd_cast" => {
                let source_ty = self.operand_ty(&args[0]);
                let output_ty = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                let (from, count, source_size) = self.simd_shape(source_ty)?;
                let (to, output_count, target_size) = self.simd_shape(output_ty)?;
                if count != output_count
                    || !(from.is_integral() || matches!(from, Ty::F32 | Ty::F64))
                    || !(to.is_integral() || matches!(to, Ty::F32 | Ty::F64))
                {
                    return Err("SIMD casts require equally many integer or f32/f64 lanes".into());
                }
                let source = self.alloc(source_size * count, 16);
                let result = self.alloc(target_size * count, 16);
                self.store_operand(mem(Reg::Rbp, source), &args[0], source_size * count)?;
                for lane in 0..count {
                    let src = mem(Reg::Rbp, source + (lane * source_size) as i32);
                    let dst = mem(Reg::Rbp, result + (lane * target_size) as i32);
                    if from.is_integral() {
                        self.load_ext(Reg::Rax, src, source_size, from.is_signed());
                        if to.is_integral() {
                            self.store_sized(dst, Reg::Rax, target_size);
                        } else {
                            if source_size == 8 && !from.is_signed() {
                                self.a.mov_rr(Size::B64, self.arg_regs()[0], Reg::Rax);
                                self.a.call_sym(if target_size == 8 {
                                    "__floatundidf"
                                } else {
                                    "__floatundisf"
                                });
                            } else {
                                self.a
                                    .cvt_int_to_f(target_size == 8, true, Xmm(0), Reg::Rax);
                            }
                            self.a.store_f(target_size == 8, dst, Xmm(0));
                        }
                    } else {
                        let double = source_size == 8;
                        self.a.load_f(double, Xmm(0), src);
                        if to.is_integral() {
                            // simd_cast's unsafe contract excludes NaNs and values
                            // whose truncated result is outside the target's range.
                            if target_size == 8 && !to.is_signed() {
                                let low = self.a.new_label();
                                let done = self.a.new_label();
                                self.a.mov_ri(
                                    Reg::Rax,
                                    if double {
                                        0x43e0000000000000 // 2^63 as f64
                                    } else {
                                        0x5f000000 // 2^63 as f32
                                    },
                                );
                                self.a.movq_to_xmm(double, Xmm(1), Reg::Rax);
                                self.a.ucomi(double, Xmm(0), Xmm(1));
                                self.a.jcc(Cond::B, low);
                                self.a.fp_op(0x5c, double, Xmm(0), Xmm(1));
                                self.a.cvt_f_to_int(double, true, Reg::Rax, Xmm(0));
                                self.a.mov_ri(Reg::Rcx, 1 << 63);
                                self.a.alu_rr(Alu::Or, Size::B64, Reg::Rax, Reg::Rcx);
                                self.a.jmp(done);
                                self.a.bind(low);
                                self.a.cvt_f_to_int(double, true, Reg::Rax, Xmm(0));
                                self.a.bind(done);
                            } else {
                                self.a.cvt_f_to_int(double, true, Reg::Rax, Xmm(0));
                            }
                            self.store_sized(dst, Reg::Rax, target_size);
                        } else {
                            if source_size != target_size {
                                self.a.cvt_f_f(target_size == 8, Xmm(0), Xmm(0));
                            }
                            self.a.store_f(target_size == 8, dst, Xmm(0));
                        }
                    }
                }
                let d = self.place(dest, DEST)?;
                self.copy_mem(d.mem(0), mem(Reg::Rbp, result), target_size * count);
                Ok(())
            }
            "simd_add" | "simd_sub" | "simd_mul" => {
                let ty = self.operand_ty(&args[0]);
                let (element, count, size) = self.simd_shape(ty)?;
                let output = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                if self.operand_ty(&args[1]) != ty
                    || output != ty
                    || !(element.is_integral() || matches!(element, Ty::F32 | Ty::F64))
                {
                    return Err(
                        "SIMD arithmetic requires matching integer or f32/f64 vectors".into(),
                    );
                }
                let total = size * count;
                let left = self.alloc(total, 16);
                let right = self.alloc(total, 16);
                let result = self.alloc(total, 16);
                self.store_operand(mem(Reg::Rbp, left), &args[0], total)?;
                self.store_operand(mem(Reg::Rbp, right), &args[1], total)?;
                let lanes = Lane {
                    size,
                    signed: element.is_signed(),
                    float: !element.is_integral(),
                };
                let places = [result, left, right].map(|at| mem(Reg::Rbp, at));
                if self.a.simd_lanes(name, places.into(), total, lanes) {
                    let d = self.place(dest, DEST)?;
                    self.copy_mem(d.mem(0), mem(Reg::Rbp, result), total);
                    return Ok(());
                }
                for lane in 0..count {
                    let offset = (lane * size) as i32;
                    let src = mem(Reg::Rbp, left + offset);
                    let rhs = mem(Reg::Rbp, right + offset);
                    let dst = mem(Reg::Rbp, result + offset);
                    if element.is_integral() {
                        self.load_sized(Reg::Rax, src, size);
                        self.load_sized(Reg::Rcx, rhs, size);
                        match name {
                            "simd_add" => self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::Rcx),
                            "simd_sub" => self.a.alu_rr(Alu::Sub, Size::B64, Reg::Rax, Reg::Rcx),
                            _ => self.a.mul_low(Size::B64, Reg::Rax, Reg::Rcx),
                        }
                        self.store_sized(dst, Reg::Rax, size);
                    } else {
                        let double = size == 8;
                        self.a.load_f(double, Xmm(0), src);
                        self.a.load_f(double, Xmm(1), rhs);
                        let opcode = match name {
                            "simd_add" => 0x58,
                            "simd_sub" => 0x5c,
                            _ => 0x59,
                        };
                        self.a.fp_op(opcode, double, Xmm(0), Xmm(1));
                        self.a.store_f(double, dst, Xmm(0));
                    }
                }
                let d = self.place(dest, DEST)?;
                self.copy_mem(d.mem(0), mem(Reg::Rbp, result), total);
                Ok(())
            }
            "simd_shl" | "simd_shr" => {
                let source_ty = self.operand_ty(&args[0]);
                let (element, count, size) = self.simd_shape(source_ty)?;
                let output_ty = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                if !element.is_integral()
                    || self.operand_ty(&args[1]) != source_ty
                    || output_ty != source_ty
                {
                    return Err("SIMD shifts require matching integer vectors".into());
                }
                let total = size * count;
                let left = self.alloc(total, 16);
                let right = self.alloc(total, 16);
                let result = self.alloc(total, 16);
                self.store_operand(mem(Reg::Rbp, left), &args[0], total)?;
                self.store_operand(mem(Reg::Rbp, right), &args[1], total)?;
                let shift = if name == "simd_shl" {
                    Shift::Shl
                } else if element.is_signed() {
                    Shift::Sar
                } else {
                    Shift::Shr
                };
                if !self.a.simd_shift(
                    mem(Reg::Rbp, result),
                    mem(Reg::Rbp, left),
                    mem(Reg::Rbp, right),
                    total,
                    size,
                    shift,
                ) {
                    for lane in 0..count {
                        let offset = (lane * size) as i32;
                        self.load_ext(
                            Reg::Rax,
                            mem(Reg::Rbp, left + offset),
                            size,
                            element.is_signed(),
                        );
                        self.load_sized(Reg::Rcx, mem(Reg::Rbp, right + offset), size);
                        // The intrinsic requires every count to be below the lane width.
                        self.a.shift_cl(shift, Size::B64, Reg::Rax);
                        self.a.store(
                            Size::from_bytes(size),
                            mem(Reg::Rbp, result + offset),
                            Reg::Rax,
                        );
                    }
                }
                let d = self.place(dest, DEST)?;
                self.copy_mem(d.mem(0), mem(Reg::Rbp, result), total);
                Ok(())
            }
            "simd_extract" | "simd_insert" | "simd_extract_dyn" | "simd_insert_dyn" => {
                let source_ty = self.operand_ty(&args[0]);
                let (element, count, size) = self.simd_shape(source_ty)?;
                let output_ty = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                let insert = name.starts_with("simd_insert");
                if self.operand_ty(&args[1]) != Ty::U32
                    || (!insert && output_ty != element)
                    || (insert && (output_ty != source_ty || self.operand_ty(&args[2]) != element))
                {
                    return Err("SIMD lane type mismatch".into());
                }
                let index = if name.ends_with("_dyn") {
                    None
                } else {
                    let index = self.constant_bits(&args[1])?;
                    if index >= count as u128 {
                        return Err("SIMD lane index out of bounds".into());
                    }
                    Some(index as u64)
                };
                let vector = self.alloc(size * count, 16);
                self.store_operand(mem(Reg::Rbp, vector), &args[0], size * count)?;
                let lane_value = if insert {
                    let value = self.alloc(size, 8);
                    self.store_operand(mem(Reg::Rbp, value), &args[2], size)?;
                    Some(value)
                } else {
                    None
                };
                let lane = if let Some(index) = index {
                    mem(Reg::Rbp, vector + (index * size) as i32)
                } else {
                    self.load_scalar(&args[1], Reg::Rcx)?;
                    self.a.mov_ri(Reg::Rdx, size);
                    self.a.imul_rr(Size::B64, Reg::Rcx, Reg::Rdx);
                    self.a.lea(Reg::Rsi, mem(Reg::Rbp, vector));
                    self.a.alu_rr(Alu::Add, Size::B64, Reg::Rsi, Reg::Rcx);
                    mem(Reg::Rsi, 0)
                };
                if let Some(value) = lane_value {
                    self.load_sized(Reg::Rax, mem(Reg::Rbp, value), size);
                    self.a.store(Size::from_bytes(size), lane, Reg::Rax);
                    let d = self.place(dest, DEST)?;
                    self.copy_mem(d.mem(0), mem(Reg::Rbp, vector), size * count);
                    Ok(())
                } else {
                    self.load_sized(Reg::Rax, lane, size);
                    self.store_result(dest, size)
                }
            }
            "select_unpredictable" => {
                let layout = self.layout(iargs.ty(0))?;
                let yes = self.alloc(layout.size.max(8), layout.align);
                let no = self.alloc(layout.size.max(8), layout.align);
                self.store_operand(mem(Reg::Rbp, yes), &args[1], layout.size)?;
                self.store_operand(mem(Reg::Rbp, no), &args[2], layout.size)?;
                self.load_scalar(&args[0], Reg::Rax)?;
                self.a.test_rr(Size::B8, Reg::Rax, Reg::Rax);
                if matches!(layout.size, 1 | 2 | 4 | 8) {
                    self.load_sized(Reg::Rax, mem(Reg::Rbp, no), layout.size);
                    self.load_sized(Reg::Rcx, mem(Reg::Rbp, yes), layout.size);
                    self.a.cmov(Cond::Ne, Reg::Rax, Reg::Rcx);
                    self.store_result(dest, layout.size)
                } else {
                    let false_label = self.a.new_label();
                    let done = self.a.new_label();
                    let result = self.alloc(layout.size, layout.align);
                    self.a.jcc(Cond::E, false_label);
                    self.copy_mem(mem(Reg::Rbp, result), mem(Reg::Rbp, yes), layout.size);
                    self.a.jmp(done);
                    self.a.bind(false_label);
                    self.copy_mem(mem(Reg::Rbp, result), mem(Reg::Rbp, no), layout.size);
                    self.a.bind(done);
                    let d = self.place(dest, DEST)?;
                    self.copy_mem(d.mem(0), mem(Reg::Rbp, result), layout.size);
                    Ok(())
                }
            }
            "type_id" => {
                let value = self.cx.type_id(iargs.ty(0))?;
                let d = self.place(dest, DEST)?;
                if d.layout.size != 16 {
                    return Err("TypeId is not 128 bits".into());
                }
                self.store_imm(d.mem(0), value, 16);
                Ok(())
            }
            "type_id_eq" => {
                let size = self.layout(self.operand_ty(&args[0]))?.size;
                if size != 16 {
                    return Err("TypeId is not 128 bits".into());
                }
                let left = self.alloc(16, 8);
                let right = self.alloc(16, 8);
                self.store_operand(mem(Reg::Rbp, left), &args[0], 16)?;
                self.store_operand(mem(Reg::Rbp, right), &args[1], 16)?;
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, left));
                self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, right));
                self.a.alu_rr(Alu::Xor, Size::B64, Reg::Rax, Reg::Rcx);
                self.a.load(Size::B64, Reg::Rdx, mem(Reg::Rbp, left + 8));
                self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, right + 8));
                self.a.alu_rr(Alu::Xor, Size::B64, Reg::Rdx, Reg::Rcx);
                self.a.alu_rr(Alu::Or, Size::B64, Reg::Rax, Reg::Rdx);
                self.a.test_rr(Size::B64, Reg::Rax, Reg::Rax);
                self.a.setcc(Cond::E, Reg::Rax);
                self.a.zx_rr(Size::B8, Reg::Rax, Reg::Rax);
                self.store_result(dest, 1)
            }
            "simd_or" | "simd_and" | "simd_xor" | "simd_eq" | "simd_ne" | "simd_lt" | "simd_le"
            | "simd_gt" | "simd_ge" => {
                let source_ty = self.operand_ty(&args[0]);
                let (element, count, size) = self.simd_shape(source_ty)?;
                if !element.is_integral() {
                    return Err(format!("{name} with non-integer lanes"));
                }
                let destination_ty =
                    self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                let (_, output_count, output_size) = self.simd_shape(destination_ty)?;
                if output_count != count || output_size != size {
                    return Err(format!("{name} with incompatible output lanes"));
                }
                let total = size * count;
                let left = self.alloc(total, 16);
                let right = self.alloc(total, 16);
                let result = self.alloc(total, 16);
                self.store_operand(mem(Reg::Rbp, left), &args[0], total)?;
                self.store_operand(mem(Reg::Rbp, right), &args[1], total)?;
                let lanes = Lane {
                    size,
                    signed: element.is_signed(),
                    float: !element.is_integral(),
                };
                let places = [result, left, right].map(|at| mem(Reg::Rbp, at));
                if self.a.simd_lanes(name, places.into(), total, lanes) {
                    let d = self.place(dest, DEST)?;
                    self.copy_mem(d.mem(0), mem(Reg::Rbp, result), total);
                    return Ok(());
                }
                for lane in 0..count {
                    let offset = (lane * size) as i32;
                    self.load_sized(Reg::Rax, mem(Reg::Rbp, left + offset), size);
                    self.load_sized(Reg::Rcx, mem(Reg::Rbp, right + offset), size);
                    let op = match name {
                        "simd_or" => Alu::Or,
                        "simd_and" => Alu::And,
                        "simd_xor" => Alu::Xor,
                        _ => Alu::Cmp,
                    };
                    self.a
                        .alu_rr(op, Size::from_bytes(size), Reg::Rax, Reg::Rcx);
                    if matches!(op, Alu::Cmp) {
                        let condition = match (name, element.is_signed()) {
                            ("simd_eq", _) => Cond::E,
                            ("simd_ne", _) => Cond::Ne,
                            ("simd_lt", true) => Cond::L,
                            ("simd_lt", false) => Cond::B,
                            ("simd_le", true) => Cond::Le,
                            ("simd_le", false) => Cond::Be,
                            ("simd_gt", true) => Cond::G,
                            ("simd_gt", false) => Cond::A,
                            ("simd_ge", true) => Cond::Ge,
                            ("simd_ge", false) => Cond::Ae,
                            _ => unreachable!(),
                        };
                        self.a.setcc(condition, Reg::Rax);
                        self.a.zx_rr(Size::B8, Reg::Rax, Reg::Rax);
                        self.a.neg(Size::B64, Reg::Rax);
                    }
                    self.a.store(
                        Size::from_bytes(size),
                        mem(Reg::Rbp, result + offset),
                        Reg::Rax,
                    );
                }
                let d = self.place(dest, DEST)?;
                self.copy_mem(d.mem(0), mem(Reg::Rbp, result), total);
                Ok(())
            }
            "simd_shuffle" => {
                let source_ty = self.operand_ty(&args[0]);
                let (element, input_count, size) = self.simd_shape(source_ty)?;
                let output_ty = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                let (output_element, output_count, _) = self.simd_shape(output_ty)?;
                let index_ty = self.operand_ty(&args[2]);
                let (index_element, index_count, _) = self.simd_shape(index_ty)?;
                if self.operand_ty(&args[1]) != source_ty
                    || element != output_element
                    || index_element != Ty::U32
                    || index_count != output_count
                {
                    return Err("SIMD shuffle input/output shape mismatch".into());
                }
                let Operand::Constant(index) = &args[2] else {
                    return Err("SIMD shuffle indices must be a constant vector".into());
                };
                let indices = match &index.kind {
                    ConstValue::Expr(body, expr, args) => {
                        let args = args.unwrap_or(self.inst.args);
                        self.cx.const_expr_image(*body, *expr, index_ty, args)?
                    }
                    ConstValue::Item(def, args) => {
                        let args = args.subst(self.inst.args);
                        let (def, args) = match self.cx.resolve(*def, args) {
                            Some(Instance {
                                kind: InstanceKind::Item(def),
                                args,
                            }) => (def, args),
                            _ => (*def, args),
                        };
                        self.cx.const_item_image(def, args, index_ty)?
                    }
                    _ => return Err("SIMD shuffle indices must be a constant vector".into()),
                };
                if !indices.relocs.is_empty() || indices.bytes.len() as u64 != output_count * 4 {
                    return Err("invalid SIMD shuffle index representation".into());
                }
                let indices: Vec<_> = indices
                    .bytes
                    .chunks_exact(4)
                    .map(|b| u32::from_le_bytes(b.try_into().unwrap()) as u64)
                    .collect();
                if indices.iter().any(|&index| index >= input_count * 2) {
                    return Err("SIMD shuffle index out of bounds".into());
                }
                let input = self.alloc(input_count * size * 2, 16);
                let output = self.alloc(output_count * size, 16);
                self.store_operand(mem(Reg::Rbp, input), &args[0], input_count * size)?;
                self.store_operand(
                    mem(Reg::Rbp, input + (input_count * size) as i32),
                    &args[1],
                    input_count * size,
                )?;
                // Consecutive indices become bulk copies, including runs that
                // cross the boundary between the two concatenated inputs.
                let mut lane = 0;
                while lane < indices.len() {
                    let mut end = lane + 1;
                    while end < indices.len() && indices[end] == indices[end - 1] + 1 {
                        end += 1;
                    }
                    self.copy_mem(
                        mem(Reg::Rbp, output + (lane as u64 * size) as i32),
                        mem(Reg::Rbp, input + (indices[lane] * size) as i32),
                        (end - lane) as u64 * size,
                    );
                    lane = end;
                }
                let d = self.place(dest, DEST)?;
                self.copy_mem(d.mem(0), mem(Reg::Rbp, output), output_count * size);
                Ok(())
            }
            "simd_splat" => {
                let destination_ty =
                    self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                let (element, count, size) = self.simd_shape(destination_ty)?;
                if element != self.operand_ty(&args[0]) {
                    return Err("SIMD splat lane type mismatch".into());
                }
                let value = self.alloc(size, 8);
                let result = self.alloc(size * count, 16);
                self.store_operand(mem(Reg::Rbp, value), &args[0], size)?;
                self.load_sized(Reg::Rax, mem(Reg::Rbp, value), size);
                if !(self.a).simd_splat(mem(Reg::Rbp, result), Reg::Rax, size * count, size) {
                    for lane in 0..count {
                        self.a.store(
                            Size::from_bytes(size),
                            mem(Reg::Rbp, result + (lane * size) as i32),
                            Reg::Rax,
                        );
                    }
                }
                let d = self.place(dest, DEST)?;
                self.copy_mem(d.mem(0), mem(Reg::Rbp, result), size * count);
                Ok(())
            }
            "simd_saturating_add" | "simd_saturating_sub" => {
                let source = self.operand_ty(&args[0]);
                let (element, count, size) = self.simd_shape(source)?;
                let output = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                if !element.is_integral() || self.operand_ty(&args[1]) != source || output != source
                {
                    return Err(
                        "SIMD saturating arithmetic requires matching integer vectors".into(),
                    );
                }
                let total = count * size;
                let left = self.alloc(total, 16);
                let right = self.alloc(total, 16);
                self.store_operand(mem(Reg::Rbp, left), &args[0], total)?;
                self.store_operand(mem(Reg::Rbp, right), &args[1], total)?;
                let lanes = Lane {
                    size,
                    signed: element.is_signed(),
                    float: !element.is_integral(),
                };
                let places = [left, left, right].map(|at| mem(Reg::Rbp, at));
                if self.a.simd_lanes(name, places.into(), total, lanes) {
                    let d = self.place(dest, DEST)?;
                    self.copy_mem(d.mem(0), mem(Reg::Rbp, left), total);
                    return Ok(());
                }
                let signed = element.is_signed();
                let add = name == "simd_saturating_add";
                let width = Size::from_bytes(size);
                for lane in 0..count {
                    let offset = (lane * size) as i32;
                    let result = mem(Reg::Rbp, left + offset);
                    self.load_sized(Reg::Rax, result, size);
                    self.load_sized(Reg::Rcx, mem(Reg::Rbp, right + offset), size);
                    if signed && size < 8 {
                        self.a.sx_rr(width, Reg::Rax, Reg::Rax);
                        self.a.sx_rr(width, Reg::Rcx, Reg::Rcx);
                    }
                    self.saturating_integer(size, signed, add);
                    self.a.store(width, result, Reg::Rax);
                }
                let d = self.place(dest, DEST)?;
                self.copy_mem(d.mem(0), mem(Reg::Rbp, left), total);
                Ok(())
            }
            "simd_reduce_min" | "simd_reduce_max" => {
                let (element, count, size) = self.simd_shape(self.operand_ty(&args[0]))?;
                let output = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                if !element.is_integral() || element != output {
                    return Err(
                        "SIMD min/max reduction requires matching integer lane and result types"
                            .into(),
                    );
                }
                let condition = match (name == "simd_reduce_max", element.is_signed()) {
                    (true, true) => Cond::L,
                    (true, false) => Cond::B,
                    (false, true) => Cond::G,
                    (false, false) => Cond::A,
                };
                let value = self.alloc(count * size, 16);
                self.store_operand(mem(Reg::Rbp, value), &args[0], count * size)?;
                let lanes = Lane {
                    size,
                    signed: element.is_signed(),
                    float: !element.is_integral(),
                };
                let from = mem(Reg::Rbp, value);
                let largest = name == "simd_reduce_max";
                if (self.a).simd_extreme(Reg::Rax, from, count * size, lanes, largest) {
                    return self.store_result(dest, size);
                }
                self.load_sized(Reg::Rax, mem(Reg::Rbp, value), size);
                for lane in 1..count {
                    self.load_sized(Reg::Rcx, mem(Reg::Rbp, value + (lane * size) as i32), size);
                    self.a
                        .alu_rr(Alu::Cmp, Size::from_bytes(size), Reg::Rax, Reg::Rcx);
                    self.a.cmov(condition, Reg::Rax, Reg::Rcx);
                }
                self.store_result(dest, size)
            }
            "simd_reduce_all" | "simd_reduce_any" => {
                let (element, count, size) = self.simd_shape(self.operand_ty(&args[0]))?;
                if !element.is_integral() {
                    return Err("SIMD masks require integer lanes".into());
                }
                let total = count * size;
                let value = self.alloc(total, 16);
                self.store_operand(mem(Reg::Rbp, value), &args[0], total)?;
                let all = name == "simd_reduce_all";
                self.a.mov_ri(Reg::R8, if all { u64::MAX } else { 0 });
                let mut offset = 0;
                while offset < total {
                    let chunk = [8, 4, 2, 1]
                        .into_iter()
                        .find(|&size| size <= total - offset)
                        .unwrap();
                    self.load_sized(Reg::Rax, mem(Reg::Rbp, value + offset as i32), chunk);
                    if all && chunk < 8 {
                        self.a.mov_ri(Reg::Rcx, u64::MAX << (chunk * 8));
                        self.a.alu_rr(Alu::Or, Size::B64, Reg::Rax, Reg::Rcx);
                    }
                    self.a.alu_rr(
                        if all { Alu::And } else { Alu::Or },
                        Size::B64,
                        Reg::R8,
                        Reg::Rax,
                    );
                    offset += chunk;
                }
                if all {
                    self.a.alu_ri(Alu::Cmp, Size::B64, Reg::R8, -1);
                } else {
                    self.a.test_rr(Size::B64, Reg::R8, Reg::R8);
                }
                self.a.setcc(if all { Cond::E } else { Cond::Ne }, Reg::Rax);
                self.a.zx_rr(Size::B8, Reg::Rax, Reg::Rax);
                self.store_result(dest, 1)
            }
            "simd_bitmask" => {
                let ty = self.operand_ty(&args[0]);
                let (element, count, size) = self.simd_shape(ty)?;
                let destination_ty =
                    self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                let output_size = self.layout(destination_ty)?.size;
                if !element.is_integral()
                    || !destination_ty.is_integral()
                    || output_size > 8
                    || count > output_size * 8
                {
                    return Err("unsupported SIMD bitmask output".into());
                }
                let value = self.alloc(size * count, 16);
                self.store_operand(mem(Reg::Rbp, value), &args[0], size * count)?;
                self.a.mov_ri(Reg::R8, 0);
                for lane in 0..count {
                    self.load_sized(Reg::Rax, mem(Reg::Rbp, value + (lane * size) as i32), size);
                    self.a
                        .shift_ri(Shift::Shr, Size::B64, Reg::Rax, (size * 8 - 1) as u8);
                    if lane != 0 {
                        self.a.shift_ri(Shift::Shl, Size::B64, Reg::Rax, lane as u8);
                    }
                    self.a.alu_rr(Alu::Or, Size::B64, Reg::R8, Reg::Rax);
                }
                self.a.mov_rr(Size::B64, Reg::Rax, Reg::R8);
                self.store_result(dest, output_size)
            }
            "atomic_load" => {
                let ty = iargs.ty(0);
                let size = self.layout(ty)?.size;
                if !matches!(size, 1 | 2 | 4 | 8) {
                    return Err(format!("atomic_load of {size} bytes isn't supported yet"));
                }
                self.load_scalar(&args[0], Reg::Rsi)?;
                self.a
                    .atomic_load(Size::from_bytes(size), Reg::Rax, Reg::Rsi);
                self.store_result(dest, size)
            }
            "atomic_store" => {
                let size = self.layout(iargs.ty(0))?.size;
                if !matches!(size, 1 | 2 | 4 | 8) {
                    return Err(format!("atomic store of {size} bytes isn't supported yet"));
                }
                let pointer = self.alloc(8, 8);
                self.load_scalar(&args[0], Reg::Rax)?;
                self.a.store(Size::B64, mem(Reg::Rbp, pointer), Reg::Rax);
                self.load_scalar(&args[1], Reg::Rax)?;
                self.a.load(Size::B64, Reg::Rsi, mem(Reg::Rbp, pointer));
                self.a
                    .atomic_store(Size::from_bytes(size), Reg::Rsi, Reg::Rax);
                Ok(())
            }
            "atomic_cxchg" | "atomic_cxchgweak" => {
                let size = self.layout(iargs.ty(0))?.size;
                if !matches!(size, 1 | 2 | 4 | 8) {
                    return Err(format!(
                        "atomic compare-exchange of {size} bytes isn't supported yet"
                    ));
                }
                let mut slots = Vec::new();
                for argument in args {
                    let slot = self.alloc(8, 8);
                    self.load_scalar(argument, Reg::Rax)?;
                    self.a.store(Size::B64, mem(Reg::Rbp, slot), Reg::Rax);
                    slots.push(slot);
                }
                self.a.load(Size::B64, Reg::Rsi, mem(Reg::Rbp, slots[0]));
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, slots[1]));
                self.a.load(Size::B64, Reg::Rdx, mem(Reg::Rbp, slots[2]));
                // A strong CAS is a valid implementation of the weak operation.
                // Stronger ordering satisfies every ordering requested by core.
                self.a
                    .atomic_cmpxchg(Size::from_bytes(size), Reg::Rsi, Reg::Rdx, Reg::Rcx);
                let result = self.alloc(16, 8);
                self.a.store(Size::B64, mem(Reg::Rbp, result), Reg::Rax);
                self.a.store(Size::B64, mem(Reg::Rbp, result + 8), Reg::Rcx);
                let d = self.place(dest, DEST)?;
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, result));
                self.store_sized(d.mem(d.layout.field_offset(0) as i32), Reg::Rax, size);
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, result + 8));
                self.a
                    .store(Size::B8, d.mem(d.layout.field_offset(1) as i32), Reg::Rax);
                Ok(())
            }
            "atomic_or" | "atomic_and" | "atomic_xor" | "atomic_nand" | "atomic_xadd"
            | "atomic_xsub" | "atomic_xchg" | "atomic_min" | "atomic_max" | "atomic_umin"
            | "atomic_umax" => {
                let size = self.layout(iargs.ty(0))?.size;
                if !matches!(size, 1 | 2 | 4 | 8) {
                    return Err(format!(
                        "atomic read-modify-write of {size} bytes isn't supported yet"
                    ));
                }
                let pointer = self.alloc(8, 8);
                let operand = self.alloc(8, 8);
                let observed = self.alloc(8, 8);
                self.load_scalar(&args[0], Reg::Rax)?;
                self.a.store(Size::B64, mem(Reg::Rbp, pointer), Reg::Rax);
                self.load_scalar(&args[1], Reg::Rax)?;
                self.a.store(Size::B64, mem(Reg::Rbp, operand), Reg::Rax);
                self.a.load(Size::B64, Reg::Rsi, mem(Reg::Rbp, pointer));
                self.a
                    .atomic_load(Size::from_bytes(size), Reg::Rax, Reg::Rsi);
                let retry = self.a.new_label();
                self.a.bind(retry);
                self.a.store(Size::B64, mem(Reg::Rbp, observed), Reg::Rax);
                self.a.load(Size::B64, Reg::Rdx, mem(Reg::Rbp, operand));
                if name != "atomic_xchg" {
                    self.a.mov_rr(Size::B64, Reg::Rcx, Reg::Rax);
                    let op = match name {
                        "atomic_or" => Alu::Or,
                        "atomic_and" | "atomic_nand" => Alu::And,
                        "atomic_xor" => Alu::Xor,
                        "atomic_xadd" => Alu::Add,
                        "atomic_xsub" => Alu::Sub,
                        _ => Alu::Cmp,
                    };
                    self.a
                        .alu_rr(op, Size::from_bytes(size), Reg::Rcx, Reg::Rdx);
                    if name == "atomic_nand" {
                        self.a.not(Size::from_bytes(size), Reg::Rcx);
                    }
                    let condition = match name {
                        "atomic_min" => Some(Cond::G),
                        "atomic_max" => Some(Cond::L),
                        "atomic_umin" => Some(Cond::A),
                        "atomic_umax" => Some(Cond::B),
                        _ => None,
                    };
                    if let Some(condition) = condition {
                        self.a.cmov(condition, Reg::Rcx, Reg::Rdx);
                    }
                    self.a.mov_rr(Size::B64, Reg::Rdx, Reg::Rcx);
                }
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, observed));
                self.a
                    .atomic_cmpxchg(Size::from_bytes(size), Reg::Rsi, Reg::Rdx, Reg::Rcx);
                self.a.test_rr(Size::B8, Reg::Rcx, Reg::Rcx);
                self.a.jcc(Cond::E, retry);
                self.store_result(dest, size)
            }
            // The emitter preserves MIR memory-operation order without an
            // instruction for a compiler-only fence.
            "assume" | "cold_path" | "atomic_singlethreadfence" => Ok(()),
            "atomic_fence" => {
                self.a.atomic_fence();
                Ok(())
            }
            "assert_zero_valid" => {
                if !self.cx.zero_valid(iargs.ty(0))? {
                    self.a.call_sym(Name::intern("abort"));
                    self.a.ud2();
                }
                Ok(())
            }
            "assert_mem_uninitialized_valid" => {
                if !self.cx.uninit_valid(iargs.ty(0))? {
                    self.a.call_sym(Name::intern("abort"));
                    self.a.ud2();
                }
                Ok(())
            }
            "assert_inhabited" => {
                let l = self.layout(iargs.ty(0))?;
                if matches!(l.abi, Abi::Uninhabited) {
                    self.a.call_sym(Name::intern("abort"));
                    self.a.ud2();
                }
                Ok(())
            }
            "discriminant_value" => {
                let ty = iargs.ty(0);
                let dty = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                let size = self.layout(dty)?.size;
                self.load_scalar(&args[0], Reg::Rsi)?;
                let value = PlaceRef {
                    base: Base::Reg(Reg::Rsi),
                    disp: 0,
                    ty,
                    layout: self.layout(ty)?,
                    meta: None,
                };
                self.read_discriminant(&value)?;
                self.store_discriminant(dest, size)
            }
            "rotate_left" | "rotate_right" => {
                let ty = self.operand_ty(&args[0]);
                let size = self.layout(ty)?.size;
                if !ty.is_integral() || !matches!(size, 1 | 2 | 4 | 8 | 16) {
                    return Err("rotation requires an 8–128 bit integer".into());
                }
                let input = self.alloc(size, 16);
                self.store_operand(mem(Reg::Rbp, input), &args[0], size)?;
                self.load_scalar(&args[1], Reg::Rcx)?;
                // Express both directions as a right rotation with a wrapped count.
                if name == "rotate_left" {
                    self.a.neg(Size::B32, Reg::Rcx);
                }
                self.a
                    .alu_ri(Alu::And, Size::B32, Reg::Rcx, (size * 8 - 1) as i32);
                self.load_sized(Reg::Rax, mem(Reg::Rbp, input), size.min(8));
                if size == 16 {
                    self.a.load(Size::B64, Reg::Rdx, mem(Reg::Rbp, input + 8));
                    let small = self.a.new_label();
                    let done = self.a.new_label();
                    self.a.alu_ri(Alu::Cmp, Size::B32, Reg::Rcx, 64);
                    self.a.jcc(Cond::B, small);
                    self.a.mov_rr(Size::B64, Reg::R8, Reg::Rax);
                    self.a.mov_rr(Size::B64, Reg::Rax, Reg::Rdx);
                    self.a.mov_rr(Size::B64, Reg::Rdx, Reg::R8);
                    self.a.bind(small);
                    self.a.alu_ri(Alu::And, Size::B32, Reg::Rcx, 63);
                    self.a.test_rr(Size::B32, Reg::Rcx, Reg::Rcx);
                    self.a.jcc(Cond::E, done);
                    self.a.mov_rr(Size::B64, Reg::R8, Reg::Rax);
                    self.a.mov_rr(Size::B64, Reg::R9, Reg::Rdx);
                    self.a.shift_cl(Shift::Shr, Size::B64, Reg::Rax);
                    self.a.shift_cl(Shift::Shr, Size::B64, Reg::Rdx);
                    self.a.neg(Size::B32, Reg::Rcx);
                    self.a.shift_cl(Shift::Shl, Size::B64, Reg::R8);
                    self.a.shift_cl(Shift::Shl, Size::B64, Reg::R9);
                    self.a.alu_rr(Alu::Or, Size::B64, Reg::Rax, Reg::R9);
                    self.a.alu_rr(Alu::Or, Size::B64, Reg::Rdx, Reg::R8);
                    self.a.bind(done);
                    let output = self.alloc(16, 16);
                    self.a.store(Size::B64, mem(Reg::Rbp, output), Reg::Rax);
                    self.a.store(Size::B64, mem(Reg::Rbp, output + 8), Reg::Rdx);
                    let d = self.place(dest, DEST)?;
                    self.copy_mem(d.mem(0), mem(Reg::Rbp, output), 16);
                    Ok(())
                } else {
                    self.a.mov_rr(Size::B64, Reg::Rdx, Reg::Rax);
                    self.a.shift_cl(Shift::Shr, Size::B64, Reg::Rax);
                    // Narrow values use an actual width-minus-count shift;
                    // the zero-count case keeps the original low bits.
                    self.a.neg(Size::B32, Reg::Rcx);
                    self.a
                        .alu_ri(Alu::Add, Size::B32, Reg::Rcx, (size * 8) as i32);
                    self.a.shift_cl(Shift::Shl, Size::B64, Reg::Rdx);
                    self.a.alu_rr(Alu::Or, Size::B64, Reg::Rax, Reg::Rdx);
                    self.store_result(dest, size)
                }
            }
            "bitreverse" | "bswap" => {
                let ty = self.operand_ty(&args[0]);
                let size = self.layout(ty)?.size;
                if !ty.is_integral() || !matches!(size, 1 | 2 | 4 | 8 | 16) {
                    return Err(format!("{name} requires an 8–128 bit integer"));
                }
                if size == 16 {
                    let input = self.alloc(16, 16);
                    let output = self.alloc(16, 16);
                    self.store_operand(mem(Reg::Rbp, input), &args[0], 16)?;
                    for word in 0..2 {
                        self.a
                            .load(Size::B64, Reg::Rax, mem(Reg::Rbp, input + word * 8));
                        if name == "bswap" {
                            self.a.swap_bytes(Reg::Rax, Reg::Rax);
                        } else {
                            self.a.reverse_bits(Reg::Rax, Reg::Rax);
                        }
                        self.a
                            .store(Size::B64, mem(Reg::Rbp, output + (1 - word) * 8), Reg::Rax);
                    }
                    let d = self.place(dest, DEST)?;
                    self.copy_mem(d.mem(0), mem(Reg::Rbp, output), 16);
                    Ok(())
                } else {
                    self.load_scalar(&args[0], Reg::Rax)?;
                    if name == "bswap" {
                        self.a.swap_bytes(Reg::Rax, Reg::Rax);
                    } else {
                        self.a.reverse_bits(Reg::Rax, Reg::Rax);
                    }
                    if size < 8 {
                        self.a
                            .shift_ri(Shift::Shr, Size::B64, Reg::Rax, (64 - size * 8) as u8);
                    }
                    self.store_result(dest, size)
                }
            }
            "cttz" | "cttz_nonzero" | "ctlz" | "ctlz_nonzero" => {
                let leading = name.starts_with("ctlz");
                let ty = self.operand_ty(&args[0]);
                let size = self.layout(ty)?.size;
                if size > 8 {
                    let value = self.alloc(16, 16);
                    self.store_operand(mem(Reg::Rbp, value), &args[0], 16)?;
                    let count = self.a.new_label();
                    let done = self.a.new_label();
                    self.a.mov_ri(Reg::R8, 0);
                    self.a.load(
                        Size::B64,
                        Reg::Rax,
                        mem(Reg::Rbp, value + if leading { 8 } else { 0 }),
                    );
                    self.a.test_rr(Size::B64, Reg::Rax, Reg::Rax);
                    self.a.jcc(Cond::Ne, count);
                    self.a.load(
                        Size::B64,
                        Reg::Rax,
                        mem(Reg::Rbp, value + if leading { 0 } else { 8 }),
                    );
                    self.a.mov_ri(Reg::R8, 64);
                    self.a.test_rr(Size::B64, Reg::Rax, Reg::Rax);
                    self.a.jcc(Cond::Ne, count);
                    self.a.mov_ri(Reg::Rax, 128);
                    self.a.jmp(done);
                    self.a.bind(count);
                    if leading {
                        self.a.leading_zeros(Reg::Rax, Reg::Rax);
                    } else {
                        self.a.trailing_zeros(Reg::Rax, Reg::Rax);
                    }
                    self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::R8);
                    self.a.bind(done);
                    return self.store_result(dest, 4);
                }
                self.load_scalar(&args[0], Reg::Rax)?;
                if size < 8 {
                    self.a.mov_ri(Reg::Rcx, (1u64 << (size * 8)) - 1);
                    self.a.alu_rr(Alu::And, Size::B64, Reg::Rax, Reg::Rcx);
                }
                let done = self.a.new_label();
                let nonzero = self.a.new_label();
                self.a.test_rr(Size::B64, Reg::Rax, Reg::Rax);
                self.a.jcc(Cond::Ne, nonzero);
                self.a.mov_ri(Reg::Rax, size * 8);
                self.a.jmp(done);
                self.a.bind(nonzero);
                if leading {
                    self.a.leading_zeros(Reg::Rax, Reg::Rax);
                    self.a
                        .alu_ri(Alu::Sub, Size::B64, Reg::Rax, (64 - size * 8) as i32);
                } else {
                    self.a.trailing_zeros(Reg::Rax, Reg::Rax);
                }
                self.a.bind(done);
                self.store_result(dest, 4)
            }
            "saturating_add" | "saturating_sub" => {
                let ty = self.operand_ty(&args[0]);
                let size = self.layout(ty)?.size;
                if !ty.is_integral() {
                    return Err(format!("{name} requires an integer operand, got {ty}"));
                }
                let signed = ty.is_signed();
                let add = name == "saturating_add";
                if size == 16 {
                    return self.saturating_integer128(dest, args, signed, add);
                }
                self.load_scalar(&args[0], Reg::Rax)?;
                self.a.push(Reg::Rax);
                self.load_scalar(&args[1], Reg::Rcx)?;
                self.a.pop(Reg::Rax);
                self.saturating_integer(size, signed, add);
                self.store_result(dest, size)
            }
            "raw_eq" => {
                let size = self.layout(iargs.ty(0))?.size;
                if size == 0 {
                    self.a.mov_ri(Reg::Rax, 1);
                } else {
                    let left = self.alloc(8, 8);
                    let right = self.alloc(8, 8);
                    self.store_operand(mem(Reg::Rbp, left), &args[0], 8)?;
                    self.store_operand(mem(Reg::Rbp, right), &args[1], 8)?;
                    let registers = self.arg_regs();
                    self.a.load(Size::B64, registers[0], mem(Reg::Rbp, left));
                    self.a.load(Size::B64, registers[1], mem(Reg::Rbp, right));
                    self.a.mov_ri(registers[2], size);
                    self.a.call_sym(Name::intern("memcmp"));
                    self.a.test_rr(Size::B32, Reg::Rax, Reg::Rax);
                    self.a.setcc(Cond::E, Reg::Rax);
                }
                self.store_result(dest, 1)
            }
            "compare_bytes" => {
                let mut slots = Vec::new();
                for arg in args {
                    let slot = self.alloc(8, 8);
                    self.store_operand(mem(Reg::Rbp, slot), arg, 8)?;
                    slots.push(slot);
                }
                for (i, slot) in slots.into_iter().enumerate() {
                    self.a
                        .load(Size::B64, self.arg_regs()[i], mem(Reg::Rbp, slot));
                }
                self.a.call_sym(Name::intern("memcmp"));
                self.store_result(dest, 4)
            }
            "slice_get_unchecked" => {
                let slot = self.alloc(16, 8);
                self.store_operand(mem(Reg::Rbp, slot), &args[0], 16)?;
                self.load_scalar(&args[1], Reg::Rcx)?;
                let size = self.layout(iargs.ty(2))?.size;
                self.mul_imm(Reg::Rcx, size as i32);
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, slot));
                self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::Rcx);
                self.store_result(dest, 8)
            }
            "wrapping_add" | "unchecked_add" | "wrapping_sub" | "unchecked_sub"
            | "wrapping_mul" | "unchecked_mul" | "unchecked_div" | "exact_div"
            | "unchecked_rem" | "unchecked_shl" | "unchecked_shr" | "add_with_overflow"
            | "sub_with_overflow" | "mul_with_overflow" | "offset" | "arith_offset"
            | "disjoint_bitor" | "three_way_compare" => {
                let checked = name.ends_with("_with_overflow");
                let op = match name {
                    "wrapping_add" | "unchecked_add" | "add_with_overflow" => BinOp::Add,
                    "wrapping_sub" | "unchecked_sub" | "sub_with_overflow" => BinOp::Sub,
                    "wrapping_mul" | "unchecked_mul" | "mul_with_overflow" => BinOp::Mul,
                    "unchecked_div" | "exact_div" => BinOp::Div,
                    "unchecked_rem" => BinOp::Rem,
                    "unchecked_shl" => BinOp::Shl,
                    "unchecked_shr" => BinOp::Shr,
                    "disjoint_bitor" => BinOp::BitOr,
                    "three_way_compare" => BinOp::Cmp,
                    _ => BinOp::Offset,
                };
                let ty = self.operand_ty(&args[0]);
                let size = self.layout(ty)?.size;
                self.binary(dest, op, &args[0], &args[1], size, checked)
            }
            "catch_unwind" if self.cx.unwinding() => {
                let slot = self.alloc(24, 8);
                for (i, arg) in args.iter().enumerate() {
                    self.store_operand(mem(Reg::Rbp, slot + 8 * i as i32), arg, 8)?;
                }
                for (i, reg) in self.cx.argument_registers().into_iter().enumerate() {
                    self.a
                        .load(Size::B64, reg, mem(Reg::Rbp, slot + 8 * i as i32));
                }
                self.cx
                    .catches
                    .store(true, std::sync::atomic::Ordering::Relaxed);
                self.a.call_sym(crate::unwind::CATCH);
                let result = urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest);
                let size = self.layout(self.mono(result))?.size;
                self.store_result(dest, size)
            }
            "catch_unwind" => {
                // With aborting panics no Rust exception can reach the catch
                // callback. Execute the try callback and report success.
                let callback = self.alloc(8, 8);
                self.store_operand(mem(Reg::Rbp, callback), &args[0], 8)?;
                self.load_scalar(&args[1], self.arg_regs()[0])?;
                self.a.load(Size::B64, Reg::R11, mem(Reg::Rbp, callback));
                self.a.call_r(Reg::R11);
                self.a.mov_ri(Reg::Rax, 0);
                self.store_result(dest, 1)
            }
            "ptr_mask" => {
                // The intrinsic operates on a thin pointer (the public raw
                // pointer methods split off and preserve any DST metadata).
                self.load_scalar(&args[0], Reg::Rax)?;
                self.a.push(Reg::Rax);
                self.load_scalar(&args[1], Reg::Rcx)?;
                self.a.pop(Reg::Rax);
                self.a.alu_rr(Alu::And, Size::B64, Reg::Rax, Reg::Rcx);
                self.store_result(dest, 8)
            }
            "ptr_offset_from" | "ptr_offset_from_unsigned" => {
                self.load_scalar(&args[0], Reg::Rax)?;
                self.a.push(Reg::Rax);
                self.load_scalar(&args[1], Reg::Rcx)?;
                self.a.pop(Reg::Rax);
                self.a.alu_rr(Alu::Sub, Size::B64, Reg::Rax, Reg::Rcx);
                let stride = self.layout(iargs.ty(0))?.size;
                if stride == 0 {
                    self.a.ud2();
                    return Ok(());
                }
                self.a.mov_ri(Reg::Rcx, stride);
                self.a.sign_extend_ax(Size::B64);
                self.a.idiv(Size::B64, Reg::Rcx);
                self.store_result(dest, 8)
            }
            "read_via_copy" => {
                self.load_scalar(&args[0], Reg::Rax)?;
                let saved = self.alloc(8, 8);
                self.a.store(Size::B64, mem(Reg::Rbp, saved), Reg::Rax);
                let d = self.place(dest, DEST)?;
                self.a.load(Size::B64, Reg::Rsi, mem(Reg::Rbp, saved));
                self.copy_mem(d.mem(0), mem(Reg::Rsi, 0), d.layout.size);
                Ok(())
            }
            "write_via_move" => {
                let size = self.layout(iargs.ty(0))?.size;
                let value = self.alloc(size.max(8), 8);
                self.store_operand(mem(Reg::Rbp, value), &args[1], size)?;
                self.load_scalar(&args[0], Reg::Rsi)?;
                self.copy_mem(mem(Reg::Rsi, 0), mem(Reg::Rbp, value), size);
                Ok(())
            }
            "write_box_via_move" => {
                let value_size = self.layout(iargs.ty(0))?.size;
                if self.layout(self.operand_ty(&args[0]))?.size != 8 {
                    return Err("write_box_via_move with a non-pointer Box isn't supported".into());
                }
                let value = self.alloc(value_size.max(8), 8);
                self.store_operand(mem(Reg::Rbp, value), &args[1], value_size)?;
                let box_slot = self.alloc(8, 8);
                self.load_scalar(&args[0], Reg::Rax)?;
                self.a.store(Size::B64, mem(Reg::Rbp, box_slot), Reg::Rax);
                self.a.mov_rr(Size::B64, Reg::R11, Reg::Rax);
                self.copy_mem(mem(Reg::R11, 0), mem(Reg::Rbp, value), value_size);
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, box_slot));
                self.store_result(dest, 8)
            }
            "typed_swap_nonoverlapping" => {
                let layout = self.layout(iargs.ty(0))?;
                let left = self.alloc(8, 8);
                let right = self.alloc(8, 8);
                let value = self.alloc(layout.size, layout.align);
                self.load_scalar(&args[0], Reg::Rax)?;
                self.a.store(Size::B64, mem(Reg::Rbp, left), Reg::Rax);
                self.load_scalar(&args[1], Reg::Rax)?;
                self.a.store(Size::B64, mem(Reg::Rbp, right), Reg::Rax);
                self.a.load(Size::B64, Reg::R11, mem(Reg::Rbp, left));
                self.copy_mem(mem(Reg::Rbp, value), mem(Reg::R11, 0), layout.size);
                self.a.load(Size::B64, Reg::R11, mem(Reg::Rbp, left));
                self.a.load(Size::B64, Reg::R10, mem(Reg::Rbp, right));
                self.copy_mem(mem(Reg::R11, 0), mem(Reg::R10, 0), layout.size);
                self.a.load(Size::B64, Reg::R11, mem(Reg::Rbp, right));
                self.copy_mem(mem(Reg::R11, 0), mem(Reg::Rbp, value), layout.size);
                Ok(())
            }
            "write_bytes" => {
                // Save all operands before loading ABI registers: an operand's
                // address calculation may itself use those registers.
                let mut slots = Vec::new();
                for arg in args {
                    let slot = self.alloc(8, 8);
                    self.load_scalar(arg, Reg::Rax)?;
                    self.a.store(Size::B64, mem(Reg::Rbp, slot), Reg::Rax);
                    slots.push(slot);
                }
                let size = self.layout(iargs.ty(0))?.size;
                let registers = self.arg_regs();
                self.a
                    .load(Size::B64, registers[2], mem(Reg::Rbp, slots[2]));
                self.a.mov_ri(Reg::Rax, size);
                self.a.imul_rr(Size::B64, registers[2], Reg::Rax);
                self.a
                    .load(Size::B64, registers[0], mem(Reg::Rbp, slots[0]));
                self.a
                    .load(Size::B64, registers[1], mem(Reg::Rbp, slots[1]));
                self.a.call_sym(Name::intern("memset"));
                Ok(())
            }
            "copy" | "copy_nonoverlapping" => {
                let mut slots = Vec::new();
                for arg in args {
                    let slot = self.alloc(8, 8);
                    self.load_scalar(arg, Reg::Rax)?;
                    self.a.store(Size::B64, mem(Reg::Rbp, slot), Reg::Rax);
                    slots.push(slot);
                }
                let size = self.layout(iargs.ty(0))?.size;
                let registers = self.arg_regs();
                self.a
                    .load(Size::B64, registers[2], mem(Reg::Rbp, slots[2]));
                self.a.mov_ri(Reg::Rax, size);
                self.a.imul_rr(Size::B64, registers[2], Reg::Rax);
                self.a
                    .load(Size::B64, registers[0], mem(Reg::Rbp, slots[1]));
                self.a
                    .load(Size::B64, registers[1], mem(Reg::Rbp, slots[0]));
                self.a
                    .call_sym(if name == "copy" { "memmove" } else { "memcpy" });
                Ok(())
            }
            "volatile_load" | "volatile_store" => {
                let layout = self.layout(iargs.ty(0))?;
                let size = layout.size;
                if size == 0 {
                    return Ok(());
                }
                let pointer = self.alloc(8, 8);
                self.load_scalar(&args[0], Reg::Rax)?;
                self.a.store(Size::B64, mem(Reg::Rbp, pointer), Reg::Rax);
                if !matches!(size, 1 | 2 | 4 | 8) {
                    // Keep the access inline and stage the value away from the raw
                    // pointer while evaluating the other operand.
                    let value = self.alloc(size, layout.align);
                    if name == "volatile_store" {
                        self.store_operand(mem(Reg::Rbp, value), &args[1], size)?;
                        self.a.load(Size::B64, Reg::Rsi, mem(Reg::Rbp, pointer));
                        self.copy_mem(mem(Reg::Rsi, 0), mem(Reg::Rbp, value), size);
                    } else {
                        self.a.load(Size::B64, Reg::Rsi, mem(Reg::Rbp, pointer));
                        self.copy_mem(mem(Reg::Rbp, value), mem(Reg::Rsi, 0), size);
                        let d = self.place(dest, DEST)?;
                        self.copy_mem(d.mem(0), mem(Reg::Rbp, value), size);
                    }
                    return Ok(());
                }
                if name == "volatile_store" {
                    self.load_scalar(&args[1], Reg::Rax)?;
                    self.a.load(Size::B64, Reg::Rsi, mem(Reg::Rbp, pointer));
                    self.a
                        .store(Size::from_bytes(size), mem(Reg::Rsi, 0), Reg::Rax);
                    Ok(())
                } else {
                    self.a.load(Size::B64, Reg::Rsi, mem(Reg::Rbp, pointer));
                    self.a
                        .load(Size::from_bytes(size), Reg::Rax, mem(Reg::Rsi, 0));
                    self.store_result(dest, size)
                }
            }
            "carrying_mul_add" => {
                let ty = self.operand_ty(&args[0]);
                let size = self.layout(ty)?.size;
                if ty == Ty::U128 && args.len() == 4 {
                    return self.carrying_mul_add128(args, dest);
                }
                if !ty.is_integral() || ty.is_signed() || size > 8 || args.len() != 4 {
                    return Err(format!(
                        "carrying_mul_add currently requires four unsigned operands up to 64 bits, got {ty} and {} operands",
                        args.len()
                    ));
                }
                let mut slots = Vec::new();
                for arg in args {
                    let slot = self.alloc(8, 8);
                    self.load_scalar(arg, Reg::Rax)?;
                    self.a.store(Size::B64, mem(Reg::Rbp, slot), Reg::Rax);
                    slots.push(slot);
                }
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, slots[0]));
                self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, slots[1]));
                self.a.mul(Size::B64, Reg::Rcx);
                for slot in &slots[2..] {
                    self.a.load(Size::B64, Reg::R8, mem(Reg::Rbp, *slot));
                    self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::R8);
                    self.a.setcc(Cond::B, Reg::R8);
                    self.a.zx_rr(Size::B8, Reg::R8, Reg::R8);
                    self.a.alu_rr(Alu::Add, Size::B64, Reg::Rdx, Reg::R8);
                }
                if size < 8 {
                    self.a.mov_rr(Size::B64, Reg::Rdx, Reg::Rax);
                    self.a
                        .shift_ri(Shift::Shr, Size::B64, Reg::Rdx, (size * 8) as u8);
                }
                let d = self.place(dest, DEST)?;
                self.store_sized(d.mem(0), Reg::Rax, size);
                self.store_sized(d.mem(d.layout.field_offset(1) as i32), Reg::Rdx, size);
                Ok(())
            }
            "const_eval_select" => {
                // Machine code always takes the runtime implementation. Do not
                // collect the const-only function just because its item is passed.
                let tuple_ty = self.operand_ty(&args[0]);
                let TyKind::Tuple(fields) = *tuple_ty.kind() else {
                    return Err("const_eval_select requires a tuple".into());
                };
                let mut operands = Vec::new();
                for (index, &ty) in fields.as_slice().iter().enumerate() {
                    let place = match &args[0] {
                        Operand::Copy(p) | Operand::Move(p) => p.clone(),
                        _ => return Err("nonempty const_eval_select tuple without a place".into()),
                    };
                    operands.push(Operand::Copy(place.field(index as u32, ty)));
                }
                match *self.operand_ty(&args[2]).kind() {
                    TyKind::FnDef(d, a) => {
                        if let Some(inst) = self.cx.resolve(d, a) {
                            self.cx.request(inst);
                        }
                    }
                    TyKind::FnPtr(_) => {}
                    _ => {
                        return Err("const_eval_select runtime closure is not supported yet".into());
                    }
                }
                self.call(&args[2], &operands, dest, span)
            }
            "aggregate_raw_ptr" => {
                self.load_scalar(&args[0], Reg::Rax)?;
                let ty = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                let size = self.layout(ty)?.size;
                let tmp = self.alloc(16, 8);
                self.a.store(Size::B64, mem(Reg::Rbp, tmp), Reg::Rax);
                if size > 8 {
                    self.load_scalar(&args[1], Reg::Rax)?;
                    self.a.store(Size::B64, mem(Reg::Rbp, tmp + 8), Reg::Rax);
                }
                let d = self.place(dest, DEST)?;
                self.copy_mem(d.mem(0), mem(Reg::Rbp, tmp), size);
                Ok(())
            }
            "ptr_guaranteed_cmp" => {
                self.load_scalar(&args[0], Reg::Rax)?;
                self.a.mov_rr(Size::B64, Reg::Rdx, Reg::Rax);
                self.load_scalar(&args[1], Reg::Rax)?;
                self.a.alu_rr(Alu::Cmp, Size::B64, Reg::Rax, Reg::Rdx);
                self.a.setcc(Cond::E, Reg::Rax);
                self.store_result(dest, 1)
            }
            "overflow_checks" => {
                let d = self.place(dest, DEST)?;
                self.store_imm(d.mem(0), u128::from(self.cx.mcx.overflow_checks), 1);
                Ok(())
            }
            "ub_checks" => {
                let d = self.place(dest, DEST)?;
                self.store_imm(d.mem(0), u128::from(self.cx.mcx.ub_checks), 1);
                Ok(())
            }
            "is_val_statically_known" | "contract_checks" => {
                self.a.mov_ri(Reg::Rax, 0);
                self.store_result(dest, 1)
            }
            "ctpop" => {
                let ty = self.operand_ty(&args[0]);
                let size = self.layout(ty)?.size;
                if size > 8 {
                    let value = self.alloc(16, 16);
                    let count = self.alloc(8, 8);
                    self.store_operand(mem(Reg::Rbp, value), &args[0], 16)?;
                    self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, value));
                    self.population_count();
                    self.a.store(Size::B64, mem(Reg::Rbp, count), Reg::Rax);
                    self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, value + 8));
                    self.population_count();
                    self.a.load(Size::B64, Reg::Rcx, mem(Reg::Rbp, count));
                    self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::Rcx);
                    return self.store_result(dest, 4);
                }
                self.load_scalar(&args[0], Reg::Rax)?;
                if size < 8 {
                    self.a.mov_ri(Reg::Rcx, (1u64 << (size * 8)) - 1);
                    self.a.alu_rr(Alu::And, Size::B64, Reg::Rax, Reg::Rcx);
                }
                self.population_count();
                self.store_result(dest, 4)
            }
            "vtable_size" | "vtable_align" => {
                self.load_scalar(&args[0], Reg::Rax)?;
                let offset = if name == "vtable_size" { 8 } else { 16 };
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rax, offset));
                self.store_result(dest, 8)
            }
            "size_of_val" | "align_of_val" => {
                let ty = iargs.ty(0);
                let layout = self.layout(ty)?;
                let align = name == "align_of_val";
                if !matches!(layout.abi, Abi::Aggregate { sized: false }) {
                    self.a
                        .mov_ri(Reg::Rax, if align { layout.align } else { layout.size });
                } else {
                    let pointer = self.alloc(16, 8);
                    self.store_operand(mem(Reg::Rbp, pointer), &args[0], 16)?;
                    self.dynamic_layout(ty, pointer + 8)?;
                    if align {
                        self.a.mov_rr(Size::B64, Reg::Rax, Reg::Rdx);
                    }
                }
                self.store_result(dest, 8)
            }
            "size_of" | "min_align_of" | "align_of" => {
                let t = iargs.ty(0);
                let l = self.layout(t)?;
                self.a
                    .mov_ri(Reg::Rax, if name == "size_of" { l.size } else { l.align });
                self.store_result(dest, 8)
            }
            "abort" | "abort_immediate" | "unreachable" => {
                self.a.ud2();
                Ok(())
            }
            "transmute" | "transmute_unchecked" | "black_box" | "likely" | "unlikely" => {
                let dty = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
                let size = self.layout(dty)?.size;
                let tmp = self.alloc(size.max(8), 8);
                self.store_operand(mem(Reg::Rbp, tmp), &args[0], size)?;
                let d = self.place(dest, DEST)?;
                self.copy_mem(d.mem(0), mem(Reg::Rbp, tmp), size);
                Ok(())
            }
            "caller_location" => {
                self.load_caller_location(Reg::Rax, span)?;
                self.store_result(dest, 8)
            }
            "ptr_metadata" => {
                let pty = self.operand_ty(&args[0]);
                let l = self.layout(pty)?;
                if l.size > 8 {
                    let tmp = self.alloc(l.size, 8);
                    self.store_operand(mem(Reg::Rbp, tmp), &args[0], l.size)?;
                    self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, tmp + 8));
                    self.store_result(dest, 8)?;
                }
                Ok(())
            }
            _ => self.composed_intrinsic(name, def, iargs, args, dest, span),
        }
    }
}
