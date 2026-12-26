//! `asm!`, `naked_asm!` and `global_asm!`.
//!
//! The operands' values pass through a buffer in the caller's frame. Arm templates made only
//! of instructions [`encode`] knows run in place. Every other template becomes a function of
//! its own, in assembly: it saves the callee-saved registers the template uses, loads the
//! inputs from the buffer, runs the template and stores the outputs. The system assembler
//! turns these functions, `global_asm!` and naked functions into a second object.

mod encode;
mod registers;

use crate::func::{DEST, FnGen};
use crate::machine::{Alu, Asm, Cond, Reg, Size, mem};
use crate::{CodegenCx, Name};
use registers::{Bank, Register};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::hash::{Hash, Hasher};
use std::sync::Arc;
use urc_hir::{self as hir, AsmMacro, AsmOptions, AsmPiece};
use urc_mir::mir::*;
use urc_mir::mono::{Instance, InstanceKind};
use urc_span::FxHashSet;
use urc_span::target::{Arch, Target};
use urc_ty::{Args, TyKind};

/// The assembly a compilation produces.
#[derive(Default)]
pub(crate) struct Assembly {
    /// By symbol, so the text doesn't depend on the order functions are compiled in.
    pieces: BTreeMap<String, String>,
    /// What the assembly refers to: these symbols must be visible outside the main object.
    pub(crate) referenced: FxHashSet<Name>,
}

impl Assembly {
    pub(crate) fn len(&self) -> usize {
        self.pieces.len()
    }

    /// The assembler's input, if there is any.
    pub(crate) fn finish(&self, target: &Target) -> Option<String> {
        if self.pieces.is_empty() {
            return None;
        }
        let mut text = String::from(".text\n");
        for piece in self.pieces.values() {
            text.push_str(piece);
        }
        text.push_str(if target.os == "macos" {
            ".subsections_via_symbols\n"
        } else {
            ".section .note.GNU-stack,\"\",%progbits\n"
        });
        Some(text)
    }
}

/// A register operand.
struct Slot {
    register: Register,
    /// Its place in the buffer.
    offset: i32,
    size: u64,
    input: bool,
    output: bool,
}

/// What an operand's placeholder stands for.
enum Rendered {
    Register(usize),
    Text(String),
}

impl FnGen<'_, '_, '_> {
    pub(crate) fn inline_asm(
        &mut self,
        asm: &InlineAsm,
        operands: &[AsmOperand],
        destination: Option<BasicBlock>,
        labels: &[BasicBlock],
    ) -> Result<(), String> {
        let target = self.cx.target;
        let mut slots: Vec<Slot> = Vec::new();
        let mut rendered = Vec::with_capacity(operands.len());
        // Explicit registers are taken before the allocator chooses any.
        let mut taken = FxHashSet::default();
        for operand in operands {
            if let Some(hir::AsmReg::Explicit(name)) = register_of(operand)
                && let Some(register) = registers::explicit(target.arch, name.as_str())?
            {
                taken.insert(register);
            }
        }
        let mut buffer = 0i32;
        for operand in operands {
            let (input, output) = match operand {
                AsmOperand::Const(value) => {
                    rendered.push(Rendered::Text(self.asm_const(value)?));
                    continue;
                }
                AsmOperand::Sym(value) => {
                    rendered.push(Rendered::Text(self.asm_symbol(value)?));
                    continue;
                }
                AsmOperand::Label(index) => {
                    rendered.push(Rendered::Text(local_label(target, *index)));
                    continue;
                }
                AsmOperand::In { .. } => (true, false),
                AsmOperand::Out { place, .. } => (false, place.is_some()),
                AsmOperand::InOut { place, .. } => (true, place.is_some()),
            };
            let mut size = match operand.value() {
                Some(value) => self.layout(self.operand_ty(value))?.size,
                None => 0,
            };
            if let Some(place) = operand.place() {
                let ty = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, place));
                size = size.max(self.layout(ty)?.size);
            }
            let register = match register_of(operand).unwrap() {
                hir::AsmReg::Explicit(name) => registers::explicit(target.arch, name.as_str())?,
                hir::AsmReg::Class(class) => {
                    let register = registers::allocate(
                        target.arch,
                        class.as_str(),
                        &taken,
                        target.os == "macos",
                    )?;
                    taken.insert(register);
                    Some(register)
                }
            };
            // A register no value can be in, such as `st(0)`: only ever clobbered.
            let Some(register) = register else {
                if input || output {
                    return Err("this register can only be used as a clobber".into());
                }
                rendered.push(Rendered::Text(String::new()));
                continue;
            };
            let room = (size.max(8) as i32 + 7) / 8 * 8;
            if room >= 16 {
                buffer = (buffer + 15) / 16 * 16;
            }
            rendered.push(Rendered::Register(slots.len()));
            slots.push(Slot {
                register,
                offset: buffer,
                size,
                input,
                output,
            });
            buffer += room;
        }

        let template = render(target, asm, &rendered, &slots)?;
        let base = self.alloc(buffer.max(1) as u64, 16);
        let at = |offset: i32| mem(Reg::Rbp, base + offset);
        let mut registers = rendered.iter();
        for operand in operands {
            let slot = match registers.next() {
                Some(Rendered::Register(slot)) => &slots[*slot],
                _ => continue,
            };
            if let Some(value) = operand.value() {
                if slot.size < 8 {
                    self.a.store_imm(Size::B64, at(slot.offset), 0);
                }
                let size = self.layout(self.operand_ty(value))?.size;
                self.store_operand(at(slot.offset), value, size)?;
            }
        }

        let nothing = is_comment(target.arch, &template) && labels.is_empty();
        let mut result = None;
        if nothing {
            // An optimization barrier. Values are in memory here anyway.
        } else if let Some(words) = in_place(target.arch, &template, &slots)
            && labels.is_empty()
            && let Asm::Arm(a) = &mut self.a
        {
            for slot in slots.iter().filter(|slot| slot.input) {
                a.transfer(
                    slot.register.arm(),
                    slot.register.vector(),
                    at(slot.offset),
                    slot.size,
                    true,
                );
            }
            for word in words {
                a.emit(word);
            }
            for slot in slots.iter().filter(|slot| slot.output) {
                a.transfer(
                    slot.register.arm(),
                    slot.register.vector(),
                    at(slot.offset),
                    slot.size,
                    false,
                );
            }
        } else {
            let symbol = self.asm_function(asm, &template, &slots, &taken, labels.len());
            let argument = self.arg_regs()[0];
            self.a.lea(argument, at(0));
            self.a.call_sym(symbol);
            if !labels.is_empty() {
                let slot = self.alloc(8, 8);
                self.a.store(Size::B64, mem(Reg::Rbp, slot), Reg::Rax);
                result = Some(slot);
            }
        }

        let mut registers = rendered.iter();
        for operand in operands {
            let slot = match registers.next() {
                Some(Rendered::Register(slot)) => &slots[*slot],
                _ => continue,
            };
            if let Some(place) = operand.place() {
                let place = self.place(place, DEST)?;
                let size = place.layout_size();
                self.copy_mem(place.mem(0), at(slot.offset), size);
            }
        }
        if let Some(slot) = result {
            for (index, block) in labels.iter().enumerate() {
                self.a.load(Size::B64, Reg::Rax, mem(Reg::Rbp, slot));
                self.a
                    .alu_ri(Alu::Cmp, Size::B32, Reg::Rax, index as i32 + 1);
                let label = self.block_label(*block);
                self.a.jcc(Cond::E, label);
            }
        }
        match destination {
            Some(block) => {
                let label = self.block_label(block);
                self.a.jmp(label);
            }
            None => self.a.ud2(),
        }
        Ok(())
    }

    /// Emits the function around a template and returns its symbol.
    fn asm_function(
        &self,
        asm: &InlineAsm,
        template: &str,
        slots: &[Slot],
        taken: &FxHashSet<Register>,
        labels: usize,
    ) -> String {
        let target = self.cx.target;
        let mut saved: Vec<Register> = taken
            .iter()
            .copied()
            .filter(|register| register.callee_saved(target.arch))
            .collect();
        saved.sort();
        let mut text = String::new();
        let stores = |text: &mut String| {
            for slot in slots.iter().filter(|slot| slot.output) {
                registers::transfer(
                    target.arch,
                    text,
                    slot.register,
                    slot.offset,
                    slot.size,
                    false,
                );
            }
        };
        let arm = target.arch == Arch::Aarch64;
        if arm {
            text.push_str("\tstp x29, x30, [sp, #-16]!\n\tmov x29, sp\n");
            // x19 holds the buffer's address: like LLVM, operands can't use it.
            text.push_str("\tstp x19, xzr, [sp, #-16]!\n");
            for register in &saved {
                let _ = writeln!(text, "\tstr {}, [sp, #-16]!", register.arm_saved());
            }
            text.push_str("\tmov x19, x0\n");
        } else {
            text.push_str(".intel_syntax noprefix\n\tpush rbp\n\tmov rbp, rsp\n\tpush rbx\n");
            for register in &saved {
                let _ = writeln!(text, "\tpush {}", registers::x86_name(*register, 8));
            }
            if saved.len() % 2 == 0 {
                text.push_str("\tsub rsp, 8\n");
            }
            text.push_str("\tmov rbx, rdi\n");
        }
        // The register holding the buffer's address isn't an operand, so any order works.
        for slot in slots.iter().filter(|slot| slot.input) {
            registers::transfer(
                target.arch,
                &mut text,
                slot.register,
                slot.offset,
                slot.size,
                true,
            );
        }
        let att = !arm && asm.options.contains(AsmOptions::ATT_SYNTAX);
        if att {
            text.push_str(".att_syntax\n");
        }
        text.push_str(template);
        text.push('\n');
        if att {
            text.push_str(".intel_syntax noprefix\n");
        }
        if asm.options.contains(AsmOptions::NORETURN) {
            text.push_str(if arm { "\tbrk #1\n" } else { "\tud2\n" });
        }
        let exit = local_label(target, labels);
        stores(&mut text);
        if labels > 0 {
            text.push_str(if arm {
                "\tmov w0, #0\n"
            } else {
                "\txor eax, eax\n"
            });
            let _ = writeln!(text, "{exit}:");
        }
        if arm {
            for register in saved.iter().rev() {
                let _ = writeln!(text, "\tldr {}, [sp], #16", register.arm_saved());
            }
            text.push_str("\tldp x19, xzr, [sp], #16\n\tldp x29, x30, [sp], #16\n\tret\n");
        } else {
            if saved.len() % 2 == 0 {
                text.push_str("\tadd rsp, 8\n");
            }
            for register in saved.iter().rev() {
                let _ = writeln!(text, "\tpop {}", registers::x86_name(*register, 8));
            }
            text.push_str("\tpop rbx\n\tpop rbp\n\tret\n");
        }
        for label in 0..labels {
            let _ = writeln!(text, "{}:", local_label(target, label));
            stores(&mut text);
            let _ = if arm {
                writeln!(text, "\tmov w0, #{}\n\tb {exit}", label + 1)
            } else {
                writeln!(text, "\tmov eax, {}\n\tjmp {exit}", label + 1)
            };
        }
        if !arm {
            text.push_str(".att_syntax\n");
        }
        let mut hasher = rustc_hash::FxHasher::default();
        text.hash(&mut hasher);
        let id = format!("{:016x}", hasher.finish());
        let symbol = format!("__urc_asm_{id}");
        let text = text.replace(LABEL_ID, &id);
        let piece = format!("{}{text}", function_header(target, &symbol, false));
        let mut assembly = self.cx.assembly.lock().unwrap();
        assembly.pieces.insert(symbol.clone(), piece);
        symbol
    }

    /// The `naked_asm!` this body consists of.
    pub(crate) fn naked_asm(&self) -> Option<(Arc<InlineAsm>, Vec<AsmOperand>)> {
        self.body
            .blocks
            .iter()
            .find_map(|block| match &block.terminator.as_ref()?.kind {
                TerminatorKind::InlineAsm { asm, operands, .. } if asm.kind != AsmMacro::Asm => {
                    Some((asm.clone(), operands.clone()))
                }
                _ => None,
            })
    }

    /// A naked function or `global_asm!`: the template is all there is.
    pub(crate) fn emit_naked(
        &self,
        asm: &InlineAsm,
        operands: &[AsmOperand],
        symbol: Name,
        exported: bool,
    ) -> Result<(), String> {
        let target = self.cx.target;
        let rendered = operands
            .iter()
            .map(|operand| {
                Ok(Rendered::Text(match operand {
                    AsmOperand::Const(value) => self.asm_const(value)?,
                    AsmOperand::Sym(value) => self.asm_symbol(value)?,
                    _ => return Err("only `const` and `sym` operands work here".to_string()),
                }))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let template = render(target, asm, &rendered, &[])?;
        let mut text = String::new();
        if asm.kind == AsmMacro::NakedAsm {
            text.push_str(&function_header(target, symbol.as_str(), exported));
        }
        let intel = target.arch == Arch::X86_64 && !asm.options.contains(AsmOptions::ATT_SYNTAX);
        if intel {
            text.push_str(".intel_syntax noprefix\n");
        }
        text.push_str(&template);
        text.push('\n');
        if intel {
            text.push_str(".att_syntax\n");
        }
        if asm.kind == AsmMacro::GlobalAsm {
            // It may have left another section active.
            text.push_str(".text\n");
        }
        self.cx
            .assembly
            .lock()
            .unwrap()
            .pieces
            .insert(symbol.to_string(), text);
        Ok(())
    }

    fn asm_const(&self, value: &Operand) -> Result<String, String> {
        let ty = self.operand_ty(value);
        let bits = self.constant_bits(value)?;
        Ok(if ty.is_signed() {
            urc_ty::consteval::sext(bits, ty, self.cx.tcx.pointer_width).to_string()
        } else {
            bits.to_string()
        })
    }

    fn asm_symbol(&self, value: &Operand) -> Result<String, String> {
        let symbol = if let Operand::Constant(constant) = value
            && let ConstValue::StaticRef(def) = constant.kind
        {
            self.cx.requested_statics.lock().unwrap().push(def);
            self.cx.static_symbol(def)
        } else {
            let TyKind::FnDef(def, args) = *self.operand_ty(value).kind() else {
                return Err("a `sym` operand must name a function or a static".into());
            };
            let instance = self
                .cx
                .resolve(def, args)
                .ok_or("can't resolve a `sym` operand")?;
            self.cx.request(instance);
            self.cx.symbol_for(instance)
        };
        let mut assembly = self.cx.assembly.lock().unwrap();
        let name = symbol_text(self.cx.target, symbol.as_str());
        assembly.referenced.insert(symbol);
        Ok(name)
    }
}

/// Emits the `global_asm!`s of a crate and what it depends on.
pub(crate) fn global_asm(cx: &CodegenCx<'_, '_>) -> Result<(), String> {
    for &def in &cx.tcx.hir.special.assembly {
        if !cx.mcx.in_crate(def) {
            continue;
        }
        let instance = Instance {
            kind: InstanceKind::Item(def),
            args: Args::EMPTY,
        };
        let Some(body) = cx.mcx.instance_mir(instance) else {
            continue;
        };
        let function = FnGen::new(cx, instance, body);
        if let Some((asm, operands)) = function.naked_asm() {
            // In source order, before the functions.
            let key = format!("\0{:010}", def.0);
            function.emit_naked(&asm, &operands, key.into(), false)?;
        }
    }
    Ok(())
}

fn register_of(operand: &AsmOperand) -> Option<hir::AsmReg> {
    match operand {
        AsmOperand::In { reg, .. }
        | AsmOperand::Out { reg, .. }
        | AsmOperand::InOut { reg, .. } => Some(*reg),
        _ => None,
    }
}

/// Stands for a wrapper's hash in its own labels until its text is complete.
const LABEL_ID: &str = "\0id\0";

fn local_label(target: &Target, index: usize) -> String {
    let prefix = if target.os == "macos" { "L" } else { ".L" };
    format!("{prefix}urc_asm_{LABEL_ID}_{index}")
}

/// A symbol as the assembler spells it.
fn symbol_text(target: &Target, symbol: &str) -> String {
    let (prefix, symbol) = match symbol.strip_prefix('\u{1}') {
        Some(verbatim) => ("", verbatim),
        None if target.os == "macos" => ("_", symbol),
        None => ("", symbol),
    };
    if symbol
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '$' | '.'))
    {
        format!("{prefix}{symbol}")
    } else {
        format!("\"{prefix}{symbol}\"")
    }
}

fn function_header(target: &Target, symbol: &str, exported: bool) -> String {
    let name = symbol_text(target, symbol);
    let align = if target.arch == Arch::Aarch64 { 2 } else { 4 };
    let visibility = match (exported, target.os == "macos") {
        (true, _) => String::new(),
        (false, true) => format!(".private_extern {name}\n"),
        (false, false) => format!(".hidden {name}\n"),
    };
    let kind = if target.os == "macos" {
        String::new()
    } else {
        format!(".type {name}, %function\n")
    };
    format!(".globl {name}\n{visibility}{kind}.p2align {align}\n{name}:\n")
}

fn render(
    target: &Target,
    asm: &InlineAsm,
    operands: &[Rendered],
    slots: &[Slot],
) -> Result<String, String> {
    let att = target.arch == Arch::X86_64 && asm.options.contains(AsmOptions::ATT_SYNTAX);
    let mut text = String::new();
    for piece in &asm.template {
        match piece {
            AsmPiece::Text(part) => text.push_str(part),
            AsmPiece::Operand { index, modifier } => {
                match operands.get(*index).ok_or("an asm operand is missing")? {
                    Rendered::Text(part) => text.push_str(part),
                    Rendered::Register(slot) => {
                        if att {
                            text.push('%');
                        }
                        text.push_str(&registers::name(
                            target.arch,
                            slots[*slot].register,
                            *modifier,
                        )?);
                    }
                }
            }
        }
    }
    Ok(text)
}

/// The template's statements, without comments.
fn statements(arch: Arch, template: &str) -> Vec<String> {
    let mut text = String::new();
    let mut rest = template;
    while let Some(start) = rest.find("/*") {
        text.push_str(&rest[..start]);
        text.push(' ');
        rest = rest[start + 2..]
            .split_once("*/")
            .map_or("", |(_, rest)| rest);
    }
    text.push_str(rest);
    let mut out = Vec::new();
    for line in text.lines() {
        let line = line.split("//").next().unwrap_or("");
        // On Arm `#` starts a comment only at the start of a line: `#1` is an immediate.
        let line = if arch == Arch::X86_64 || line.trim_start().starts_with('#') {
            line.split('#').next().unwrap_or("")
        } else {
            line
        };
        out.extend(
            line.split(';')
                .map(str::trim)
                .filter(|statement| !statement.is_empty())
                .map(str::to_string),
        );
    }
    out
}

fn is_comment(arch: Arch, template: &str) -> bool {
    statements(arch, template).is_empty()
}

/// The instructions of a template that needs no function around it.
fn in_place(arch: Arch, template: &str, slots: &[Slot]) -> Option<Vec<u32>> {
    if arch != Arch::Aarch64
        || slots
            .iter()
            .any(|slot| slot.register.callee_saved(arch) || slot.register.scratch())
    {
        return None;
    }
    statements(arch, template)
        .iter()
        .map(|statement| encode::instruction(statement))
        .collect()
}

impl Register {
    fn arm(self) -> u32 {
        self.number as u32
    }

    fn vector(self) -> bool {
        self.bank == Bank::Vector
    }

    /// Registers the memory operands of an in-place transfer may need.
    fn scratch(self) -> bool {
        self.bank == Bank::General && matches!(self.number, 16..=30)
    }

    fn arm_saved(self) -> String {
        let prefix = if self.vector() { 'd' } else { 'x' };
        format!("{prefix}{}", self.number)
    }
}
