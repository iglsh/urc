//! Unwinding: which calls of a function lead to which landing pad when they panic, and the
//! tables that tell the platform's unwinder. All values live in the frame, so a landing pad
//! needs nothing but the frame pointer, and every frame unwinds the same way.
use crate::CodegenCx;
use crate::machine::{Asm, Label, Reg, Size, mem};
use urc_mir::mono::Instance;
use urc_span::target::Arch;

/// How the unwinder gets through a function: the landing pads of its calls. Without any, a
/// panic passes right through.
pub type Unwind = Vec<CallSite>;

/// The calls between two offsets, and what a panic in one of them runs.
#[derive(Clone, Copy, Debug)]
pub struct CallSite {
    pub start: u32,
    pub end: u32,
    /// `None` lets it pass.
    pub pad: Option<(u32, Action)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    /// Cleans up, then continues the panic.
    Cleanup,
    /// Stops the panic.
    Catch,
    /// Ends the program. The unwinder has to know: it looks for something that stops the
    /// panic first, and reports that there's nothing instead of unwinding.
    Terminate,
}

/// A call site whose offsets aren't final yet.
pub(crate) struct Site {
    pub start: Label,
    pub end: Label,
    pub pad: Label,
    pub action: Action,
}

/// The call sites of a function that ends at `end`. Every offset is part of one: a panic in
/// a call the table doesn't know ends the program.
pub(crate) fn call_sites(a: &Asm, sites: &[Site], end: usize) -> Unwind {
    let mut ranges: Vec<_> = sites
        .iter()
        .map(|site| CallSite {
            start: a.offset(site.start),
            end: a.offset(site.end),
            pad: Some((a.offset(site.pad), site.action)),
        })
        .filter(|site| site.start < site.end)
        .collect();
    ranges.sort_by_key(|site| site.start);
    let mut out = Vec::with_capacity(ranges.len() * 2 + 1);
    let mut at = 0;
    let gap = |start, end| CallSite {
        start,
        end,
        pad: None,
    };
    for site in ranges {
        if at < site.start {
            out.push(gap(at, site.start));
        }
        at = site.end;
        out.push(site);
    }
    if !out.is_empty() && at < end as u32 {
        out.push(gap(at, end as u32));
    }
    out
}

fn uleb(out: &mut Vec<u8>, mut value: u32) {
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

/// The language-specific data of a function: what Rust's personality function reads.
pub fn language_data(sites: &[CallSite], out: &mut Vec<u8>) {
    const OMITTED: u8 = 0xff;
    const ULEB: u8 = 0x01;
    let mut table = Vec::new();
    // Two actions without a next one: catch anything, and a filter that nothing passes.
    const ACTIONS: [u8; 4] = [1, 0, 0x7f, 0];
    let mut acts = false;
    for site in sites {
        let (pad, action) = match site.pad {
            None => (0, 0),
            Some((pad, Action::Cleanup)) => (pad, 0),
            Some((pad, Action::Catch)) => (pad, 1),
            Some((pad, Action::Terminate)) => (pad, 3),
        };
        acts |= action != 0;
        for value in [site.start, site.end - site.start, pad, action] {
            uleb(&mut table, value);
        }
    }
    // Landing pads are relative to the function, and there are no type infos.
    out.extend([OMITTED, OMITTED, ULEB]);
    uleb(out, table.len() as u32);
    out.extend(table);
    if acts {
        out.extend(ACTIONS);
    }
}

impl CodegenCx<'_, '_> {
    /// Whether panics unwind: that takes a library that knows how.
    pub(crate) fn unwinding(&self) -> bool {
        self.personality().is_some()
    }

    /// The function that tells the unwinder what a frame does with a panic.
    pub(crate) fn personality(&self) -> Option<&str> {
        self.personality
            .get_or_init(|| {
                let def = self.tcx.lang_item("eh_personality")?;
                if self.panic_abort || self.tcx.generics_of(def).count() != 0 {
                    return None;
                }
                let inst = Instance::item(def, urc_ty::Args::EMPTY);
                self.request(inst);
                Some(self.symbol_for(inst))
            })
            .as_deref()
    }

    /// Ends the program over a panic that can't go on, with the message of a lang item.
    pub(crate) fn terminate(&self, a: &mut Asm, reason: &str) {
        let symbol = match self.tcx.lang_item(reason) {
            Some(def) if self.tcx.generics_of(def).count() == 0 => {
                let inst = Instance::item(def, urc_ty::Args::EMPTY);
                self.request(inst);
                self.symbol_for(inst)
            }
            _ => "abort".into(),
        };
        a.call_sym(&symbol);
        a.ud2();
    }

    /// `fn(call, data, catch) -> bool`: whether `call(data)` panicked. If so, `catch` got
    /// `data` and the exception.
    pub(crate) fn compile_catch(&self) -> crate::func::CompiledFn {
        let args = self.argument_registers();
        let mut a = Asm::new(self.target.arch);
        let frame = a.prologue();
        a.patch_frame(frame, 16);
        a.store(Size::B64, mem(Reg::Rbp, -8), args[1]);
        a.store(Size::B64, mem(Reg::Rbp, -16), args[2]);
        a.mov_rr(Size::B64, Reg::R11, args[0]);
        a.mov_rr(Size::B64, args[0], args[1]);
        let [start, end, pad] = std::array::from_fn(|_| a.new_label());
        a.bind(start);
        a.call_r(Reg::R11);
        a.bind(end);
        a.mov_ri(Reg::Rax, 0);
        a.epilogue();
        a.bind(pad);
        if args[1] != Reg::Rax {
            a.mov_rr(Size::B64, args[1], Reg::Rax);
        }
        a.load(Size::B64, args[0], mem(Reg::Rbp, -8));
        a.load(Size::B64, Reg::R11, mem(Reg::Rbp, -16));
        a.call_r(Reg::R11);
        a.mov_ri(Reg::Rax, 1);
        a.epilogue();
        a.finish();
        let site = Site {
            start,
            end,
            pad,
            action: Action::Catch,
        };
        let unwind = call_sites(&a, &[site], a.len());
        let (code, relocs) = a.parts();
        crate::func::CompiledFn {
            symbol: CATCH.into(),
            code,
            relocs,
            global: false,
            unwind: Some(unwind),
        }
    }

    pub(crate) fn argument_registers(&self) -> [Reg; 3] {
        if self.target.arch == Arch::Aarch64 {
            [Reg::Rax, Reg::Rdx, Reg::Rdi]
        } else {
            [Reg::Rdi, Reg::Rsi, Reg::Rdx]
        }
    }
}

pub(crate) const CATCH: &str = ".Lurc.catch_unwind";
/// Continues a panic with the exception it's given.
pub(crate) const RESUME: &str = "_Unwind_Resume";
