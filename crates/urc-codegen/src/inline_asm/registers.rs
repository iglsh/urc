//! The registers `asm!` operands can be in: their names, classes and moves to memory.

use std::fmt::Write;
use urc_span::FxHashSet;
use urc_span::target::Arch;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(super) enum Bank {
    General,
    Vector,
    /// AVX-512 masks.
    Mask,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(super) struct Register {
    pub bank: Bank,
    pub number: u8,
    /// Written for the 256 and 512-bit classes, whose names differ on x86.
    width: u8,
}

const X86_NAMES: [&str; 16] = [
    "ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "8", "9", "10", "11", "12", "13", "14", "15",
];

fn general(number: u8) -> Register {
    Register {
        bank: Bank::General,
        number,
        width: 0,
    }
}

fn vector(number: u8) -> Register {
    Register {
        bank: Bank::Vector,
        number,
        width: 0,
    }
}

impl Register {
    pub(super) fn callee_saved(self, arch: Arch) -> bool {
        match (arch, self.bank) {
            (Arch::Aarch64, Bank::General) => (20..=28).contains(&self.number),
            (Arch::Aarch64, Bank::Vector) => (8..=15).contains(&self.number),
            (Arch::X86_64, Bank::General) => (12..=15).contains(&self.number),
            _ => false,
        }
    }
}

/// `"x0"`, `"eax"`: `None` for registers that can only be clobbered.
pub(super) fn explicit(arch: Arch, name: &str) -> Result<Option<Register>, String> {
    let numbered = |prefixes: &[&str], limit: u8| {
        prefixes.iter().find_map(|prefix| {
            let number: u8 = name.strip_prefix(prefix)?.parse().ok()?;
            (number < limit).then_some(number)
        })
    };
    let reserved = |why: &str| {
        Err(format!(
            "invalid register `{name}`: {why} cannot be used as an operand for inline asm"
        ))
    };
    if arch == Arch::Aarch64 {
        match name {
            "x19" | "w19" => return reserved("x19 is used internally and"),
            "sp" | "wsp" => return reserved("the stack pointer"),
            "x29" | "w29" | "fp" | "wfp" => return reserved("the frame pointer"),
            "xzr" | "wzr" => return reserved("the zero register"),
            "lr" | "wlr" => return Ok(Some(general(30))),
            "ffr" | "za" | "zt0" => return Ok(None),
            _ => {}
        }
        if let Some(number) = numbered(&["x", "w"], 31) {
            return Ok(Some(general(number)));
        }
        if let Some(number) = numbered(&["v", "q", "d", "s", "h", "b", "z"], 32) {
            return Ok(Some(vector(number)));
        }
        if numbered(&["p"], 16).is_some() {
            return Ok(None);
        }
    } else {
        match name {
            "rsp" | "esp" | "sp" | "spl" => return reserved("the stack pointer"),
            "rbp" | "ebp" | "bp" | "bpl" => return reserved("the frame pointer"),
            "rbx" | "ebx" | "bx" | "bl" | "bh" => return reserved("rbx is used internally and"),
            "rip" | "eip" | "ip" => return reserved("the instruction pointer"),
            "st" | "k0" => return Ok(None),
            _ => {}
        }
        if let Some(number) = numbered(&["xmm", "ymm", "zmm"], 32) {
            return Ok(Some(vector(number)));
        }
        if let Some(number) = numbered(&["k"], 8) {
            return Ok(Some(Register {
                bank: Bank::Mask,
                number,
                width: 0,
            }));
        }
        if numbered(&["mm", "tmm"], 8).is_some() || name.starts_with("st(") {
            return Ok(None);
        }
        let base = name.trim_end_matches(['d', 'w', 'b']);
        if let Some(number) = base.strip_prefix('r').and_then(|n| n.parse::<u8>().ok())
            && (8..16).contains(&number)
        {
            return Ok(Some(general(number)));
        }
        for number in 0..8 {
            if [1, 2, 4, 8]
                .iter()
                .any(|&size| x86_name(general(number), size) == name)
                || (number < 4 && name == format!("{}h", &X86_NAMES[number as usize][..1]))
            {
                return Ok(Some(general(number)));
            }
        }
    }
    Err(format!("invalid register `{name}`: unknown register"))
}

/// A free register of a class.
pub(super) fn allocate(
    arch: Arch,
    class: &str,
    taken: &FxHashSet<Register>,
    apple: bool,
) -> Result<Register, String> {
    // Caller-saved registers first: the others must be saved around the template.
    let (candidates, width): (Vec<Register>, u8) = match (arch, class) {
        (Arch::Aarch64, "reg") => (
            (0..16)
                .chain([16, 17, 30])
                .chain((!apple).then_some(18))
                .chain(20..29)
                .map(general)
                .collect(),
            0,
        ),
        (Arch::Aarch64, "vreg") => ((0..8).chain(16..32).chain(8..16).map(vector).collect(), 0),
        (Arch::Aarch64, "vreg_low16") => ((0..16).map(vector).collect(), 0),
        (Arch::X86_64, "reg") => (
            [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
                .map(general)
                .to_vec(),
            0,
        ),
        (Arch::X86_64, "reg_abcd") => ([0, 1, 2].map(general).to_vec(), 0),
        (Arch::X86_64, "reg_byte") => (
            [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
                .map(general)
                .to_vec(),
            1,
        ),
        (Arch::X86_64, "xmm_reg") => ((0..16).map(vector).collect(), 0),
        (Arch::X86_64, "ymm_reg") => ((0..16).map(vector).collect(), 32),
        (Arch::X86_64, "zmm_reg") => ((0..32).map(vector).collect(), 64),
        (Arch::X86_64, "kreg") => (
            (1..8)
                .map(|number| Register {
                    bank: Bank::Mask,
                    number,
                    width: 0,
                })
                .collect(),
            0,
        ),
        _ => {
            return Err(format!(
                "invalid register class `{class}`: unknown register class"
            ));
        }
    };
    candidates
        .into_iter()
        .find(|c| {
            !taken
                .iter()
                .any(|t| t.bank == c.bank && t.number == c.number)
        })
        .map(|register| Register { width, ..register })
        .ok_or_else(|| "inline assembly requires more registers than available".into())
}

/// How a template spells an operand's register.
pub(super) fn name(
    arch: Arch,
    register: Register,
    modifier: Option<char>,
) -> Result<String, String> {
    let number = register.number;
    let unknown = |modifier: char| {
        Err(format!(
            "invalid asm template modifier `{modifier}` for this register class"
        ))
    };
    if arch == Arch::Aarch64 {
        return match (register.bank, modifier) {
            (Bank::General, None | Some('x')) => Ok(format!("x{number}")),
            (Bank::General, Some('w')) => Ok(format!("w{number}")),
            (Bank::Vector, None) => Ok(format!("v{number}")),
            (Bank::Vector, Some(m @ ('v' | 'b' | 'h' | 's' | 'd' | 'q'))) => {
                Ok(format!("{m}{number}"))
            }
            (_, Some(m)) => unknown(m),
            _ => Err("invalid register".into()),
        };
    }
    match register.bank {
        Bank::General => Ok(match modifier {
            None if register.width == 1 => x86_name(register, 1),
            None | Some('r') => x86_name(register, 8),
            Some('e') => x86_name(register, 4),
            Some('x') => x86_name(register, 2),
            Some('l') => x86_name(register, 1),
            Some('h') if number < 4 => format!("{}h", &X86_NAMES[number as usize][..1]),
            Some(m) => return unknown(m),
        }),
        Bank::Vector => {
            let prefix = match (modifier, register.width) {
                (Some('x'), _) | (None, 0) => "xmm",
                (Some('y'), _) | (None, 32) => "ymm",
                (Some('z'), _) | (None, _) => "zmm",
                (Some(m), _) => return unknown(m),
            };
            Ok(format!("{prefix}{number}"))
        }
        Bank::Mask => match modifier {
            None => Ok(format!("k{number}")),
            Some(m) => unknown(m),
        },
    }
}

/// The name of an x86 general register's low `size` bytes.
pub(super) fn x86_name(register: Register, size: u8) -> String {
    let number = register.number as usize;
    let name = X86_NAMES[number];
    if number >= 8 {
        let suffix = match size {
            1 => "b",
            2 => "w",
            4 => "d",
            _ => "",
        };
        return format!("r{name}{suffix}");
    }
    match size {
        1 if number < 4 => format!("{}l", &name[..1]),
        1 => format!("{name}l"),
        2 => name.into(),
        4 => format!("e{name}"),
        _ => format!("r{name}"),
    }
}

/// Moves a register from (`load`) or to its slot in the buffer, whose address is in x19 or rbx.
pub(super) fn transfer(
    arch: Arch,
    text: &mut String,
    register: Register,
    offset: i32,
    size: u64,
    load: bool,
) {
    let number = register.number;
    let line = if arch == Arch::Aarch64 {
        let name = match (register.bank, size) {
            (Bank::Vector, 9..) => format!("q{number}"),
            (Bank::Vector, _) => format!("d{number}"),
            _ => format!("x{number}"),
        };
        let instruction = if load { "ldr" } else { "str" };
        format!("{instruction} {name}, [x19, #{offset}]")
    } else {
        let (instruction, name) = match (register.bank, size) {
            (Bank::General, _) => ("mov", x86_name(register, 8)),
            (Bank::Mask, _) => ("kmovq", format!("k{number}")),
            (Bank::Vector, 0..=8) => ("movq", format!("xmm{number}")),
            (Bank::Vector, 9..=16) => ("movups", format!("xmm{number}")),
            (Bank::Vector, 17..=32) => ("vmovups", format!("ymm{number}")),
            (Bank::Vector, _) => ("vmovups", format!("zmm{number}")),
        };
        if load {
            format!("{instruction} {name}, [rbx + {offset}]")
        } else {
            format!("{instruction} [rbx + {offset}], {name}")
        }
    };
    let _ = writeln!(text, "\t{line}");
}
