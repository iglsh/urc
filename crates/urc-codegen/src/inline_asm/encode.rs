//! Encodings of the Arm instructions that `asm!` in common crates and in `libm` consists of,
//! so these need neither a call nor the system assembler.

/// The operand's register number after one of `prefixes`: `x3`, `v2.16b`.
fn register(operand: &str, prefix: &str, suffix: &str) -> Option<u32> {
    let number = operand.strip_prefix(prefix)?.strip_suffix(suffix)?;
    let number: u32 = number.parse().ok()?;
    (number < 32 && !(number == 31 && matches!(prefix, "x" | "w"))).then_some(number)
}

fn barrier(name: &str) -> Option<u32> {
    Some(match name {
        "oshld" => 1,
        "oshst" => 2,
        "osh" => 3,
        "nshld" => 5,
        "nshst" => 6,
        "nsh" => 7,
        "ishld" => 9,
        "ishst" => 10,
        "ish" => 11,
        "ld" => 13,
        "st" => 14,
        "sy" => 15,
        _ => return None,
    })
}

pub(super) fn instruction(statement: &str) -> Option<u32> {
    let statement = statement.to_ascii_lowercase();
    let (name, operands) = statement
        .split_once(char::is_whitespace)
        .unwrap_or((&statement, ""));
    let operands: Vec<&str> = if operands.trim().is_empty() {
        Vec::new()
    } else {
        operands.split(',').map(str::trim).collect()
    };
    match (name, operands.as_slice()) {
        ("nop", []) => return Some(0xd503201f),
        ("yield", []) => return Some(0xd503203f),
        ("wfe", []) => return Some(0xd503205f),
        ("wfi", []) => return Some(0xd503207f),
        ("sev", []) => return Some(0xd503209f),
        ("sevl", []) => return Some(0xd50320bf),
        ("sb", []) => return Some(0xd50330ff),
        ("isb", [] | ["sy"]) => return Some(0xd5033fdf),
        ("dsb", [kind]) => return Some(0xd503309f | (barrier(kind)? << 8)),
        ("dmb", [kind]) => return Some(0xd50330bf | (barrier(kind)? << 8)),
        ("mrs", [to, "dit"]) => return Some(0xd53b42a0 | register(to, "x", "")?),
        ("msr", ["dit", "#1"]) => return Some(0xd503415f),
        ("msr", ["dit", "#0"]) => return Some(0xd503405f),
        ("msr", ["dit", from]) => return Some(0xd51b42a0 | register(from, "x", "")?),
        _ => {}
    }
    let crc = match name {
        "crc32b" => Some((0x1ac04000, "w")),
        "crc32h" => Some((0x1ac04400, "w")),
        "crc32w" => Some((0x1ac04800, "w")),
        "crc32x" => Some((0x9ac04c00, "x")),
        "crc32cb" => Some((0x1ac05000, "w")),
        "crc32ch" => Some((0x1ac05400, "w")),
        "crc32cw" => Some((0x1ac05800, "w")),
        "crc32cx" => Some((0x9ac05c00, "x")),
        _ => None,
    };
    if let (Some((opcode, data)), [d, n, m]) = (crc, operands.as_slice()) {
        return Some(
            opcode
                | register(d, "w", "")?
                | (register(n, "w", "")? << 5)
                | (register(m, data, "")? << 16),
        );
    }
    let scalar = |operand: &str| {
        register(operand, "s", "")
            .map(|r| (0u32, r))
            .or_else(|| register(operand, "d", "").map(|r| (1 << 22, r)))
    };
    let unary = match name {
        "fsqrt" => Some(0x1e21c000),
        "fabs" => Some(0x1e20c000),
        "frintn" => Some(0x1e244000),
        "frintp" => Some(0x1e24c000),
        "frintm" => Some(0x1e254000),
        "frintz" => Some(0x1e25c000),
        "frinta" => Some(0x1e264000),
        "frintx" => Some(0x1e274000),
        "frinti" => Some(0x1e27c000),
        _ => None,
    };
    match (name, operands.as_slice()) {
        (_, [d, n]) if unary.is_some() => {
            let ((size, d), (from, n)) = (scalar(d)?, scalar(n)?);
            (size == from).then_some(unary? | size | (n << 5) | d)
        }
        ("fmadd", [d, n, m, a]) => {
            let ((size, d), (s1, n), (s2, m), (s3, a)) =
                (scalar(d)?, scalar(n)?, scalar(m)?, scalar(a)?);
            (size == s1 && size == s2 && size == s3)
                .then_some(0x1f000000 | size | (m << 16) | (a << 10) | (n << 5) | d)
        }
        ("cmeq" | "and", [d, n, m]) => {
            let opcode = if name == "cmeq" {
                0x6e208c00
            } else {
                0x4e201c00
            };
            let v = |operand| register(operand, "v", ".16b");
            Some(opcode | v(d)? | (v(n)? << 5) | (v(m)? << 16))
        }
        ("shrn", [d, n, "#4"]) => {
            Some(0x0f0c8400 | register(d, "v", ".8b")? | (register(n, "v", ".8h")? << 5))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::instruction;

    // What clang assembles these to.
    #[test]
    fn encodings() {
        for (text, word) in [
            ("nop", 0xd503201f),
            ("isb sy", 0xd5033fdf),
            ("dsb nsh", 0xd503379f),
            ("dmb ish", 0xd5033bbf),
            ("sb", 0xd50330ff),
            ("mrs x3, dit", 0xd53b42a3),
            ("msr dit, x3", 0xd51b42a3),
            ("msr dit, #1", 0xd503415f),
            ("crc32b w0, w1, w2", 0x1ac24020),
            ("crc32cx w0, w1, x2", 0x9ac25c20),
            ("fsqrt d1, d2", 0x1e61c041),
            ("fsqrt s1, s2", 0x1e21c041),
            ("frintn d1, d2", 0x1e644041),
            ("frinta s1, s2", 0x1e264041),
            ("fmadd d0, d1, d2, d3", 0x1f420c20),
            ("cmeq v0.16b, v1.16b, v2.16b", 0x6e228c20),
            ("and v0.16b, v1.16b, v2.16b", 0x4e221c20),
            ("shrn v0.8b, v1.8h, #4", 0x0f0c8420),
        ] {
            assert_eq!(instruction(text), Some(word), "{text}");
        }
        for text in ["fsqrt d1, s2", "crc32b w0, w1, x2", "mov x0, x1", "nop x0"] {
            assert_eq!(instruction(text), None, "{text}");
        }
    }
}
