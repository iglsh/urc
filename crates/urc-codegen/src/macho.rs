//! Mach-O 64-bit relocatable objects for Apple arm64 and x86_64.
use crate::elf::{Object, Section, SymKind, Symbol};
use crate::x86_64::asm::RelocKind;
use urc_span::FxHashMap;
use urc_span::target::Arch;

fn u32le(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}
fn u64le(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}
fn name(out: &mut Vec<u8>, value: &str) {
    let mut field = [0u8; 16];
    field[..value.len()].copy_from_slice(value.as_bytes());
    out.extend_from_slice(&field);
}
fn align(n: usize, a: usize) -> usize {
    n.div_ceil(a) * a
}
fn index(section: Section) -> usize {
    match section {
        Section::Text => 0,
        Section::Rodata => 1,
        Section::LanguageData => 2,
        Section::Data => 3,
        Section::ThreadVars => 4,
        Section::ThreadData => 5,
        Section::Frames => 6,
        Section::Bss => 7,
        Section::Undef => SECTIONS,
    }
}
const SECTIONS: usize = 8;
/// Those with bytes in the file: all but the last.
const STORED: usize = SECTIONS - 1;

/// Every function starts with `push rbp; mov rbp, rsp` or `stp fp, lr, [sp, #-16]!;
/// mov fp, sp`, which compact unwind info has a word for. On AArch64 bits in it say which pairs
/// of registers are saved below.
const RBP_FRAME: u32 = 0x0100_0000;
const FP_FRAME: u32 = 0x0400_0000;
const HAS_LANGUAGE_DATA: u32 = 0x4000_0000;

pub fn write(object: &Object, arch: Arch) -> Vec<u8> {
    let arm = arch == Arch::Aarch64;
    let mut data = [
        object.text.clone(),
        object.rodata.clone(),
        object.language_data.clone(),
        object.data.clone(),
        object.thread_vars.clone(),
        object.thread_data.clone(),
        vec![0; object.frames.len() * 32],
        Vec::new(),
    ];
    let sizes: [usize; SECTIONS] = std::array::from_fn(|i| {
        if i == STORED {
            object.bss_size as usize
        } else {
            data[i].len()
        }
    });
    let aligns = [
        object.text_align.max(4) as usize,
        object.rodata_align.max(1) as usize,
        4,
        object.data_align.max(1) as usize,
        8,
        object.thread_align.max(1) as usize,
        8,
        16,
    ];
    let mut addresses = [0usize; SECTIONS];
    let mut end = 0;
    for i in 0..SECTIONS {
        addresses[i] = align(end, aligns[i]);
        end = addresses[i] + sizes[i];
    }
    // LC_SEGMENT_64 + the section_64 records, SYMTAB, DYSYMTAB, BUILD_VERSION.
    let commands_size = 72 + SECTIONS * 80 + 24 + 80 + 24;
    let mut offsets = [0usize; SECTIONS];
    let mut cursor = align(32 + commands_size, 16);
    for i in 0..STORED {
        cursor = align(cursor, aligns[i]);
        offsets[i] = cursor;
        cursor += sizes[i];
    }

    // lld goes by the symbol of an exception table, not by its offset.
    let mut tables: Vec<_> = object
        .frames
        .iter()
        .filter_map(|frame| frame.data)
        .collect();
    tables.sort_unstable();
    tables.dedup();
    let tables: Vec<_> = tables
        .into_iter()
        .enumerate()
        .map(|(i, offset)| Symbol {
            name: format!("GCC_except_table{i}").into(),
            global: false,
            section: Section::LanguageData,
            offset,
            size: 0,
            kind: SymKind::Object,
        })
        .collect();
    let mut symbols: Vec<_> = object.symbols.iter().chain(&tables).collect();
    symbols.sort_by_key(|s| {
        if s.section == Section::Undef {
            2
        } else if s.global {
            1
        } else {
            0
        }
    });
    let locals = symbols
        .iter()
        .take_while(|s| s.section != Section::Undef && !s.global)
        .count();
    let defined = symbols
        .iter()
        .filter(|s| s.section != Section::Undef)
        .count();
    let by_name: FxHashMap<_, _> = symbols
        .iter()
        .enumerate()
        .map(|(i, s)| (s.name.as_str(), i as u32))
        .collect();
    let mut relocations: [Vec<(u32, u32)>; SECTIONS] = std::array::from_fn(|_| Vec::new());
    for (section, reloc) in &object.relocs {
        let sec = index(*section);
        let symbol = by_name[reloc.symbol.as_str()];
        let local = symbols[symbol as usize].section != Section::Undef;
        let (kind, pcrel, length, addend) = match reloc.kind {
            RelocKind::Abs64 => (0, 0, 3, reloc.addend),
            RelocKind::Plt32 => (2, 1, 2, reloc.addend + 4),
            RelocKind::Pc32 => (1, 1, 2, reloc.addend + 4),
            RelocKind::ArmBranch26 => (2, 1, 2, 0),
            RelocKind::ThreadVariable => (9, 1, 2, reloc.addend + 4),
            RelocKind::ArmThreadPage21 => (8, 1, 2, 0),
            RelocKind::ArmThreadPageOff12 => (9, 0, 2, 0),
            RelocKind::ThreadOffset => unreachable!("an ELF relocation"),
            RelocKind::ArmGotPage21 => (if local { 3 } else { 5 }, 1, 2, 0),
            RelocKind::ArmGotPageOff12 => {
                if local {
                    let at = reloc.offset as usize;
                    let old = u32::from_le_bytes(data[sec][at..at + 4].try_into().unwrap());
                    let add = 0x91000000 | (old & 0x3ff); // ADD instead of GOT LDR
                    data[sec][at..at + 4].copy_from_slice(&add.to_le_bytes());
                }
                (if local { 4 } else { 6 }, 0, 2, 0)
            }
        };
        if !arm || reloc.kind == RelocKind::Abs64 {
            let at = reloc.offset as usize;
            if length == 3 {
                data[sec][at..at + 8].copy_from_slice(&addend.to_le_bytes());
            } else {
                data[sec][at..at + 4].copy_from_slice(&(addend as i32).to_le_bytes());
            }
        }
        relocations[sec].push((
            reloc.offset as u32,
            symbol | (pcrel << 24) | (length << 25) | (1 << 27) | (kind << 28),
        ));
    }
    let frames = index(Section::Frames);
    let personality = object
        .personality
        .as_ref()
        .map(|name| by_name[name.as_str()]);
    for (entry, frame) in object.frames.iter().enumerate() {
        const ABSOLUTE: u32 = 3 << 25;
        const EXTERNAL: u32 = 1 << 27;
        let at = entry * 32;
        let mut put = |offset: usize, bytes: &[u8]| {
            data[frames][at + offset..at + offset + bytes.len()].copy_from_slice(bytes);
        };
        // Within this object, addresses are relocated by section.
        let mut address = |field: usize, section: usize, offset: u64| {
            put(field, &(addresses[section] as u64 + offset).to_le_bytes());
            relocations[frames].push(((at + field) as u32, (section as u32 + 1) | ABSOLUTE));
        };
        address(0, index(Section::Text), frame.offset);
        if let Some(offset) = frame.data {
            address(24, index(Section::LanguageData), offset);
        }
        put(8, &(frame.size as u32).to_le_bytes());
        let mut encoding = if arm { FP_FRAME } else { RBP_FRAME };
        let (pairs, float_pairs) = frame.saved;
        encoding |= ((1 << pairs) - 1) | (((1 << float_pairs) - 1) << 8);
        if frame.data.is_some() {
            encoding |= HAS_LANGUAGE_DATA;
            let symbol = personality.expect("a personality for the exception tables");
            relocations[frames].push(((at + 16) as u32, symbol | ABSOLUTE | EXTERNAL));
        }
        put(12, &encoding.to_le_bytes());
    }
    let mut reloc_offsets = [0usize; SECTIONS];
    cursor = align(cursor, 8);
    for i in 0..SECTIONS {
        relocations[i].sort_by_key(|r| std::cmp::Reverse(r.0));
        reloc_offsets[i] = cursor;
        cursor += relocations[i].len() * 8;
    }
    let symoff = align(cursor, 8);
    let stroff = symoff + symbols.len() * 16;
    let mut strings = vec![0];
    let mut stridx = Vec::new();
    for s in &symbols {
        stridx.push(strings.len() as u32);
        // As in LLVM, a name that starts with `\u{1}` is the symbol as it is.
        match s.name.as_str().strip_prefix('\u{1}') {
            Some(verbatim) => strings.extend_from_slice(verbatim.as_bytes()),
            None => {
                strings.push(b'_');
                strings.extend_from_slice(s.name.as_str().as_bytes());
            }
        }
        strings.push(0);
    }

    let mut out = Vec::new();
    for value in [
        0xfeedfacf,
        if arm { 0x100000c } else { 0x1000007 },
        if arm { 0 } else { 3 },
        1,
        4,
        commands_size as u32,
        0x2000,
        0,
    ] {
        u32le(&mut out, value);
    }
    u32le(&mut out, 0x19);
    u32le(&mut out, 72 + SECTIONS as u32 * 80);
    name(&mut out, "");
    u64le(&mut out, 0);
    u64le(&mut out, end as u64);
    u64le(&mut out, offsets[0] as u64);
    u64le(
        &mut out,
        (offsets[STORED - 1] + sizes[STORED - 1] - offsets[0]) as u64,
    );
    for v in [7, 7, SECTIONS as u32, 0] {
        u32le(&mut out, v);
    }
    for (i, (sect, segment, flags)) in [
        ("__text", "__TEXT", 0x80000400),
        ("__const", "__TEXT", 0),
        ("__gcc_except_tab", "__TEXT", 0),
        ("__data", "__DATA", 0),
        ("__thread_vars", "__DATA", 0x13),
        ("__thread_data", "__DATA", 0x11),
        ("__compact_unwind", "__LD", 0x0200_0000),
        ("__bss", "__DATA", 1),
    ]
    .iter()
    .enumerate()
    {
        name(&mut out, sect);
        name(&mut out, segment);
        u64le(&mut out, addresses[i] as u64);
        u64le(&mut out, sizes[i] as u64);
        for v in [
            offsets[i] as u32,
            aligns[i].trailing_zeros(),
            reloc_offsets[i] as u32,
            relocations[i].len() as u32,
            *flags,
            0,
            0,
            0,
        ] {
            u32le(&mut out, v);
        }
    }
    for v in [
        2,
        24,
        symoff as u32,
        symbols.len() as u32,
        stroff as u32,
        strings.len() as u32,
    ] {
        u32le(&mut out, v);
    }
    for v in [
        0xb,
        80,
        0,
        locals as u32,
        locals as u32,
        (defined - locals) as u32,
        defined as u32,
        (symbols.len() - defined) as u32,
    ] {
        u32le(&mut out, v);
    }
    for _ in 0..12 {
        u32le(&mut out, 0);
    }
    for v in [
        0x32,
        24,
        1,
        if arm {
            11 << 16
        } else {
            (10 << 16) | (13 << 8)
        },
        0,
        0,
    ] {
        u32le(&mut out, v);
    }
    for i in 0..STORED {
        out.resize(offsets[i], 0);
        out.extend_from_slice(&data[i]);
    }
    for i in 0..SECTIONS {
        out.resize(reloc_offsets[i], 0);
        for (at, info) in &relocations[i] {
            u32le(&mut out, *at);
            u32le(&mut out, *info);
        }
    }
    out.resize(symoff, 0);
    for (i, s) in symbols.iter().enumerate() {
        u32le(&mut out, stridx[i]);
        let undef = s.section == Section::Undef;
        out.push(if undef { 1 } else { 0xe | u8::from(s.global) });
        out.push(if undef {
            0
        } else {
            (index(s.section) + 1) as u8
        });
        out.extend_from_slice(&0u16.to_le_bytes());
        u64le(
            &mut out,
            if undef {
                0
            } else {
                addresses[index(s.section)] as u64 + s.offset
            },
        );
    }
    out.extend_from_slice(&strings);
    out
}
