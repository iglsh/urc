//! Writing ELF64 relocatable objects (x86-64).

use crate::x86_64::asm::{Reloc, RelocKind};
use urc_span::FxHashMap;
use urc_span::Symbol as Name;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Section {
    Text,
    Rodata,
    /// Exception tables (`.gcc_except_table`).
    LanguageData,
    Data,
    Bss,
    /// Descriptors of thread-locals (Mach-O).
    ThreadVars,
    /// What thread-locals start as.
    ThreadData,
    /// What the unwinder knows about each function.
    Frames,
    Undef,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SymKind {
    Func,
    Object,
    ThreadLocal,
    NoType,
}

#[derive(Clone, Debug)]
pub struct Symbol {
    pub name: Name,
    pub section: Section,
    pub offset: u64,
    pub size: u64,
    pub global: bool,
    pub kind: SymKind,
}

/// A function in the text: every one sets up a frame pointer first thing.
#[derive(Clone, Copy, Debug)]
pub struct Frame {
    pub offset: u64,
    pub size: u64,
    /// Where its exception table is, if a panic does more than pass through.
    pub data: Option<u64>,
    /// How many pairs of registers it saves, and of floating-point registers.
    pub saved: (u8, u8),
}

#[derive(Default)]
pub struct Object {
    pub text: Vec<u8>,
    pub rodata: Vec<u8>,
    pub data: Vec<u8>,
    pub bss_size: u64,
    pub symbols: Vec<Symbol>,
    /// Relocations: the section they patch, and the relocation (offset within it).
    pub relocs: Vec<(Section, Reloc)>,
    /// The functions the unwinder has to know, by offset.
    pub frames: Vec<Frame>,
    /// Their exception tables.
    pub language_data: Vec<u8>,
    /// The symbol of the function that reads those.
    pub personality: Option<Name>,
    pub thread_vars: Vec<u8>,
    pub thread_data: Vec<u8>,
    pub thread_align: u64,
    pub text_align: u64,
    pub data_align: u64,
    pub rodata_align: u64,
}

const SHT_PROGBITS: u32 = 1;
const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_RELA: u32 = 4;
const SHT_NOBITS: u32 = 8;
const SHF_WRITE: u64 = 1;
const SHF_ALLOC: u64 = 2;
const SHF_EXECINSTR: u64 = 4;
const SHF_TLS: u64 = 0x400;
const SHF_INFO_LINK: u64 = 0x40;

struct Strtab {
    data: Vec<u8>,
    map: FxHashMap<String, u32>,
}

impl Strtab {
    fn new() -> Strtab {
        Strtab {
            data: vec![0],
            map: FxHashMap::default(),
        }
    }

    fn add(&mut self, s: &str) -> u32 {
        if s.is_empty() {
            return 0;
        }
        if let Some(&o) = self.map.get(s) {
            return o;
        }
        let o = self.data.len() as u32;
        self.data.extend_from_slice(s.as_bytes());
        self.data.push(0);
        self.map.insert(s.to_string(), o);
        o
    }
}

struct Shdr {
    name: u32,
    kind: u32,
    flags: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    entsize: u64,
}

fn push_u16(v: &mut Vec<u8>, x: u16) {
    v.extend_from_slice(&x.to_le_bytes());
}
fn push_u32(v: &mut Vec<u8>, x: u32) {
    v.extend_from_slice(&x.to_le_bytes());
}
fn push_u64(v: &mut Vec<u8>, x: u64) {
    v.extend_from_slice(&x.to_le_bytes());
}

fn pad_to(v: &mut Vec<u8>, align: u64) {
    while v.len() as u64 % align != 0 {
        v.push(0);
    }
}

impl Object {
    /// `.eh_frame`: how to get out of every function. They all start with `push rbp;
    /// mov rbp, rsp` and keep no other register. `relocate` gets the relative addresses to
    /// fill in: where, and what they are the distance to.
    fn eh_frame(
        &self,
        personality: Option<u64>,
        relocate: &mut dyn FnMut(u64, Section, u64),
    ) -> Vec<u8> {
        const RELATIVE: u8 = 0x1b; // pcrel | sdata4
        const INDIRECT: u8 = 0x80;
        let mut out = Vec::new();
        let finish = |out: &mut Vec<u8>, start: usize| {
            pad_to(out, 8);
            let length = (out.len() - start - 4) as u32;
            out[start..start + 4].copy_from_slice(&length.to_le_bytes());
        };
        // One common entry for functions without an exception table, one for those with.
        let mut common = [0usize; 2];
        for (with_data, at) in common.iter_mut().enumerate() {
            let Some(personality) = (match with_data {
                0 => Some(None),
                _ => personality.map(Some),
            }) else {
                continue;
            };
            *at = out.len();
            push_u32(&mut out, 0);
            push_u32(&mut out, 0);
            out.push(1);
            out.extend_from_slice(if personality.is_some() {
                b"zPLR\0"
            } else {
                b"zR\0"
            });
            // Code alignment 1, data alignment -8, the return address in column 16.
            out.extend([1, 0x78, 16]);
            if let Some(offset) = personality {
                out.extend([7, INDIRECT | RELATIVE]);
                relocate(out.len() as u64, Section::Data, offset);
                push_u32(&mut out, 0);
                out.push(RELATIVE);
            } else {
                out.push(1);
            }
            out.push(RELATIVE);
            // The frame address is rsp + 8, the return address right below it.
            out.extend([0x0c, 7, 8, 0x80 | 16, 1]);
            finish(&mut out, *at);
        }
        for frame in &self.frames {
            let start = out.len();
            push_u32(&mut out, 0);
            let distance = out.len() - common[usize::from(frame.data.is_some())];
            push_u32(&mut out, distance as u32);
            relocate(out.len() as u64, Section::Text, frame.offset);
            push_u32(&mut out, 0);
            push_u32(&mut out, frame.size as u32);
            if let Some(data) = frame.data {
                out.push(4);
                relocate(out.len() as u64, Section::LanguageData, data);
                push_u32(&mut out, 0);
            } else {
                out.push(0);
            }
            // After the push the frame address is rsp + 16 with rbp below; then rbp + 16.
            out.extend([0x40 | 1, 0x0e, 16, 0x80 | 6, 2, 0x40 | 3, 0x0d, 6]);
            finish(&mut out, start);
        }
        out
    }

    pub fn write(&self) -> Vec<u8> {
        // Section indices: these in order, then the rest.
        let sec_index = |s: Section| -> u16 {
            match s {
                Section::Text => 1,
                Section::Rodata => 2,
                Section::Data => 3,
                Section::Bss => 4,
                Section::LanguageData => 5,
                Section::Frames => 6,
                Section::ThreadData => 7,
                Section::ThreadVars => unreachable!("for Mach-O"),
                Section::Undef => 0,
            }
        };
        let mut strtab = Strtab::new();
        let mut shstrtab = Strtab::new();
        // Symbols: the null symbol, locals, then globals (ELF requires locals first).
        let mut order: Vec<usize> = (0..self.symbols.len())
            .filter(|&i| !self.symbols[i].global)
            .collect();
        let first_global = order.len() + 4;
        order.extend((0..self.symbols.len()).filter(|&i| self.symbols[i].global));
        let mut sym_index: FxHashMap<Name, u32> = FxHashMap::default();
        let mut symtab = vec![0u8; 24];
        // Symbols for sections: the unwind info refers to functions by offset.
        for section in [Section::Text, Section::LanguageData, Section::Data] {
            const STT_SECTION: u8 = 3;
            push_u32(&mut symtab, 0);
            symtab.extend([STT_SECTION, 0]);
            push_u16(&mut symtab, sec_index(section));
            symtab.extend([0; 16]);
        }
        const TEXT: u64 = 1;
        const LANGUAGE_DATA: u64 = 2;
        const DATA: u64 = 3;
        for (n, &i) in order.iter().enumerate() {
            let s = &self.symbols[i];
            sym_index.insert(s.name, n as u32 + 4);
            let name = strtab.add(s.name.as_str().trim_start_matches('\u{1}'));
            let bind = if s.global { 1u8 } else { 0u8 };
            let ty = match s.kind {
                SymKind::Func => 2u8,
                SymKind::Object => 1u8,
                SymKind::NoType => 0u8,
                SymKind::ThreadLocal => 6u8,
            };
            push_u32(&mut symtab, name);
            symtab.push((bind << 4) | ty);
            symtab.push(0);
            push_u16(&mut symtab, sec_index(s.section));
            push_u64(&mut symtab, s.offset);
            push_u64(&mut symtab, s.size);
        }
        let mut rela: FxHashMap<Section, Vec<u8>> = FxHashMap::default();
        for (sec, r) in &self.relocs {
            let sym = *sym_index
                .get(&r.symbol)
                .unwrap_or_else(|| panic!("relocation to unknown symbol `{}`", r.symbol));
            let ty: u64 = match r.kind {
                RelocKind::Abs64 => 1,
                RelocKind::Pc32 => 2,
                RelocKind::Plt32 => 4,
                RelocKind::ThreadOffset => 22,
                _ => unreachable!("ARM relocations must not be written to x86 ELF"),
            };
            let out = rela.entry(*sec).or_default();
            push_u64(out, r.offset);
            push_u64(out, ((sym as u64) << 32) | ty);
            push_u64(out, r.addend as u64);
        }

        let mut data = self.data.clone();
        let mut frames = Vec::new();
        if !self.frames.is_empty() {
            let personality = self.personality.as_ref().map(|name| {
                // Read-only sections of shared objects can't refer to it directly.
                pad_to(&mut data, 8);
                let at = data.len() as u64;
                push_u64(&mut data, 0);
                let relocs = rela.entry(Section::Data).or_default();
                push_u64(relocs, at);
                push_u64(relocs, u64::from(sym_index[name]) << 32 | 1);
                push_u64(relocs, 0);
                at
            });
            let relocs = rela.entry(Section::Frames).or_default();
            frames = self.eh_frame(personality, &mut |offset, section, addend| {
                const R_X86_64_PC32: u64 = 2;
                let symbol = match section {
                    Section::Text => TEXT,
                    Section::LanguageData => LANGUAGE_DATA,
                    _ => DATA,
                };
                push_u64(relocs, offset);
                push_u64(relocs, symbol << 32 | R_X86_64_PC32);
                push_u64(relocs, addend);
            });
        }

        let mut out = vec![0u8; 64];
        let mut shdrs: Vec<Shdr> = vec![Shdr {
            name: 0,
            kind: 0,
            flags: 0,
            offset: 0,
            size: 0,
            link: 0,
            info: 0,
            align: 0,
            entsize: 0,
        }];
        let mut add_section = |out: &mut Vec<u8>,
                               shdrs: &mut Vec<Shdr>,
                               name: &str,
                               kind: u32,
                               flags: u64,
                               data: &[u8],
                               align: u64,
                               link: u32,
                               info: u32,
                               entsize: u64| {
            pad_to(out, align.max(1));
            let offset = out.len() as u64;
            if kind != SHT_NOBITS {
                out.extend_from_slice(data);
            }
            shdrs.push(Shdr {
                name: shstrtab.add(name),
                kind,
                flags,
                offset,
                size: data.len() as u64,
                link,
                info,
                align,
                entsize,
            });
        };
        add_section(
            &mut out,
            &mut shdrs,
            ".text",
            SHT_PROGBITS,
            SHF_ALLOC | SHF_EXECINSTR,
            &self.text,
            self.text_align.max(16),
            0,
            0,
            0,
        );
        add_section(
            &mut out,
            &mut shdrs,
            ".rodata",
            SHT_PROGBITS,
            SHF_ALLOC,
            &self.rodata,
            self.rodata_align.max(16),
            0,
            0,
            0,
        );
        add_section(
            &mut out,
            &mut shdrs,
            ".data",
            SHT_PROGBITS,
            SHF_ALLOC | SHF_WRITE,
            &data,
            self.data_align.max(16),
            0,
            0,
            0,
        );
        // .bss: no bytes in the file; its size is set below.
        add_section(
            &mut out,
            &mut shdrs,
            ".bss",
            SHT_NOBITS,
            SHF_ALLOC | SHF_WRITE,
            &[],
            16,
            0,
            0,
            0,
        );
        shdrs[4].size = self.bss_size;
        for (name, data, align) in [
            (".gcc_except_table", &self.language_data, 4),
            (".eh_frame", &frames, 8),
        ] {
            add_section(
                &mut out,
                &mut shdrs,
                name,
                SHT_PROGBITS,
                SHF_ALLOC,
                data,
                align,
                0,
                0,
                0,
            );
        }
        add_section(
            &mut out,
            &mut shdrs,
            ".tdata",
            SHT_PROGBITS,
            SHF_ALLOC | SHF_WRITE | SHF_TLS,
            &self.thread_data,
            self.thread_align,
            0,
            0,
            0,
        );
        let relocated = [
            (Section::Text, ".rela.text"),
            (Section::Rodata, ".rela.rodata"),
            (Section::Data, ".rela.data"),
            (Section::Frames, ".rela.eh_frame"),
            (Section::ThreadData, ".rela.tdata"),
        ];
        let symtab_index = 8 + relocated
            .iter()
            .filter(|(s, _)| rela.contains_key(s))
            .count() as u32;
        for (sec, name) in relocated {
            if let Some(data) = rela.get(&sec) {
                add_section(
                    &mut out,
                    &mut shdrs,
                    name,
                    SHT_RELA,
                    SHF_INFO_LINK,
                    data,
                    8,
                    symtab_index,
                    sec_index(sec) as u32,
                    24,
                );
            }
        }
        add_section(
            &mut out,
            &mut shdrs,
            ".symtab",
            SHT_SYMTAB,
            0,
            &symtab,
            8,
            symtab_index + 1,
            first_global as u32,
            24,
        );
        let strtab_data = strtab.data.clone();
        add_section(
            &mut out,
            &mut shdrs,
            ".strtab",
            SHT_STRTAB,
            0,
            &strtab_data,
            1,
            0,
            0,
            0,
        );
        add_section(
            &mut out,
            &mut shdrs,
            ".note.GNU-stack",
            SHT_PROGBITS,
            0,
            &[],
            1,
            0,
            0,
            0,
        );
        let shstrtab_name = shstrtab.add(".shstrtab");
        let shstrtab_data = shstrtab.data.clone();
        pad_to(&mut out, 1);
        let sh_off_data = out.len() as u64;
        out.extend_from_slice(&shstrtab_data);
        shdrs.push(Shdr {
            name: shstrtab_name,
            kind: SHT_STRTAB,
            flags: 0,
            offset: sh_off_data,
            size: shstrtab_data.len() as u64,
            link: 0,
            info: 0,
            align: 1,
            entsize: 0,
        });
        pad_to(&mut out, 8);
        let shoff = out.len() as u64;
        for s in &shdrs {
            push_u32(&mut out, s.name);
            push_u32(&mut out, s.kind);
            push_u64(&mut out, s.flags);
            push_u64(&mut out, 0);
            push_u64(&mut out, s.offset);
            push_u64(&mut out, s.size);
            push_u32(&mut out, s.link);
            push_u32(&mut out, s.info);
            push_u64(&mut out, s.align);
            push_u64(&mut out, s.entsize);
        }
        // The ELF header.
        let mut h = Vec::with_capacity(64);
        h.extend_from_slice(&[0x7F, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        push_u16(&mut h, 1); // ET_REL
        push_u16(&mut h, 62); // EM_X86_64
        push_u32(&mut h, 1);
        push_u64(&mut h, 0);
        push_u64(&mut h, 0);
        push_u64(&mut h, shoff);
        push_u32(&mut h, 0);
        push_u16(&mut h, 64);
        push_u16(&mut h, 0);
        push_u16(&mut h, 0);
        push_u16(&mut h, 64);
        push_u16(&mut h, shdrs.len() as u16);
        push_u16(&mut h, shdrs.len() as u16 - 1);
        out[..64].copy_from_slice(&h);
        out
    }
}
