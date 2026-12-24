//! Where the fields of structs and enums go. `repr(Rust)` leaves this to the compiler, but
//! code relies on rustc's sizes (`static_assert_size!`, `transmute` between equally sized
//! types), so this follows `rustc_abi::layout`: the same order, niches and tags.

use super::*;
use std::cmp::Reverse;
use urc_hir::Repr;

/// Towards which end of a struct its best niche goes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Bias {
    Start,
    End,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    AlwaysSized,
    /// Unsizing the last field must not move the others: it stays last.
    MaybeUnsized,
    /// After an enum tag of this size and alignment.
    Prefixed(u64, u64),
}

pub(super) type Fields = [Arc<Layout>];

fn uninhabited(fields: &Fields) -> bool {
    fields.iter().any(|f| matches!(f.abi, Abi::Uninhabited))
}

/// A variant that doesn't exist: no value can be constructed and it takes no space.
fn absent(fields: &Fields) -> bool {
    uninhabited(fields) && fields.iter().all(|f| f.size == 0 && f.align == 1)
}

pub(super) struct Calculator {
    pub ptr: u64,
}

impl Calculator {
    fn available(&self, layout: &Layout) -> u128 {
        layout.niche.map_or(0, |(_, s)| s.niche_count(self.ptr))
    }

    pub fn univariant(&self, fields: &Fields, repr: &Repr, kind: Kind) -> Option<Layout> {
        let layout = self.biased(fields, repr, kind, Bias::Start)?;
        // Enums prefer niches at an edge, so that smaller variants fit beside them.
        if kind != Kind::MaybeUnsized
            && fields.len() > 1
            && let Some((head, niche)) = layout.niche
        {
            let tail = layout.size - head - niche.prim.size(self.ptr);
            if head != 0 && tail > 0 {
                let other = self.biased(fields, repr, kind, Bias::End)?;
                if other.niche.is_some_and(|(at, _)| at > head && at > tail) {
                    return Some(other);
                }
            }
        }
        Some(layout)
    }

    /// Field indices in the order they are in memory.
    fn order(&self, fields: &Fields, repr: &Repr, kind: Kind, bias: Bias) -> Vec<usize> {
        let mut order: Vec<usize> = (0..fields.len()).collect();
        if repr.c || repr.simd || repr.int.is_some() || fields.len() < 2 {
            return order;
        }
        let end = fields.len() - usize::from(kind == Kind::MaybeUnsized);
        let sorted = &fields[..end];
        let max_align = sorted.iter().map(|f| f.align).max().unwrap_or(1);
        let largest_niche = sorted.iter().map(|f| self.available(f)).max().unwrap_or(0);
        // Fields with equal keys need no padding between them: `[u8; 4]` goes with `u32`.
        let group = |f: &Layout| -> u64 {
            if let Some(pack) = repr.packed {
                return f.align.min(pack);
            }
            let by_size = f.align.max(f.size).trailing_zeros();
            let log = match bias {
                _ if largest_niche == 0 => by_size,
                Bias::Start => max_align.trailing_zeros().min(by_size),
                Bias::End if self.available(f) == largest_niche => f.align.trailing_zeros(),
                Bias::End => by_size,
            };
            u64::from(log)
        };
        if let Kind::Prefixed(..) = kind {
            // Small alignments first, to fill the space after the tag.
            order[..end].sort_by_key(|&i| (group(&fields[i]), self.available(&fields[i])));
        } else {
            order[..end].sort_by_key(|&i| {
                let f = &fields[i];
                let available = self.available(f);
                let (niche, offset) = match bias {
                    Bias::Start => (!available, f.niche.map_or(0, |(at, _)| at)),
                    Bias::End => (
                        available,
                        f.niche
                            .map_or(0, |(at, s)| !(f.size - s.prim.size(self.ptr) - at)),
                    ),
                };
                (Reverse(group(f)), niche, offset)
            });
        }
        order
    }

    fn biased(&self, fields: &Fields, repr: &Repr, kind: Kind, bias: Bias) -> Option<Layout> {
        let pack = |align: u64| repr.packed.map_or(align, |p| align.min(p));
        let mut align = 1u64;
        let mut offset = 0u64;
        if let Kind::Prefixed(prefix_size, prefix_align) = kind {
            align = pack(prefix_align);
            offset = align_to(prefix_size, align);
        }
        let mut offsets = vec![0; fields.len()];
        let mut niche: Option<(u64, Scalar)> = None;
        let mut largest = 0;
        for i in self.order(fields, repr, kind, bias) {
            let f = &fields[i];
            let field_align = pack(f.align);
            offset = align_to(offset, field_align);
            align = align.max(field_align);
            offsets[i] = offset;
            if let Some((at, scalar)) = f.niche {
                let available = scalar.niche_count(self.ptr);
                if available > largest || (bias == Bias::End && available == largest) {
                    largest = available;
                    niche = Some((offset + at, scalar));
                }
            }
            offset = offset.checked_add(f.size).filter(|&o| o < 1 << 61)?;
        }
        if let Some(a) = repr.align {
            align = align.max(a);
        }
        let size = align_to(offset, align);
        let abi = if uninhabited(fields) {
            Abi::Uninhabited
        } else if fields.iter().any(|f| f.is_unsized()) {
            Abi::Aggregate { sized: false }
        } else if repr.packed.is_some() {
            Abi::Aggregate { sized: true }
        } else {
            self.scalar_abi(fields, &offsets, size, align)
        };
        Some(Layout {
            size,
            align,
            abi,
            fields: FieldsShape::Arbitrary { offsets },
            variants: Variants::Single { index: 0 },
            niche,
        })
    }

    /// Newtypes and pairs keep their scalar ABI, so they go in registers.
    fn scalar_abi(&self, fields: &Fields, offsets: &[u64], size: u64, align: u64) -> Abi {
        let mut data = (0..fields.len()).filter(|&i| fields[i].size > 0);
        let memory = Abi::Aggregate { sized: true };
        match (data.next(), data.next(), data.next()) {
            (Some(i), None, None) if fields[i].size == size && offsets[i] == 0 => {
                match fields[i].abi {
                    abi @ (Abi::Scalar(_) | Abi::ScalarPair(..)) => abi,
                    _ => memory,
                }
            }
            (Some(i), Some(j), None) => {
                let (i, j) = if offsets[i] < offsets[j] {
                    (i, j)
                } else {
                    (j, i)
                };
                let (Abi::Scalar(a), Abi::Scalar(b)) = (fields[i].abi, fields[j].abi) else {
                    return memory;
                };
                let second = align_to(a.prim.size(self.ptr), b.prim.align(self.ptr));
                let natural = align_to(second + b.prim.size(self.ptr), align);
                if offsets[i] == 0 && offsets[j] == second && natural == size {
                    Abi::ScalarPair(a, b)
                } else {
                    memory
                }
            }
            _ => memory,
        }
    }

    /// An enum's layout. `discriminants` has one value per variant.
    pub fn enumeration(
        &self,
        variants: &[Vec<Arc<Layout>>],
        repr: &Repr,
        discriminants: &[i128],
    ) -> Option<Layout> {
        let fixed = repr.c || repr.int.is_some();
        let mut present = (0..variants.len()).filter(|&v| fixed || !absent(&variants[v]));
        let Some(first) = present.next() else {
            return Some(Layout::uninhabited());
        };
        if present.next().is_none() && !fixed {
            let mut layout = self.univariant(&variants[first], repr, Kind::AlwaysSized)?;
            layout.variants = Variants::Single {
                index: first as u32,
            };
            return Some(layout);
        }
        let tagged = self.tagged(variants, repr, discriminants)?;
        // The smaller one, then the one with the larger niche, then the simpler one.
        match self.niche_filled(variants, repr) {
            Some(niche)
                if niche.size < tagged.size
                    || (niche.size == tagged.size
                        && self.available(&niche) > self.available(&tagged)) =>
            {
                Some(niche)
            }
            _ => Some(tagged),
        }
    }

    /// The tag is in invalid values of a field of the largest variant.
    fn niche_filled(&self, variants: &[Vec<Arc<Layout>>], repr: &Repr) -> Option<Layout> {
        if repr.c || repr.int.is_some() || variants.len() < 2 {
            return None;
        }
        let mut layouts: Vec<Layout> = variants
            .iter()
            .map(|fields| self.univariant(fields, repr, Kind::AlwaysSized))
            .collect::<Option<_>>()?;
        let align = layouts.iter().map(|l| l.align).max()?;
        let (largest, _) = layouts.iter().enumerate().max_by_key(|(_, l)| l.size)?;
        let mut tagged = (0..variants.len()).filter(|&v| v != largest && !absent(&variants[v]));
        let start = tagged.next()?;
        let end = tagged.last().unwrap_or(start);
        let (niche_offset, niche) = layouts[largest].niche?;
        let (niche_start, tag) = niche.reserve(self.ptr, (end - start) as u128 + 1)?;
        let niche_end = niche_offset + niche.prim.size(self.ptr);
        let size = align_to(layouts[largest].size, align);

        let others_empty = (0..layouts.len()).all(|v| v == largest || layouts[v].size == 0);
        let abi = match layouts[largest].abi {
            _ if !others_empty || size != layouts[largest].size => Abi::Aggregate { sized: true },
            _ if align != layouts[largest].align => Abi::Aggregate { sized: true },
            Abi::Scalar(_) => Abi::Scalar(tag),
            Abi::ScalarPair(_, b) if niche_offset == 0 => Abi::ScalarPair(tag, b),
            Abi::ScalarPair(a, _) => Abi::ScalarPair(a, tag),
            _ => Abi::Aggregate { sized: true },
        };
        // The other variants go before or after the tag.
        for (v, layout) in layouts.iter_mut().enumerate() {
            layout.variants = Variants::Single { index: v as u32 };
            if v == largest {
                continue;
            }
            layout.niche = None;
            if layout.size <= niche_offset {
                continue;
            }
            let shift = align_to(niche_end, layout.align);
            if shift + layout.size > size {
                return None;
            }
            if let FieldsShape::Arbitrary { offsets } = &mut layout.fields {
                offsets.iter_mut().for_each(|offset| *offset += shift);
            }
            layout.size += shift;
            if layout.abi != Abi::Uninhabited {
                layout.abi = Abi::Aggregate { sized: true };
            }
        }
        let all_uninhabited = layouts.iter().all(|l| l.abi == Abi::Uninhabited);
        Some(Layout {
            size,
            align,
            abi: if all_uninhabited {
                Abi::Uninhabited
            } else {
                abi
            },
            fields: FieldsShape::Arbitrary {
                offsets: vec![niche_offset],
            },
            variants: Variants::Multiple {
                tag,
                encoding: TagEncoding::Niche {
                    untagged: largest as u32,
                    variants_start: start as u32,
                    variants_end: end as u32,
                    niche_start,
                },
                tag_offset: niche_offset,
                variants: layouts.into_iter().map(Arc::new).collect(),
            },
            niche: (tag.niche_count(self.ptr) > 0).then_some((niche_offset, tag)),
        })
    }

    /// The integer for these discriminants, and whether it is signed.
    fn tag_integer(&self, repr: &Repr, min: i128, max: i128) -> (Integer, bool) {
        if let Some(int) = repr.int {
            let usize_int = if self.ptr == 8 {
                Integer::I64
            } else {
                Integer::I32
            };
            return match *urc_ty::lower_ty::prim_ty(int).kind() {
                TyKind::Int(i) => (int_of(i, usize_int), true),
                TyKind::Uint(u) => (uint_of(u, usize_int), false),
                _ => (Integer::I32, true),
            };
        }
        let signed = min < 0;
        let fit = Integer::fitting(min, max, signed);
        let least = if repr.c { Integer::I32 } else { Integer::I8 };
        (
            if fit.size() < least.size() {
                least
            } else {
                fit
            },
            signed,
        )
    }

    /// A tag first, then each variant's fields.
    fn tagged(
        &self,
        variants: &[Vec<Arc<Layout>>],
        repr: &Repr,
        discriminants: &[i128],
    ) -> Option<Layout> {
        let values: Vec<i128> = (0..variants.len())
            .filter(|&v| repr.c || !uninhabited(&variants[v]))
            .map(|v| discriminants[v])
            .collect();
        let min = values.iter().copied().min().unwrap_or(0).min(0);
        let max = values.iter().copied().max().unwrap_or(0).max(0);
        let (small, signed) = self.tag_integer(repr, min, max);
        // `repr(C)` is a tag followed by a union, aligned for all variants.
        let prefix_align = if repr.c {
            variants
                .iter()
                .flatten()
                .map(|f| f.align)
                .fold(small.size(), u64::max)
        } else {
            small.size()
        };
        let mut layouts: Vec<Layout> = variants
            .iter()
            .map(|fields| self.univariant(fields, repr, Kind::Prefixed(small.size(), prefix_align)))
            .collect::<Option<_>>()?;
        let align = layouts.iter().map(|l| l.align).max()?;
        let size = align_to(layouts.iter().map(|l| l.size).max()?, align);

        // The tag takes the padding before the first field that can't move.
        let mut integer = small;
        if !repr.c && repr.int.is_none() {
            let room = variants
                .iter()
                .zip(&layouts)
                .filter_map(|(fields, layout)| {
                    (0..fields.len())
                        .filter(|&i| fields[i].size > 0 || fields[i].align > 1)
                        .min_by_key(|&i| (layout.field_offset(i), fields[i].size > 0))
                        .map(|i| fields[i].align)
                })
                .min();
            integer = match room {
                Some(8..=128) => Integer::I64,
                Some(4) => Integer::I32,
                Some(2) => Integer::I16,
                _ => small,
            };
            if integer.size() < small.size() {
                integer = small;
            }
        }
        if integer.size() > small.size() {
            for layout in &mut layouts {
                if let FieldsShape::Arbitrary { offsets } = &mut layout.fields {
                    for offset in offsets.iter_mut().filter(|o| **o <= small.size()) {
                        *offset = integer.size();
                    }
                }
                if layout.size <= small.size() {
                    layout.size = integer.size();
                }
            }
        }
        let bits = integer.size() * 8;
        let mask = u128::MAX >> (128 - bits);
        let (start, end) = smallest_range(values.iter().map(|&v| v as u128 & mask), bits);
        let tag = Scalar {
            prim: Primitive::Int(integer, signed),
            start,
            end,
        };
        let abi = if layouts.iter().all(|l| l.abi == Abi::Uninhabited) {
            Abi::Uninhabited
        } else if integer.size() == size {
            Abi::Scalar(tag)
        } else {
            Abi::Aggregate { sized: true }
        };
        for (v, layout) in layouts.iter_mut().enumerate() {
            layout.variants = Variants::Single { index: v as u32 };
        }
        Some(Layout {
            size,
            align,
            abi,
            fields: FieldsShape::Arbitrary { offsets: vec![0] },
            variants: Variants::Multiple {
                tag,
                encoding: TagEncoding::Direct,
                tag_offset: 0,
                variants: layouts.into_iter().map(Arc::new).collect(),
            },
            niche: (tag.niche_count(self.ptr) > 0).then_some((0, tag)),
        })
    }
}

/// The smallest range with all these values, which may wrap around.
fn smallest_range(values: impl Iterator<Item = u128>, bits: u64) -> (u128, u128) {
    let mut values: Vec<u128> = values.collect();
    values.sort_unstable();
    values.dedup();
    let (Some(&min), Some(&max)) = (values.first(), values.last()) else {
        return (0, 0);
    };
    let mask = u128::MAX >> (128 - bits);
    std::iter::once((min, max))
        .chain(values.windows(2).map(|pair| (pair[1], pair[0])))
        .min_by_key(|(start, end)| end.wrapping_sub(*start) & mask)
        .unwrap()
}

impl Scalar {
    /// Takes `count` invalid values: the first one, and the scalar with them valid. `None`
    /// of an `Option` gets zero if possible.
    fn reserve(&self, ptr: u64, count: u128) -> Option<(u128, Scalar)> {
        if count > self.niche_count(ptr) {
            return None;
        }
        let mask = self.mask(ptr);
        let (start, end) = (self.start, self.end);
        let below = || {
            let first = start.wrapping_sub(count) & mask;
            (
                first,
                Scalar {
                    start: first,
                    ..*self
                },
            )
        };
        let above = || {
            (
                end.wrapping_add(1) & mask,
                Scalar {
                    end: end.wrapping_add(count) & mask,
                    ..*self
                },
            )
        };
        let distance = |value: u128| {
            let value = value & mask;
            value.min((mask - value).wrapping_add(1))
        };
        let use_start = if count == 1 && (start, end) != (0, 1) {
            distance(start.wrapping_sub(1)) <= distance(end.wrapping_add(1))
        } else if start > end {
            false
        } else if start <= mask - end {
            count <= start
        } else {
            (1..=end).contains(&(end.wrapping_add(count) & mask))
        };
        Some(if use_start { below() } else { above() })
    }
}
