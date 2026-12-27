//! Whether what a constant computed is a value of its type. Unsafe code can make others, and
//! what uses the constant relies on there being none.
use super::*;
use urc_mir::layout::{Abi as LayoutAbi, Layout, TagEncoding, Variants};

/// How far into arrays it's looked.
const MOST_ELEMENTS: u64 = 1 << 12;

/// Where in the constant something is, and what's wrong with it.
type Invalid = (String, String);

impl CodegenCx<'_, '_> {
    /// What's wrong with the value of a constant of type `ty`, if anything is.
    pub(crate) fn invalid_value(&self, value: &Image, ty: Ty) -> Option<String> {
        let (path, found) = self.validate(value, 0, ty, &mut String::new()).err()?;
        let at = match path.as_str() {
            "" => String::new(),
            path => format!(" at {path},"),
        };
        Some(format!(
            "constructing invalid value of type {ty}:{at} encountered {found}"
        ))
    }

    fn validate(
        &self,
        value: &Image,
        offset: u64,
        ty: Ty,
        path: &mut String,
    ) -> Result<(), Invalid> {
        let invalid = |path: &String, found: String| Err((path.clone(), found));
        match *ty.kind() {
            TyKind::Never => {
                return invalid(path, "a value of the never type `!`".to_owned());
            }
            TyKind::Bool => {
                if let Some(bits) = scalar(value, offset, 1)
                    && bits > 1
                {
                    return invalid(path, format!("{bits:#04x}, but expected a boolean"));
                }
            }
            TyKind::Char => {
                if let Some(bits) = scalar(value, offset, 4)
                    && char::from_u32(bits as u32).is_none()
                {
                    let expected = "but expected a valid unicode scalar value (in `0..=0x10FFFF` \
                                    but not in `0xD800..=0xDFFF`)";
                    return invalid(path, format!("{bits:#010x}, {expected}"));
                }
            }
            TyKind::FnPtr(..) => {
                if let Some(bits) = scalar(value, offset, 8) {
                    let found = match bits {
                        0 => "null pointer".to_owned(),
                        bits => format!("{bits:#x}[noalloc]"),
                    };
                    return invalid(path, format!("{found}, but expected a function pointer"));
                }
            }
            TyKind::Ref(pointee, _) => {
                return self.validate_reference(value, offset, pointee, path);
            }
            TyKind::Array(element, len) => {
                if !self.can_be_invalid(element) {
                    return Ok(());
                }
                let (Ok(layout), Some(len)) = (self.lcx.layout_of(element), self.lcx.eval_len(len))
                else {
                    return Ok(());
                };
                for index in 0..len.min(MOST_ELEMENTS) {
                    let step = format!("[{index}]");
                    self.validate_field(value, offset + index * layout.size, element, path, &step)?;
                }
            }
            TyKind::Tuple(types) => {
                let Ok(layout) = self.lcx.layout_of(ty) else {
                    return Ok(());
                };
                for (index, &field) in types.as_slice().iter().enumerate() {
                    let at = offset + layout.field_offset(index);
                    self.validate_field(value, at, field, path, &format!(".{index}"))?;
                }
            }
            TyKind::Adt(def, args) => {
                let adt = self.tcx.adt_def(def);
                if adt.is_union() {
                    return Ok(());
                }
                if adt.variants.is_empty() {
                    let found = format!("a value of zero-variant enum `{ty}`");
                    return invalid(path, found);
                }
                let Ok(layout) = self.lcx.layout_of(ty) else {
                    return Ok(());
                };
                let length = path.len();
                let (variant, layout) = if adt.is_enum() {
                    let Some(variant) = self.variant_of(value, offset, &adt, &layout) else {
                        return Ok(());
                    };
                    let variant = match variant {
                        Ok(variant) => variant,
                        Err(tag) => {
                            path.push_str(".<enum-tag>");
                            return invalid(path, format!("{tag}, but expected a valid enum tag"));
                        }
                    };
                    let inner = self.lcx.variant_layout(&layout, variant);
                    if inner.abi == LayoutAbi::Uninhabited {
                        path.push_str(".<enum-tag>");
                        return invalid(path, "an uninhabited enum variant".to_owned());
                    }
                    let variant = &adt.variants[variant as usize];
                    path.push_str(&format!(".<enum-variant({})>", variant.name));
                    (variant, inner)
                } else {
                    (adt.non_enum_variant(), layout)
                };
                for (index, field) in variant.fields.iter().enumerate() {
                    let field_ty = self.mono_const_ty(field.ty, args);
                    let at = offset + layout.field_offset(index);
                    self.validate_field(value, at, field_ty, path, &format!(".{}", field.name))?;
                }
                path.truncate(length);
                // Only a few types of the standard library restrict their only field further.
                if adt.is_struct()
                    && let LayoutAbi::Scalar(range) = layout.abi
                    && let Some(bits) = scalar(value, offset, range.prim.size(8))
                    && !contains(range.start, range.end, bits)
                {
                    let expected = match (range.start, range.end) {
                        (start, end) if start > end => {
                            format!("less or equal to {end}, or greater or equal to {start}")
                        }
                        (0, end) => format!("less or equal to {end}"),
                        (start, end) if end == u128::MAX >> (128 - range.prim.size(8) * 8) => {
                            format!("greater or equal to {start}")
                        }
                        (start, end) => format!("in the range {start}..={end}"),
                    };
                    let found = format!("{bits}, but expected something {expected}");
                    return invalid(path, found);
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn validate_field(
        &self,
        value: &Image,
        offset: u64,
        ty: Ty,
        path: &mut String,
        step: &str,
    ) -> Result<(), Invalid> {
        let length = path.len();
        path.push_str(step);
        self.validate(value, offset, ty, path)?;
        path.truncate(length);
        Ok(())
    }

    fn validate_reference(
        &self,
        value: &Image,
        offset: u64,
        pointee: Ty,
        path: &str,
    ) -> Result<(), Invalid> {
        // One with a symbol leads to something.
        let Some(address) = scalar(value, offset, 8) else {
            return Ok(());
        };
        let found = if address == 0 {
            "a null reference".to_owned()
        } else {
            let size = match *pointee.kind() {
                TyKind::Slice(element) => {
                    let element = self.lcx.layout_of(element).map(|layout| layout.size);
                    let count = scalar(value, offset + 8, 8);
                    (element.ok().zip(count)).map(|(size, count)| count.saturating_mul(size.into()))
                }
                TyKind::Str => scalar(value, offset + 8, 8),
                TyKind::Dynamic(..) => None,
                _ => (self.lcx.layout_of(pointee).ok())
                    .filter(|layout| !layout.is_unsized())
                    .map(|layout| layout.size.into()),
            };
            match size {
                None | Some(0) => return Ok(()),
                Some(_) => {
                    format!("a dangling reference ({address:#x}[noalloc] has no provenance)")
                }
            }
        };
        Err((path.to_owned(), found))
    }

    /// The variant that's at `offset`, or its tag if there's none like that. `None` if it
    /// can't be told.
    fn variant_of(
        &self,
        value: &Image,
        offset: u64,
        adt: &urc_ty::collect::AdtDef,
        layout: &Layout,
    ) -> Option<Result<u32, String>> {
        let (tag, encoding, tag_offset) = match &layout.variants {
            Variants::Single { index } => return Some(Ok(*index)),
            Variants::Multiple {
                tag,
                encoding,
                tag_offset,
                ..
            } => (tag, encoding, *tag_offset),
        };
        let size = tag.prim.size(8);
        let Some(bits) = scalar(value, offset + tag_offset, size) else {
            // A pointer, which isn't what stands for the other variants.
            return match encoding {
                TagEncoding::Niche { untagged, .. } => Some(Ok(*untagged)),
                TagEncoding::Direct => None,
            };
        };
        match encoding {
            TagEncoding::Direct => {
                let discriminants = self.lcx.discriminants(adt);
                let mask = u128::MAX >> (128 - size * 8);
                let variant = (discriminants.iter()).position(|&d| d as u128 & mask == bits);
                let width = size as usize * 2 + 2;
                Some(match variant {
                    Some(variant) => Ok(variant as u32),
                    None => Err(format!("{bits:#0width$x}")),
                })
            }
            TagEncoding::Niche {
                untagged,
                variants_start,
                variants_end,
                niche_start,
            } => {
                let mask = u128::MAX >> (128 - size * 8);
                let relative = bits.wrapping_sub(*niche_start) & mask;
                Some(Ok(
                    match relative <= (*variants_end - *variants_start) as u128 {
                        true => *variants_start + relative as u32,
                        false => *untagged,
                    },
                ))
            }
        }
    }

    /// Whether some bytes aren't a value of `ty`: enough to not look at large arrays of numbers.
    fn can_be_invalid(&self, ty: Ty) -> bool {
        !matches!(
            ty.kind(),
            TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) | TyKind::RawPtr(..)
        )
    }
}

/// What's at `offset`, if it's a number and not a pointer.
fn scalar(value: &Image, offset: u64, size: u64) -> Option<u128> {
    let bytes = value.bytes.get(offset as usize..(offset + size) as usize)?;
    let is_pointer = |reloc: &Reloc| reloc.offset < offset + size && reloc.offset + 8 > offset;
    if value.relocs.iter().any(is_pointer) {
        return None;
    }
    let mut bits = [0; 16];
    bits[..bytes.len()].copy_from_slice(bytes);
    Some(u128::from_le_bytes(bits))
}

/// Whether `bits` is in a range that may wrap around.
fn contains(start: u128, end: u128, bits: u128) -> bool {
    match start <= end {
        true => (start..=end).contains(&bits),
        false => bits >= start || bits <= end,
    }
}
