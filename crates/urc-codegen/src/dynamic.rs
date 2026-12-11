//! Runtime alignment of DST tails, shared by field addressing and drop glue.
use crate::CodegenCx;
use crate::machine::{Alu, Asm, Cond, Reg, Size, mem};
use urc_ty::{Ty, TyKind};

impl CodegenCx<'_, '_> {
    /// Returns alignment in rcx; only rax and rcx are clobbered. Metadata is a
    /// length or vtable pointer, unchanged through nested unsized struct tails.
    pub(crate) fn dynamic_align(&self, a: &mut Asm, ty: Ty, metadata: Reg) -> Result<(), String> {
        let layout = self
            .lcx
            .layout_of(ty)
            .map_err(|e| format!("dynamic alignment: {e:?}"))?;
        if !layout.is_unsized() {
            a.mov_ri(Reg::Rcx, layout.align);
            return Ok(());
        }
        let packed = match *ty.kind() {
            TyKind::Dynamic(_) => {
                a.mov_rr(Size::B64, Reg::Rax, metadata);
                a.load(Size::B64, Reg::Rcx, mem(Reg::Rax, 16));
                return Ok(());
            }
            TyKind::Slice(e) => {
                let element = self
                    .lcx
                    .layout_of(e)
                    .map_err(|e| format!("slice alignment: {e:?}"))?;
                a.mov_ri(Reg::Rcx, element.align);
                return Ok(());
            }
            TyKind::Str => {
                a.mov_ri(Reg::Rcx, 1);
                return Ok(());
            }
            TyKind::Adt(def, args) => {
                let adt = self.tcx.adt_def(def);
                let field = adt
                    .non_enum_variant()
                    .fields
                    .last()
                    .ok_or("DST without a tail")?;
                self.dynamic_align(
                    a,
                    urc_mir::normalize_erasing(self.tcx, field.ty.subst(args)),
                    metadata,
                )?;
                adt.repr.packed
            }
            TyKind::Tuple(types) => {
                self.dynamic_align(
                    a,
                    *types.as_slice().last().ok_or("DST without a tail")?,
                    metadata,
                )?;
                None
            }
            _ => return Err(format!("dynamic alignment of `{ty}` isn't supported yet")),
        };
        Self::cap_dynamic_align(a, packed);
        let done = a.new_label();
        a.mov_ri(Reg::Rax, layout.align);
        a.alu_rr(Alu::Cmp, Size::B64, Reg::Rcx, Reg::Rax);
        a.jcc(Cond::Ae, done);
        a.mov_rr(Size::B64, Reg::Rcx, Reg::Rax);
        a.bind(done);
        Ok(())
    }
    pub(crate) fn cap_dynamic_align(a: &mut Asm, packed: Option<u64>) {
        if let Some(packed) = packed {
            let done = a.new_label();
            a.mov_ri(Reg::Rax, packed);
            a.alu_rr(Alu::Cmp, Size::B64, Reg::Rcx, Reg::Rax);
            a.jcc(Cond::Be, done);
            a.mov_rr(Size::B64, Reg::Rcx, Reg::Rax);
            a.bind(done);
        }
    }
    /// Round a byte offset in `offset` to the alignment in rcx, consuming rcx.
    pub(crate) fn align_field_offset(a: &mut Asm, offset: Reg) {
        a.alu_rr(Alu::Add, Size::B64, offset, Reg::Rcx);
        a.alu_ri(Alu::Sub, Size::B64, offset, 1);
        a.neg(Size::B64, Reg::Rcx);
        a.alu_rr(Alu::And, Size::B64, offset, Reg::Rcx);
    }
}
