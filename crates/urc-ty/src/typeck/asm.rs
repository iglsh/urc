//! Type checking of `asm!`, `naked_asm!` and `global_asm!`.

use super::*;
use urc_hir::ExprKind;
use urc_hir::{AsmMacro, AsmOperandKind, AsmReg, InlineAsm};

impl FnCtxt<'_, '_> {
    pub(crate) fn check_asm(&self, asm: &InlineAsm, span: Span) -> Ty {
        if asm.kind == AsmMacro::Asm {
            self.require_unsafe(span, "use of inline assembly");
        }
        let mut returns = !asm.diverges();
        for operand in &asm.operands {
            match operand.kind {
                AsmOperandKind::In { reg, value } => self.check_asm_input(value, reg),
                AsmOperandKind::Out { reg, place, .. } => {
                    if let Some(place) = place {
                        self.check_asm_value(place, reg);
                    }
                }
                AsmOperandKind::InOut { reg, place, .. } => {
                    self.check_asm_value(place, reg);
                    if let ExprKind::Path(hir::QPath::Resolved(_, path)) =
                        &self.body.expr(place).kind
                        && let hir::Res::Local(local) = path.res
                        && !self.body.locals[local as usize].mutable
                    {
                        self.tcx.emit(
                            Diag::error(format!(
                                "cannot assign twice to immutable variable `{}`",
                                self.body.locals[local as usize].name
                            ))
                            .code("E0384")
                            .span(operand.span, "cannot assign twice to immutable variable"),
                        );
                    }
                }
                AsmOperandKind::SplitInOut {
                    reg, value, place, ..
                } => {
                    self.check_asm_input(value, reg);
                    if let Some(place) = place {
                        self.check_asm_value(place, reg);
                    }
                }
                AsmOperandKind::Const(value) => {
                    let ty = self.check_expr(value);
                    let ty = self.structurally_resolve(ty);
                    if !ty.has_errors() && !ty.is_integral() && !self.is_int_var(ty) {
                        self.err(operand.span, "invalid type for `const` operand");
                    }
                }
                AsmOperandKind::Sym(path) => {
                    self.check_expr(path);
                    let named = matches!(
                        &self.body.expr(path).kind,
                        ExprKind::Path(hir::QPath::Resolved(_, path))
                            if matches!(path.res, hir::Res::Def(hir::DefKind::Static { .. }, _))
                    ) || self
                        .r
                        .borrow()
                        .expr_tys
                        .get(path.index())
                        .is_some_and(|ty| matches!(self.shallow(*ty).kind(), TyKind::FnDef(..)));
                    if !named {
                        self.err(operand.span, "invalid `sym` operand");
                    }
                }
                AsmOperandKind::Label(block) => {
                    let before = self.diverges.replace(false);
                    self.check_expr_has_type(block, Ty::UNIT);
                    returns |= !self.diverges.replace(before);
                }
            }
        }
        if returns { Ty::UNIT } else { Ty::NEVER }
    }

    fn is_int_var(&self, ty: Ty) -> bool {
        matches!(ty.kind(), TyKind::Infer(InferTy::IntVar(_)))
    }

    /// References and functions go into registers as pointers.
    fn check_asm_input(&self, e: ExprId, reg: AsmReg) {
        let ty = self.check_expr(e);
        let ty = self.structurally_resolve(ty);
        let pointer = match *ty.kind() {
            TyKind::Ref(inner, mutability) => Some(Ty::ptr(inner, mutability)),
            TyKind::FnDef(..) => self.fn_item_pointer(ty),
            _ => None,
        };
        let Some(pointer) = pointer else {
            return self.check_asm_type(e, ty, reg);
        };
        self.demand_coerce(e, ty, pointer);
        self.check_asm_type(e, pointer, reg);
    }

    /// A value a register of this class can hold.
    fn check_asm_value(&self, e: ExprId, reg: AsmReg) {
        let ty = self.check_expr(e);
        self.check_asm_type(e, self.structurally_resolve(ty), reg);
    }

    fn check_asm_type(&self, e: ExprId, ty: Ty, reg: AsmReg) {
        if ty.has_errors() || matches!(ty.kind(), TyKind::Infer(_)) {
            return;
        }
        let span = self.body.expr(e).span;
        // `MaybeUninit<T>` is as good as `T`.
        let ty = match *ty.kind() {
            TyKind::Adt(def, args) if self.tcx.lang_item("maybe_uninit") == Some(def) => {
                self.structurally_resolve(args.ty(0))
            }
            _ => ty,
        };
        let holds = |lang: &str, ty: Ty| {
            self.tcx.lang_item(lang).is_none_or(|def| {
                self.evaluate(Predicate::Trait(TraitRef::new(def, Args::from_tys(&[ty]))))
                    == crate::traits::Eval::Holds
            })
        };
        let bits = match *ty.kind() {
            TyKind::Int(_) | TyKind::Uint(_) => {
                crate::consteval::int_bits(ty, self.tcx.pointer_width) as u64
            }
            TyKind::Float(hir::FloatTy::F16) => 16,
            TyKind::Float(hir::FloatTy::F32) => 32,
            TyKind::Float(hir::FloatTy::F64) => 64,
            TyKind::Float(hir::FloatTy::F128) => 128,
            TyKind::FnPtr(_) => self.tcx.pointer_width as u64,
            TyKind::RawPtr(inner, _) if holds("sized", inner) => self.tcx.pointer_width as u64,
            TyKind::Adt(def, args)
                if self
                    .tcx
                    .hir
                    .get_item(def)
                    .is_some_and(|item| item.attrs.repr.simd) =>
            {
                if !holds("copy", ty) {
                    self.err(
                        span,
                        "arguments for inline assembly must be copyable: the vector doesn't \
                         implement Copy",
                    );
                    return;
                }
                let adt = self.tcx.adt_def(def);
                let element = adt
                    .variants
                    .first()
                    .and_then(|v| v.fields.first())
                    .map(|field| self.structurally_resolve(field.ty.subst(args)));
                match element.map(|ty| *ty.kind()) {
                    Some(TyKind::Array(element, count)) => {
                        let element = match *element.kind() {
                            TyKind::Int(_) | TyKind::Uint(_) => {
                                crate::consteval::int_bits(element, self.tcx.pointer_width) as u64
                            }
                            TyKind::Float(hir::FloatTy::F16) => 16,
                            TyKind::Float(hir::FloatTy::F32) => 32,
                            _ => 64,
                        };
                        match count.try_to_usize() {
                            Some(count) => element * count as u64,
                            None => return,
                        }
                    }
                    _ => return,
                }
            }
            _ => {
                self.err(
                    span,
                    format!("cannot use value of type `{ty}` for inline assembly"),
                );
                return;
            }
        };
        let vector = matches!(ty.kind(), TyKind::Adt(..));
        let AsmReg::Class(class) = reg else { return };
        let supported = match class.as_str() {
            "reg_byte" => bits == 8,
            "reg_abcd" => !vector && (16..=64).contains(&bits),
            // 8-bit values need `reg_byte` on x86.
            "reg" => !vector && bits <= self.tcx.pointer_width as u64,
            "vreg" | "vreg_low16" => (vector && matches!(bits, 64 | 128)) || !vector,
            "xmm_reg" => bits <= 128 && (!vector || bits == 128),
            "ymm_reg" => matches!(bits, 128 | 256),
            "zmm_reg" => matches!(bits, 128 | 256 | 512),
            _ => true,
        };
        if !supported {
            self.err(
                span,
                format!("type `{ty}` cannot be used with this register class `{class}`"),
            );
        }
    }
}
