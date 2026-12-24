//! Building `asm!`, `naked_asm!` and `global_asm!`.

use super::*;
use urc_hir::AsmOperandKind as K;

/// The value of a step that also continues in another block.
macro_rules! unpack {
    ($block:ident = $step:expr) => {{
        let (next, value) = $step;
        $block = next;
        value
    }};
}

impl Builder<'_, '_> {
    pub(crate) fn asm_into(
        &mut self,
        dest: Place,
        mut block: BasicBlock,
        asm: &hir::InlineAsm,
        span: Span,
    ) -> BasicBlock {
        let mut operands = Vec::with_capacity(asm.operands.len());
        let mut blocks = Vec::new();
        for operand in &asm.operands {
            operands.push(match operand.kind {
                K::In { reg, value } => {
                    let value = unpack!(block = self.as_operand(block, value));
                    AsmOperand::In { reg, value }
                }
                K::Out { reg, late, place } => {
                    let place =
                        place.map(|place| unpack!(block = self.as_place(block, place, true)));
                    AsmOperand::Out { reg, late, place }
                }
                K::InOut { reg, late, place } => {
                    let place = unpack!(block = self.as_place(block, place, true));
                    AsmOperand::InOut {
                        reg,
                        late,
                        value: Operand::Copy(place.clone()),
                        place: Some(place),
                    }
                }
                K::SplitInOut {
                    reg,
                    late,
                    value,
                    place,
                } => {
                    let value = unpack!(block = self.as_operand(block, value));
                    let place =
                        place.map(|place| unpack!(block = self.as_place(block, place, true)));
                    AsmOperand::InOut {
                        reg,
                        late,
                        value,
                        place,
                    }
                }
                K::Const(value) => {
                    let value = unpack!(block = self.as_operand(block, value));
                    AsmOperand::Const(value)
                }
                K::Sym(path) => {
                    let value = if let hir::ExprKind::Path(hir::QPath::Resolved(_, resolved)) =
                        &self.hir.expr(path).kind
                        && let hir::Res::Def(hir::DefKind::Static { .. }, def) = resolved.res
                    {
                        let ty = Ty::reference(self.expr_ty(path), Mutability::Not);
                        Operand::constant(ty, ConstValue::StaticRef(def))
                    } else {
                        unpack!(block = self.as_operand(block, path))
                    };
                    AsmOperand::Sym(value)
                }
                K::Label(body) => {
                    blocks.push((self.new_block(), body));
                    AsmOperand::Label(blocks.len() - 1)
                }
            });
        }
        let next = self.new_block();
        self.terminate(
            block,
            TerminatorKind::InlineAsm {
                asm: Arc::new(InlineAsm {
                    kind: asm.kind,
                    template: asm.template.clone(),
                    options: asm.options,
                    clobber_abis: asm.clobber_abis.clone(),
                }),
                operands,
                destination: (!asm.diverges()).then_some(next),
                labels: blocks.iter().map(|(start, _)| *start).collect(),
            },
            span,
        );
        for (start, body) in blocks {
            let end = self.expr_into(dest.clone(), start, body);
            self.goto(end, next, span);
        }
        if !asm.diverges() {
            self.assign(next, dest, Rvalue::Use(Operand::unit()), span);
        }
        next
    }
}
