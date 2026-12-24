//! Lowering of `asm!`, `naked_asm!` and `global_asm!`.

use super::{LowerCtx, err, strip_block};
use crate::hir::*;
use urc_span::Symbol;
use urc_syntax::{ast, token::LitKind};

impl LowerCtx<'_, '_> {
    pub(crate) fn lower_asm(&mut self, asm: &ast::InlineAsm) -> InlineAsm {
        let mut text = String::new();
        for (i, part) in asm.template.iter().enumerate() {
            if i > 0 {
                text.push('\n');
            }
            match string_literal(&part.expr) {
                Some(part) => text.push_str(&part),
                None => self.emit(err(part.expr.span, "asm template must be a string literal")),
            }
        }
        let operands: Vec<_> = asm
            .operands
            .iter()
            .map(|operand| AsmOperand {
                kind: self.lower_asm_operand(&operand.kind),
                span: operand.span,
            })
            .collect();
        let template = if asm.options.contains(AsmOptions::RAW) {
            vec![AsmPiece::Text(text)]
        } else {
            match parse_template(&text, &asm.operands) {
                Ok(pieces) => pieces,
                Err(message) => {
                    self.emit(err(asm.template[0].expr.span, message));
                    Vec::new()
                }
            }
        };
        for (index, (operand, syntax)) in operands.iter().zip(&asm.operands).enumerate() {
            let used = template
                .iter()
                .any(|piece| matches!(piece, AsmPiece::Operand { index: i, .. } if *i == index));
            let explicit = matches!(
                operand.kind,
                AsmOperandKind::In {
                    reg: AsmReg::Explicit(_),
                    ..
                } | AsmOperandKind::Out {
                    reg: AsmReg::Explicit(_),
                    ..
                } | AsmOperandKind::InOut {
                    reg: AsmReg::Explicit(_),
                    ..
                } | AsmOperandKind::SplitInOut {
                    reg: AsmReg::Explicit(_),
                    ..
                }
            );
            if explicit && used {
                self.emit(err(
                    operand.span,
                    "explicit register arguments cannot be used in the asm template",
                ));
            } else if !explicit
                && !used
                && !template.is_empty()
                && !asm.options.contains(AsmOptions::RAW)
                && !matches!(
                    operand.kind,
                    AsmOperandKind::Out { place: None, .. } | AsmOperandKind::Label(_)
                )
            {
                let named = if syntax.name.is_some() { "named " } else { "" };
                self.emit(err(operand.span, format!("{named}argument never used")));
            }
        }
        self.check_asm_options(asm, &operands);
        let clobber_abis = asm
            .clobber_abis
            .iter()
            .filter_map(|abi| {
                let name = string_literal(abi);
                if name.is_none() {
                    self.emit(err(abi.span, "expected string literal"));
                }
                name.map(|name| Symbol::intern(&name))
            })
            .collect();
        InlineAsm {
            kind: asm.kind,
            template,
            operands,
            options: asm.options,
            clobber_abis,
        }
    }

    fn check_asm_options(&mut self, asm: &ast::InlineAsm, operands: &[AsmOperand]) {
        let has = |option| asm.options.contains(option);
        let fail = |message: &str| self.emit(err(asm.span, message));
        if asm.kind == AsmMacro::Asm {
            if has(AsmOptions::NOMEM) && has(AsmOptions::READONLY) {
                fail("the `nomem` and `readonly` options are mutually exclusive");
            }
            if has(AsmOptions::PURE) && has(AsmOptions::NORETURN) {
                fail("the `pure` and `noreturn` options are mutually exclusive");
            }
            if has(AsmOptions::PURE) && !has(AsmOptions::NOMEM) && !has(AsmOptions::READONLY) {
                fail("the `pure` option must be combined with either `nomem` or `readonly`");
            }
            let outputs = || {
                operands.iter().map(|o| match o.kind {
                    AsmOperandKind::Out { place, .. }
                    | AsmOperandKind::SplitInOut { place, .. } => place.is_some(),
                    AsmOperandKind::InOut { .. } => true,
                    _ => false,
                })
            };
            if has(AsmOptions::PURE) && !outputs().any(|output| output) {
                fail("asm with the `pure` option must have at least one output");
            }
            if has(AsmOptions::NORETURN) && outputs().any(|output| output) {
                fail("asm outputs are not allowed with the `noreturn` option");
            }
            return;
        }
        let name = if asm.kind == AsmMacro::GlobalAsm {
            "global_asm!"
        } else {
            "naked_asm!"
        };
        if asm.options.0 & !(AsmOptions::ATT_SYNTAX.0 | AsmOptions::RAW.0) != 0 {
            fail(&format!(
                "only the `att_syntax` and `raw` options can be used with `{name}`"
            ));
        }
        if !asm.clobber_abis.is_empty()
            || operands
                .iter()
                .any(|o| !matches!(o.kind, AsmOperandKind::Const(_) | AsmOperandKind::Sym(_)))
        {
            fail(&format!(
                "only `const` and `sym` operands can be used with `{name}`"
            ));
        }
    }

    fn lower_asm_operand(&mut self, operand: &ast::AsmOperandKind) -> AsmOperandKind {
        use ast::AsmOperandKind as K;
        match operand {
            K::In { reg, value } => AsmOperandKind::In {
                reg: self.lower_asm_reg(reg),
                value: self.lower_expr(value),
            },
            K::Out { reg, late, place } => AsmOperandKind::Out {
                reg: self.lower_asm_reg(reg),
                late: *late,
                place: place.as_ref().map(|place| self.lower_expr(place)),
            },
            K::InOut { reg, late, place } => AsmOperandKind::InOut {
                reg: self.lower_asm_reg(reg),
                late: *late,
                place: self.lower_expr(place),
            },
            K::SplitInOut {
                reg,
                late,
                value,
                place,
            } => AsmOperandKind::SplitInOut {
                reg: self.lower_asm_reg(reg),
                late: *late,
                value: self.lower_expr(value),
                place: place.as_ref().map(|place| self.lower_expr(place)),
            },
            K::Const(value) => AsmOperandKind::Const(self.lower_expr(value)),
            K::Sym(path) => AsmOperandKind::Sym(self.lower_expr(path)),
            K::Label(block) => AsmOperandKind::Label(self.lower_expr(block)),
        }
    }

    fn lower_asm_reg(&mut self, reg: &ast::AsmReg) -> AsmReg {
        match reg {
            ast::AsmReg::Class(name) => AsmReg::Class(name.name),
            ast::AsmReg::Explicit(name) => match string_literal(name) {
                Some(name) => AsmReg::Explicit(Symbol::intern(&name)),
                None => {
                    self.emit(err(
                        name.span,
                        "expected register class or explicit register",
                    ));
                    AsmReg::Explicit(Symbol::intern(""))
                }
            },
        }
    }
}

/// The text of a string literal, which a macro call may have expanded to.
fn string_literal(e: &ast::Expr) -> Option<String> {
    let ast::ExprKind::Lit(lit) = &strip_block(e).kind else {
        return None;
    };
    let text = lit.symbol.as_str();
    match lit.kind {
        LitKind::Str => Some(
            urc_resolve::macros::builtin::unescape_str(text, false)
                .unwrap_or_else(|| text.to_string()),
        ),
        LitKind::StrRaw(_) => Some(text.to_string()),
        _ => None,
    }
}

fn parse_template(text: &str, operands: &[ast::AsmOperand]) -> Result<Vec<AsmPiece>, String> {
    let mut pieces = Vec::new();
    let mut literal = String::new();
    let mut next = 0;
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '{' | '}' if chars.peek() == Some(&c) => {
                chars.next();
                literal.push(c);
            }
            '}' => return Err("invalid asm template string: unmatched `}` found".into()),
            '{' => {
                let mut inside = String::new();
                loop {
                    match chars.next() {
                        Some('}') => break,
                        Some(c) => inside.push(c),
                        None => {
                            return Err(
                                "invalid asm template string: expected `}`, found end of string"
                                    .into(),
                            );
                        }
                    }
                }
                let (name, modifier) = inside.split_once(':').unwrap_or((&inside, ""));
                let name = name.trim();
                let index = if name.is_empty() {
                    next += 1;
                    next - 1
                } else if let Ok(index) = name.parse() {
                    index
                } else {
                    operands
                        .iter()
                        .position(|o| o.name.is_some_and(|n| n.name.as_str() == name))
                        .ok_or_else(|| format!("there is no argument named `{name}`"))?
                };
                if index >= operands.len() {
                    return Err(format!(
                        "invalid reference to asm argument at index {index}"
                    ));
                }
                let mut modifier = modifier.trim().chars();
                if !literal.is_empty() {
                    pieces.push(AsmPiece::Text(std::mem::take(&mut literal)));
                }
                pieces.push(AsmPiece::Operand {
                    index,
                    modifier: modifier.next(),
                });
                if modifier.next().is_some() {
                    return Err("asm template modifier must be a single character".into());
                }
            }
            c => literal.push(c),
        }
    }
    if !literal.is_empty() || pieces.is_empty() {
        pieces.push(AsmPiece::Text(literal));
    }
    Ok(pieces)
}
