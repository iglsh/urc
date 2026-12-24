//! The arguments of `asm!`, `naked_asm!` and `global_asm!`.

use super::*;
use crate::ast::*;
use crate::token::{Delim, LitKind, TokenKind};
use urc_span::kw;

impl Parser<'_> {
    /// Everything up to the call's closing parenthesis.
    pub(crate) fn parse_asm_args(&mut self, kind: AsmMacro, lo: Span) -> PResult<InlineAsm> {
        let mut asm = InlineAsm {
            kind,
            template: Vec::new(),
            operands: Vec::new(),
            options: AsmOptions::default(),
            clobber_abis: Vec::new(),
            span: lo,
        };
        while !self.check(TokenKind::Close(Delim::Paren)) && !self.check(TokenKind::Eof) {
            let attrs = self.parse_outer_attributes()?;
            self.parse_asm_arg(attrs, &mut asm)?;
            if !self.eat(TokenKind::Comma) {
                break;
            }
        }
        if asm.template.is_empty() {
            return Err(self.error_at(lo, "requires at least a template string argument"));
        }
        asm.span = lo.to(self.token.span);
        Ok(asm)
    }

    fn parse_asm_arg(&mut self, attrs: Vec<Attribute>, asm: &mut InlineAsm) -> PResult<()> {
        let lo = self.token.span;
        let called = |p: &Self, name: &str| {
            p.token.kind == TokenKind::Ident
                && p.token.sym.as_str() == name
                && p.look_kind(1) == TokenKind::Open(Delim::Paren)
        };
        if called(self, "options") {
            self.bump();
            self.bump();
            while !self.check(TokenKind::Close(Delim::Paren)) {
                let flag = self.parse_ident_any()?;
                match AsmOptions::named(flag.name.as_str()) {
                    Some(option) => asm.options.0 |= option.0,
                    None => {
                        return Err(
                            self.error_at(flag.span, format!("unknown assembly option `{flag}`"))
                        );
                    }
                }
                if !self.eat(TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::Close(Delim::Paren))?;
            return Ok(());
        }
        if called(self, "clobber_abi") {
            self.bump();
            self.bump();
            while !self.check(TokenKind::Close(Delim::Paren)) {
                asm.clobber_abis.push(self.parse_expr()?);
                if !self.eat(TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::Close(Delim::Paren))?;
            return Ok(());
        }
        let name = if matches!(self.token.kind, TokenKind::Ident | TokenKind::RawIdent)
            && self.look_kind(1) == TokenKind::Eq
        {
            let name = self.parse_ident_any()?;
            self.bump();
            Some(name)
        } else {
            None
        };
        let word = if self.token.kind == TokenKind::Ident {
            self.token.sym.as_str()
        } else {
            ""
        };
        let register = self.look_kind(1) == TokenKind::Open(Delim::Paren);
        let kind = match word {
            "in" if register => {
                self.bump();
                let reg = self.parse_asm_reg()?;
                let value = self.parse_expr()?;
                AsmOperandKind::In { reg, value }
            }
            "out" | "lateout" if register => {
                self.bump();
                let reg = self.parse_asm_reg()?;
                AsmOperandKind::Out {
                    reg,
                    late: word == "lateout",
                    place: self.parse_asm_place()?,
                }
            }
            "inout" | "inlateout" if register => {
                self.bump();
                let reg = self.parse_asm_reg()?;
                let late = word == "inlateout";
                let value = self.parse_expr()?;
                if self.eat(TokenKind::FatArrow) {
                    AsmOperandKind::SplitInOut {
                        reg,
                        late,
                        value,
                        place: self.parse_asm_place()?,
                    }
                } else {
                    AsmOperandKind::InOut {
                        reg,
                        late,
                        place: value,
                    }
                }
            }
            "const" => {
                self.bump();
                let value = self.parse_expr()?;
                let span = value.span;
                AsmOperandKind::Const(Box::new(Expr {
                    id: NodeId::DUMMY,
                    kind: ExprKind::ConstBlock(AnonConst {
                        id: NodeId::DUMMY,
                        value,
                    }),
                    span,
                    attrs: Vec::new(),
                }))
            }
            "sym" if self.look_kind(1) != TokenKind::Not => {
                self.bump();
                AsmOperandKind::Sym(self.parse_expr()?)
            }
            "label" if self.look_kind(1) == TokenKind::Open(Delim::Brace) => {
                self.bump();
                let block = self.parse_block()?;
                let span = block.span;
                AsmOperandKind::Label(Box::new(Expr {
                    id: NodeId::DUMMY,
                    kind: ExprKind::Block(block, None),
                    span,
                    attrs: Vec::new(),
                }))
            }
            _ if name.is_none() && asm.operands.is_empty() => {
                let expr = self.parse_expr()?;
                asm.template.push(AsmTemplate { attrs, expr });
                return Ok(());
            }
            _ => {
                return Err(self.expected(
                    "`clobber_abi`, `const`, `in`, `inlateout`, `inout`, `label`, `lateout`, \
                     `options`, `out` or `sym`",
                ));
            }
        };
        asm.operands.push(AsmOperand {
            attrs,
            name,
            kind,
            span: lo.to(self.prev_token.span),
        });
        Ok(())
    }

    /// `(reg)` or `("x0")`.
    fn parse_asm_reg(&mut self) -> PResult<AsmReg> {
        self.expect(TokenKind::Open(Delim::Paren))?;
        // `$reg:ident` and `$reg:tt` leave the name itself, `$reg:literal` a group.
        let reg = if matches!(
            self.token.kind,
            TokenKind::Literal(LitKind::Str | LitKind::StrRaw(_))
                | TokenKind::Open(Delim::Invisible)
        ) {
            AsmReg::Explicit(self.parse_expr()?)
        } else {
            AsmReg::Class(self.parse_ident_any()?)
        };
        self.expect(TokenKind::Close(Delim::Paren))?;
        Ok(reg)
    }

    /// Where an output goes: `None` for `_`.
    fn parse_asm_place(&mut self) -> PResult<Option<P<Expr>>> {
        if self.token.is_keyword(kw::Underscore) {
            self.bump();
            return Ok(None);
        }
        self.parse_expr().map(Some)
    }
}
