//! Lower the core formatting ABI through its constructors, keeping its argument
//! representation and formatter function selection in core rather than codegen.
use super::Builder;
use crate::mir::*;
use std::sync::Arc;
use urc_hir::{DefId, ExprId, FormatArgs, FormatCount, FormatPiece, FormatTrait, Mutability};
use urc_span::{Span, Symbol};
use urc_ty::{Args, Const, GenericArg, Ty, TyKind};

impl Builder<'_, '_> {
    fn format_method(&self, def: DefId, name: &str) -> Result<DefId, String> {
        let symbol = Symbol::intern(name);
        self.tcx
            .inherent_impls(urc_ty::collect::SimplifiedType::Adt(def), symbol)
            .find_map(|imp| self.tcx.assoc_item(imp, symbol, true))
            .ok_or_else(|| format!("the loaded core formatting ABI has no `{name}` constructor"))
    }

    pub(super) fn format_args_into(
        &mut self,
        dest: Place,
        block: BasicBlock,
        e: ExprId,
        f: &FormatArgs,
        span: Span,
    ) -> BasicBlock {
        match self.lower_format_args(dest, block, e, f, span) {
            Ok(block) => block,
            Err(error) => {
                self.emit(urc_span::Diag::error(error).span(span, ""));
                block
            }
        }
    }

    fn lower_format_args(
        &mut self,
        dest: Place,
        mut block: BasicBlock,
        e: ExprId,
        f: &FormatArgs,
        span: Span,
    ) -> Result<BasicBlock, String> {
        let arguments = self
            .tcx
            .lang_item("format_arguments")
            .ok_or("missing core `format_arguments`")?;
        if f.args.is_empty()
            && f.template
                .iter()
                .all(|p| matches!(p, FormatPiece::Literal(_)))
        {
            let text: String = f
                .template
                .iter()
                .filter_map(|p| match p {
                    FormatPiece::Literal(s) => Some(s.as_str()),
                    _ => None,
                })
                .collect();
            let ctor = self.format_method(arguments, "from_str")?;
            return Ok(self.emit_call(
                block,
                dest,
                function(ctor, Args::EMPTY),
                vec![Operand::constant(
                    Ty::reference(Ty::STR, Mutability::Not),
                    ConstValue::Bytes(Arc::from(text.into_bytes())),
                )],
                span,
            ));
        }
        let argument = self
            .tcx
            .lang_item("format_argument")
            .ok_or("missing core `format_argument`")?;
        let ctor = self.format_method(arguments, "new")?;
        // Evaluate each source expression once, in source order. A repeated
        // placeholder may have several formatter wrappers but borrows one value.
        let mut values = Vec::new();
        for &expr in &f.args {
            let ty = self.expr_ty_adjusted(expr);
            let (next, place) = self.as_place(block, expr, false);
            block = next;
            let reference = Ty::reference(ty, Mutability::Not);
            let local = self.temp(reference, span);
            self.assign(
                block,
                Place::local(local),
                Rvalue::Ref(Mutability::Not, place),
                self.hir.expr(expr).span,
            );
            values.push((ty, Operand::Copy(Place::local(local))));
        }
        let mut wrappers: Vec<(usize, Option<FormatTrait>)> = Vec::new();
        let mut template = Vec::new();
        for piece in &f.template {
            match piece {
                FormatPiece::Literal(text) => literal(&mut template, text.as_str()),
                FormatPiece::Placeholder { arg, trait_, spec } => {
                    let index = wrapper(&mut wrappers, *arg, Some(*trait_))?;
                    let mut tag = 0xc8;
                    let mut flags = spec.fill.unwrap_or(' ') as u32
                        | (match spec.align {
                            1 => 0,
                            2 => 1,
                            3 => 2,
                            _ => 3,
                        } << 29);
                    for (enabled, bit) in [
                        (spec.sign_plus, 21),
                        (spec.sign_minus, 22),
                        (spec.alternate, 23),
                        (spec.zero_pad, 24),
                        (spec.debug_hex == 1, 25),
                        (spec.debug_hex == 2, 26),
                        (spec.width.is_some(), 27),
                        (spec.precision.is_some(), 28),
                    ] {
                        if enabled {
                            flags |= 1 << bit;
                        }
                    }
                    let width = count(&mut wrappers, spec.width.as_ref(), &mut tag, 2, 16)?;
                    let precision = count(&mut wrappers, spec.precision.as_ref(), &mut tag, 4, 32)?;
                    if flags != (' ' as u32 | 3 << 29) {
                        tag |= 1;
                    }
                    template.push(tag);
                    if tag & 1 != 0 {
                        template.extend_from_slice(&flags.to_le_bytes());
                    }
                    if let Some(width) = width {
                        template.extend_from_slice(&width.to_le_bytes());
                    }
                    if let Some(precision) = precision {
                        template.extend_from_slice(&precision.to_le_bytes());
                    }
                    template.extend_from_slice(&index.to_le_bytes());
                }
            }
        }
        template.push(0);
        let argument_ty = Ty::adt(argument, Args::EMPTY);
        let mut operands = Vec::new();
        for (index, trait_) in wrappers {
            let (ty, value) = values
                .get(index)
                .ok_or("format placeholder refers to a missing argument")?;
            let name = match trait_ {
                None => "from_usize",
                Some(trait_) => trait_.argument_constructor(),
            };
            let method = self.format_method(argument, name)?;
            let args = if trait_.is_some() {
                Args::from_tys(&[*ty])
            } else {
                Args::EMPTY
            };
            // `{:w$}` where `w` is a `&usize`.
            let mut value = value.clone();
            let mut counted = *ty;
            while trait_.is_none()
                && let TyKind::Ref(inner, _) = *counted.kind()
                && let Operand::Copy(place) | Operand::Move(place) = &value
            {
                let shorter = self.temp(counted, span);
                let place = place.clone().deref();
                let read = Rvalue::Use(Operand::Copy(place));
                self.assign(block, Place::local(shorter), read, span);
                value = Operand::Copy(Place::local(shorter));
                counted = inner;
            }
            let local = self.temp(argument_ty, span);
            block = self.emit_call(
                block,
                Place::local(local),
                function(method, args),
                vec![value],
                span,
            );
            operands.push(Operand::Move(Place::local(local)));
        }
        let len = operands.len();
        let array_ty = Ty::array(argument_ty, Const::from_usize(len as u64));
        // It's there for as long as what is borrowed for the arguments.
        let array = self.new_local(array_ty, None, span, true);
        let scope = self.scope_of(e);
        self.scopes[scope].push(array);
        self.assign(
            block,
            Place::local(array),
            Rvalue::Aggregate(AggregateKind::Array(argument_ty), operands),
            span,
        );
        let reference_ty = Ty::reference(array_ty, Mutability::Not);
        let reference = self.temp(reference_ty, span);
        self.assign(
            block,
            Place::local(reference),
            Rvalue::Ref(Mutability::Not, Place::local(array)),
            span,
        );
        let template_len = template.len();
        let template_ty = Ty::reference(
            Ty::array(Ty::U8, Const::from_usize(template_len as u64)),
            Mutability::Not,
        );
        let args = Args::new(&[
            GenericArg::Const(Const::from_usize(template_len as u64)),
            GenericArg::Const(Const::from_usize(len as u64)),
        ]);
        Ok(self.emit_call(
            block,
            dest,
            function(ctor, args),
            vec![
                Operand::constant(template_ty, ConstValue::Bytes(Arc::from(template))),
                Operand::Move(Place::local(reference)),
            ],
            span,
        ))
    }
}

fn function(def: DefId, args: Args) -> Operand {
    Operand::constant(Ty::fn_def(def, args), ConstValue::ZeroSized)
}

fn wrapper(
    wrappers: &mut Vec<(usize, Option<FormatTrait>)>,
    index: usize,
    trait_: Option<FormatTrait>,
) -> Result<u16, String> {
    let key = (index, trait_);
    let slot = if let Some(i) = wrappers.iter().position(|x| *x == key) {
        i
    } else {
        wrappers.push(key);
        wrappers.len() - 1
    };
    u16::try_from(slot).map_err(|_| "too many formatting arguments".into())
}

fn count(
    wrappers: &mut Vec<(usize, Option<FormatTrait>)>,
    count: Option<&FormatCount>,
    tag: &mut u8,
    present: u8,
    indirect: u8,
) -> Result<Option<u16>, String> {
    Ok(match count {
        None => None,
        Some(count) => {
            *tag |= present;
            Some(match count {
                FormatCount::Literal(n) => {
                    u16::try_from(*n).map_err(|_| "format width or precision exceeds u16::MAX")?
                }
                FormatCount::Arg(index) => {
                    *tag |= indirect;
                    wrapper(wrappers, *index, None)?
                }
            })
        }
    })
}

fn literal(out: &mut Vec<u8>, mut text: &str) {
    while !text.is_empty() {
        let mut n = text.len().min(u16::MAX as usize);
        while !text.is_char_boundary(n) {
            n -= 1;
        }
        if n < 128 {
            out.push(n as u8);
        } else {
            out.push(128);
            out.extend_from_slice(&(n as u16).to_le_bytes());
        }
        out.extend_from_slice(&text.as_bytes()[..n]);
        text = &text[n..];
    }
}
