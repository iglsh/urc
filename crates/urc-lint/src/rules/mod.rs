//! The rules, a module per family. These functions say what is looked at by which.

mod methods;
mod operators;
mod returns;

use crate::cx::{BodyCx, Cx};
use crate::early::{EarlyCx, FnPlace};
use urc_hir as hir;
use urc_span::{Ident, Span};
use urc_syntax::ast::*;

pub fn early_crate(_cx: &mut EarlyCx<'_>, _attributes: &[Attribute]) {}

pub fn early_attributes(_cx: &mut EarlyCx<'_>, _attributes: &[Attribute], _span: Span) {}

pub fn early_item(_cx: &mut EarlyCx<'_>, _item: &Item) {}

pub fn early_fn(_cx: &mut EarlyCx<'_>, _f: &Fn, _name: Ident, _span: Span, _place: FnPlace) {}

pub fn early_generics(_cx: &mut EarlyCx<'_>, _generics: &Generics) {}

pub fn early_ty(_cx: &mut EarlyCx<'_>, _ty: &Ty) {}

pub fn early_pat(_cx: &mut EarlyCx<'_>, _pat: &Pat) {}

pub fn early_block(_cx: &mut EarlyCx<'_>, _block: &Block) {}

pub fn early_local(_cx: &mut EarlyCx<'_>, _local: &Local) {}

pub fn early_expr(_cx: &mut EarlyCx<'_>, _e: &Expr) {}

pub fn late_crate(_cx: &Cx<'_>, _defs: &[hir::DefId], _bodies: &[hir::BodyId]) {}

pub fn late_item(_cx: &Cx<'_>, _item: &hir::Item) {}

pub fn late_body(cx: &BodyCx<'_>) {
    returns::body(cx);
}

pub fn late_expr(cx: &BodyCx<'_>, e: hir::ExprId) {
    use hir::ExprKind;
    match cx.kind(e) {
        ExprKind::Block(block, _) => returns::block(cx, e, block),
        ExprKind::Binary(op, a, b) => operators::binary(cx, e, *op, *a, *b),
        ExprKind::Unary(op, inner) => operators::unary(cx, e, *op, *inner),
        ExprKind::Assign(a, b) => operators::assign(cx, e, *a, *b),
        ExprKind::AssignOp(op, a, b) => operators::assign_op(cx, e, *op, *a, *b),
        ExprKind::MethodCall { .. } => methods::check(cx, e),
        ExprKind::Closure(id) => returns::closure(cx, &cx.body.closures[id.index()]),
        _ => {}
    }
}

pub fn late_pat(_cx: &BodyCx<'_>, _p: hir::PatId) {}
