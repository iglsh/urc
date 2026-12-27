//! The rules, a module per family. These functions say what is looked at by which.

mod casts;
mod functions;
mod ifs;
mod len;
mod literals;
mod matches;
mod methods;
pub mod operators;
mod question;
mod returns;
mod style;
mod transmutes;
mod types;

use crate::cx::{BodyCx, Cx};
use crate::early::{EarlyCx, FnPlace};
use urc_hir as hir;
use urc_span::{Ident, Span};
use urc_syntax::ast::*;

pub fn early_crate(_cx: &mut EarlyCx<'_>, _attributes: &[Attribute]) {}

pub fn early_attributes(_cx: &mut EarlyCx<'_>, _attributes: &[Attribute], _span: Span) {}

pub fn early_item(cx: &mut EarlyCx<'_>, item: &Item) {
    style::item(cx, item);
    if let ItemKind::Use(tree) = &item.kind {
        casts::legacy_import(cx, tree, &[]);
    }
}

pub fn early_fn(cx: &mut EarlyCx<'_>, f: &Fn, _name: Ident, span: Span, place: FnPlace) {
    style::function(cx, f);
    functions::early(cx, f, span, place);
}

pub fn early_generics(cx: &mut EarlyCx<'_>, generics: &Generics) {
    style::generics(cx, generics);
}

pub fn early_ty(_cx: &mut EarlyCx<'_>, _ty: &Ty) {}

pub fn early_pat(cx: &mut EarlyCx<'_>, pat: &Pat) {
    literals::pattern(cx, pat);
    style::pattern(cx, pat);
}

pub fn early_block(cx: &mut EarlyCx<'_>, block: &Block) {
    style::block(cx, block);
}

pub fn early_local(_cx: &mut EarlyCx<'_>, _local: &Local) {}

pub fn early_expr(cx: &mut EarlyCx<'_>, e: &Expr) {
    literals::check(cx, e);
    style::expression(cx, e);
}

pub fn late_crate(_cx: &Cx<'_>, _defs: &[hir::DefId], _bodies: &[hir::BodyId]) {}

pub fn late_item(cx: &Cx<'_>, item: &hir::Item) {
    len::item(cx, item);
    types::item(cx, item);
    match &item.kind {
        hir::ItemKind::Fn(f) => functions::item(cx, item, f),
        hir::ItemKind::Impl(i) => functions::implementation(cx, item, i),
        _ => {}
    }
}

pub fn late_body(cx: &BodyCx<'_>) {
    returns::body(cx);
    functions::body(cx);
}

pub fn late_expr(cx: &BodyCx<'_>, e: hir::ExprId) {
    use hir::{BorrowKind, ExprKind};
    match cx.kind(e) {
        ExprKind::Block(block, _) => {
            returns::block(cx, e, block);
            ifs::needless_bool_end(cx, e, block);
            block.stmts.iter().for_each(|stmt| statement(cx, stmt));
        }
        ExprKind::Loop { body, .. } => body.stmts.iter().for_each(|stmt| statement(cx, stmt)),
        ExprKind::Binary(op, a, b) => {
            operators::binary(cx, e, *op, *a, *b);
            if !cx.span(e).from_expansion() {
                ifs::bool_comparison(cx, e, *op, *a, *b);
                len::compared(cx, e, *op, *a, *b);
            }
        }
        ExprKind::Let { pat, init } => {
            len::let_empty(cx, e, *pat, *init);
            matches::let_(cx, e, *pat, *init);
        }
        ExprKind::If { cond, then, els } => {
            ifs::check(cx, e, *cond, *then, *els);
            matches::if_let(cx, e, *cond, *then, *els);
            if let Some(els) = els {
                question::if_let_else(cx, e, *cond, *then, *els);
            }
        }
        ExprKind::Unary(op, inner) => operators::unary(cx, e, *op, *inner),
        ExprKind::Assign(a, b) => operators::assign(cx, e, *a, *b),
        ExprKind::AssignOp(op, a, b) => operators::assign_op(cx, e, *op, *a, *b),
        ExprKind::MethodCall { .. } => {
            methods::check(cx, e);
            casts::call(cx, e);
        }
        ExprKind::Call(f, args) => {
            casts::call(cx, e);
            casts::legacy_method(cx, e, *f);
            transmutes::call(cx, e, *f, args);
        }
        ExprKind::AddrOf(BorrowKind::Ref, _, place) => casts::borrow(cx, e, *place),
        ExprKind::Path(_) => casts::legacy_constant(cx, e),
        ExprKind::Cast(inner, ty) => {
            casts::check(cx, e, *inner, ty);
            casts::slices(cx, e);
        }
        ExprKind::Match { scrutinee, arms, source } => {
            operators::assertion(cx, e, *scrutinee);
            if *source == hir::MatchSource::Normal {
                question::match_(cx, e, *scrutinee, arms);
                matches::check(cx, e, *scrutinee, arms);
            }
        }
        ExprKind::Closure(id) => returns::closure(cx, &cx.body.closures[id.index()]),
        _ => {}
    }
}

fn statement(cx: &BodyCx<'_>, stmt: &hir::Stmt) {
    question::let_else(cx, stmt);
    if let hir::StmtKind::Let { ty: Some(ty), .. } = &stmt.kind {
        types::local(cx, ty, cx.levels.of_node(stmt.span).unwrap_or(cx.set));
    }
}

pub fn late_pat(_cx: &BodyCx<'_>, _p: hir::PatId) {}
