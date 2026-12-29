//! Parentheses and braces that change nothing. The rules are those of rustc's `rustc_lint::unused`.

use crate::diag::{Applicability, Finding};
use crate::early::EarlyCx;
use crate::lint::*;
use crate::tree::SpanExt;
use urc_span::{Edition, Span};
use urc_syntax::ast::*;

/// What the value is, for the message.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    FunctionArg,
    MethodArg,
    Assigned,
    Local,
    AssignedOrElse,
    If,
    While,
    For,
    Scrutinee,
    Return,
    BlockValue,
    Break,
    Let,
    ArrayLen,
    AnonConst,
    Arm,
    Index,
    Closure,
}

impl Place {
    fn name(self) -> &'static str {
        match self {
            Place::FunctionArg => "function argument",
            Place::MethodArg => "method argument",
            Place::Assigned | Place::Local | Place::AssignedOrElse => "assigned value",
            Place::If => "`if` condition",
            Place::While => "`while` condition",
            Place::For => "`for` iterator expression",
            Place::Scrutinee => "`match` scrutinee expression",
            Place::Return => "`return` value",
            Place::BlockValue => "block return value",
            Place::Break => "`break` value",
            Place::Let => "`let` scrutinee expression",
            Place::ArrayLen | Place::AnonConst => "const expression",
            Place::Arm => "match arm expression",
            Place::Index => "index expression",
            Place::Closure => "closure body",
        }
    }
}

/// Whether a statement that starts with it ends with it.
fn is_blocklike(e: &Expr) -> bool {
    use ExprKind::*;
    matches!(
        e.kind,
        If(..)
            | Match(..)
            | Block(..)
            | While(..)
            | Loop(..)
            | ForLoop { .. }
            | TryBlock(_)
            | ConstBlock(_)
    )
}

/// Whether there's a struct expression in it that isn't inside of other delimiters.
fn has_struct(e: &Expr) -> bool {
    use ExprKind::*;
    match &e.kind {
        Struct(_) => true,
        Assign(a, b, _) | AssignOp(_, a, b) | Binary(_, a, b) => has_struct(a) || has_struct(b),
        Await(a, _)
        | Use(a, _)
        | Field(a, _)
        | Unary(_, a)
        | Cast(a, _)
        | Type(a, _)
        | Index(a, ..)
        | Try(a) => has_struct(a),
        MethodCall(call) => has_struct(&call.receiver),
        Range(a, b, _) => a.iter().chain(b).any(|e| has_struct(e)),
        _ => false,
    }
}

fn is_lazy(op: &BinOp) -> bool {
    matches!(op.kind, BinOpKind::And | BinOpKind::Or)
}

fn is_needed(cx: &EarlyCx<'_>, inner: &Expr, place: Place, before_block: bool) -> bool {
    use ExprKind::*;
    if place == Place::AssignedOrElse {
        let is_lazy = matches!(&inner.kind, Binary(op, ..) if is_lazy(op));
        if is_lazy
            || cx.text(inner.span).trim_end().ends_with(['}', ')', ']'])
                && cx.text(inner.span).contains('{')
        {
            return true;
        }
    }
    if matches!(inner.kind, Range(..)) && place == Place::Let
        || matches!(inner.kind, AddrOf(BorrowKind::Raw, ..))
    {
        return true;
    }
    let mut first = inner;
    while let Binary(_, e, _) | Call(e, _) | Cast(e, _) | Type(e, _) | Index(e, ..) = &first.kind {
        first = e;
        if is_blocklike(first) {
            return true;
        }
    }
    if !before_block {
        return false;
    }
    let mut last = inner;
    while let AddrOf(_, _, e) = &last.kind {
        last = e;
    }
    if has_struct(last) {
        return true;
    }
    let mut last = inner;
    loop {
        last = match &last.kind {
            Unary(_, e) | Binary(_, _, e) | AssignOp(_, _, e) | Assign(_, e, _) => e,
            Ret(_) | Yield(_) | Yeet(_) => return true,
            Break(_, None) => return false,
            Break(_, Some(value)) => return matches!(value.kind, Block(..) | Path(..)),
            Range(_, Some(end), _) => return matches!(end.kind, Block(..)),
            _ => return has_struct(inner),
        };
    }
}

fn check(
    cx: &mut EarlyCx<'_>,
    value: &Expr,
    around: Option<Span>,
    place: Place,
    before_block: bool,
) {
    if value.span.from_expansion()
        || !value.attrs.is_empty()
        || around.is_some_and(|span| span.ctxt != value.span.ctxt)
    {
        return;
    }
    match &value.kind {
        ExprKind::Paren(inner) => {
            let is_kept = match &inner.kind {
                ExprKind::Binary(op, ..) => place == Place::Let && is_lazy(op),
                ExprKind::Assign(..) => matches!(place, Place::Return | Place::Break),
                _ => false,
            };
            if !is_kept && place != Place::AnonConst && !is_needed(cx, inner, place, before_block) {
                report(
                    cx,
                    UNUSED_PARENS,
                    value.span,
                    with_attributes(inner.span, &inner.attrs),
                    "parentheses",
                    place.name(),
                );
            }
        }
        ExprKind::Block(block, None) if !matches!(block.rules, BlockCheckMode::Unsafe) => {
            let [
                Stmt {
                    kind: StmtKind::Expr(inner),
                    ..
                },
            ] = block.stmts.as_slice()
            else {
                return;
            };
            let edition = cx.edition();
            let is_kept = match place {
                Place::Closure
                | Place::Scrutinee
                | Place::Let
                | Place::Arm
                | Place::AssignedOrElse
                | Place::Local => true,
                Place::For => edition >= Edition::E2024,
                Place::AnonConst => {
                    !matches!(inner.kind, ExprKind::Lit(_)) || inner.span.from_expansion()
                }
                Place::FunctionArg | Place::MethodArg => {
                    edition >= Edition::E2024
                        && !matches!(
                            inner.kind,
                            ExprKind::Lit(_)
                                | ExprKind::Path(..)
                                | ExprKind::Binary(..)
                                | ExprKind::Unary(..)
                        )
                }
                _ => false,
            };
            if !is_kept
                && inner.span.ctxt == value.span.ctxt
                && !cx.text(value.span).contains('\n')
                && !is_needed(cx, inner, place, before_block)
            {
                report(
                    cx,
                    UNUSED_BRACES,
                    value.span,
                    with_attributes(inner.span, &inner.attrs),
                    "braces",
                    place.name(),
                );
            }
        }
        ExprKind::Let(_, value, _) => check(cx, value, around, Place::Let, before_block),
        _ => {}
    }
}

fn with_attributes(span: Span, attributes: &[Attribute]) -> Span {
    let first = attributes.iter().map(|attribute| attribute.span.lo).min();
    first.map_or(span, |lo| span.with_lo(lo.min(span.lo)))
}

fn report(
    cx: &mut EarlyCx<'_>,
    lint: LintId,
    outer: Span,
    inner: Span,
    delimiters: &str,
    what: &str,
) {
    // Where the macro is used that made it.
    let mut inner = inner;
    while inner.ctxt != outer.ctxt && inner.from_expansion() {
        inner = inner.ctxt.outer_expn().data().call_site;
    }
    if !cx.is_on(lint) || inner.ctxt != outer.ctxt || inner.lo <= outer.lo || inner.hi >= outer.hi {
        return;
    }
    let (left, right) = (outer.with_hi(inner.lo), outer.with_lo(inner.hi));
    let text = |span: Span| cx.text(span);
    if !text(left).starts_with(['(', '{']) || !text(right).ends_with([')', '}']) {
        return;
    }
    // Only the delimiters, if there's a comment.
    let left = if text(left)[1..].trim().is_empty() {
        left
    } else {
        left.with_hi(left.lo + 1)
    };
    let right = if text(right)[..text(right).len() - 1].trim().is_empty() {
        right
    } else {
        right.with_lo(right.hi - 1)
    };
    let before = text(outer.with_lo(outer.lo.saturating_sub(1)).with_hi(outer.lo));
    let after = text(outer.with_lo(outer.hi).with_hi(outer.hi + 1));
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    let space = |is_needed: bool| if is_needed { " " } else { "" }.to_owned();
    let edits = vec![
        (left, space(before.ends_with(is_word))),
        (right, space(after.starts_with(|c| is_word(c) || c == '{'))),
    ];
    let finding = Finding::new(
        lint,
        left,
        format!("unnecessary {delimiters} around {what}"),
    )
    .also(right, "")
    .suggest_all(
        format!("remove these {delimiters}"),
        edits,
        Applicability::Exact,
    );
    cx.emit(finding);
}

pub fn expression(cx: &mut EarlyCx<'_>, e: &Expr) {
    let around = Some(e.span);
    match &e.kind {
        ExprKind::If(cond, ..) => check(cx, cond, around, Place::If, true),
        ExprKind::While(cond, ..) => check(cx, cond, around, Place::While, true),
        ExprKind::ForLoop { pat, iter, .. } => {
            pattern_in(cx, pat, e.span, false, false);
            check(cx, iter, around, Place::For, true);
        }
        ExprKind::Let(pat, ..) => pattern_in(cx, pat, e.span, false, false),
        ExprKind::Match(value, arms, _) => {
            check(cx, value, around, Place::Scrutinee, true);
            for arm in arms {
                pattern_in(cx, &arm.pat, arm.span, false, false);
                if let Some(body) = &arm.body {
                    check(cx, body, around, Place::Arm, false);
                }
            }
        }
        ExprKind::Ret(Some(value)) => check(cx, value, around, Place::Return, false),
        ExprKind::Break(label, Some(value)) => {
            let is_block = matches!(&value.kind, ExprKind::Paren(inner) if matches!(inner.kind, ExprKind::Block(..)));
            if label.is_none() || !is_block {
                check(cx, value, around, Place::Break, false);
            }
        }
        ExprKind::Index(_, index, _) => check(cx, index, around, Place::Index, false),
        ExprKind::Assign(_, value, _) | ExprKind::AssignOp(_, _, value) => {
            check(cx, value, around, Place::Assigned, false)
        }
        ExprKind::Call(f, args) if !f.span.from_expansion() => {
            args.iter()
                .for_each(|arg| check(cx, arg, around, Place::FunctionArg, false));
        }
        ExprKind::MethodCall(call) if !call.seg.ident.span.from_expansion() => {
            call.args
                .iter()
                .for_each(|arg| check(cx, arg, around, Place::MethodArg, false));
        }
        ExprKind::Closure(closure) => {
            closure
                .fn_decl
                .inputs
                .iter()
                .for_each(|param| pattern_in(cx, &param.pat, param.span, true, false));
            if matches!(closure.fn_decl.output, FnRetTy::Default(_)) {
                check(cx, &closure.body, around, Place::Closure, false);
            }
        }
        ExprKind::Repeat(_, len) => check(cx, &len.value, around, Place::AnonConst, false),
        _ => {}
    }
}

pub fn block(cx: &mut EarlyCx<'_>, block: &Block) {
    for stmt in &block.stmts {
        if let StmtKind::Expr(e) = &stmt.kind {
            check(cx, e, Some(block.span), Place::BlockValue, false);
        }
    }
}

pub fn local(cx: &mut EarlyCx<'_>, local: &Local) {
    pattern_in(cx, &local.pat, local.span, true, false);
    match &local.kind {
        LocalKind::Decl => {}
        LocalKind::Init(value) => check(cx, value, Some(local.span), Place::Local, false),
        LocalKind::InitElse(value, _) => {
            check(cx, value, Some(local.span), Place::AssignedOrElse, false)
        }
    }
}

pub fn item(cx: &mut EarlyCx<'_>, item: &Item) {
    let value = match &item.kind {
        ItemKind::Const(c) => &c.expr,
        ItemKind::Static(s) => &s.expr,
        ItemKind::Enum(def, _) => {
            for variant in &def.variants {
                if let Some(value) = &variant.disr_expr {
                    check(
                        cx,
                        &value.value,
                        Some(variant.span),
                        Place::AnonConst,
                        false,
                    );
                }
            }
            return;
        }
        _ => return,
    };
    if let Some(value) = value {
        check(cx, value, Some(item.span), Place::Assigned, false);
    }
}

pub fn function(cx: &mut EarlyCx<'_>, f: &Fn) {
    f.sig
        .decl
        .inputs
        .iter()
        .for_each(|param| pattern_in(cx, &param.pat, param.span, true, false));
}

fn pattern_in(cx: &mut EarlyCx<'_>, pat: &Pat, around: Span, keeps_or: bool, keeps_mut: bool) {
    let PatKind::Paren(inner) = &pat.kind else {
        return;
    };
    let is_kept = match &inner.kind {
        PatKind::Range(..) | PatKind::Guard(..) => true,
        PatKind::Or(_) => keeps_or,
        PatKind::Ident(
            BindingMode {
                mutbl: Mutability::Mut,
                ..
            },
            ..,
        ) => keeps_mut,
        _ => false,
    };
    if !is_kept && !pat.span.from_expansion() && around.ctxt == pat.span.ctxt {
        report(
            cx,
            UNUSED_PARENS,
            pat.span,
            inner.span,
            "parentheses",
            "pattern",
        );
    }
}

pub fn pattern(cx: &mut EarlyCx<'_>, pat: &Pat) {
    match &pat.kind {
        PatKind::TupleStruct(_, _, pats)
        | PatKind::Tuple(pats)
        | PatKind::Slice(pats)
        | PatKind::Or(pats) => {
            pats.iter()
                .for_each(|sub| pattern_in(cx, sub, pat.span, false, false));
        }
        PatKind::Struct(_, _, fields, _) => {
            fields
                .iter()
                .for_each(|field| pattern_in(cx, &field.pat, pat.span, false, false));
        }
        PatKind::Ident(_, _, Some(sub)) | PatKind::Deref(sub) | PatKind::Guard(sub, _) => {
            pattern_in(cx, sub, pat.span, true, false);
        }
        PatKind::Ref(sub, mutability) => {
            let is_at = matches!(&sub.kind, PatKind::Paren(inner) if matches!(inner.kind, PatKind::Ident(_, _, Some(_))));
            if !is_at {
                pattern_in(cx, sub, pat.span, true, *mutability == Mutability::Not);
            }
        }
        _ => {}
    }
}

pub fn ty(cx: &mut EarlyCx<'_>, ty: &Ty) {
    match &ty.kind {
        TyKind::Array(_, len) => check(cx, &len.value, Some(ty.span), Place::ArrayLen, false),
        TyKind::Paren(inner) if !ty.span.from_expansion() => {
            let is_kept = match &inner.kind {
                // `&(dyn A + B)`, `impl Fn() -> (impl A + B)`
                TyKind::ImplTrait(_, bounds) | TyKind::TraitObject(bounds, _) => bounds.len() > 1,
                // `(for<'a> fn(&'a T)): Trait`
                TyKind::BareFn(f) => !f.generic_params.is_empty(),
                _ => false,
            };
            // `x as (usize) < y`
            let is_compared = (0..).map_while(|up| cx.parent(up)).any(|e| {
                matches!(&e.kind, ExprKind::Binary(op, ..) if matches!(op.kind, BinOpKind::Lt | BinOpKind::Shl))
            });
            // `Fn() -> (dyn A) + B`
            let after = ty.span.with_lo(ty.span.hi).with_hi(ty.span.hi + 3);
            let is_added = matches!(inner.kind, TyKind::ImplTrait(..) | TyKind::TraitObject(..))
                && cx.text(after).trim_start().starts_with('+');
            if !is_kept && !is_compared && !is_added {
                report(
                    cx,
                    UNUSED_PARENS,
                    ty.span,
                    inner.span,
                    "parentheses",
                    "type",
                );
            }
        }
        TyKind::TraitObject(bounds, _) | TyKind::ImplTrait(_, bounds) => {
            for bound in bounds {
                let GenericBound::Trait(bound) = bound else {
                    continue;
                };
                let is_plain = bound
                    .trait_ref
                    .path
                    .segments
                    .last()
                    .is_some_and(|segment| segment.args.is_none());
                if bound.parens
                    && is_plain
                    && cx.edition() > Edition::E2015
                    && !bound.span.from_expansion()
                {
                    let inner = bound
                        .span
                        .with_lo(bound.span.lo + 1)
                        .with_hi(bound.span.hi - 1);
                    report(cx, UNUSED_PARENS, bound.span, inner, "parentheses", "type");
                }
            }
        }
        _ => {}
    }
}
