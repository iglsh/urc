//! Lints of rustc on how code is written.

use crate::diag::{Applicability, Finding};
use crate::early::EarlyCx;
use crate::lint::*;
use crate::tree::SpanExt;
use urc_span::{Edition, Ident, Span};
use urc_syntax::ast::*;
use urc_syntax::token::CommentKind;

pub fn expression(cx: &mut EarlyCx<'_>, e: &Expr) {
    match &e.kind {
        ExprKind::While(cond, _, label) => while_true(cx, e, cond, label.as_ref()),
        ExprKind::Unary(UnOp::Neg, inner) => {
            if let ExprKind::Unary(UnOp::Neg, value) = &inner.kind
                && !matches!(value.kind, ExprKind::Unary(UnOp::Neg, _))
                && !e.span.from_expansion()
            {
                let finding = Finding::new(DOUBLE_NEGATIONS, e.span, "use of a double negation")
                    .note("the prefix `--` could be misinterpreted as a decrement operator which exists in other languages")
                    .note("use `-= 1` if you meant to decrement the value")
                    .suggest_all(
                        "add parentheses for clarity",
                        vec![
                            (inner.span.with_hi(inner.span.lo), "(".into()),
                            (value.span.with_lo(value.span.hi), ")".into()),
                        ],
                        Applicability::Maybe,
                    );
                cx.emit(finding);
            }
        }
        ExprKind::Block(block, _) if block.rules == BlockCheckMode::Unsafe => {
            cx.emit(Finding::new(
                UNSAFE_CODE,
                block.span,
                "usage of an `unsafe` block",
            ));
        }
        ExprKind::Match(_, arms, _) => {
            for arm in arms {
                doc_comment(cx, &arm.attrs, "match arms");
            }
        }
        _ => {}
    }
    if !e.attrs.is_empty() {
        doc_comment(cx, &e.attrs, "expressions");
    }
}

fn while_true(cx: &mut EarlyCx<'_>, e: &Expr, cond: &Expr, label: Option<&Label>) {
    let mut inner = cond;
    while let ExprKind::Paren(e) = &inner.kind {
        inner = e;
    }
    let is_true = matches!(inner.kind, ExprKind::Lit(_)) && cx.text(inner.span) == "true";
    if !is_true || inner.span.from_expansion() || e.span.ctxt != cond.span.ctxt {
        return;
    }
    let span = e.span.with_hi(cond.span.hi);
    let label = label
        .map(|label| format!("{}: ", label.ident.as_str()))
        .unwrap_or_default();
    cx.replace(
        WHILE_TRUE,
        span,
        "denote infinite loops with `loop { ... }`",
        "use `loop`",
        format!("{label}loop"),
    );
}

/// Doc comments where there's nothing to document.
fn doc_comment(cx: &mut EarlyCx<'_>, attributes: &[Attribute], what: &str) {
    if !cx.is_on(UNUSED_DOC_COMMENTS) {
        return;
    }
    let docs: Vec<&Attribute> = (attributes.iter())
        .filter(|attribute| matches!(attribute.kind, AttrKind::DocComment(..)))
        .collect();
    let (Some(first), Some(last)) = (docs.first(), docs.last()) else {
        return;
    };
    let help = match first.kind {
        AttrKind::DocComment(CommentKind::Line, _) => "use `//` for a plain comment",
        _ => "use `/* */` for a plain comment",
    };
    let finding = Finding::new(
        UNUSED_DOC_COMMENTS,
        first.span.with_hi(last.span.hi),
        "unused doc comment",
    )
    .label(format!(
        "rustdoc does not generate documentation for {what}"
    ))
    .help(help);
    cx.emit(finding);
}

pub fn local(cx: &mut EarlyCx<'_>, local: &Local) {
    doc_comment(cx, &local.attrs, "statements");
}

pub fn block(cx: &mut EarlyCx<'_>, block: &Block) {
    let mut run: Option<Span> = None;
    let mut found = Vec::new();
    for stmt in &block.stmts {
        match stmt.kind {
            StmtKind::Empty => run = Some(run.map_or(stmt.span, |run| run.with_hi(stmt.span.hi))),
            _ => found.extend(run.take()),
        }
    }
    found.extend(run);
    for span in found {
        let text = cx.text(span);
        // One in the arguments of a macro is something for it.
        let before = cx
            .text(span.with_lo(block.span.lo).with_hi(span.lo))
            .trim_end();
        if !before.ends_with(['}', '{', ';', ')', '/']) || block.span.ctxt != span.ctxt {
            continue;
        }
        if !span.from_expansion() && text.chars().all(|c| c == ';' || c.is_whitespace()) {
            let is_one = text.len() == 1;
            let message = if is_one {
                "unnecessary trailing semicolon"
            } else {
                "unnecessary trailing semicolons"
            };
            cx.replace(REDUNDANT_SEMICOLONS, span, message, "remove it", "");
        }
    }
}

pub fn item(cx: &mut EarlyCx<'_>, item: &Item) {
    if let ItemKind::MacCall(..) = item.kind {
        doc_comment(cx, &item.attrs, "macro invocations");
    }
    match &item.kind {
        ItemKind::Trait(t) if t.safety != Safety::Default => {
            cx.emit(Finding::new(
                UNSAFE_CODE,
                item.span,
                "declaration of an `unsafe` trait",
            ));
        }
        ItemKind::Impl(i) if i.of_trait.is_some() && i.safety != Safety::Default => {
            cx.emit(Finding::new(
                UNSAFE_CODE,
                item.span,
                "implementation of an `unsafe` trait",
            ));
        }
        ItemKind::Use(tree) => import_braces(cx, tree, item.span),
        _ => {}
    }
}

fn import_braces(cx: &mut EarlyCx<'_>, tree: &UseTree, span: Span) {
    let UseTreeKind::Nested { items: trees, .. } = &tree.kind else {
        return;
    };
    trees
        .iter()
        .for_each(|(tree, _)| import_braces(cx, tree, span));
    let [(only, _)] = trees.as_slice() else {
        return;
    };
    let name = match &only.kind {
        UseTreeKind::Simple(rename) => {
            let Some(last) = only.prefix.segments.last() else {
                return;
            };
            if last.ident.as_str() == "self" {
                return;
            }
            rename.unwrap_or(last.ident).as_str()
        }
        UseTreeKind::Glob => "*",
        UseTreeKind::Nested { .. } => return,
    };
    cx.emit(Finding::new(
        UNUSED_IMPORT_BRACES,
        span,
        format!("braces around {name} is unnecessary"),
    ));
}

pub fn function(cx: &mut EarlyCx<'_>, f: &Fn, span: Span, is_method: bool) {
    if f.body.is_some() && matches!(f.sig.header.safety, Safety::Unsafe(_)) {
        let what = if is_method {
            "implementation of an `unsafe` method"
        } else {
            "declaration of an `unsafe` function"
        };
        cx.emit(Finding::new(UNSAFE_CODE, span, what));
    }
    params(cx, &f.sig.decl);
}

fn params(cx: &mut EarlyCx<'_>, decl: &FnDecl) {
    for param in &decl.inputs {
        doc_comment(cx, &param.attrs, "function parameters");
    }
}

pub fn pattern(cx: &mut EarlyCx<'_>, pat: &Pat) {
    let PatKind::Range(from, to, RangeEnd::Included(RangeSyntax::DotDotDot)) = &pat.kind else {
        return;
    };
    let (Some(from), Some(to)) = (from, to) else {
        return;
    };
    if cx.edition() >= Edition::E2021
        || from.span.ctxt != pat.span.ctxt
        || to.span.ctxt != pat.span.ctxt
    {
        return;
    }
    let between = pat.span.with_lo(from.span.hi).with_hi(to.span.lo);
    let Some(at) = cx.text(between).find("...") else {
        return;
    };
    let dots = between
        .with_lo(between.lo + at as u32)
        .with_hi(between.lo + at as u32 + 3);
    let finding = Finding::new(
        ELLIPSIS_INCLUSIVE_RANGE_PATTERNS,
        dots,
        "`...` range patterns are deprecated",
    )
    .suggest(
        "use `..=` for an inclusive range",
        dots,
        "..=",
        Applicability::Exact,
    );
    cx.emit(finding);
}

pub fn ty(cx: &mut EarlyCx<'_>, ty: &Ty) {
    let TyKind::TraitObject(bounds, TraitObjectSyntax::None) = &ty.kind else {
        return;
    };
    if cx.edition() >= Edition::E2021 || bounds.is_empty() {
        return;
    }
    let finding = Finding::new(
        BARE_TRAIT_OBJECTS,
        ty.span,
        "trait objects without an explicit `dyn` are deprecated",
    )
    .suggest(
        "if this is a dyn-compatible trait, use `dyn`",
        ty.span.with_hi(ty.span.lo),
        "dyn ",
        Applicability::Exact,
    );
    cx.emit(finding);
}

pub fn anonymous(cx: &mut EarlyCx<'_>, f: &Fn) {
    if cx.edition() != Edition::E2015 {
        return;
    }
    for param in &f.sig.decl.inputs {
        // The parser gives them a pattern of no width.
        if matches!(&param.pat.kind, PatKind::Wild) && param.pat.span.lo == param.pat.span.hi {
            let text = cx.text(param.ty.span).to_owned();
            let finding = Finding::new(
                ANONYMOUS_PARAMETERS,
                param.ty.span,
                "anonymous parameters are deprecated and will be removed in the next edition",
            )
            .suggest(
                "try naming the parameter or explicitly ignoring it",
                param.ty.span,
                format!("_: {text}"),
                Applicability::Exact,
            );
            cx.emit(finding);
        }
    }
}

/// A label that's in scope, and whether something jumps to it.
pub struct Scope {
    label: Ident,
    is_used: bool,
}

/// The label of a loop or block.
pub fn enter(e: &Expr) -> Option<Scope> {
    match &e.kind {
        ExprKind::While(_, _, label)
        | ExprKind::Loop(_, label)
        | ExprKind::ForLoop { label, .. }
        | ExprKind::Block(_, label) => label.as_ref().map(|label| Scope {
            label: label.ident,
            is_used: false,
        }),
        _ => None,
    }
}

pub fn jump(e: &Expr, scopes: &mut [Scope]) {
    match &e.kind {
        ExprKind::Break(Some(label), _) | ExprKind::Continue(Some(label)) => {
            for scope in scopes.iter_mut().rev() {
                if scope.label.name == label.ident.name {
                    scope.is_used = true;
                    // One of a macro is another one.
                    if scope.label.span.ctxt == label.ident.span.ctxt {
                        break;
                    }
                }
            }
        }
        // Its blocks aren't looked into.
        ExprKind::InlineAsm(_) => scopes.iter_mut().for_each(|scope| scope.is_used = true),
        _ => {}
    }
}

pub fn leave(cx: &mut EarlyCx<'_>, scope: Scope) {
    let name = scope.label.as_str();
    if !scope.is_used && !name.starts_with("'_") {
        cx.emit(Finding::new(
            UNUSED_LABELS,
            scope.label.span,
            format!("unused label: `{name}`"),
        ));
    }
}
