//! Values that say nothing, and statements that do nothing. After clippy's `unused_unit`,
//! `unit_types`, `no_effect`, `needless_late_init` and `unneeded_struct_pattern`.

use super::ifs::has_cfg;
use super::question::diverges;
use crate::cx::BodyCx;
use crate::diag::{Applicability, Finding};
use crate::early::EarlyCx;
use crate::lint::*;
use crate::tree::{self, Role, SpanExt};
use urc_hir::*;
use urc_span::Span;
use urc_syntax::ast;
use urc_ty::{Ty as Type, TyKind as Kind};

// ---------------------------------------------------------------------------------------------
// `()` as it's written

fn is_unit_ty(ty: &ast::Ty) -> bool {
    matches!(&ty.kind, ast::TyKind::Tup(types) if types.is_empty()) && !ty.span.from_expansion()
}

fn is_unit_expr(e: &ast::Expr) -> bool {
    matches!(&e.kind, ast::ExprKind::Tup(parts) if parts.is_empty())
        && !e.span.from_expansion()
        && e.attrs.is_empty()
}

/// Takes away `-> ()`, with the space before it.
fn needless_return(cx: &mut EarlyCx<'_>, start: Span, ty: Span) {
    let before = cx.text(Span {
        lo: start.lo,
        hi: ty.lo,
        ..ty
    });
    let Some(arrow) = before
        .rfind("->")
        .filter(|&at| before[at + 2..].trim().is_empty())
    else {
        return;
    };
    let span = ty.with_lo(start.lo + before[..arrow].trim_end().len() as u32);
    let finding = Finding::new(UNUSED_UNIT, span, "unneeded unit return type");
    cx.emit(finding.suggest("remove the `-> ()`", span, "", Applicability::Exact));
}

pub fn function(cx: &mut EarlyCx<'_>, f: &ast::Fn) {
    let ast::FnRetTy::Ty(output) = &f.sig.decl.output else {
        return;
    };
    if !is_unit_ty(output) || f.sig.header.coroutine_kind.is_some() || !cx.is_on(UNUSED_UNIT) {
        return;
    }
    // What falls back to `()` is another type since 2024.
    let ends_open = (f.body.as_ref()).is_some_and(|body| {
        matches!(
            body.stmts.last(),
            Some(ast::Stmt {
                kind: ast::StmtKind::Expr(_) | ast::StmtKind::MacCall(_),
                ..
            })
        )
    });
    if ends_open && cx.edition() >= urc_span::Edition::E2024 {
        return;
    }
    needless_return(cx, f.sig.span, output.span);
}

pub fn bounds(cx: &mut EarlyCx<'_>, bounds: &[ast::GenericBound]) {
    for bound in bounds {
        let ast::GenericBound::Trait(of) = bound else {
            continue;
        };
        if let Some(ast::GenericArgs::Parenthesized {
            output: ast::FnRetTy::Ty(output),
            span,
            ..
        }) = of
            .trait_ref
            .path
            .segments
            .last()
            .and_then(|segment| segment.args.as_deref())
            && is_unit_ty(output)
        {
            needless_return(cx, *span, output.span);
        }
    }
}

pub fn expression(cx: &mut EarlyCx<'_>, e: &ast::Expr) {
    if let ast::ExprKind::Ret(Some(value)) | ast::ExprKind::Break(_, Some(value)) = &e.kind
        && is_unit_expr(value)
    {
        cx.replace(
            UNUSED_UNIT,
            value.span,
            "unneeded `()`",
            "remove the `()`",
            "",
        );
    }
}

pub fn block(cx: &mut EarlyCx<'_>, block: &ast::Block) {
    if let Some(ast::Stmt {
        kind: ast::StmtKind::Expr(last),
        ..
    }) = block.stmts.last()
        && is_unit_expr(last)
        && block.span.ctxt == last.span.ctxt
    {
        cx.replace(
            UNUSED_UNIT,
            last.span,
            "unneeded unit expression",
            "remove the final `()`",
            "",
        );
    }
}

// ---------------------------------------------------------------------------------------------
// Values of type `()`

fn is_unit(ty: Type) -> bool {
    matches!(ty.kind(), Kind::Tuple(parts) if parts.as_slice().is_empty())
}

/// `f(g())` where `g` gives nothing
pub fn arguments(cx: &BodyCx<'_>, e: ExprId) {
    if !cx.wants(UNIT_ARG) || cx.is_macro(e) || cx.is_made_up(e) {
        return;
    }
    let (first, args) = match cx.kind(e) {
        ExprKind::Call(f, args) if !cx.is_made_up(*f) => (None, args),
        ExprKind::MethodCall { receiver, args, .. } => (Some(*receiver), args),
        _ => return,
    };
    let units: Vec<ExprId> = (first.into_iter().chain(args.iter().copied()))
        .filter(|&arg| {
            is_unit(cx.ty(arg))
                && !matches!(cx.kind(arg), ExprKind::Tuple(_))
                && !cx.is_made_up(arg)
                && !matches!(
                    cx.kind(arg),
                    ExprKind::Path(_)
                        | ExprKind::Match {
                            source: MatchSource::Try,
                            ..
                        }
                )
        })
        .collect();
    if units.is_empty() {
        return;
    }
    let is_empty = |e: ExprId| matches!(cx.kind(e), ExprKind::Block(block, _) if block.stmts.is_empty() && block.tail.is_none());
    let span = cx.span(e);
    let (a, s, them) = if units.len() > 1 {
        ("", "s", "them")
    } else {
        ("a ", "", "it")
    };
    let mut finding = Finding::new(
        UNIT_ARG,
        span,
        format!("passing {a}unit value{s} to a function"),
    );
    if units.iter().all(|&unit| is_empty(unit)) {
        let edits = units
            .iter()
            .map(|&unit| (cx.span(unit), "()".to_owned()))
            .collect();
        finding = finding.suggest_all(
            format!("use {a}unit literal{s} instead"),
            edits,
            Applicability::Exact,
        );
    } else if units.iter().all(|&unit| cx.span(unit).ctxt == span.ctxt) {
        let mut text = cx.text(e).to_owned();
        for &unit in units.iter().rev() {
            let at = cx.span(unit);
            text.replace_range((at.lo - span.lo) as usize..(at.hi - span.lo) as usize, "()");
        }
        let indent = cx.indent(span);
        let is_stmt = matches!(cx.role(e), Role::Stmt { .. } | Role::Tail);
        let inner = if is_stmt {
            indent.clone()
        } else {
            format!("{indent}    ")
        };
        let before: Vec<String> = (units.iter().filter(|&&unit| !is_empty(unit)))
            .map(|&unit| {
                match cx.is_certain(unit)
                    || matches!(cx.kind(unit), ExprKind::Block(block, _) if block.tail.is_none())
                {
                    true => format!("{};\n{inner}", cx.text(unit)),
                    false => format!("let _: () = {};\n{inner}", cx.text(unit)),
                }
            })
            .collect();
        text = format!("{}{text}", before.concat());
        if !is_stmt {
            text = format!("{{\n{inner}{text}\n{indent}}}");
        }
        // What's before it would be done after it.
        let help = format!(
            "move the expression{s} in front of the call and replace {them} with the unit literal `()`"
        );
        finding = finding.suggest(help, span, text, Applicability::Maybe);
    }
    cx.lint(e, finding);
}

/// `f() == g()` where both give nothing
pub fn compared(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId) {
    if !cx.wants(UNIT_CMP) || cx.span(e).from_expansion() || !is_unit(cx.ty(a)) {
        return;
    }
    let (name, result) = match op {
        BinOpKind::Eq => ("==", "true"),
        BinOpKind::Le => ("<=", "true"),
        BinOpKind::Ge => (">=", "true"),
        BinOpKind::Ne => ("!=", "false"),
        BinOpKind::Lt => ("<", "false"),
        BinOpKind::Gt => (">", "false"),
        _ => return,
    };
    let message =
        format!("{name}-comparison of unit values detected. This will always be {result}");
    cx.lint(e, Finding::new(UNIT_CMP, cx.span(e), message));
}

/// The same in an `assert_eq!`.
pub fn asserted(cx: &BodyCx<'_>, e: ExprId, name: &str, a: ExprId, b: ExprId, place: Span) {
    if is_unit(cx.ty(a)) && !cx.is_unit(a) && !cx.is_unit(b) {
        let result = if name.ends_with("eq") {
            "succeed"
        } else {
            "fail"
        };
        let message = format!("`{name}` of unit values detected. This will always {result}");
        cx.lint(e, Finding::new(UNIT_CMP, place, message));
    }
}

/// `let x = f();` where `f` gives nothing
pub fn binding(cx: &BodyCx<'_>, stmt: &Stmt) {
    let StmtKind::Let {
        pat,
        ty,
        init: Some(init),
        els: None,
        ..
    } = &stmt.kind
    else {
        return;
    };
    if !cx.wants(LET_UNIT_VALUE) || !is_unit(cx.types.pat_tys[pat.index()]) {
        return;
    }
    let (pat, init) = (*pat, *init);
    let place = cx.pat_span(pat);
    let is_unit_pat = matches!(cx.pat(pat), PatKind::Tuple { pats, rest: None } if pats.is_empty());
    let is_written =
        matches!(ty.as_ref().map(|ty| &ty.kind), Some(TyKind::Tup(types)) if types.is_empty());
    if is_unit_pat
        || is_written
        || stmt.span.from_expansion()
        || place.from_expansion()
        || cx.levels.is_mixed(stmt.span)
        || cx.is_unit(init)
        || cx.is_made_up(init)
        || cx.snippet(stmt.span).contains("#[cfg")
        || matches!(cx.kind(init), ExprKind::Await(_))
    {
        return;
    }
    let message = "this let-binding has unit value";
    let finding = Finding::new(LET_UNIT_VALUE, stmt.span, message);
    let has_type = ty
        .as_ref()
        .is_some_and(|ty| !matches!(ty.kind, TyKind::Infer));
    if has_type && asks_for_type(cx, init) {
        if !matches!(cx.pat(pat), PatKind::Wild) {
            cx.lint(
                init,
                finding.suggest("use a wildcard binding", place, "_", Applicability::Maybe),
            );
        }
        return;
    }
    let mut edits = Vec::new();
    let mut is_open = false;
    if let Some(local) = cx.pat_local(pat) {
        tree::any(cx.body, cx.body.value, &mut |e| {
            if cx.local(e) == Some(local) {
                let span = cx.span(e);
                is_open |= cx.is_macro(e)
                    || matches!(cx.role(e), Role::Format | Role::Part)
                    || span.ctxt != stmt.span.ctxt;
                edits.push((span, "()".to_owned()));
            }
            false
        });
    }
    let help = match edits.is_empty() {
        true => "omit the `let` binding",
        false => "omit the `let` binding and replace variable usages with `()`",
    };
    edits.push((
        stmt.span.with_hi(cx.span_in(init, stmt.span).lo),
        String::new(),
    ));
    let finding = if is_open {
        finding
    } else {
        finding.suggest_all(help, edits, Applicability::Exact)
    };
    cx.lint(init, finding);
}

/// Whether only the binding's type says what a generic call gives.
fn asks_for_type(cx: &BodyCx<'_>, e: ExprId) -> bool {
    match cx.kind(e) {
        ExprKind::Block(block, _) => block.tail.is_some_and(|tail| asks_for_type(cx, tail)),
        ExprKind::If {
            then,
            els: Some(els),
            ..
        } => asks_for_type(cx, *then) && asks_for_type(cx, *els),
        ExprKind::Match { arms, .. } => arms
            .iter()
            .all(|arm| diverges(cx, arm.body) || asks_for_type(cx, arm.body)),
        ExprKind::Call(..) | ExprKind::MethodCall { .. } => {
            let Some(def) = cx.callee(e) else {
                return false;
            };
            if !matches!(cx.hir.def_kind(def), DefKind::Fn | DefKind::AssocFn) {
                return false;
            }
            let sig = cx.tcx.fn_sig(def);
            let output = sig.output();
            let (receiver, args) = match cx.kind(e) {
                ExprKind::MethodCall { receiver, args, .. } => (Some(*receiver), args),
                ExprKind::Call(_, args) => (None, args),
                _ => return false,
            };
            matches!(output.kind(), Kind::Param(..))
                && sig
                    .inputs()
                    .iter()
                    .zip(receiver.into_iter().chain(args.iter().copied()))
                    .all(|(&ty, arg)| ty != output || asks_for_type(cx, arg))
        }
        ExprKind::Path(_) => cx.local(e).is_some_and(|local| {
            let pat = cx.body.local(local).pat;
            matches!(cx.let_with(pat), Some((Some(init), None)) if asks_for_type(cx, init))
        }),
        _ => diverges(cx, e),
    }
}

// ---------------------------------------------------------------------------------------------
// Statements without an effect

fn is_overloaded(cx: &BodyCx<'_>, e: ExprId) -> bool {
    cx.types.overloaded.contains_key(&e)
}

fn has_no_effect(cx: &BodyCx<'_>, e: ExprId) -> bool {
    if is_overloaded(cx, e) {
        return false;
    }
    let is_plain = || !cx.has_significant_drop(cx.ty(e));
    match cx.kind(e) {
        ExprKind::Lit(_) | ExprKind::Closure(_) => true,
        ExprKind::Path(_) => is_plain(),
        ExprKind::Index(a, b, _) | ExprKind::Binary(_, a, b) => {
            has_no_effect(cx, *a) && has_no_effect(cx, *b)
        }
        ExprKind::Array(parts) | ExprKind::Tuple(parts) => {
            parts.iter().all(|&part| has_no_effect(cx, part))
        }
        ExprKind::Repeat(inner, _)
        | ExprKind::Cast(inner, _)
        | ExprKind::Type(inner, _)
        | ExprKind::Unary(_, inner)
        | ExprKind::Field(inner, _)
        | ExprKind::AddrOf(_, _, inner) => has_no_effect(cx, *inner),
        ExprKind::Struct { fields, tail, .. } => {
            is_plain()
                && fields.iter().all(|field| has_no_effect(cx, field.expr))
                && !matches!(tail, StructTail::Base(base) if !has_no_effect(cx, *base))
        }
        ExprKind::Call(f, args) => {
            let is_made = matches!(cx.path_res(*f), Some(Res::Def(DefKind::Ctor(..), _)))
                || cx.range(e).is_some();
            is_made && is_plain() && args.iter().all(|&arg| has_no_effect(cx, arg))
        }
        _ => false,
    }
}

/// What's left of an expression without what doesn't do anything.
fn reduced(cx: &BodyCx<'_>, e: ExprId) -> Option<Vec<ExprId>> {
    if cx.span(e).from_expansion()
        || is_overloaded(cx, e) && !matches!(cx.kind(e), ExprKind::Index(..) | ExprKind::Binary(..))
    {
        return None;
    }
    let deeper = |inner: ExprId| reduced(cx, inner).or(Some(vec![inner]));
    match cx.kind(e) {
        ExprKind::Index(a, b, _) => Some(vec![*a, *b]),
        ExprKind::Binary(op, a, b) if !matches!(op, BinOpKind::And | BinOpKind::Or) => {
            Some(vec![*a, *b])
        }
        ExprKind::Array(parts) | ExprKind::Tuple(parts) => Some(parts.clone()),
        ExprKind::Repeat(inner, _)
        | ExprKind::Type(inner, _)
        | ExprKind::Unary(_, inner)
        | ExprKind::Field(inner, _)
        | ExprKind::AddrOf(_, _, inner)
            if !cx.ty(e).is_never() =>
        {
            deeper(*inner)
        }
        ExprKind::Cast(inner, _) if cx.is_certain(*inner) => deeper(*inner),
        ExprKind::Struct { fields, tail, .. } if !cx.needs_drop_itself(cx.ty(e)) => {
            let base = match tail {
                StructTail::Base(base) => Some(*base),
                _ => None,
            };
            Some(fields.iter().map(|field| field.expr).chain(base).collect())
        }
        ExprKind::Call(f, args)
            if matches!(cx.path_res(*f), Some(Res::Def(DefKind::Ctor(..), _)))
                && !cx.needs_drop_itself(cx.ty(e)) =>
        {
            Some(args.clone())
        }
        ExprKind::Block(block, None) if block.stmts.is_empty() && !block.unsafe_ => {
            // Items aren't among the statements.
            let tail = block.tail?;
            let before = cx.snippet(cx.span(e).with_hi(cx.span(tail).lo));
            before
                .strip_prefix('{')
                .is_some_and(|before| before.trim().is_empty())
                .then(|| vec![tail])
        }
        _ => None,
    }
}

pub fn statement(cx: &BodyCx<'_>, stmt: &Stmt, block: ExprId) {
    let StmtKind::Expr(whole) = stmt.kind else {
        return;
    };
    if !stmt.semi || !(cx.wants(NO_EFFECT) || cx.wants(UNNECESSARY_OPERATION)) {
        return;
    }
    if matches!(cx.kind(whole), ExprKind::Path(_))
        || cx.is_macro(whole)
        || cx.is_made_up(whole)
        || cx.levels.is_mixed(stmt.span)
    {
        return;
    }
    let e = cx.peel_blocks(whole);
    if matches!(cx.kind(e), ExprKind::Binary(..) | ExprKind::Unary(..)) && is_overloaded(cx, e) {
        return;
    }
    if has_no_effect(cx, e) {
        let mut finding = Finding::new(NO_EFFECT, stmt.span, "statement with no effect");
        let is_last = block == cx.body.value
            && matches!(cx.kind(block), ExprKind::Block(of, _)
            if of.tail.is_none() && of.stmts.last().is_some_and(|last| last.span == stmt.span));
        if is_last
            && let Some(ItemKind::Fn(f)) = cx.hir.get_item(cx.body.owner).map(|item| &item.kind)
            && !f.sig.is_async
            && cx.tcx.fn_sig(cx.body.owner).output() == cx.ty(e)
            && !is_unit(cx.ty(e))
        {
            let start = stmt.span.with_hi(stmt.span.lo);
            finding = finding.suggest(
                "did you mean to return it?",
                start,
                "return ",
                Applicability::Maybe,
            );
        }
        cx.lint(whole, finding);
        return;
    }
    let Some(parts) = reduced(cx, whole) else {
        return;
    };
    let is_there = |part: ExprId| {
        cx.span(part).ctxt == stmt.span.ctxt && !cx.is_macro(part) && cx.range(part).is_none()
    };
    if !parts.iter().all(|&part| is_there(part)) {
        return;
    }
    let finding = Finding::new(UNNECESSARY_OPERATION, stmt.span, "unnecessary operation");
    if let ExprKind::Index(a, b, _) = cx.kind(whole) {
        if !cx.in_const(whole) && !matches!(cx.ty(*b).kind(), Kind::Adt(..)) {
            let text = format!("assert!({}.len() > {});", cx.text(*a), cx.text(*b));
            cx.lint(
                whole,
                finding.suggest(
                    "statement can be written as",
                    stmt.span,
                    text,
                    Applicability::Maybe,
                ),
            );
        }
        return;
    }
    let text: Vec<String> = parts
        .iter()
        .map(|&part| format!("{};", cx.text(part)))
        .collect();
    cx.lint(
        whole,
        finding.suggest(
            "statement can be reduced to",
            stmt.span,
            text.join(" "),
            Applicability::Exact,
        ),
    );
}

/// `let _x = 1;` that nothing uses
pub fn unused(cx: &BodyCx<'_>, stmt: &Stmt) {
    let StmtKind::Let {
        pat,
        init: Some(init),
        els: None,
        ..
    } = &stmt.kind
    else {
        return;
    };
    if !cx.wants(NO_EFFECT_UNDERSCORE_BINDING) || stmt.span.from_expansion() || cx.is_made_up(*init)
    {
        return;
    }
    let PatKind::Binding { local, .. } = cx.pat(*pat) else {
        return;
    };
    if cx.body.local(*local).name.as_str().starts_with('_')
        && !cx.ty(*init).has_params()
        && has_no_effect(cx, *init)
        && !cx.uses(cx.body.value, *local)
    {
        let message = "binding to `_` prefixed variable with no side-effect";
        cx.lint(
            *init,
            Finding::new(
                NO_EFFECT_UNDERSCORE_BINDING,
                cx.body.local(*local).name.span,
                message,
            ),
        );
    }
}

// ---------------------------------------------------------------------------------------------
// `let x; … x = 1;`

/// The last statement of a branch, if it's what sets the variable.
fn last_assignment(cx: &BodyCx<'_>, e: ExprId, local: LocalId) -> Option<(Span, ExprId)> {
    let (set, span) = match cx.kind(e) {
        // Several variables could be set at once.
        ExprKind::Block(
            Block {
                stmts, tail: None, ..
            },
            None,
        ) if let [
            ..,
            Stmt {
                kind: StmtKind::Expr(before),
                ..
            },
            _,
        ] = stmts.as_slice()
            && matches!(cx.kind(*before), ExprKind::Assign(to, _) if cx.local(*to).is_some()) =>
        {
            return None;
        }
        ExprKind::Block(block, None) => match (block.stmts.last(), block.tail) {
            (_, Some(tail)) => (tail, cx.span(tail)),
            (
                Some(Stmt {
                    kind: StmtKind::Expr(e),
                    span,
                    ..
                }),
                None,
            ) => (*e, *span),
            _ => return None,
        },
        ExprKind::Assign(..) => (e, cx.span(e)),
        _ => return None,
    };
    let ExprKind::Assign(to, value) = cx.kind(set) else {
        return None;
    };
    (cx.local(*to) == Some(local) && cx.count_uses(e, local) == 1 && !cx.is_macro(set))
        .then_some((span, *value))
}

pub fn late(cx: &BodyCx<'_>, stmts: &[Stmt], tail: Option<ExprId>) {
    if !cx.wants(NEEDLESS_LATE_INIT) {
        return;
    }
    for (at, stmt) in stmts.iter().enumerate() {
        let StmtKind::Let {
            pat,
            ty,
            init: None,
            els: None,
            ..
        } = &stmt.kind
        else {
            continue;
        };
        let PatKind::Binding {
            mode: BindingMode::Value { mutable: false },
            local,
            sub: None,
        } = cx.pat(*pat)
        else {
            continue;
        };
        if stmt.span.from_expansion() || cx.levels.is_mixed(stmt.span) {
            continue;
        }
        let local = *local;
        let rest = stmts[at + 1..].iter().filter_map(|stmt| match &stmt.kind {
            StmtKind::Expr(e) => Some((*e, Some(stmt))),
            StmtKind::Let { init, .. } => init.map(|init| (init, None)),
        });
        let Some((first, of)) = rest
            .chain(tail.map(|tail| (tail, None)))
            .find(|(e, _)| cx.uses(*e, local))
        else {
            continue;
        };
        let is_tail = Some(first) == tail;
        let drops = |pat: PatId| {
            cx.bindings(pat)
                .iter()
                .any(|local| cx.has_significant_drop(cx.types.local_tys[local.index()]))
        };
        let between = stmts[at + 1..]
            .iter()
            .take_while(|stmt| !matches!(stmt.kind, StmtKind::Expr(e) if e == first));
        if drops(*pat)
            && between
                .into_iter()
                .any(|stmt| matches!(stmt.kind, StmtKind::Let { pat, .. } if drops(pat)))
        {
            continue;
        }
        if of.is_none() && !is_tail || cx.is_macro(first) {
            continue;
        }
        let name = cx.body.local(local).name.as_str();
        let ty = ty
            .as_ref()
            .map(|ty| format!(": {}", cx.snippet(ty.span)))
            .unwrap_or_default();
        let whole = cx.span(first);
        // The statement with its line.
        let line = cx.indent(stmt.span).len() as u32 + 1;
        let gone = stmt.span.with_lo(stmt.span.lo - line.min(stmt.span.lo));
        let gone = if cx.snippet(gone).starts_with('\n') {
            gone
        } else {
            stmt.span
        };
        let finding = Finding::new(
            NEEDLESS_LATE_INIT,
            stmt.span,
            "unneeded late initialization",
        )
        .also(whole, "initialized here");
        let mut edits = vec![(gone, String::new())];
        let head = format!("let {name}{ty} = ");
        let branches: Vec<ExprId> = match cx.kind(first) {
            ExprKind::Assign(to, value)
                if cx.local(*to) == Some(local) && !cx.uses(*value, local) =>
            {
                edits.push((whole.with_hi(cx.span_in(*value, whole).lo), head));
                let help = format!("move the declaration `{name}` here");
                cx.lint(
                    first,
                    finding.suggest_all(help, edits, Applicability::Exact),
                );
                continue;
            }
            ExprKind::If {
                cond,
                then,
                els: Some(els),
            } if !has_let(cx, *cond) => {
                let mut branches = vec![*then];
                let mut els = *els;
                while let ExprKind::If {
                    cond,
                    then,
                    els: next,
                } = cx.kind(els)
                {
                    let Some(next) = next.filter(|_| !has_let(cx, *cond)) else {
                        branches.clear();
                        break;
                    };
                    branches.push(*then);
                    els = next;
                }
                if branches.is_empty() {
                    continue;
                }
                branches.push(els);
                branches
            }
            ExprKind::Match {
                scrutinee,
                arms,
                source: MatchSource::Normal,
            } if !cx.uses(*scrutinee, local) && !cx.has_significant_drop(cx.ty(*scrutinee)) => {
                arms.iter().map(|arm| arm.body).collect()
            }
            _ => continue,
        };
        if has_cfg(cx, first) {
            continue;
        }
        let mut is_set = false;
        let mut is_fit = true;
        for branch in branches {
            if cx.ty(branch).is_never() || diverges(cx, branch) {
                is_fit &= !cx.uses(branch, local);
                continue;
            }
            match last_assignment(cx, branch, local) {
                Some((span, value)) => {
                    is_set = true;
                    let value = cx.span_in(value, span);
                    edits.push((span.with_hi(value.lo), String::new()));
                    if value.hi < span.hi {
                        edits.push((span.with_lo(value.hi), String::new()));
                    }
                }
                None => is_fit = false,
            }
        }
        if !is_fit || !is_set {
            continue;
        }
        edits.push((whole.with_hi(whole.lo), head));
        if !of.is_some_and(|stmt| stmt.semi) {
            edits.push((whole.with_lo(whole.hi), ";".to_owned()));
        }
        cx.lint(first, finding.suggest_all(format!("move the declaration `{name}` here and remove the assignments from the branches"), edits, Applicability::Exact));
    }
}

fn has_let(cx: &BodyCx<'_>, cond: ExprId) -> bool {
    tree::any(cx.body, cond, &mut |e| {
        matches!(cx.kind(e), ExprKind::Let { .. })
    })
}

// ---------------------------------------------------------------------------------------------
// Patterns

/// `None {}`
pub fn pattern(cx: &BodyCx<'_>, p: PatId) {
    let PatKind::Struct { path, fields, .. } = cx.pat(p) else {
        return;
    };
    let span = cx.pat_span(p);
    if !cx.wants(UNNEEDED_STRUCT_PATTERN)
        || !fields.is_empty()
        || span.from_expansion()
        || cx.levels.is_mixed(span)
    {
        return;
    }
    let QPath::Resolved(_, written) = path else {
        return;
    };
    let Res::Def(DefKind::Variant, variant) = written.res else {
        return;
    };
    let Some(of) = cx.hir.parent(variant) else {
        return;
    };
    let adt = cx.tcx.adt_def(of);
    let is_unit = adt
        .variants
        .iter()
        .any(|v| v.def == variant && v.shape == CtorShape::Unit);
    if !is_unit
        || adt.non_exhaustive && !cx.is_local(of)
        || crate::attrs::has(cx.inputs.attributes_of(variant), "non_exhaustive")
    {
        return;
    }
    let rest = span.with_lo(written.span.hi);
    let finding = Finding::new(
        UNNEEDED_STRUCT_PATTERN,
        rest,
        "struct pattern is not needed for a unit variant",
    );
    cx.lint_pat(
        p,
        finding.suggest("remove the struct pattern", rest, "", Applicability::Exact),
    );
}
