//! Conversions to the same type, and `mem::replace`. After clippy's `useless_conversion` and
//! `mem_replace`.

use super::methods::option::is_default;
use crate::cx::{BodyCx, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::SpanExt;
use urc_hir::*;
use urc_span::Span;
use urc_ty::typeck::Adjust;
use urc_ty::{Args, GenericArg, Predicate, Ty as Type, TyKind as Kind};

pub fn call(cx: &BodyCx<'_>, e: ExprId, f: ExprId, args: &[ExprId]) {
    if cx.is_macro(e) {
        return;
    }
    match (cx.std_path(f), args) {
        (Some("mem::replace"), &[to, from]) => replace(cx, e, to, from),
        (Some(name @ ("From::from" | "TryFrom::try_from")), &[arg])
            if cx.wants(USELESS_CONVERSION) =>
        {
            from_same(cx, e, f, arg, name == "From::from");
        }
        _ => {}
    }
}

fn result_of(cx: &BodyCx<'_>, ty: Type) -> Option<Type> {
    match *ty.kind() {
        Kind::Adt(_, args) if cx.is(ty, "Result") => Some(args.ty(0)),
        _ => None,
    }
}

fn from_same(cx: &BodyCx<'_>, e: ExprId, f: ExprId, arg: ExprId, is_from: bool) {
    // A type alias may be another type elsewhere.
    let is_alias = match cx.kind(f) {
        ExprKind::Path(QPath::TypeRelative(ty, _)) => is_alias(ty),
        ExprKind::Path(QPath::Resolved(Some(ty), _)) => is_alias(ty),
        _ => false,
    };
    let ty = cx.ty(arg);
    let made = if is_from {
        Some(cx.ty(e))
    } else {
        result_of(cx, cx.ty(e))
    };
    if is_alias || made != Some(ty) || !is_known(cx, arg) {
        return;
    }
    let span = cx.span(e);
    let finding = Finding::new(
        USELESS_CONVERSION,
        span,
        format!("useless conversion to the same type: `{ty}`"),
    );
    let help = format!("consider removing `{}()`", cx.text(f));
    let finding = match is_from {
        true => finding.suggest(
            help,
            span,
            cx.text_at(arg, Prec::Postfix, span),
            Applicability::Exact,
        ),
        false => finding.help(help),
    };
    cx.lint(e, finding);
}

fn is_alias(ty: &Ty) -> bool {
    matches!(&ty.kind, TyKind::Path(QPath::Resolved(_, path)) if matches!(path.res, Res::Def(DefKind::TyAlias, _)))
}

/// Whether the type doesn't come from something that differs from target to target.
fn is_known(cx: &BodyCx<'_>, e: ExprId) -> bool {
    match cx
        .callee(e)
        .map(|def| cx.hir.get_item(def).map(|item| &item.kind))
    {
        Some(Some(ItemKind::Fn(f))) => !f.sig.output.as_ref().is_some_and(is_alias),
        _ => match cx.kind(e) {
            ExprKind::Cast(_, ty) => !is_alias(ty),
            _ => true,
        },
    }
}

pub fn method(cx: &BodyCx<'_>, e: ExprId) {
    if !cx.wants(USELESS_CONVERSION) || cx.is_macro(e) || cx.is_made_up(e) {
        return;
    }
    let Some(m) = cx.method(e) else { return };
    let span = cx.span(e);
    let from = cx.ty(m.receiver);
    let message = |ty: Type| format!("useless conversion to the same type: `{ty}`");
    match (m.name, m.args) {
        ("map" | "map_err" | "map_break" | "map_continue", &[f]) => {
            let is_fit = cx.std_call(e) == Some("Iterator::map")
                || matches!(cx.std_ty(from), Some("Option" | "Result" | "ControlFlow"));
            if is_fit
                && let Kind::FnDef(def, args) = *cx.ty(f).kind()
                && matches!(cx.std_name(def), Some("From::from" | "Into::into"))
                && args.ty(0) == args.ty(1)
            {
                let part = span.with_lo(cx.span(m.receiver).hi);
                let finding = Finding::new(USELESS_CONVERSION, part, message(args.ty(0)));
                cx.lint(
                    e,
                    finding.suggest("consider removing", part, "", Applicability::Exact),
                );
            }
        }
        ("into", [])
            if cx.std_call(e) == Some("Into::into")
                && cx.ty(e) == from
                && is_known(cx, m.receiver) =>
        {
            let finding = Finding::new(USELESS_CONVERSION, span, message(from));
            let text = cx.text_in(m.receiver, span);
            cx.lint(
                e,
                finding.suggest(
                    "consider removing `.into()`",
                    span,
                    text,
                    Applicability::Exact,
                ),
            );
        }
        ("try_into", [])
            if cx.std_call(e) == Some("TryInto::try_into")
                && result_of(cx, cx.ty(e)) == Some(from)
                && is_known(cx, m.receiver) =>
        {
            cx.lint(
                e,
                Finding::new(USELESS_CONVERSION, span, message(from))
                    .help("consider removing `.try_into()`"),
            );
        }
        ("into_iter", []) if cx.std_call(e) == Some("IntoIterator::into_iter") => {
            into_iter(cx, e, m.receiver, span)
        }
        _ => {}
    }
}

fn into_iter(cx: &BodyCx<'_>, e: ExprId, receiver: ExprId, span: Span) {
    let is_into_iter = |e: ExprId| cx.std_call(e) == Some("IntoIterator::into_iter");
    let parent = cx.parent(e);
    if parent.is_some_and(|parent| is_into_iter(parent) && !cx.is_made_up(parent)) {
        return;
    }
    if let Some(parent) = parent
        && let crate::tree::Role::Arg(at) = cx.role(e)
        && let Some(def) = cx.callee(parent)
        && !cx
            .around(e)
            .any(|outer| cx.span(outer).from_expansion() && !cx.is_made_up(outer))
        && takes_iterables(cx, parent, def, at, cx.ty(receiver))
    {
        let mut base = receiver;
        while is_into_iter(base)
            && let Some(inner) = cx.method(base)
        {
            base = inner.receiver;
        }
        let mut prefix = String::new();
        let steps = cx
            .types
            .adjustments
            .get(&base)
            .map_or(&[][..], |steps| steps);
        let target = steps.last().map(|step| step.target);
        for step in steps {
            match step.kind {
                Adjust::Deref(_) => prefix.insert(0, '*'),
                Adjust::Borrow(Mutability::Mut) => prefix.insert_str(0, "&mut "),
                Adjust::Borrow(Mutability::Not) => prefix.insert(0, '&'),
                _ => {}
            }
            if Some(step.target) == target {
                break;
            }
        }
        let of = cx.span(base);
        let mut edits = vec![(span.with_lo(of.hi), String::new())];
        if !prefix.is_empty() {
            edits.push((of.with_hi(of.lo), prefix));
        }
        let plural = if base == receiver { "" } else { "s" };
        let message =
            "explicit call to `.into_iter()` in function argument accepting `IntoIterator`";
        let help = format!("consider removing the `.into_iter()`{plural}");
        cx.lint(
            e,
            Finding::new(USELESS_CONVERSION, span, message).suggest_all(
                help,
                edits,
                Applicability::Exact,
            ),
        );
        return;
    }
    let ty = cx.ty(receiver);
    if ty != cx.ty(e) || cx.is_copy(ty) || cx.is_adjusted(receiver) {
        return;
    }
    // Taking it away would ask for `mut`.
    if cx
        .local(receiver)
        .is_some_and(|local| !cx.body.local(local).mutable)
    {
        return;
    }
    if let Some(parent) = parent
        && let Some(outer) = cx.method(parent).filter(|outer| outer.receiver == e)
    {
        let takes_mut = matches!(cx.callee(parent).map(|def| cx.tcx.fn_sig(def)), Some(sig)
            if sig.inputs().len() >= 2 && matches!(sig.inputs()[0].kind(), Kind::Ref(_, Mutability::Mut)));
        let _ = outer;
        if takes_mut
            || matches!(
                cx.std_ty(ty),
                Some("Range" | "RangeFrom" | "RangeInclusive")
            )
        {
            return;
        }
    }
    let finding = Finding::new(
        USELESS_CONVERSION,
        span,
        format!("useless conversion to the same type: `{ty}`"),
    );
    let text = cx.text_in(receiver, span);
    cx.lint(
        e,
        finding.suggest(
            "consider removing `.into_iter()`",
            span,
            text,
            Applicability::Exact,
        ),
    );
}

/// Whether a parameter is anything that can be iterated over, and `ty` meets all that's asked.
fn takes_iterables(cx: &BodyCx<'_>, call: ExprId, def: DefId, at: u32, ty: Type) -> bool {
    if !matches!(cx.hir.def_kind(def), DefKind::Fn | DefKind::AssocFn) {
        return false;
    }
    let args = match cx.kind(call) {
        ExprKind::Call(f, _) => match *cx.ty(*f).kind() {
            Kind::FnDef(_, args) => args,
            _ => return false,
        },
        ExprKind::MethodCall { .. } => match cx.types.type_dependent.get(&call) {
            Some(callee) => callee.args,
            None => return false,
        },
        _ => return false,
    };
    let at = at as usize + usize::from(matches!(cx.kind(call), ExprKind::MethodCall { .. }));
    let sig = cx.tcx.fn_sig(def);
    let Some(&param) = sig.inputs().get(at) else {
        return false;
    };
    let Kind::Param(index, _) = *param.kind() else {
        return false;
    };
    let args: Vec<GenericArg> = (args.as_slice().iter().enumerate())
        .map(|(i, arg)| {
            if i == index as usize {
                GenericArg::Ty(ty)
            } else {
                *arg
            }
        })
        .collect();
    let args = Args::new(&args);
    let mut takes = false;
    for predicate in cx.tcx.predicates_of(def).iter() {
        match predicate {
            Predicate::Trait(of) if of.self_ty() == param => {
                if cx.hir.name(of.def).as_str() == "IntoIterator"
                    && cx.inputs.std_names.is_std(cx.tcx, of.def)
                {
                    takes = true;
                } else if !cx.satisfies(Predicate::Trait(of.subst(args))) {
                    return false;
                }
            }
            _ => {}
        }
    }
    // The parameter could be a part of another one, or of the result.
    let count = |ty: Type| {
        let mut is_there = false;
        ty.walk(&mut |ty| is_there |= ty == param);
        is_there
    };
    takes && sig.inputs().iter().filter(|&&ty| count(ty)).count() == 1 && !count(sig.output())
}

fn replace(cx: &BodyCx<'_>, e: ExprId, to: ExprId, from: ExprId) {
    let span = cx.span(e);
    let base = match cx.kind(to) {
        ExprKind::AddrOf(_, _, inner) => *inner,
        _ => to,
    };
    let place = |outer| cx.text_at(base, Prec::Postfix, outer);
    if cx.is_none(from) {
        let message = "replacing an `Option` with `None`";
        cx.replace(
            MEM_REPLACE_OPTION_WITH_NONE,
            e,
            message,
            "consider using `Option::take()` instead",
            format!("{}.take()", place(span)),
        );
        return;
    }
    if let Some(("Some", inner)) = cx.wrapped(from)
        && cx.msrv(1, 31)
    {
        let text = format!("{}.replace({})", place(span), cx.text_in(inner, span));
        let message = "replacing an `Option` with `Some(..)`";
        cx.replace(
            MEM_REPLACE_OPTION_WITH_SOME,
            e,
            message,
            "consider using `Option::replace()` instead",
            text,
        );
        return;
    }
    let std = cx.std();
    let ty = cx.ty_adjusted(from);
    let is_plain = matches!(
        ty.kind(),
        Kind::Bool
            | Kind::Char
            | Kind::Int(_)
            | Kind::Uint(_)
            | Kind::Float(_)
            | Kind::RawPtr(..)
            | Kind::Never
    );
    let is_used = !matches!(cx.role(e), crate::tree::Role::Stmt { .. });
    if is_used
        && !is_plain
        && is_default(cx, from)
        && cx.msrv(1, 40)
        && cx.implements(ty, "Default")
    {
        let message = "replacing a value of type `T` with `T::default()`";
        let help = format!("consider using `{std}::mem::take` instead");
        cx.replace(
            MEM_REPLACE_WITH_DEFAULT,
            e,
            message,
            &help,
            format!("{std}::mem::take({})", cx.text_in(to, span)),
        );
        return;
    }
    let read = |message: &str| {
        let help = format!("consider using `{std}::ptr::read` instead");
        cx.replace(
            MEM_REPLACE_WITH_UNINIT,
            e,
            message,
            &help,
            format!("{std}::ptr::read({})", cx.text_in(to, span)),
        );
    };
    match cx.std_call(cx.peel_unsafe(from)) {
        Some("MaybeUninit::assume_init") => {
            read("replacing with `mem::MaybeUninit::uninit().assume_init()`")
        }
        Some("mem::uninitialized") => read("replacing with `mem::uninitialized()`"),
        Some("mem::zeroed") if !is_plain => {
            let finding = Finding::new(
                MEM_REPLACE_WITH_UNINIT,
                span,
                "replacing with `mem::zeroed()`",
            );
            cx.lint(
                e,
                finding.help("consider using a default value or the `take_mut` crate instead"),
            );
        }
        _ => {}
    }
}
