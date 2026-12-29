//! `clone`, `to_owned` and other conversions.

use crate::cx::{BodyCx, Method, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::Role;
use urc_hir::*;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn check(cx: &BodyCx<'_>, e: ExprId, name: &str, m: Method<'_>) {
    match name {
        "Clone::clone" => clone(cx, e, m),
        "Option::cloned" => cloned_instead_of_copied(cx, e, m),
        "AsRef::as_ref" | "AsMut::as_mut" => useless_as_ref(cx, e, m),
        "ToOwned::to_owned" | "slice::to_vec" | "ToString::to_string" | "Path::to_path_buf" => {
            if m.name != "to_owned" || !cx.is(cx.ty(e), "Cow") {
                implicit_clone(cx, e, m);
            } else {
                let base = cx.text_at(m.receiver, Prec::Postfix, cx.span(e));
                let message = "this `to_owned` call clones the `Cow` itself and does not cause its contents to become owned";
                let finding = Finding::new(SUSPICIOUS_TO_OWNED, cx.span(e), message).suggest(
                    "depending on intent, either make the `Cow` an `Owned` variant",
                    cx.span(e),
                    format!("{base}.into_owned()"),
                    Applicability::Maybe,
                );
                cx.lint(e, finding);
            }
            if m.name == "to_string" {
                inefficient_to_string(cx, e, m);
            }
        }
        _ => {}
    }
}

/// The type whose `clone` is called.
fn cloned_ty(cx: &BodyCx<'_>, e: ExprId) -> Option<Type> {
    cx.types.type_dependent.get(&e)?.args.get(0)?.as_ty()
}

fn clone(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let Some(ty) = cloned_ty(cx, e) else { return };
    let span = cx.span(e);
    if let Some(name @ ("Rc" | "Arc")) = cx.std_ty(ty) {
        if cx.wants(CLONE_ON_REF_PTR) {
            let inner = match *ty.kind() {
                Kind::Adt(_, args) => urc_ty::print::ty_to_string(args.ty(0)),
                _ => return,
            };
            let base = cx.text_in(m.receiver, span);
            let amp = if matches!(cx.ty(m.receiver).kind(), Kind::Ref(..)) {
                ""
            } else {
                "&"
            };
            cx.replace(
                CLONE_ON_REF_PTR,
                e,
                "using `.clone()` on a ref-counted pointer",
                "try",
                format!("{name}::<{inner}>::clone({amp}{base})"),
            );
        }
        return;
    }
    if !cx.wants(CLONE_ON_COPY) || matches!(ty.kind(), Kind::Ref(..)) || !cx.is_copy(ty) {
        return;
    }
    let is_by_ref = |(pat, _): (PatId, _)| {
        matches!(
            cx.pat(pat),
            PatKind::Binding {
                mode: BindingMode::Ref { .. },
                ..
            }
        )
    };
    if cx.let_of(e).is_some_and(is_by_ref) {
        return;
    }
    if let Some(parent) = cx.parent(e) {
        match (cx.kind(parent), cx.role(e)) {
            // `&*x` isn't `&x.clone()`.
            (ExprKind::AddrOf(..), _) => return,
            // Calling a method on a copy can work where on the original it doesn't.
            (ExprKind::MethodCall { .. }, Role::Receiver)
                if matches!(cx.ty_adjusted(e).kind(), Kind::Ref(..)) =>
            {
                return;
            }
            // The scrutinee of a match becomes a place.
            (ExprKind::Match { .. }, Role::Scrutinee) | (ExprKind::Let { .. }, Role::LetInit) => {
                return;
            }
            _ => {}
        }
    }
    let base = cx.text_at(m.receiver, Prec::Prefix, span);
    let steps = cx.types.adjustments.get(&m.receiver).map_or(0, |steps| {
        steps
            .iter()
            .filter(|step| matches!(step.kind, urc_ty::typeck::Adjust::Deref(_)))
            .count()
    });
    let borrows = cx.types.adjustments.get(&m.receiver).is_some_and(|steps| {
        steps
            .iter()
            .any(|step| matches!(step.kind, urc_ty::typeck::Adjust::Borrow(_)))
    });
    // Without a borrow, the receiver was the reference that `clone` takes.
    let derefs = if borrows { steps } else { steps + 1 };
    let stars = "*".repeat(derefs);
    let is_operand = derefs > 0
        && matches!(cx.role(e), Role::Receiver | Role::Operand | Role::Callee)
        && !matches!(
            cx.parent(e).map(|p| cx.kind(p)),
            Some(ExprKind::Unary(..) | ExprKind::Cast(..))
        );
    let text = match derefs {
        0 => cx.text_in(m.receiver, span).to_owned(),
        _ if is_operand => format!("({stars}{base})"),
        _ => format!("{stars}{base}"),
    };
    let name = urc_ty::print::ty_to_string(ty);
    let message = format!("using `clone` on type `{name}` which implements the `Copy` trait");
    let help = if derefs == 0 {
        "try removing the `clone` call"
    } else {
        "try dereferencing it"
    };
    cx.replace(CLONE_ON_COPY, e, &message, help, text);
}

/// `x.iter().cloned()` of what's `Copy`.
pub fn cloned_instead_of_copied(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(CLONED_INSTEAD_OF_COPIED) {
        return;
    }
    let inner = match *cx.ty(m.receiver).kind() {
        Kind::Adt(_, args) if cx.is(cx.ty(m.receiver), "Option") && cx.msrv(1, 35) => args.ty(0),
        _ if cx.msrv(1, 36) => match cx.item_ty(cx.ty(m.receiver)) {
            Some(item) => item,
            None => return,
        },
        _ => return,
    };
    if let Kind::Ref(inner, _) = *inner.kind()
        && !matches!(inner.kind(), Kind::Ref(..))
        && cx.is_copy(inner)
    {
        let finding = Finding::new(
            CLONED_INSTEAD_OF_COPIED,
            m.name_span,
            "used `cloned` where `copied` could be used instead",
        );
        cx.lint(
            e,
            finding.suggest("try", m.name_span, "copied", Applicability::Exact),
        );
    }
}

/// `x.map(|y| y.clone())`
pub fn map_clone(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(MAP_CLONE)
        || cx
            .method(m.receiver)
            .is_some_and(|before| before.name == "as_ref")
    {
        return;
    }
    let f = m.args[0];
    let is_iterator = cx.std_call(e) == Some("Iterator::map");
    if !is_iterator && !cx.is(cx.ty(m.receiver), "Option") {
        return;
    }
    let item = match *cx.ty(m.receiver).kind() {
        Kind::Adt(_, args) if !is_iterator => Some(args.ty(0)),
        _ => cx.item_ty(cx.ty(m.receiver)),
    };
    let Some(item) = item else { return };
    let Kind::Ref(inner, Mutability::Not) = *item.kind() else {
        return;
    };
    let is_pointer = matches!(cx.std_ty(inner), Some("Rc" | "Arc" | "Weak"));
    if matches!(inner.kind(), Kind::Ref(..)) || is_pointer && cx.closure1(f).is_none() {
        return;
    }
    let is_clone = match cx.closure1(f) {
        Some((pat, body)) => {
            if cx.span(f).from_expansion() {
                return;
            }
            let body = cx.peel_blocks(body);
            match cx.pat(pat) {
                PatKind::Ref(inner, _) => {
                    let local = cx.pat_local(*inner);
                    local.is_some() && cx.local(body) == local
                }
                _ => {
                    let Some(local) = cx.pat_local(pat) else {
                        return;
                    };
                    match cx.kind(body) {
                        ExprKind::Unary(UnOp::Deref, e) => {
                            cx.local(*e) == Some(local) && !cx.types.overloaded.contains_key(&body)
                        }
                        ExprKind::MethodCall { receiver, .. } => {
                            cx.std_call(body) == Some("Clone::clone")
                                && cx.local(*receiver) == Some(local)
                                && !cx.is_adjusted(*receiver)
                        }
                        _ => false,
                    }
                }
            }
        }
        None => cx.std_path(f) == Some("Clone::clone"),
    };
    if !is_clone {
        return;
    }
    let is_copy = cx.is_copy(inner);
    let span = cx.span(e);
    let base = cx.text_at(m.receiver, Prec::Postfix, span);
    let (what, instead) = match is_copy && cx.msrv(1, 36) {
        true => ("copying", "copied"),
        false => ("cloning", "cloned"),
    };
    cx.replace(
        MAP_CLONE,
        e,
        &format!("you are using an explicit closure for {what} elements"),
        &format!("consider calling the dedicated `{instead}` method"),
        format!("{base}.{instead}()"),
    );
}

/// `x.as_ref()` that gives the type it's called on.
fn useless_as_ref(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(USELESS_ASREF) {
        return;
    }
    let (from, to) = (cx.ty(m.receiver), cx.ty(e));
    let count = |mut ty: Type| {
        let mut n = 0;
        while let Kind::Ref(inner, _) = *ty.kind() {
            ty = inner;
            n += 1;
        }
        (ty, n)
    };
    let ((inner_from, from_refs), (inner_to, to_refs)) = (count(from), count(to));
    if inner_from != inner_to || from_refs < to_refs || from_refs == 0 {
        return;
    }
    // The trait's own method may be meant.
    if matches!(cx.kind(m.receiver), ExprKind::Path(_)) && from_refs > to_refs + 1
        || cx.hir.name(cx.def).as_str() == m.name
        || matches!(cx.kind(m.receiver), ExprKind::Path(_))
            && cx.text(m.receiver) == "self"
            && from_refs > to_refs
    {
        return;
    }
    // In generic code it may be another type for others.
    if let Some(parent) = cx.parent(e)
        && matches!(cx.kind(parent), ExprKind::Closure(_))
        && from_refs > to_refs
    {
        return;
    }
    let base = cx.text_in(m.receiver, cx.span(e));
    cx.replace(
        USELESS_ASREF,
        e,
        &format!("this call to `{}` does nothing", m.name),
        "try",
        base.to_owned(),
    );
}

/// `x.to_owned()` where `x.clone()` does the same.
fn implicit_clone(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(IMPLICIT_CLONE) {
        return;
    }
    let ty = cx.ty(m.receiver);
    let inner = cx.peel_refs(ty);
    let output = cx.ty(e);
    let is_it = match m.name {
        "to_owned" => inner == ty && matches!(inner.kind(), Kind::Adt(..)),
        "to_path_buf" => cx.is(inner, "PathBuf"),
        "to_vec" => cx.is(inner, "Vec"),
        "to_string" => cx.is(inner, "String"),
        _ => false,
    };
    if !is_it || inner != output {
        return;
    }
    let mut refs = 0;
    let mut at = ty;
    while let Kind::Ref(inner, _) = *at.kind() {
        at = inner;
        refs += 1;
    }
    let base = cx.text_at(m.receiver, Prec::Postfix, cx.span(e));
    let text = match refs {
        0 | 1 => format!("{base}.clone()"),
        _ => format!("({}{base}).clone()", "*".repeat(refs - 1)),
    };
    let name = urc_ty::print::ty_to_string(inner);
    let message = format!(
        "implicitly cloning a `{}` by calling `{}` on its dereferenced type",
        name.split(['<', '&'])
            .next()
            .unwrap_or(&name)
            .rsplit("::")
            .next()
            .unwrap_or(&name),
        m.name
    );
    cx.replace(IMPLICIT_CLONE, e, &message, "consider using", text);
}

fn inefficient_to_string(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(INEFFICIENT_TO_STRING) {
        return;
    }
    let Some(ty) = cloned_ty(cx, e) else { return };
    let mut refs = 0;
    let mut inner = ty;
    while let Kind::Ref(next, _) = *inner.kind() {
        inner = next;
        refs += 1;
    }
    let is_special = inner == Type::STR || cx.is(inner, "String") || cx.is(inner, "Cow");
    if refs == 0 || !is_special || cx.msrv(1, 82) {
        return;
    }
    let base = cx.text_at(m.receiver, Prec::Prefix, cx.span(e));
    let text = format!("({}{base}).to_string()", "*".repeat(refs));
    let name = urc_ty::print::ty_to_string(ty);
    let message = format!("calling `to_string` on `&{name}`");
    cx.replace(
        INEFFICIENT_TO_STRING,
        e,
        &message,
        "try dereferencing the receiver",
        text,
    );
}
