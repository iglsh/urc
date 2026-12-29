//! `len()` and `is_empty()`. After clippy's `len_zero` and `len_without_is_empty`.

use crate::cx::{BodyCx, Cx, Prec};
use crate::diag::Finding;
use crate::lint::*;
use urc_hir::*;
use urc_span::Symbol;
use urc_syntax::token::LitKind;
use urc_ty::{Ty as Type, TyKind as Kind};

/// `x.len() == 0`, `x == ""`
pub fn compared(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    if !cx.wants(LEN_ZERO) && !cx.wants(COMPARISON_TO_EMPTY) {
        return;
    }
    let sides = [(a, op, b), (b, super::operators::mirror(op), a)];
    for (value, op, lit) in sides {
        if let Some(number) = cx.int_lit(lit) {
            let not = match (op, number) {
                (Eq, 0) | (Lt, 1) => "",
                (Ne | Gt, 0) | (Ge, 1) => "!",
                _ => continue,
            };
            let Some(m) = cx.method(value) else { continue };
            if m.name != "len"
                || !m.args.is_empty()
                || cx.is_macro(value)
                || in_is_empty(cx)
                || !has_is_empty(cx, cx.ty(m.receiver))
            {
                continue;
            }
            let name = if number == 0 { "zero" } else { "one" };
            let text = format!(
                "{not}{}.is_empty()",
                cx.text_at(m.receiver, Prec::Postfix, cx.span(e))
            );
            let message = format!("length comparison to {name}");
            let help = format!("using `{not}is_empty` is clearer and more explicit");
            cx.replace(LEN_ZERO, e, &message, &help, text);
        } else if matches!(op, Eq | Ne) && is_empty(cx, cx.peel_refs_of(lit)) && !cx.is_macro(value)
        {
            let not = if op == Eq { "" } else { "!" };
            to_empty(cx, e, value, not);
        }
    }
}

fn to_empty(cx: &BodyCx<'_>, e: ExprId, value: ExprId, not: &str) {
    let mut value = value;
    if !has_is_empty(cx, cx.ty(value)) || in_is_empty(cx) {
        return;
    }
    while let ExprKind::AddrOf(_, _, inner) | ExprKind::Unary(UnOp::Deref, inner) = cx.kind(value) {
        value = *inner;
    }
    let text = format!(
        "{not}{}.is_empty()",
        cx.text_at(value, Prec::Postfix, cx.span(e))
    );
    let help = format!("using `{not}is_empty` is clearer and more explicit");
    cx.replace(
        COMPARISON_TO_EMPTY,
        e,
        "comparison to empty slice",
        &help,
        text,
    );
}

/// `if let [] = x`
pub fn let_empty(cx: &BodyCx<'_>, e: ExprId, pat: PatId, init: ExprId) {
    if !cx.wants(COMPARISON_TO_EMPTY) || cx.span(e).from_expansion() {
        return;
    }
    let is_it = match cx.pat(pat) {
        PatKind::Slice {
            before,
            rest: None,
            after,
            has_rest: false,
        } => before.is_empty() && after.is_empty(),
        PatKind::Lit(lit) => is_empty(cx, *lit),
        _ => false,
    };
    if !is_it || !has_is_empty(cx, cx.ty(init)) {
        return;
    }
    let mut value = init;
    while let ExprKind::AddrOf(_, _, inner) | ExprKind::Unary(UnOp::Deref, inner) = cx.kind(value) {
        value = *inner;
    }
    let text = format!(
        "{}.is_empty()",
        cx.text_at(value, Prec::Postfix, cx.span(e))
    );
    let message = "comparison to empty slice using `if let`";
    cx.replace(
        COMPARISON_TO_EMPTY,
        e,
        message,
        "using `is_empty` is clearer and more explicit",
        text,
    );
}

/// Whether it's `""` or `[]`.
fn is_empty(cx: &BodyCx<'_>, e: ExprId) -> bool {
    match cx.kind(e) {
        ExprKind::Lit(lit) => {
            matches!(lit.kind, LitKind::Str | LitKind::StrRaw(_)) && lit.symbol.as_str().is_empty()
        }
        ExprKind::Array(es) => es.is_empty() && !cx.span(e).from_expansion(),
        _ => false,
    }
}

fn in_is_empty(cx: &BodyCx<'_>) -> bool {
    cx.hir.name(cx.def).as_str() == "is_empty"
}

fn has_is_empty(cx: &Cx<'_>, ty: Type) -> bool {
    match *ty.kind() {
        Kind::Str | Kind::Slice(_) | Kind::Array(..) => true,
        Kind::Ref(inner, _) => has_is_empty(cx, inner),
        Kind::Adt(_, args) => {
            cx.inherent_method(ty, "is_empty")
                .is_some_and(|f| is_simple(cx, f))
                && !is_unstable(cx, ty)
                || matches!(cx.std_ty(ty), Some("Box" | "Rc" | "Arc" | "Cow"))
                    && args
                        .as_slice()
                        .first()
                        .and_then(|arg| arg.as_ty())
                        .is_some_and(|ty| has_is_empty(cx, ty))
        }
        _ => false,
    }
}

/// `ExactSizeIterator::is_empty` and that of ranges came later or aren't there yet.
fn is_unstable(cx: &Cx<'_>, ty: Type) -> bool {
    match cx.std_ty(ty) {
        Some("Range" | "RangeInclusive") => !cx.msrv(1, 47),
        _ => false,
    }
}

/// Whether a function takes `self` and nothing else.
fn is_simple(cx: &Cx<'_>, f: DefId) -> bool {
    match cx.hir.get_item(f).map(|item| &item.kind) {
        Some(ItemKind::Fn(f)) => f.sig.inputs.len() == 1,
        _ => false,
    }
}

/// A public `len` without `is_empty`.
pub fn item(cx: &Cx<'_>, item: &Item) {
    if !cx.wants(LEN_WITHOUT_IS_EMPTY) {
        return;
    }
    let name = Symbol::intern("is_empty");
    match &item.kind {
        ItemKind::Fn(f) if cx.hir.name(cx.def).as_str() == "len" => {
            let Some(parent) = cx.hir.parent(cx.def) else {
                return;
            };
            let is_inherent = matches!(cx.hir.def_kind(parent), DefKind::Impl { of_trait: false });
            if !is_inherent || f.sig.inputs.len() != 1 || !cx.is_exported(cx.def) {
                return;
            }
            let sig = cx.tcx.fn_sig(cx.def);
            let takes_ref = sig
                .inputs()
                .first()
                .is_some_and(|ty| matches!(ty.kind(), Kind::Ref(_, Mutability::Not)));
            if !takes_ref || !gives_length(cx, sig.output()) {
                return;
            }
            let Kind::Adt(of, _) = *cx.tcx.type_of(parent).kind() else {
                return;
            };
            let (what, of_name) = (
                match cx.hir.def_kind(of) {
                    DefKind::Enum => "enum",
                    _ => "struct",
                },
                cx.hir.name(of),
            );
            let found = cx.inherent_method(cx.tcx.type_of(parent), "is_empty");
            let message = match found {
                None => format!(
                    "{what} `{of_name}` has a public `len` method, but no `is_empty` method"
                ),
                Some(f) if !cx.is_exported(f) => {
                    format!(
                        "{what} `{of_name}` has a public `len` method, but a private `is_empty` method"
                    )
                }
                Some(f) => {
                    let ty = cx.tcx.fn_sig(f);
                    let fits = ty.inputs().len() == 1
                        && matches!(ty.inputs()[0].kind(), Kind::Ref(..))
                        && (ty.output() == Type::BOOL || gives_bool(cx, ty.output()));
                    if fits {
                        return;
                    }
                    format!(
                        "{what} `{of_name}` has a public `len` method, but the `is_empty` method has an unexpected signature"
                    )
                }
            };
            let finding = Finding::new(LEN_WITHOUT_IS_EMPTY, item.span, message);
            // Allowing it is done at the type, too.
            if cx
                .levels
                .of_def(of)
                .is_none_or(|set| cx.levels.is_on(set, LEN_WITHOUT_IS_EMPTY))
            {
                cx.emit(finding);
            }
        }
        ItemKind::Trait(_) if cx.is_exported(cx.def) => {
            let Some(len) = cx.tcx.assoc_item(cx.def, Symbol::intern("len"), true) else {
                return;
            };
            let takes_self = |f: DefId| cx.tcx.fn_sig(f).inputs().len() == 1 && is_simple(cx, f);
            let above = cx.traits_above(cx.def);
            let has = above
                .iter()
                .any(|&t| cx.tcx.assoc_item(t, name, true).is_some_and(takes_self));
            if takes_self(len)
                && !has
                && matches!(cx.tcx.fn_sig(len).inputs()[0].kind(), Kind::Ref(..))
            {
                let message = format!(
                    "trait `{}` has a `len` method but no (possibly inherited) `is_empty` method",
                    cx.hir.name(cx.def)
                );
                cx.emit(Finding::new(LEN_WITHOUT_IS_EMPTY, item.span, message));
            }
        }
        _ => {}
    }
}

fn gives_length(cx: &Cx<'_>, ty: Type) -> bool {
    match *ty.kind() {
        Kind::Adt(_, args) if matches!(cx.std_ty(ty), Some("Option" | "Result")) => args.as_slice()
            [0]
        .as_ty()
        .is_some_and(|ty| ty.is_integral()),
        _ => ty.is_integral(),
    }
}

fn gives_bool(cx: &Cx<'_>, ty: Type) -> bool {
    match *ty.kind() {
        Kind::Adt(_, args) if matches!(cx.std_ty(ty), Some("Option" | "Result")) => {
            args.as_slice()[0].as_ty() == Some(Type::BOOL)
        }
        _ => false,
    }
}
