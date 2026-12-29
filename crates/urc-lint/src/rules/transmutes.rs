//! `transmute`. After clippy's `transmute`.

use crate::cx::{BodyCx, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::Role;
use urc_hir::*;
use urc_span::Span;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn call(cx: &BodyCx<'_>, e: ExprId, f: ExprId, args: &[ExprId]) {
    let ([arg], Some("mem::transmute" | "intrinsics::transmute")) = (args, cx.std_path(f)) else {
        return;
    };
    let (from, to) = (cx.ty_adjusted(*arg), cx.ty(e));
    if from.has_errors() || to.has_errors() || from.has_infer() || to.has_infer() {
        return;
    }
    if useless(cx, e, *arg, from, to) {
        return;
    }
    let found = [
        wrong(cx, e, from, to),
        crosspointer(cx, e, from, to),
        null(cx, e, *arg, to),
        ptr_to_ref(cx, e, *arg, from, to),
        annotations(cx, e, f, from, to),
        ref_to_ref(cx, e, *arg, from, to),
        ptr_to_ptr(cx, e, *arg, from, to),
        int(cx, e, *arg, from, to),
        collection(cx, e, from, to),
        eager(cx, e, *arg, to),
    ];
    if !found.contains(&true) {
        as_cast(cx, e, *arg, from, to);
    }
}

fn is_fn(ty: Type) -> bool {
    matches!(ty.kind(), Kind::FnPtr(_) | Kind::FnDef(..))
}

fn is_ptr_size(ty: Type) -> bool {
    matches!(
        ty.kind(),
        Kind::Int(IntTy::Isize) | Kind::Uint(UintTy::Usize)
    )
}

fn useless(cx: &BodyCx<'_>, e: ExprId, arg: ExprId, from: Type, to: Type) -> bool {
    let span = cx.span(e);
    // Lifetimes aren't part of the types here: it could be about them.
    if from == to {
        let mut may_differ = false;
        from.walk(&mut |ty| {
            may_differ |= matches!(
                ty.kind(),
                Kind::Dynamic(_) | Kind::FnPtr(_) | Kind::Param(..)
            )
        });
        if !cx.may_borrow(from) && !may_differ {
            let message = format!("transmute from a type (`{from}`) to itself");
            cx.lint(e, Finding::new(USELESS_TRANSMUTE, span, message));
        }
        return true;
    }
    match (from.kind(), to.kind()) {
        (&Kind::Ref(a, mutability), &Kind::RawPtr(b, to_mutability)) => {
            let text = cx.text_at(arg, Prec::Cast, span);
            let is_simple = a == b && mutability == to_mutability;
            let text = match is_simple {
                true => format!("{text} as {to}"),
                false => format!("{text} as {} as {to}", Type::ptr(a, mutability)),
            };
            if !cx.may_borrow(a) {
                cx.replace_maybe(
                    USELESS_TRANSMUTE,
                    e,
                    "transmute from a reference to a pointer",
                    "try",
                    text,
                );
            }
            true
        }
        (Kind::Int(_) | Kind::Uint(_), Kind::RawPtr(..)) => true,
        _ => false,
    }
}

fn wrong(cx: &BodyCx<'_>, e: ExprId, from: Type, to: Type) -> bool {
    let is_wrong = matches!(from.kind(), Kind::Float(_) | Kind::Char)
        && (matches!(to.kind(), Kind::Ref(..) | Kind::RawPtr(..)) || is_fn(to));
    if is_wrong {
        let message = format!("transmute from a `{from}` to a pointer");
        cx.lint(e, Finding::new(WRONG_TRANSMUTE, cx.span(e), message));
    }
    is_wrong
}

fn crosspointer(cx: &BodyCx<'_>, e: ExprId, from: Type, to: Type) -> bool {
    let message = match (from.kind(), to.kind()) {
        (Kind::RawPtr(ty, _), _) if *ty == to => {
            format!("transmute from a type (`{from}`) to the type that it points to (`{to}`)")
        }
        (_, Kind::RawPtr(ty, _)) if *ty == from => {
            format!("transmute from a type (`{from}`) to a pointer to that type (`{to}`)")
        }
        _ => return false,
    };
    cx.lint(e, Finding::new(CROSSPOINTER_TRANSMUTE, cx.span(e), message));
    true
}

/// `ptr::null()`, `0 as *const T`, or a constant with that.
fn is_null(cx: &BodyCx<'_>, e: ExprId) -> bool {
    let e = cx.initializer(e);
    match cx.kind(e) {
        ExprKind::Cast(inner, _) => cx.is_lit(*inner, 0) || is_null(cx, *inner),
        ExprKind::Call(..) => matches!(cx.std_call(e), Some("ptr::null" | "ptr::null_mut")),
        _ => false,
    }
}

fn null(cx: &BodyCx<'_>, e: ExprId, arg: ExprId, to: Type) -> bool {
    if matches!(to.kind(), Kind::Ref(..)) && is_null(cx, arg) {
        let message = "transmuting a known null pointer into a reference";
        cx.lint(e, Finding::new(TRANSMUTING_NULL, cx.span(e), message));
        return true;
    }
    if is_fn(to) && is_null(cx, arg) {
        let finding = Finding::new(
            TRANSMUTE_NULL_TO_FN,
            cx.span(e),
            "transmuting a known null pointer into a function pointer",
        );
        let finding = finding.label("this transmute results in undefined behavior").help(
            "try wrapping your function pointer type in `Option<T>` instead, and using `None` as a null pointer value",
        );
        cx.lint(e, finding);
        return true;
    }
    false
}

fn ptr_to_ref(cx: &BodyCx<'_>, e: ExprId, arg: ExprId, from: Type, to: Type) -> bool {
    let (&Kind::RawPtr(a, _), &Kind::Ref(b, mutability)) = (from.kind(), to.kind()) else {
        return false;
    };
    let span = cx.span(e);
    let (deref, cast) = match mutability {
        Mutability::Mut => ("&mut *", "*mut"),
        Mutability::Not => ("&*", "*const"),
    };
    let text = match (a == b, cx.may_borrow(b)) {
        (true, false) => format!("{deref}{}", cx.text_at(arg, Prec::Prefix, span)),
        // The lifetimes in the type can't be told here.
        (_, true) => String::new(),
        _ => format!(
            "{deref}({} as {cast} {b})",
            cx.text_at(arg, Prec::Cast, span)
        ),
    };
    let message = format!("transmute from a pointer type (`{from}`) to a reference type (`{to}`)");
    let mut finding = Finding::new(TRANSMUTE_PTR_TO_REF, span, message);
    if !text.is_empty() && cx.is_sized(a) == cx.is_sized(b) {
        finding = finding.suggest("try", span, text, Applicability::Maybe);
    }
    cx.lint(e, finding);
    true
}

fn annotations(cx: &BodyCx<'_>, e: ExprId, f: ExprId, from: Type, to: Type) -> bool {
    if !cx.wants(MISSING_TRANSMUTE_ANNOTATIONS) {
        return false;
    }
    let ExprKind::Path(QPath::Resolved(_, path)) = cx.kind(f) else {
        return false;
    };
    let Some(last) = path.segments.last() else {
        return false;
    };
    let is_told = last.args.as_ref().is_some_and(|args| {
        args.args.iter().all(|arg| {
            !matches!(arg, GenericArg::Infer)
                && !matches!(arg, GenericArg::Type(ty) if matches!(ty.kind, TyKind::Infer))
        }) && !args.args.is_empty()
    });
    let nameless = |ty: Type| {
        let mut found = false;
        ty.walk(&mut |ty| {
            found |= matches!(
                ty.kind(),
                Kind::Closure(..) | Kind::Coroutine(..) | Kind::FnDef(..)
            )
        });
        found
    };
    if is_told
        || cx.span(e).from_expansion() && cx.span(e).ctxt != last.ident.span.ctxt
        || nameless(from)
        || nameless(to)
    {
        return false;
    }
    // The value of the whole function has its type said there.
    let mut at = e;
    while cx.role(at) == Role::Tail
        && cx
            .parent(at)
            .is_some_and(|p| matches!(cx.kind(p), ExprKind::Block(..)))
    {
        at = cx.parent(at).unwrap();
    }
    if at == cx.body.value || cx.let_of(at).is_some_and(|(_, ty)| ty.is_some()) {
        return false;
    }
    let span = Span {
        lo: last.ident.span.lo,
        ..path.span
    };
    let finding = Finding::new(
        MISSING_TRANSMUTE_ANNOTATIONS,
        span,
        "transmute used without annotations",
    );
    let text = format!("transmute::<{from}, {to}>");
    cx.lint(
        e,
        finding.suggest(
            "consider adding missing annotations",
            span,
            text,
            Applicability::Maybe,
        ),
    );
    true
}

fn ref_to_ref(cx: &BodyCx<'_>, e: ExprId, arg: ExprId, from: Type, to: Type) -> bool {
    let (&Kind::Ref(a, from_mut), &Kind::Ref(b, to_mut)) = (from.kind(), to.kind()) else {
        return false;
    };
    let span = cx.span(e);
    if matches!(a.kind(), Kind::Slice(ty) if *ty == Type::U8)
        && b == Type::STR
        && from_mut == to_mut
    {
        let suffix = if from_mut == Mutability::Mut {
            "_mut"
        } else {
            ""
        };
        let message = format!("transmute from a `{from}` to a `{to}`");
        let text = match cx.in_const(e) {
            true => format!(
                "{}::str::from_utf8_unchecked{suffix}({})",
                cx.std(),
                cx.text_in(arg, span)
            ),
            false => format!(
                "{}::str::from_utf8{suffix}({}).unwrap()",
                cx.std(),
                cx.text_in(arg, span)
            ),
        };
        cx.replace_maybe(TRANSMUTE_BYTES_TO_STR, e, &message, "consider using", text);
        return true;
    }
    if a != b && !cx.in_const(e) {
        let message = "transmute from a reference to a reference";
        if !cx.is_sized(a) || !cx.is_sized(b) {
            cx.lint(e, Finding::new(TRANSMUTE_PTR_TO_PTR, span, message));
            return true;
        }
        let text = cx.text_at(arg, Prec::Cast, span);
        let deref = if to_mut == Mutability::Mut {
            "&mut *"
        } else {
            "&*"
        };
        let text = format!(
            "{deref}({text} as {} as {})",
            Type::ptr(a, from_mut),
            Type::ptr(b, to_mut)
        );
        cx.replace_maybe(TRANSMUTE_PTR_TO_PTR, e, message, "try", text);
        return true;
    }
    false
}

fn ptr_to_ptr(cx: &BodyCx<'_>, e: ExprId, arg: ExprId, from: Type, to: Type) -> bool {
    let (&Kind::RawPtr(a, from_mut), &Kind::RawPtr(b, to_mut)) = (from.kind(), to.kind()) else {
        return false;
    };
    // Pointers with metadata may not be castable.
    if !cx.is_sized(b) && !cx.is_sized(a) && a != b {
        return false;
    }
    let span = cx.span(e);
    let text = match a == b && from_mut != to_mut {
        true => format!(
            "{}.cast_{}()",
            cx.text_at(arg, Prec::Postfix, span),
            if to_mut == Mutability::Mut {
                "mut"
            } else {
                "const"
            }
        ),
        false if from_mut == to_mut => {
            format!("{}.cast::<{b}>()", cx.text_at(arg, Prec::Postfix, span))
        }
        false => format!("{} as {to}", cx.text_at(arg, Prec::Cast, span)),
    };
    cx.replace_maybe(
        TRANSMUTE_PTR_TO_PTR,
        e,
        "transmute from a pointer to a pointer",
        "try",
        text,
    );
    true
}

fn int(cx: &BodyCx<'_>, e: ExprId, arg: ExprId, from: Type, to: Type) -> bool {
    let span = cx.span(e);
    if to == Type::BOOL && (from == Type::U8 || from == Type::new(Kind::Int(IntTy::I8))) {
        let text = format!("{} != 0", cx.text_at(arg, Prec::BitOr, span));
        let message = format!("transmute from a `{from}` to a `bool`");
        cx.replace_maybe(TRANSMUTE_INT_TO_BOOL, e, &message, "consider using", text);
        return true;
    }
    if from.is_integral()
        && let Kind::Adt(_, args) = to.kind()
        && cx.is(to, "NonZero")
        && args.as_slice().first().and_then(|arg| arg.as_ty()) == Some(from)
    {
        let name = match cx.msrv(1, 79) {
            true => "NonZero".to_owned(),
            false => match from.to_string() {
                name if name.starts_with('u') => format!("NonZeroU{}", &name[1..]),
                name => format!("NonZeroI{}", &name[1..]),
            },
        };
        let text = format!(
            "{}::num::{name}::new_unchecked({})",
            cx.std(),
            cx.text_in(arg, span)
        );
        let message = format!("transmute from a `{from}` to a `{name}<{from}>`");
        cx.replace_maybe(
            TRANSMUTE_INT_TO_NON_ZERO,
            e,
            &message,
            "consider using",
            text,
        );
        return true;
    }
    false
}

fn collection(cx: &BodyCx<'_>, e: ExprId, from: Type, to: Type) -> bool {
    let (Kind::Adt(a, from_args), Kind::Adt(b, to_args)) = (from.kind(), to.kind()) else {
        return false;
    };
    let is_collection = matches!(
        cx.std_ty(from),
        Some("BTreeMap" | "BTreeSet" | "BinaryHeap" | "HashMap" | "HashSet" | "Vec" | "VecDeque")
    );
    if a != b || !is_collection {
        return false;
    }
    let differ = from_args
        .as_slice()
        .iter()
        .zip(to_args.as_slice())
        .any(|(a, b)| {
            let (Some(a), Some(b)) = (a.as_ty(), b.as_ty()) else {
                return false;
            };
            matches!((cx.size_of(a), cx.size_of(b)), (Some(a), Some(b)) if a != b)
                || matches!((cx.align_of(a), cx.align_of(b)), (Some(a), Some(b)) if a != b)
        });
    if differ {
        let message =
            format!("transmute from `{from}` to `{to}` with mismatched layout of the elements");
        cx.lint(
            e,
            Finding::new(UNSOUND_COLLECTION_TRANSMUTE, cx.span(e), message),
        );
    }
    differ
}

/// `(x < 4).then_some(unsafe { transmute(x) })`
fn eager(cx: &BodyCx<'_>, e: ExprId, arg: ExprId, to: Type) -> bool {
    if !cx.wants(EAGER_TRANSMUTE) {
        return false;
    }
    let mut at = e;
    while let Some(parent) = cx.parent(at)
        && matches!(cx.kind(parent), ExprKind::Block(..))
    {
        at = parent;
    }
    let Some(call) = cx.parent(at) else {
        return false;
    };
    let Some(m) = cx.std_method(call, "bool::then_some") else {
        return false;
    };
    let mut place = arg;
    while let ExprKind::Field(inner, _) = cx.kind(place) {
        place = *inner;
    }
    if at == m.receiver || cx.local(place).is_none() || !compares(cx, m.receiver, arg) {
        return false;
    }
    // Every value of the integers is one of theirs.
    let has_all = !cx.ty(arg).is_integral() || !cx.has_niche(to);
    if has_all {
        return false;
    }
    let message = "this transmute is always evaluated eagerly, even if the condition is false";
    let start = cx.span(m.args[0]);
    let finding = Finding::new(EAGER_TRANSMUTE, cx.span(e), message).suggest_all(
        "consider using `bool::then` to only transmute if the condition holds",
        vec![
            (m.name_span, "then".to_owned()),
            (
                Span {
                    hi: start.lo,
                    ..start
                },
                "|| ".to_owned(),
            ),
        ],
        Applicability::Maybe,
    );
    cx.lint(e, finding);
    true
}

fn compares(cx: &BodyCx<'_>, e: ExprId, wanted: ExprId) -> bool {
    match cx.kind(e) {
        ExprKind::Binary(_, a, b) => compares(cx, *a, wanted) || compares(cx, *b, wanted),
        ExprKind::MethodCall {
            receiver,
            segment,
            args,
        } if segment.ident.as_str() == "contains" => {
            matches!(args.as_slice(), [arg] if cx.same(cx.peel_refs_of(*arg), wanted))
                && cx
                    .std_ty(cx.cx.peel_refs(cx.ty(*receiver)))
                    .is_some_and(|name| name.starts_with("Range"))
        }
        _ => cx.same(e, wanted),
    }
}

fn as_cast(cx: &BodyCx<'_>, e: ExprId, arg: ExprId, from: Type, to: Type) {
    let is_castable = match (from.kind(), to.kind()) {
        (Kind::RawPtr(a, _), Kind::RawPtr(b, _)) => cx.is_sized(*b) || a == b,
        (Kind::RawPtr(a, _), _) => cx.is_sized(*a) && is_ptr_size(to),
        (_, Kind::RawPtr(a, _)) if is_fn(from) => cx.is_sized(*a),
        _ => is_fn(from) && is_ptr_size(to),
    };
    if is_castable && !(cx.in_const(e) && is_ptr_size(to)) {
        let message = format!(
            "transmute from `{from}` to `{to}` which could be expressed as a pointer cast instead"
        );
        let text = format!("{} as {to}", cx.text_at(arg, Prec::Cast, cx.span(e)));
        cx.replace_maybe(
            TRANSMUTES_EXPRESSIBLE_AS_PTR_CASTS,
            e,
            &message,
            "try",
            text,
        );
    }
}
