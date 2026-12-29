//! Boxes, raw memory and swapping. After clippy's `swap`, `manual_take`, `replace_box`,
//! `unnecessary_box_pin`, `box_default`, `escape`, `size_of_ref`, `size_of_in_element_count`,
//! `swap_ptr_to_ref`, `from_raw_with_void_ptr`, `drop_forget_ref`, `let_underscore` and
//! `methods::{uninit_assumed_init, zst_offset, type_id_on_box, waker_clone_wake,
//! ptr_offset_with_cast, swap_with_temporary}`.

use crate::cx::{BodyCx, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{SpanExt, any};
use urc_hir::*;
use urc_ty::{Ty as Type, TyKind as Kind};

/// Whether any bits are a value of a type.
pub fn may_be_uninit(cx: &BodyCx<'_>, ty: Type) -> bool {
    match ty.kind() {
        Kind::Array(item, len) => len.try_to_usize() == Some(0) || may_be_uninit(cx, *item),
        Kind::Tuple(items) => items.as_slice().iter().all(|&ty| may_be_uninit(cx, ty)),
        Kind::Adt(def, _)
            if cx.is(ty, "MaybeUninit") || matches!(cx.hir.def_kind(*def), DefKind::Union) =>
        {
            true
        }
        // An enum with a single inhabited variant has no tag.
        Kind::Adt(def, args) => {
            let variants = &cx.tcx.adt_def(*def).variants;
            !variants.is_empty()
                && variants.iter().all(|variant| {
                    let mut fields = variant
                        .fields
                        .iter()
                        .map(|field| cx.normalize(field.ty.subst(*args)));
                    let is_enum = variants.len() > 1;
                    match is_enum {
                        // It may be the only one, so that there's no tag to be wrong.
                        true => fields.all(|field| {
                            field != ty && (is_empty(cx, field) || may_be_uninit(cx, field))
                        }),
                        false => fields.all(|field| field != ty && may_be_uninit(cx, field)),
                    }
                })
        }
        _ => false,
    }
}

fn is_empty(cx: &BodyCx<'_>, ty: Type) -> bool {
    matches!(ty.kind(), Kind::Never) || cx.is(ty, "Infallible")
}

pub fn method(cx: &BodyCx<'_>, e: ExprId) {
    let (Some(name), Some(m)) = (cx.std_call(e), cx.method(e)) else {
        return;
    };
    let span = cx.span(e);
    match name {
        "MaybeUninit::assume_init" if cx.std_call(m.receiver) == Some("MaybeUninit::uninit") => {
            let ty = cx.ty(e);
            if !may_be_uninit(cx, ty) && !ty.has_params() && !span.from_expansion() {
                let message = "this call for this type may be undefined behavior";
                cx.lint(e, Finding::new(UNINIT_ASSUMED_INIT, span, message));
            }
        }
        "raw::add"
        | "raw::sub"
        | "raw::offset"
        | "raw::wrapping_add"
        | "raw::wrapping_sub"
        | "raw::wrapping_offset" => {
            if let Kind::RawPtr(to, _) = cx.ty(m.receiver).kind()
                && !to.has_params()
                && cx.is_sized(*to)
                && cx.size_of(*to) == Some(0)
            {
                cx.lint(
                    e,
                    Finding::new(ZST_OFFSET, span, "offset calculation on zero-sized value"),
                );
            }
            let better = match m.name {
                "offset" => "add",
                "wrapping_offset" => "wrapping_add",
                _ => return,
            };
            let ExprKind::Cast(by, _) = cx.kind(m.args[0]) else {
                return;
            };
            if cx.ty(*by) != Type::USIZE || cx.span(*by).from_expansion() || span.from_expansion() {
                return;
            }
            let arg = cx.span(m.args[0]);
            let message = format!("use of `{}` with a `usize` casted to an `isize`", m.name);
            let edits = vec![
                (m.name_span, better.to_owned()),
                (arg.with_lo(cx.span(*by).hi), String::new()),
            ];
            let finding = Finding::new(PTR_OFFSET_WITH_CAST, span, message);
            cx.lint(
                e,
                finding.suggest_all(
                    format!("use `{better}` instead"),
                    edits,
                    Applicability::Exact,
                ),
            );
        }
        "Any::type_id" => {
            let ty = cx.ty(m.receiver);
            let Some(inner) = boxed(cx, ty) else { return };
            // The `Any` that's asked is the box's.
            if !matches!(inner.kind(), Kind::Dynamic(..))
                || cx.peel_refs(cx.ty_adjusted(m.receiver)) != ty
            {
                return;
            }
            let message = format!("calling `.type_id()` on `{}`", shown(ty));
            let finding = Finding::new(TYPE_ID_ON_BOX, span, message)
                .note("this returns the type id of the literal type `Box<_>` instead of the type id of the boxed value, which is most likely not what you want")
                .note("if this is intentional, use `TypeId::of::<Box<dyn Any>>()` instead, which makes it more clear");
            let text = format!("(*{})", cx.text_at(m.receiver, Prec::Prefix, span));
            let help = "consider dereferencing first";
            cx.lint(
                e,
                finding.suggest(help, cx.span(m.receiver), text, Applicability::Maybe),
            );
        }
        "Waker::wake" => {
            let Some(clone) = cx.std_method(m.receiver, "Clone::clone") else {
                return;
            };
            let text = format!(
                "{}.wake_by_ref()",
                cx.text_at(clone.receiver, Prec::Postfix, span)
            );
            cx.replace(
                WAKER_CLONE_WAKE,
                e,
                "cloning a `Waker` only to wake it",
                "replace with",
                text,
            );
        }
        "Pin::as_mut" => pinned(cx, m.receiver),
        _ => {}
    }
}

fn shown(ty: Type) -> String {
    // `alloc::boxed::Box<dyn core::any::Any>`
    let text = ty.to_string();
    let mut out = String::new();
    let mut word = String::new();
    for c in text.chars().chain(['\0']) {
        if c.is_alphanumeric() || matches!(c, '_' | ':') {
            word.push(c);
        } else {
            out.push_str(word.rsplit("::").next().unwrap_or_default());
            word.clear();
            if c != '\0' {
                out.push(c);
            }
        }
    }
    out
}

pub fn boxed(cx: &BodyCx<'_>, ty: Type) -> Option<Type> {
    match ty.kind() {
        Kind::Adt(_, args) if cx.is(ty, "Box") => Some(args.ty(0)),
        _ => None,
    }
}

/// `Box::pin(f).as_mut()`, `Box::pin(f).await`
pub fn pinned(cx: &BodyCx<'_>, e: ExprId) {
    let ExprKind::Call(_, args) = cx.kind(e) else {
        return;
    };
    if cx.std_call(e) != Some("Box::pin") || cx.span(e).from_expansion() || !cx.msrv(1, 68) {
        return;
    }
    let finding = Finding::new(
        UNNECESSARY_BOX_PIN,
        cx.span(e),
        "pinning a value with `Box::pin` when local pinning suffices",
    );
    let text = format!(
        "{}::pin::pin!({})",
        cx.std(),
        cx.text_in(args[0], cx.span(e))
    );
    cx.lint(
        e,
        finding.suggest(
            "use the `pin!` macro",
            cx.span(e),
            text,
            Applicability::Maybe,
        ),
    );
}

/// What a raw pointer in an argument is a box or counter of.
const COUNTS: [&str; 15] = [
    "copy_nonoverlapping",
    "copy",
    "copy_to",
    "copy_from",
    "copy_to_nonoverlapping",
    "copy_from_nonoverlapping",
    "write_bytes",
    "swap_nonoverlapping",
    "slice_from_raw_parts",
    "slice_from_raw_parts_mut",
    "from_raw_parts",
    "from_raw_parts_mut",
    "add",
    "sub",
    "offset",
];

/// `copy(from, to, size_of::<T>() * n)`
fn counts(cx: &BodyCx<'_>, e: ExprId, args: &[ExprId], receiver: Option<ExprId>) {
    let Some(name) = cx
        .std_call(e)
        .filter(|_| cx.wants(SIZE_OF_IN_ELEMENT_COUNT))
    else {
        return;
    };
    let (of, name) = name.split_once("::").unwrap_or_default();
    if !COUNTS.contains(&name)
        && !matches!(name, "wrapping_add" | "wrapping_sub" | "wrapping_offset")
        || !matches!(
            of,
            "ptr" | "intrinsics" | "raw" | "slice" | "mut_ptr" | "const_ptr"
        )
    {
        return;
    }
    let (Some(&count), Some(pointer)) = (args.last(), receiver.or(args.first().copied())) else {
        return;
    };
    let item = match cx.ty(pointer).kind() {
        Kind::RawPtr(to, _) | Kind::Ref(to, _) => *to,
        _ => return,
    };
    let mut found = None;
    fn look(cx: &BodyCx<'_>, e: ExprId, found: &mut Option<Type>) {
        match cx.kind(e) {
            ExprKind::Binary(BinOpKind::Mul, a, b) => {
                look(cx, *a, found);
                look(cx, *b, found);
            }
            ExprKind::Binary(BinOpKind::Div, a, _) => look(cx, *a, found),
            ExprKind::Cast(inner, _) => look(cx, *inner, found),
            ExprKind::Call(f, args) => {
                let ty = match cx.std_call(e) {
                    Some("mem::size_of") => cx.types.node_args.get(f).map(|args| args.ty(0)),
                    Some("mem::size_of_val") => match cx.ty(args[0]).kind() {
                        Kind::Ref(to, _) => Some(*to),
                        _ => None,
                    },
                    _ => None,
                };
                *found = found.or(ty);
            }
            _ => {}
        }
    }
    look(cx, count, &mut found);
    // Divided by it, it's a count again.
    let is_divided = any(
        cx.body,
        count,
        &mut |e| matches!(cx.kind(e), ExprKind::Binary(BinOpKind::Div, _, by) if any(cx.body, *by, &mut |e| matches!(cx.std_call(e), Some("mem::size_of" | "mem::size_of_val")))),
    );
    if found == Some(item) && !is_divided && item != Type::U8 {
        let message = format!("found a count of bytes instead of a count of elements of `{item}`");
        let help = "use a count of elements instead of a count of bytes, it already gets multiplied by the size of the type";
        cx.lint(
            e,
            Finding::new(SIZE_OF_IN_ELEMENT_COUNT, cx.span(count), message).help(help),
        );
    }
}

pub fn method_counts(cx: &BodyCx<'_>, e: ExprId, receiver: ExprId, args: &[ExprId]) {
    if matches!(cx.ty(receiver).kind(), Kind::RawPtr(..)) {
        counts(cx, e, args, Some(receiver));
    }
}

pub fn call(cx: &BodyCx<'_>, e: ExprId, f: ExprId, args: &[ExprId]) {
    counts(cx, e, args, None);
    let span = cx.span(e);
    match (cx.std_call(e), args) {
        (Some("mem::size_of_val"), &[of]) => {
            // `size_of_val(&&x)`
            if let Kind::Ref(to, _) = cx.ty_adjusted(of).kind()
                && matches!(to.kind(), Kind::Ref(..))
                && matches!(cx.ty(of).kind(), Kind::Ref(to, _) if matches!(to.kind(), Kind::Ref(..)))
            {
                let finding = Finding::new(
                    SIZE_OF_REF,
                    span,
                    "argument to `size_of_val()` is a reference to a reference",
                );
                let help = "dereference the argument to `size_of_val()` to get the size of the value instead of the size of the reference-type";
                cx.lint(e, finding.help(help));
            }
        }
        (Some("mem::swap"), &[a, b]) => {
            swap_pointers(cx, e, a, b);
            swap_temporaries(cx, e, a, b);
        }
        (
            Some(name @ ("Box::from_raw" | "Rc::from_raw" | "Arc::from_raw" | "Weak::from_raw")),
            &[pointer],
        ) => {
            if let Kind::RawPtr(to, _) = cx.ty(pointer).kind()
                && cx.is(*to, "c_void")
            {
                let of = name.split("::").next().unwrap_or_default();
                let finding = Finding::new(
                    FROM_RAW_WITH_VOID_PTR,
                    span,
                    format!("creating a `{of}` from a void raw pointer"),
                );
                cx.lint(
                    e,
                    finding
                        .also(cx.span(pointer), "")
                        .help("cast this to a pointer of the appropriate type"),
                );
            }
        }
        (Some(name @ ("mem::drop" | "mem::forget")), &[value]) => {
            let ty = cx.ty(value);
            if matches!(ty.kind(), Kind::Ref(..))
                || cx.is_copy(ty)
                || ty.has_params()
                || cx.needs_drop(ty)
                || matches!(ty.kind(), Kind::Coroutine(..))
                || span.from_expansion()
            {
                return;
            }
            // Ends an arm or says that a `must_use` isn't needed.
            let is_arm = cx.role(e) == crate::tree::Role::Arm
                || cx.is_must_use(ty)
                || matches!(ty.kind(), Kind::Never);
            let is_used_call = cx
                .callee(value)
                .is_some_and(|def| cx.hir.get_item(def).is_some_and(|item| item.attrs.must_use));
            let (lint, message) = match name {
                "mem::drop" => (
                    DROP_NON_DROP,
                    "call to `std::mem::drop` with a value that does not implement `Drop`. Dropping such a type only extends its contained lifetimes",
                ),
                _ => (
                    FORGET_NON_DROP,
                    "call to `std::mem::forget` with a value that does not implement `Drop`. Forgetting such a type is the same as dropping it",
                ),
            };
            if name == "mem::drop" && (is_arm || is_used_call) {
                return;
            }
            let finding = Finding::new(lint, span, message);
            cx.lint(
                e,
                finding.note_at(cx.span(value), format!("argument has type `{ty}`")),
            );
        }
        (Some("Box::new"), &[value]) => default(cx, e, f, value),
        _ => {}
    }
}

/// `swap(&mut *pointer, …)`
fn swap_pointers(cx: &BodyCx<'_>, e: ExprId, a: ExprId, b: ExprId) {
    let from_raw = |e: ExprId| match cx.kind(e) {
        ExprKind::AddrOf(BorrowKind::Ref, Mutability::Mut, place) => match cx.kind(*place) {
            ExprKind::Unary(UnOp::Deref, inner)
                if matches!(cx.ty(*inner).kind(), Kind::RawPtr(..)) =>
            {
                Some(*inner)
            }
            _ => None,
        },
        _ => None,
    };
    let (x, y) = (from_raw(a), from_raw(b));
    if x.is_none() && y.is_none() {
        return;
    }
    let message = "call to `core::mem::swap` with a parameter derived from a raw pointer";
    let mut finding = Finding::new(SWAP_PTR_TO_REF, cx.span(e), message);
    if let (Some(x), Some(y)) = (x, y)
        && !cx.span(e).from_expansion()
    {
        let text = format!(
            "{}::ptr::swap({}, {})",
            cx.std(),
            cx.text_in(x, cx.span(e)),
            cx.text_in(y, cx.span(e))
        );
        finding = finding.suggest("use ptr::swap", cx.span(e), text, Applicability::Exact);
    }
    cx.lint(e, finding);
}

fn swap_temporaries(cx: &BodyCx<'_>, e: ExprId, a: ExprId, b: ExprId) {
    if cx.span(e).from_expansion() {
        return;
    }
    let temporary = |e: ExprId| match cx.kind(e) {
        ExprKind::AddrOf(BorrowKind::Ref, Mutability::Mut, value) => {
            let value = *value;
            // Through what a guard points to, it isn't one.
            if matches!(cx.ty_adjusted(e).kind(), Kind::Ref(to, _) if *to != cx.ty(value)) {
                return None;
            }
            let is_call = matches!(
                cx.kind(value),
                ExprKind::Call(..) | ExprKind::MethodCall { .. }
            ) || super::vectors::vec(cx, value).is_some();
            is_call.then_some(value)
        }
        _ => None,
    };
    let (temporary, other) = match (temporary(a), temporary(b)) {
        (Some(_), Some(_)) => {
            let finding = Finding::new(
                SWAP_WITH_TEMPORARY,
                cx.span(e),
                "swapping temporary values has no effect",
            );
            return cx.lint(e, finding);
        }
        (Some(temporary), None) => (temporary, b),
        (None, Some(temporary)) => (temporary, a),
        _ => return,
    };
    let finding = Finding::new(
        SWAP_WITH_TEMPORARY,
        cx.span(e),
        "swapping with a temporary value is inefficient",
    );
    let place = match cx.kind(other) {
        ExprKind::AddrOf(_, _, place) => cx.text_in(*place, cx.span(e)).to_owned(),
        _ => format!("*{}", cx.text_at(other, Prec::Prefix, cx.span(e))),
    };
    let is_unused = matches!(cx.role(e), crate::tree::Role::Stmt { semi: true });
    let finding = match is_unused {
        true => {
            let text = format!("{place} = {}", cx.text_in(temporary, cx.span(e)));
            finding.suggest(
                "use assignment instead",
                cx.span(e),
                text,
                Applicability::Maybe,
            )
        }
        false => finding,
    };
    cx.lint(e, finding);
}

/// `Box::new(T::default())`
fn default(cx: &BodyCx<'_>, e: ExprId, f: ExprId, value: ExprId) {
    if !cx.wants(BOX_DEFAULT) || cx.span(e).from_expansion() {
        return;
    }
    let ty = cx.ty(value);
    let is_macro = super::vectors::vec(cx, value)
        .is_some_and(|(items, _)| matches!(items, super::vectors::Items::List([])));
    if !matches!(cx.kind(value), ExprKind::Call(..)) && !is_macro {
        return;
    }
    let is_default = cx.std_call(value) == Some("Default::default")
        || super::methods::option::is_default(cx, value)
        || is_macro
        || cx.std_call(value) == Some("From::from")
            && matches!(cx.kind(value), ExprKind::Call(_, args) if matches!(cx.kind(args[0]), ExprKind::Array(items) if items.is_empty()));
    let ExprKind::Path(QPath::TypeRelative(..)) = cx.kind(f) else {
        return;
    };
    if !is_default || !cx.implements(ty, "Default") || cx.span(value).from_expansion() && !is_macro
    {
        return;
    }
    // `Box<dyn Trait>` has none.
    if cx.ty_adjusted(e) != cx.ty(e) {
        return;
    }
    let is_plain = cx.std_call(value) == Some("Default::default")
        && matches!(cx.kind(value), ExprKind::Call(f, _) if matches!(cx.kind(*f), ExprKind::Path(QPath::Resolved(None, _))));
    // Whether the type is known without the value.
    let is_known = match cx.let_of(e) {
        Some((_, ty)) => ty.is_some_and(|ty| {
            !cx.snippet(ty.span)
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .any(|word| word == "_")
        }),
        None => is_declared_argument(cx, e),
    };
    if is_plain || is_known {
        cx.replace(
            BOX_DEFAULT,
            e,
            "`Box::new(_)` of default value",
            "try",
            "Box::default()".to_owned(),
        );
    }
}

/// Whether the function that gets it says what it is, without type parameters of its own.
fn is_declared_argument(cx: &BodyCx<'_>, e: ExprId) -> bool {
    let Some(parent) = cx.parent(e) else {
        return false;
    };
    let ExprKind::Call(_, args) = cx.kind(parent) else {
        return false;
    };
    let Some(index) = args.iter().position(|&arg| arg == e) else {
        return false;
    };
    let Some(def) = cx.callee(parent).filter(|&def| {
        cx.hir.def_kind(def) == DefKind::Fn || cx.hir.def_kind(def) == DefKind::AssocFn
    }) else {
        return false;
    };
    let sig = cx.tcx.fn_sig(def);
    sig.inputs()
        .get(index)
        .is_some_and(|&input| !input.has_params() && input == cx.ty_adjusted(e))
}

/// `b = Box::new(5);`
pub fn assign(cx: &BodyCx<'_>, e: ExprId, place: ExprId, value: ExprId) {
    if !cx.wants(REPLACE_BOX)
        || cx.span(place).from_expansion()
        || cx.span(value).from_expansion()
        || cx.is_made_up(e)
    {
        return;
    }
    let Some(inner) = boxed(cx, cx.ty(place)) else {
        return;
    };
    // `m!(b) = …`
    if cx
        .snippet(cx.span(e))
        .split('=')
        .next()
        .is_some_and(|place| place.contains('!'))
    {
        return;
    }
    let mut root = place;
    while let ExprKind::Field(of, _) = cx.kind(root) {
        root = *of;
    }
    if let Some(local) = cx.local(root) {
        let is_set = cx
            .let_with(cx.body.local(local).pat)
            .is_none_or(|(init, _)| init.is_some());
        if cx.is_moved(local) || !is_set {
            return;
        }
    }
    let span = cx.span(e);
    let target = match cx.kind(place) {
        ExprKind::Unary(UnOp::Deref, inner) => {
            format!("**{}", cx.text_at(*inner, Prec::Prefix, span))
        }
        _ => format!("*{}", cx.text_at(place, Prec::Prefix, span)),
    };
    if matches!(cx.std_call(value), Some("Default::default")) && cx.implements(inner, "Default") {
        let finding = Finding::new(REPLACE_BOX, span, "creating a new box with default content")
            .note("this creates a needless allocation");
        let text = format!("{target} = Default::default()");
        cx.lint(
            e,
            finding.suggest(
                "replace existing content with default instead",
                span,
                text,
                Applicability::Exact,
            ),
        );
    } else if cx.std_call(value) == Some("Box::new")
        && let ExprKind::Call(_, args) = cx.kind(value)
        && cx.is_sized(inner)
        && cx.ty(args[0]) == inner
    {
        let finding = Finding::new(REPLACE_BOX, span, "creating a new box")
            .note("this creates a needless allocation");
        let text = format!("{target} = {}", cx.text_in(args[0], span));
        cx.lint(
            e,
            finding.suggest(
                "replace existing content with inner value instead",
                span,
                text,
                Applicability::Exact,
            ),
        );
    }
}

/// `if x { x = false; true } else { false }`
pub fn take(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId, els: Option<ExprId>) {
    let (ExprKind::Path(_), ExprKind::Block(block, None), Some(els)) =
        (cx.kind(cond), cx.kind(then), els)
    else {
        return;
    };
    let ([stmt], Some(tail)) = (block.stmts.as_slice(), block.tail) else {
        return;
    };
    let StmtKind::Expr(assign) = stmt.kind else {
        return;
    };
    let ExprKind::Assign(place, value) = cx.kind(assign) else {
        return;
    };
    let (Some(first), Some(second)) = (cx.bool_lit(tail), cx.bool_lit(cx.peel_blocks(els))) else {
        return;
    };
    if cx.bool_lit(*value) == Some(false)
        && cx.same(*place, cond)
        && first != second
        && cx.msrv(1, 40)
        && !cx.span(e).from_expansion()
    {
        let not = if first { "" } else { "!" };
        let text = format!("{not}{}::mem::take(&mut {})", cx.std(), cx.text(cond));
        cx.replace(
            MANUAL_TAKE,
            e,
            "manual implementation of `mem::take`",
            "use",
            text,
        );
    }
}

fn assigned(cx: &BodyCx<'_>, stmt: &Stmt) -> Option<(ExprId, ExprId)> {
    match stmt.kind {
        StmtKind::Expr(e) => match cx.kind(e) {
            ExprKind::Assign(a, b) => Some((*a, *b)),
            _ => None,
        },
        _ => None,
    }
}

pub fn block(cx: &BodyCx<'_>, block: &Block) {
    for stmts in block.stmts.windows(3) {
        let [first, second, third] = stmts else {
            continue;
        };
        manual_swap(cx, first, second, third);
        xor_swap(cx, first, second, third);
    }
    for stmts in block.stmts.windows(2) {
        let [first, second] = stmts else { continue };
        almost_swapped(cx, first, second);
    }
}

fn is_place(cx: &BodyCx<'_>, e: ExprId) -> bool {
    match cx.kind(e) {
        ExprKind::Path(_) => cx.path_res(e).is_some(),
        ExprKind::Field(of, _) | ExprKind::Unary(UnOp::Deref, of) => is_place(cx, *of),
        ExprKind::Index(of, at, _) => is_place(cx, *of) && cx.is_pure(*at),
        _ => false,
    }
}

/// `let t = a; a = b; b = t;`
fn manual_swap(cx: &BodyCx<'_>, first: &Stmt, second: &Stmt, third: &Stmt) {
    let StmtKind::Let {
        pat,
        init: Some(init),
        els: None,
        ..
    } = first.kind
    else {
        return;
    };
    let (Some(temporary), Some((a, b)), Some((c, d))) =
        (cx.pat_local(pat), assigned(cx, second), assigned(cx, third))
    else {
        return;
    };
    if cx.local(d) != Some(temporary)
        || !cx.same(init, a)
        || !cx.same(b, c)
        || !is_place(cx, a)
        || !is_place(cx, b)
    {
        return;
    }
    if cx.uses(a, temporary) || cx.uses(b, temporary) || cx.ty(a) != cx.ty(b) {
        return;
    }
    swapped(cx, first.span.to(third.span), a, b, second);
}

/// `a ^= b; b ^= a; a ^= b;`
fn xor_swap(cx: &BodyCx<'_>, first: &Stmt, second: &Stmt, third: &Stmt) {
    let xor = |stmt: &Stmt| match stmt.kind {
        StmtKind::Expr(e) => match cx.kind(e) {
            ExprKind::AssignOp(BinOpKind::BitXor, a, b) => Some((*a, *b)),
            _ => None,
        },
        _ => None,
    };
    let (Some((a, b)), Some((c, d)), Some((x, y))) = (xor(first), xor(second), xor(third)) else {
        return;
    };
    if cx.same(a, d)
        && cx.same(b, c)
        && cx.same(a, x)
        && cx.same(b, y)
        && is_place(cx, a)
        && is_place(cx, b)
        && cx.ty(a).is_integral()
    {
        swapped(cx, first.span.to(third.span), a, b, first);
    }
}

fn swapped(cx: &BodyCx<'_>, span: urc_span::Span, a: ExprId, b: ExprId, at: &Stmt) {
    let StmtKind::Expr(at) = at.kind else { return };
    if span.from_expansion() || !cx.wants(MANUAL_SWAP) {
        return;
    }
    if cx.in_const(at) && !cx.msrv(1, 85) {
        return;
    }
    // Elements of one slice can't be borrowed together.
    if let (ExprKind::Index(x, i, _), ExprKind::Index(y, j, _)) = (cx.kind(a), cx.kind(b)) {
        let ty = cx.peel_refs(cx.ty(*x));
        let is_slice = matches!(ty.kind(), Kind::Slice(_) | Kind::Array(..))
            || cx.is(ty, "Vec")
            || cx.is(ty, "VecDeque");
        if cx.same(*x, *y) {
            if is_slice {
                let slice = cx.text(*x);
                let text = format!("{slice}.swap({}, {});", cx.text(*i), cx.text(*j));
                let finding = Finding::new(
                    MANUAL_SWAP,
                    span,
                    format!("this looks like you are swapping elements of `{slice}` manually"),
                );
                cx.lint(at, finding.suggest("try", span, text, Applicability::Exact));
            }
            return;
        }
    }
    let (first, second) = (cx.text(a), cx.text(b));
    let std = cx.std();
    let borrow = |e: ExprId| match cx.kind(e) {
        ExprKind::Unary(UnOp::Deref, inner) if matches!(cx.ty(*inner).kind(), Kind::Ref(..)) => {
            cx.text(*inner).to_owned()
        }
        _ => format!("&mut {}", cx.text(e)),
    };
    let text = format!("{std}::mem::swap({}, {});", borrow(a), borrow(b));
    let finding = Finding::new(
        MANUAL_SWAP,
        span,
        format!("this looks like you are swapping `{first}` and `{second}` manually"),
    );
    let finding = finding.suggest("try", span, text, Applicability::Maybe);
    cx.lint(
        at,
        finding.note(format!("or maybe you should use `{std}::mem::replace`?")),
    );
}

/// `a = b; b = a;`
fn almost_swapped(cx: &BodyCx<'_>, first: &Stmt, second: &Stmt) {
    // `let a = b; b = a;`
    let (a, b) = match &first.kind {
        StmtKind::Let {
            pat,
            init: Some(init),
            els: None,
            ..
        } => {
            let Some(local) = cx.pat_local(*pat) else {
                return;
            };
            let Some((c, d)) = assigned(cx, second) else {
                return;
            };
            if cx.local(d) == Some(local)
                && cx.same(c, *init)
                && is_place(cx, c)
                && !cx.is_adjusted(d)
            {
                report_almost(
                    cx,
                    first,
                    second,
                    cx.body.local(local).name.as_str(),
                    cx.text(c),
                    d,
                );
            }
            return;
        }
        _ => match assigned(cx, first) {
            Some(both) => both,
            None => return,
        },
    };
    let Some((c, d)) = assigned(cx, second) else {
        return;
    };
    if cx.same(a, d)
        && cx.same(b, c)
        && is_place(cx, a)
        && is_place(cx, b)
        && !cx.same(a, b)
        && !cx.is_made_up(a)
    {
        report_almost(cx, first, second, cx.text(a), cx.text(b), a);
    }
}

fn report_almost(cx: &BodyCx<'_>, first: &Stmt, second: &Stmt, x: &str, y: &str, at: ExprId) {
    let span = first.span.to(second.span);
    if span.from_expansion() {
        return;
    }
    let std = cx.std();
    let finding = Finding::new(
        ALMOST_SWAPPED,
        span,
        format!("this looks like you are trying to swap `{x}` and `{y}`"),
    );
    let text = format!("{std}::mem::swap(&mut {x}, &mut {y})");
    let finding = finding.suggest("try", span, text, Applicability::Maybe);
    cx.lint(
        at,
        finding.note(format!("or maybe you should use `{std}::mem::replace`?")),
    );
}

/// `let _ = future;`, `let _ = mutex.lock();`
pub fn ignored(cx: &BodyCx<'_>, stmt: &Stmt) {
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
    if !matches!(cx.pat(*pat), PatKind::Wild) || stmt.span.from_expansion() {
        return;
    }
    let of = cx.ty(*init);
    let mut guard = false;
    walk(of, &mut |ty| {
        if let Kind::Adt(def, _) = ty.kind() {
            let name = cx.hir.name(*def).as_str();
            guard |= matches!(name, "MutexGuard" | "RwLockReadGuard" | "RwLockWriteGuard")
                && cx.std_name(*def).is_none();
        }
    });
    if guard {
        let finding = Finding::new(
            LET_UNDERSCORE_LOCK,
            stmt.span,
            "non-binding `let` on a synchronization lock",
        );
        let help = "consider using an underscore-prefixed named binding or dropping explicitly with `std::mem::drop`";
        cx.lint(*init, finding.help(help));
    } else if ty.is_none() && cx.implements(of, "Future") {
        let finding = Finding::new(
            LET_UNDERSCORE_FUTURE,
            stmt.span,
            "non-binding `let` on a future",
        );
        cx.lint(
            *init,
            finding
                .help("consider awaiting the future or dropping explicitly with `std::mem::drop`"),
        );
    } else if ty.is_none() {
        let is_must_use = cx
            .callee(*init)
            .is_some_and(|def| cx.hir.get_item(def).is_some_and(|item| item.attrs.must_use));
        let what = match (is_must_use, cx.is_must_use(of)) {
            (true, _) => Some((
                "non-binding `let` on a result of a `#[must_use]` function",
                "consider explicitly using function result",
            )),
            (_, true) => Some((
                "non-binding `let` on an expression with `#[must_use]` type",
                "consider explicitly using expression value",
            )),
            _ => None,
        };
        if let Some((message, help)) = what {
            cx.lint(
                *init,
                Finding::new(LET_UNDERSCORE_MUST_USE, stmt.span, message).help(help),
            );
        }
    }
    let is_nameable = {
        let mut nameable = true;
        walk(of, &mut |ty| {
            nameable &= !matches!(
                ty.kind(),
                Kind::Alias(..)
                    | Kind::Closure(..)
                    | Kind::Coroutine(..)
                    | Kind::FnDef(..)
                    | Kind::Error
            );
        });
        nameable
    };
    // `_ = x` has no `let`.
    if ty.is_none() && is_nameable && cx.snippet(stmt.span).starts_with("let") {
        let finding = Finding::new(
            LET_UNDERSCORE_UNTYPED,
            stmt.span,
            "non-binding `let` without a type annotation",
        );
        cx.lint(*init, finding.help("consider adding a type annotation"));
    }
}

fn walk(ty: Type, f: &mut dyn FnMut(Type)) {
    f(ty);
    if let Kind::Adt(_, args) = ty.kind() {
        args.walk_tys(f);
    }
}

/// `fn f(x: Box<u32>)`, of which only what's in it is used
pub fn parameters(cx: &BodyCx<'_>) {
    if cx.body.kind != BodyKind::Fn || !cx.wants(BOXED_LOCAL) {
        return;
    }
    let owner = cx.body.owner;
    if let Some(item) = cx
        .hir
        .parent(owner)
        .and_then(|parent| cx.hir.get_item(parent))
    {
        let in_trait = matches!(&item.kind, ItemKind::Impl(i) if i.of_trait.is_some());
        if in_trait {
            return;
        }
    }
    if matches!(cx.hir.get_item(owner).map(|item| &item.kind), Some(ItemKind::Fn(f)) if f.sig.abi != Abi::Rust)
    {
        return;
    }
    for &param in &cx.body.params {
        let Some(local) = cx.pat_local(param) else {
            continue;
        };
        let Some(inner) = boxed(cx, cx.types.local_tys[local.index()]) else {
            continue;
        };
        let is_small = cx
            .size_of(inner)
            .is_some_and(|size| size <= cx.inputs.conf.too_large_for_stack);
        let is_fat = !cx.is_sized(inner) || matches!(inner.kind(), Kind::Array(..));
        let name = cx.body.local(local).name;
        if !is_small || is_fat || name.as_str() == "self" {
            continue;
        }
        let mut stays = true;
        for u in (0..cx.body.exprs.len() as u32)
            .map(ExprId)
            .filter(|&u| cx.local(u) == Some(local))
        {
            let is_deref = matches!(
                cx.parent(u).map(|p| cx.kind(p)),
                Some(ExprKind::Unary(UnOp::Deref, _) | ExprKind::Field(..))
            );
            // Through the box, not at it.
            let steps = cx.types.adjustments.get(&u).into_iter().flatten();
            let derefs = steps
                .into_iter()
                .filter(|step| matches!(step.kind, urc_ty::typeck::Adjust::Deref(_)))
                .count();
            let is_moved = matches!(cx.parent(u).map(|p| cx.kind(p)), Some(ExprKind::Closure(_)));
            stays &= (is_deref || derefs > 0) && !is_moved && !cx.in_closure(u);
        }
        if stays {
            cx.lint_pat(
                param,
                Finding::new(
                    BOXED_LOCAL,
                    cx.pat_span(param),
                    "local variable doesn't need to be boxed here",
                ),
            );
        }
    }
}
