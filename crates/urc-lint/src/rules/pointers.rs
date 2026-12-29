//! Pointers and references that go wrong. Several of rustc's lints.

use crate::cx::BodyCx;
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::Role;
use urc_hir::*;
use urc_ty::typeck::Adjust;
use urc_ty::{Ty as Type, TyKind as Kind};

/// The place that fields are taken of.
fn root(cx: &BodyCx<'_>, mut e: ExprId, through_index: bool) -> ExprId {
    loop {
        match *cx.kind(e) {
            ExprKind::Field(base, _) if !is_behind(cx, base) => e = base,
            ExprKind::Index(base, ..)
                if through_index
                    && !cx.types.overloaded.contains_key(&e)
                    && !is_behind(cx, base) =>
            {
                e = base
            }
            _ => return e,
        }
    }
}

/// Whether a pointer is followed to get to what's used.
fn is_behind(cx: &BodyCx<'_>, e: ExprId) -> bool {
    (cx.types.adjustments.get(&e)).is_some_and(|steps| {
        steps
            .iter()
            .any(|step| matches!(step.kind, Adjust::Deref(_)))
    })
}

fn mutable_static(cx: &BodyCx<'_>, e: ExprId) -> bool {
    let Some(def) = cx.path_def(root(cx, e, false)) else {
        return false;
    };
    matches!(
        cx.hir.get_item(def).map(|item| &item.kind),
        Some(ItemKind::Static { mutable: true, .. })
    )
}

fn borrowed_static(cx: &BodyCx<'_>, e: ExprId, is_mut: bool) {
    let (what, message) = match is_mut {
        true => ("mutable", "creating a mutable reference to mutable static"),
        false => ("shared", "creating a shared reference to mutable static"),
    };
    let finding = Finding::new(STATIC_MUT_REFS, cx.span(e), message)
        .label(format!("{what} reference to mutable static"));
    cx.lint(e, finding);
}

/// `&place`
pub fn borrow(cx: &BodyCx<'_>, e: ExprId, mutability: Mutability, place: ExprId) {
    if cx.wants(STATIC_MUT_REFS) && mutable_static(cx, place) {
        borrowed_static(cx, e, mutability == Mutability::Mut);
    }
    if mutability == Mutability::Mut
        && let ExprKind::Unary(UnOp::Deref, pointer) = cx.kind(place)
    {
        cast_reference(
            cx,
            e,
            *pointer,
            "casting `&T` to `&mut T` is undefined behavior, even if the reference is unused, consider instead using an `UnsafeCell`",
        );
    }
}

/// A receiver that's borrowed by itself, and a `let ref`.
pub fn adjusted(cx: &BodyCx<'_>, e: ExprId) {
    if !cx.wants(STATIC_MUT_REFS) || !matches!(cx.kind(e), ExprKind::Path(_) | ExprKind::Field(..))
    {
        return;
    }
    let Some(steps) = cx.types.adjustments.get(&e) else {
        return;
    };
    if cx.role(e) == Role::Receiver
        && let Some(Adjust::Borrow(mutability)) = steps.first().map(|step| step.kind)
        && mutable_static(cx, e)
    {
        borrowed_static(cx, e, mutability == Mutability::Mut);
    }
}

pub fn let_ref(cx: &BodyCx<'_>, stmt: &Stmt) {
    if let StmtKind::Let {
        pat,
        init: Some(init),
        ..
    } = &stmt.kind
        && cx.wants(STATIC_MUT_REFS)
        && let PatKind::Binding {
            mode: BindingMode::Ref { mutable },
            ..
        } = cx.pat(*pat)
        && mutable_static(cx, *init)
    {
        borrowed_static(cx, *init, *mutable);
    }
}

pub fn assign(cx: &BodyCx<'_>, e: ExprId, to: ExprId) {
    if let ExprKind::Unary(UnOp::Deref, pointer) = cx.kind(root(cx, to, true)) {
        cast_reference(
            cx,
            e,
            *pointer,
            "assigning to `&T` is undefined behavior, consider using an `UnsafeCell`",
        );
    }
    if cx.wants(CONST_ITEM_MUTATION) && root(cx, to, true) != to {
        constant(cx, e, to, "attempting to modify a `const` item");
    }
}

/// `*(&x as *const T as *mut T) = …`
fn cast_reference(cx: &BodyCx<'_>, e: ExprId, pointer: ExprId, message: &str) {
    if !cx.wants(INVALID_REFERENCE_CASTING)
        || !matches!(cx.ty(pointer).kind(), Kind::RawPtr(_, Mutability::Mut))
    {
        return;
    }
    let Some(origin) = origin(cx, pointer) else {
        return;
    };
    let Kind::Ref(inner, Mutability::Not) = *cx.ty(origin).kind() else {
        return;
    };
    // What a cell is in may change.
    if cx.is_freeze(inner) && !inner.has_params() {
        cx.lint(
            e,
            Finding::new(INVALID_REFERENCE_CASTING, cx.span(e), message),
        );
    }
}

/// What's cast to a pointer, if it changes from immutable to mutable on the way.
fn origin(cx: &BodyCx<'_>, mut e: ExprId) -> Option<ExprId> {
    let mut is_cast = false;
    loop {
        e = cx.peel_blocks(e);
        let next = match cx.kind(e) {
            ExprKind::Cast(inner, _) => *inner,
            ExprKind::MethodCall { receiver, .. }
                if matches!(
                    cx.std_call(e),
                    Some("raw::cast" | "raw::cast_mut" | "raw::cast_const")
                ) =>
            {
                *receiver
            }
            ExprKind::Call(_, args)
                if matches!(
                    cx.std_call(e),
                    Some("ptr::from_ref" | "intrinsics::transmute" | "mem::transmute")
                ) && args.len() == 1 =>
            {
                args[0]
            }
            ExprKind::Path(_) => {
                let init = cx.initializer(e);
                if init == e {
                    return is_cast.then_some(e);
                }
                init
            }
            _ => return is_cast.then_some(e),
        };
        is_cast |= !matches!(cx.kind(e), ExprKind::Path(_));
        // A type with an `as_ptr` of its own knows what it does.
        if !matches!(cx.ty(next).kind(), Kind::RawPtr(..) | Kind::Ref(..)) {
            return None;
        }
        if matches!(cx.ty(next).kind(), Kind::Ref(..)) {
            // A pointer is followed: what's in it may be anything.
            if let ExprKind::AddrOf(_, _, place) = cx.kind(next)
                && let ExprKind::Unary(UnOp::Deref, _) = cx.kind(root(cx, *place, true))
            {
                return None;
            }
            return Some(next);
        }
        e = next;
    }
}

pub fn method(cx: &BodyCx<'_>, e: ExprId) {
    let Some(m) = cx.method(e) else { return };
    if m.name == "is_null"
        && cx.wants(USELESS_PTR_NULL_CHECKS)
        && cx.std_call(e) == Some("raw::is_null")
        && let Some((kind, from)) = never_null(cx, m.receiver)
    {
        report_never_null(cx, e, kind, from);
    }
    if matches!(m.name, "as_ptr" | "as_mut_ptr" | "get" | "cast") {
        temporary(cx, e, m.receiver);
    }
    if matches!(
        m.name,
        "eq" | "ne" | "cmp" | "partial_cmp" | "lt" | "le" | "gt" | "ge"
    ) && matches!(cx.ty(m.receiver).kind(), Kind::RawPtr(..))
        && is_wide(cx, cx.ty(m.receiver))
        && cx.std_call(e).is_some()
    {
        wide(cx, e);
    }
    if cx.wants(CONST_ITEM_MUTATION)
        && let Some(steps) = cx.types.adjustments.get(&m.receiver)
        && let [step] = steps.as_slice()
        && step.kind == Adjust::Borrow(Mutability::Mut)
    {
        constant(
            cx,
            e,
            m.receiver,
            "taking a mutable reference to a `const` item",
        );
    }
    if cx.wants(CONST_ITEM_INTERIOR_MUTATIONS)
        && let Some(def) = cx.callee(e)
        && let Some(item) = cx.hir.get_item(def)
        && item
            .attrs
            .rustc
            .iter()
            .any(|name| name.as_str() == "rustc_should_not_be_called_on_const_items")
        && is_constant(cx, m.receiver)
        && !is_behind(cx, m.receiver)
    {
        let message = format!(
            "mutation of an interior mutable `const` item with call to `{}`",
            m.name
        );
        cx.lint(
            e,
            Finding::new(CONST_ITEM_INTERIOR_MUTATIONS, cx.span(e), message),
        );
    }
}

fn is_constant(cx: &BodyCx<'_>, e: ExprId) -> bool {
    let is_const = |def| matches!(cx.hir.def_kind(def), DefKind::Const);
    cx.path_def(e).is_some_and(is_const)
}

fn constant(cx: &BodyCx<'_>, e: ExprId, place: ExprId, message: &str) {
    let base = root(cx, place, true);
    // A guard's destructor may have use for it.
    if is_constant(cx, base)
        && !cx.needs_drop_itself(cx.ty(base))
        && !matches!(cx.ty(base).kind(), Kind::Ref(..))
    {
        let note = "each usage of a `const` item creates a new temporary";
        cx.lint(
            e,
            Finding::new(CONST_ITEM_MUTATION, cx.span(e), message).note(note),
        );
    }
}

/// What's cast to a pointer, if that can't be null: a reference or a function.
fn never_null(cx: &BodyCx<'_>, mut e: ExprId) -> Option<(&'static str, ExprId)> {
    loop {
        let next = match cx.kind(e) {
            ExprKind::Cast(inner, _) => *inner,
            ExprKind::MethodCall { receiver, .. }
                if matches!(
                    cx.std_call(e),
                    Some("raw::cast" | "raw::cast_mut" | "raw::cast_const")
                ) =>
            {
                *receiver
            }
            ExprKind::Call(_, args)
                if matches!(cx.std_call(e), Some("ptr::from_ref" | "ptr::from_mut")) =>
            {
                args[0]
            }
            _ => e,
        };
        let is_raw = matches!(cx.ty(next).kind(), Kind::RawPtr(..));
        if next == e {
            // `let p: *const T = &x;`
            let is_coerced = matches!(cx.ty_adjusted(e).kind(), Kind::RawPtr(..));
            return (is_coerced && !is_raw && matches!(cx.ty(e).kind(), Kind::Ref(..)))
                .then_some(("reference", e));
        }
        match cx.ty(next).kind() {
            Kind::Ref(..) => return Some(("reference", next)),
            Kind::FnDef(..) | Kind::FnPtr(_) => return Some(("function pointer", next)),
            Kind::RawPtr(..) => e = next,
            _ => return None,
        }
    }
}

fn report_never_null(cx: &BodyCx<'_>, e: ExprId, kind: &str, from: ExprId) {
    let message = match kind {
        "reference" => {
            "references are not nullable, so checking them for null will always return false"
        }
        _ => {
            "function pointers are not nullable, so checking them for null will always return false"
        }
    };
    let label = format!("expression has type `{}`", cx.ty(from));
    cx.lint(
        e,
        Finding::new(USELESS_PTR_NULL_CHECKS, cx.span(e), message).also(cx.span(from), label),
    );
}

pub fn is_null(cx: &BodyCx<'_>, e: ExprId) -> bool {
    match cx.kind(e) {
        ExprKind::Cast(inner, _) => {
            is_null(cx, *inner)
                || cx.is_lit(*inner, 0) && matches!(cx.ty(e).kind(), Kind::RawPtr(..))
        }
        ExprKind::Call(..) => matches!(cx.std_call(e), Some("ptr::null" | "ptr::null_mut")),
        ExprKind::MethodCall { receiver, .. } => {
            cx.std_call(e) == Some("raw::cast") && is_null(cx, *receiver)
        }
        _ => false,
    }
}

pub fn compared(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    if !matches!(op, Eq | Ne | Lt | Le | Gt | Ge) {
        return;
    }
    let (x, y) = (cx.ty(a), cx.ty(b));
    if matches!(op, Eq | Ne) && cx.wants(USELESS_PTR_NULL_CHECKS) {
        for (pointer, other) in [(a, b), (b, a)] {
            if is_null(cx, other)
                && let Some((kind, from)) = never_null(cx, pointer)
            {
                return report_never_null(cx, e, kind, from);
            }
        }
    }
    if is_wide(cx, x) && is_wide(cx, y) && !is_null(cx, a) && !is_null(cx, b) {
        wide(cx, e);
    }
    let is_fn = |ty: Type| matches!(ty.kind(), Kind::FnPtr(_) | Kind::FnDef(..));
    if is_fn(cx.peel_refs(x)) && is_fn(cx.peel_refs(y)) && !cx.span(e).from_expansion() {
        let message = "function pointer comparisons do not produce meaningful results since their addresses are not guaranteed to be unique";
        cx.lint(
            e,
            Finding::new(
                UNPREDICTABLE_FUNCTION_POINTER_COMPARISONS,
                cx.span(e),
                message,
            ),
        );
    }
}

/// Whether it's a pointer with a vtable, or may be.
fn is_wide(cx: &BodyCx<'_>, ty: Type) -> bool {
    // References compare what's behind them.
    let Kind::RawPtr(to, _) = *cx.peel_refs(ty).kind() else {
        return false;
    };
    match to.kind() {
        Kind::Dynamic(_) => true,
        Kind::Param(..) => !cx.is_sized(to),
        _ => false,
    }
}

fn wide(cx: &BodyCx<'_>, e: ExprId) {
    let message = "ambiguous pointer comparison, the target metadata may differ";
    let help = "use `std::ptr::addr_eq` or untyped pointers to only compare their addresses";
    cx.lint(
        e,
        Finding::new(AMBIGUOUS_WIDE_POINTER_COMPARISONS, cx.span(e), message).help(help),
    );
}

pub fn deref(cx: &BodyCx<'_>, e: ExprId, pointer: ExprId) {
    let mut origin = cx.initializer(pointer);
    // `*&*ptr` and the like aren't looked through.
    origin = cx.peel_blocks(origin);
    if cx.wants(DEREF_NULLPTR)
        && is_null(cx, origin)
        && cx.size_of(cx.ty(e)) != Some(0)
        && !(cx.parent(e))
            .is_some_and(|parent| matches!(cx.kind(parent), ExprKind::AddrOf(BorrowKind::Raw, ..)))
    {
        let label = "this code causes undefined behavior when executed";
        cx.lint(
            e,
            Finding::new(DEREF_NULLPTR, cx.span(e), "dereferencing a null pointer").label(label),
        );
    }
}

/// `CString::new(…).unwrap().as_ptr()`, kept.
fn temporary(cx: &BodyCx<'_>, e: ExprId, receiver: ExprId) {
    if !cx.wants(DANGLING_POINTERS_FROM_TEMPORARIES) || is_place(cx, receiver) {
        return;
    }
    let Some(def) = cx.callee(e) else { return };
    let marked = (cx.hir.get_item(def)).is_some_and(|item| {
        item.attrs
            .rustc
            .iter()
            .any(|name| name.as_str() == "rustc_as_ptr")
    });
    let ty = cx.ty(receiver);
    if !marked || !owns(cx, ty) || !is_kept(cx, e) {
        return;
    }
    let message = format!(
        "this creates a dangling pointer because temporary `{ty}` is dropped at end of statement"
    );
    let span = cx.method(e).map_or(cx.span(e), |m| m.name_span);
    let help = "bind the temporary to a variable, so that it outlives the pointer";
    cx.lint(
        e,
        Finding::new(DANGLING_POINTERS_FROM_TEMPORARIES, span, message).help(help),
    );
}

/// Whether the value itself holds what a pointer from it points to.
fn owns(cx: &BodyCx<'_>, ty: Type) -> bool {
    match *ty.kind() {
        Kind::Array(..)
        | Kind::Bool
        | Kind::Char
        | Kind::Int(_)
        | Kind::Uint(_)
        | Kind::Float(_)
        | Kind::Tuple(_) => true,
        Kind::Adt(..) => matches!(
            cx.std_ty(ty),
            Some(
                "Box"
                    | "Vec"
                    | "String"
                    | "CString"
                    | "MaybeUninit"
                    | "Cell"
                    | "SyncUnsafeCell"
                    | "UnsafeCell"
            )
        ),
        _ => false,
    }
}

fn is_place(cx: &BodyCx<'_>, e: ExprId) -> bool {
    match cx.kind(e) {
        ExprKind::Path(_) => !is_constant(cx, e),
        ExprKind::Field(base, _) | ExprKind::Index(base, ..) => {
            is_behind(cx, *base) || is_place(cx, *base)
        }
        ExprKind::Unary(UnOp::Deref, _) => true,
        _ => false,
    }
}

/// Whether a value is around after the statement.
fn is_kept(cx: &BodyCx<'_>, mut e: ExprId) -> bool {
    loop {
        match cx.role(e) {
            Role::Init | Role::Return => return true,
            Role::Body => return true,
            Role::Right => {
                return cx
                    .parent(e)
                    .is_some_and(|parent| matches!(cx.kind(parent), ExprKind::Assign(..)));
            }
            Role::Operand | Role::Tail | Role::Part | Role::Then | Role::Else | Role::Arm => {}
            Role::Receiver => {
                let Some(parent) = cx.parent(e) else {
                    return false;
                };
                if !matches!(
                    cx.std_call(parent),
                    Some("raw::cast" | "raw::cast_mut" | "raw::cast_const")
                ) {
                    return false;
                }
            }
            _ => return false,
        }
        let Some(parent) = cx.parent(e) else {
            return true;
        };
        if matches!(
            cx.kind(parent),
            ExprKind::Unary(..) | ExprKind::Field(..) | ExprKind::Binary(..)
        ) {
            return false;
        }
        e = parent;
    }
}

pub fn call(cx: &BodyCx<'_>, e: ExprId, args: &[ExprId]) {
    let Some(name) = cx.std_call(e) else { return };
    match name {
        "ptr::write" | "ptr::write_volatile" | "ptr::write_unaligned" => {
            cast_reference(
                cx,
                e,
                args[0],
                "assigning to `&T` is undefined behavior, consider using an `UnsafeCell`",
            );
        }
        _ => {}
    }
    null_argument(cx, e, name, args);
    if name == "mem::transmute" || name == "intrinsics::transmute" {
        transmute(cx, e, args);
    }
}

fn null_argument(cx: &BodyCx<'_>, e: ExprId, name: &str, args: &[ExprId]) {
    let wanted: &[usize] = match name {
        "ptr::read"
        | "ptr::read_unaligned"
        | "ptr::replace"
        | "ptr::write"
        | "ptr::write_unaligned"
        | "ptr::write_bytes"
        | "slice::from_raw_parts"
        | "slice::from_raw_parts_mut" => &[0],
        "ptr::copy" | "ptr::copy_nonoverlapping" | "ptr::swap" | "ptr::swap_nonoverlapping" => {
            &[0, 1]
        }
        _ => return,
    };
    if !cx.wants(INVALID_NULL_ARGUMENTS) {
        return;
    }
    for &index in wanted {
        let is_bad = |arg: ExprId| {
            let pointee = cx.ty_adjusted(arg).builtin_deref(true).map(|(to, _)| to);
            is_null(cx, cx.initializer(arg)) && pointee.is_none_or(|to| cx.size_of(to) != Some(0))
        };
        if args.get(index).is_some_and(|&arg| is_bad(arg)) {
            let message = "calling this function with a null pointer is undefined behavior, even if the result of the function is unused";
            return cx.lint(e, Finding::new(INVALID_NULL_ARGUMENTS, cx.span(e), message));
        }
    }
}

fn transmute(cx: &BodyCx<'_>, e: ExprId, args: &[ExprId]) {
    let (from, to) = (cx.ty(args[0]), cx.ty(e));
    let is_target = matches!(to.kind(), Kind::RawPtr(..) | Kind::Ref(..))
        && to
            .builtin_deref(true)
            .is_some_and(|(to, _)| cx.size_of(to).is_some_and(|size| size > 0));
    if cx.wants(INTEGER_TO_PTR_TRANSMUTES)
        && matches!(from, Type::USIZE | Type::ISIZE)
        && is_target
        && !cx.is_lit(args[0], 0)
    {
        let message = "transmuting an integer to a pointer creates a pointer without provenance";
        cx.lint(
            e,
            Finding::new(INTEGER_TO_PTR_TRANSMUTES, cx.span(e), message),
        );
    }
    if matches!(from.kind(), Kind::Ref(_, Mutability::Not))
        && matches!(to.kind(), Kind::Ref(_, Mutability::Mut))
    {
        let message = "transmuting &T to &mut T is undefined behavior, even if the reference is unused, consider instead using an UnsafeCell";
        cx.lint(e, Finding::new(MUTABLE_TRANSMUTES, cx.span(e), message));
    }
    unnecessary(cx, e, args[0], from, to);
}

fn unnecessary(cx: &BodyCx<'_>, e: ExprId, arg: ExprId, from: Type, to: Type) {
    if !cx.wants(UNNECESSARY_TRANSMUTES) {
        return;
    }
    let is_bytes = |ty: Type| matches!(ty.kind(), Kind::Array(item, _) if *item == Type::U8);
    let is_number = |ty: Type| ty.is_integral() || ty.is_float();
    let text = |after: &str| {
        format!(
            "{}{after}",
            cx.text_at(arg, crate::cx::Prec::Postfix, cx.span(e))
        )
    };
    let new = if is_bytes(from) && is_number(to) {
        format!("{to}::from_ne_bytes({})", cx.text(arg))
    } else if is_number(from) && is_bytes(to) {
        text(".to_ne_bytes()")
    } else if from == Type::CHAR && to == Type::U32 || from == Type::BOOL && to == Type::U8 {
        format!(
            "{} as {to}",
            cx.text_at(arg, crate::cx::Prec::Cast, cx.span(e))
        )
    } else if from.is_integral() && to.is_integral() && from.is_signed() != to.is_signed() {
        text(if to.is_signed() {
            ".cast_signed()"
        } else {
            ".cast_unsigned()"
        })
    } else if from.is_float() && to.is_integral() {
        text(if to.is_signed() {
            ".to_bits().cast_signed()"
        } else {
            ".to_bits()"
        })
    } else if from.is_integral() && to.is_float() {
        let bits = if from.is_signed() {
            text(".cast_unsigned()")
        } else {
            cx.text(arg).to_owned()
        };
        format!("{to}::from_bits({bits})")
    } else {
        return;
    };
    let finding = Finding::new(UNNECESSARY_TRANSMUTES, cx.span(e), "unnecessary transmute");
    cx.lint(
        e,
        finding.suggest("replace this with", cx.span(e), new, Applicability::Maybe),
    );
}

pub fn cast(cx: &BodyCx<'_>, e: ExprId, inner: ExprId) {
    if matches!(cx.ty(inner).kind(), Kind::FnDef(..)) && cx.ty(e).is_integral() {
        let message = "direct cast of function item into an integer";
        let help = "first cast to a pointer `as *const ()`";
        let span = cx.span(inner);
        let finding = Finding::new(FUNCTION_CASTS_AS_INTEGER, cx.span(e), message);
        let text = format!(
            "{} as *const ()",
            cx.text_at(inner, crate::cx::Prec::Cast, span)
        );
        cx.lint(e, finding.suggest(help, span, text, Applicability::Exact));
    }
}
