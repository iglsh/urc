//! Calls that don't do what they look like. Several of rustc's lints.

use crate::cx::{BodyCx, ForLoop};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{Role, SpanExt};
use urc_hir::*;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn call(cx: &BodyCx<'_>, e: ExprId, f: ExprId, args: &[ExprId]) {
    let Some(name) = cx.std_call(e) else { return };
    match (name, args) {
        ("mem::drop" | "mem::forget", &[arg]) => dropped(cx, e, name == "mem::drop", arg),
        ("mem::discriminant" | "mem::variant_count" | "intrinsics::discriminant_value", _) => {
            let Some(ty) = cx
                .types
                .node_args
                .get(&f)
                .and_then(|args| args.get(0)?.as_ty())
            else {
                return;
            };
            let is_other = !matches!(
                ty.kind(),
                Kind::Param(..) | Kind::Alias(..) | Kind::Error | Kind::Infer(_)
            ) && !matches!(*ty.kind(), Kind::Adt(def, _) if cx.tcx.adt_def(def).is_enum());
            if is_other {
                let message = format!(
                    "the return value of `{name}` is unspecified when called with a non-enum type"
                );
                cx.lint(
                    e,
                    Finding::new(ENUM_INTRINSICS_NON_ENUMS, cx.span(e), message),
                );
            }
        }
        ("atomic::fence" | "atomic::compiler_fence", &[order])
            if ordering(cx, order) == Some("Relaxed") =>
        {
            let message = "memory fences cannot have `Relaxed` ordering";
            let help = "consider using ordering modes `Acquire`, `Release`, `AcqRel` or `SeqCst`";
            cx.lint(
                order,
                Finding::new(INVALID_ATOMIC_ORDERING, cx.span(order), message).help(help),
            );
        }
        _ => {}
    }
}

fn dropped(cx: &BodyCx<'_>, e: ExprId, is_drop: bool, arg: ExprId) {
    let ty = cx.ty_adjusted(arg);
    let name = if is_drop {
        "std::mem::drop"
    } else {
        "std::mem::forget"
    };
    let is_arm = cx.role(e) == Role::Arm;
    let (lint, what) = match *ty.kind() {
        Kind::Ref(..) if is_drop => (DROPPING_REFERENCES, "a reference"),
        Kind::Ref(..) => (FORGETTING_REFERENCES, "a reference"),
        _ if cx.is(ty, "ManuallyDrop") && is_drop => {
            let message = "calls to `std::mem::drop` with `std::mem::ManuallyDrop` instead of the inner value does nothing";
            let finding = Finding::new(UNDROPPED_MANUALLY_DROPS, cx.span(e), message);
            return cx.lint(
                e,
                finding.also(cx.span(arg), format!("argument has type `{ty}`")),
            );
        }
        _ if cx.is_copy(ty) && is_drop => (DROPPING_COPY_TYPES, "a value that implements `Copy`"),
        _ if cx.is_copy(ty) => (FORGETTING_COPY_TYPES, "a value that implements `Copy`"),
        _ => return,
    };
    // `x => drop(y),` is for the unit type.
    if is_arm && is_drop {
        return;
    }
    let message = format!("calls to `{name}` with {what} does nothing");
    let mut finding = Finding::new(lint, cx.span(e), message)
        .also(cx.span(arg), format!("argument has type `{ty}`"));
    if matches!(cx.role(e), Role::Stmt { semi: true }) && !cx.span(e).from_expansion() {
        finding = finding.suggest(
            "use `let _ = ...` to ignore the expression or result",
            cx.span(e),
            format!("let _ = {}", cx.text(arg)),
            Applicability::Maybe,
        );
    }
    cx.lint(e, finding);
}

pub fn method(cx: &BodyCx<'_>, e: ExprId) {
    let Some(m) = cx.method(e) else { return };
    match m.name {
        "clone" | "borrow" | "deref" if m.args.is_empty() => reference(cx, e, m.receiver, m.name),
        "map" if m.args.len() == 1 && cx.std_call(e) == Some("Iterator::map") => {
            let output = match *cx.ty(m.args[0]).kind() {
                Kind::FnDef(def, _) => cx.tcx.fn_sig(def).output(),
                Kind::Closure(closure, _) if closure.body == cx.id.0 => {
                    match &cx.types.closures[closure.index as usize] {
                        Some(closure) => closure.sig.output(),
                        None => return,
                    }
                }
                _ => return,
            };
            if output.is_unit() {
                let message = "`Iterator::map` call that discard the iterator's values";
                let finding = Finding::new(MAP_UNIT_FN, cx.span(e), message).label(
                    "after this call to map, the resulting iterator is `impl Iterator<Item = ()>`, which means the only information carried by the iterator is the number of items",
                );
                cx.lint(
                    e,
                    finding.suggest(
                        "you might have meant to use `Iterator::for_each`",
                        m.name_span,
                        "for_each",
                        Applicability::Maybe,
                    ),
                );
            }
        }
        "load"
        | "store"
        | "fetch_update"
        | "compare_exchange"
        | "compare_exchange_weak"
        | "try_update"
        | "update" => atomic(cx, e, m.receiver, m.name, m.args),
        _ => {}
    }
}

/// `.clone()` of a reference to what can't be cloned.
fn reference(cx: &BodyCx<'_>, e: ExprId, receiver: ExprId, name: &str) {
    if !(cx.wants(NOOP_METHOD_CALL) || cx.wants(SUSPICIOUS_DOUBLE_REF_OP)) {
        return;
    }
    let Some(callee) = cx.types.type_dependent.get(&e) else {
        return;
    };
    if !matches!(
        cx.std_name(callee.def),
        Some("Clone::clone" | "Borrow::borrow" | "Deref::deref")
    ) {
        return;
    }
    let Some(this) = callee.args.get(0).and_then(|arg| arg.as_ty()) else {
        return;
    };
    if !matches!(this.kind(), Kind::Ref(_, Mutability::Not))
        || this.has_params() && name == "borrow"
    {
        return;
    }
    let is_overloaded = |step: &urc_ty::typeck::Adjustment| {
        matches!(step.kind, urc_ty::typeck::Adjust::Deref(Some(_)))
    };
    if cx
        .types
        .adjustments
        .get(&receiver)
        .is_some_and(|steps| steps.iter().any(is_overloaded))
    {
        return;
    }
    let result = cx.ty_adjusted(e);
    let given = cx.ty(receiver);
    let from = cx
        .method(e)
        .map_or(cx.span(e), |m| cx.span(e).with_lo(m.name_span.lo - 1));
    if given == result {
        let Kind::Ref(inner, _) = *result.kind() else {
            return;
        };
        let message = format!("call to `.{name}()` on a reference in this situation does nothing");
        let note = format!(
            "the type `{inner}` does not implement `{}`, so calling `{name}` on `&{inner}` copies the reference, which does not do anything and can be removed",
            trait_name(name)
        );
        let finding = Finding::new(NOOP_METHOD_CALL, from, message).note(note);
        cx.lint(
            e,
            finding.suggest("remove this redundant call", from, "", Applicability::Exact),
        );
    } else if name != "borrow" {
        let what = if name == "clone" {
            "cloning"
        } else {
            "dereferencing"
        };
        let message = format!(
            "using `.{name}()` on a double reference, which returns `{result}` instead of {what} the inner type"
        );
        cx.lint(e, Finding::new(SUSPICIOUS_DOUBLE_REF_OP, from, message));
    }
}

fn trait_name(method: &str) -> &'static str {
    match method {
        "clone" => "Clone",
        "borrow" => "Borrow",
        _ => "Deref",
    }
}

fn ordering(cx: &BodyCx<'_>, e: ExprId) -> Option<&'static str> {
    let def = cx.path_def(e)?;
    let of = cx.hir.parent(def)?;
    let is_it = cx.hir.name(of).as_str() == "Ordering" && cx.inputs.std_names.is_std(cx.tcx, of);
    is_it.then(|| cx.hir.name(def).as_str())
}

fn atomic(cx: &BodyCx<'_>, e: ExprId, receiver: ExprId, name: &str, args: &[ExprId]) {
    let ty = cx.peel_refs(cx.ty_adjusted(receiver));
    if !cx.std_ty(ty).is_some_and(|name| name.starts_with("Atomic")) {
        return;
    }
    let (index, wrong): (usize, &[&str]) = match name {
        "load" => (0, &["Release", "AcqRel"]),
        "store" => (1, &["Acquire", "AcqRel"]),
        "fetch_update" | "try_update" | "update" => (1, &["Release", "AcqRel"]),
        _ => (3, &["Release", "AcqRel"]),
    };
    let Some((&arg, order)) = args
        .get(index)
        .and_then(|arg| Some((arg, ordering(cx, *arg)?)))
    else {
        return;
    };
    if !wrong.contains(&order) {
        return;
    }
    let (message, help) = match name {
        "load" => (
            "atomic loads cannot have `Release` or `AcqRel` ordering".to_owned(),
            "consider using ordering modes `Acquire`, `SeqCst` or `Relaxed`",
        ),
        "store" => (
            "atomic stores cannot have `Acquire` or `AcqRel` ordering".to_owned(),
            "consider using ordering modes `Release`, `SeqCst` or `Relaxed`",
        ),
        _ => (
            format!(
                "`{name}`'s failure ordering may not be `Release` or `AcqRel`, since a failed `{name}` does not result in a write"
            ),
            "consider using `Acquire` or `Relaxed` failure ordering instead",
        ),
    };
    cx.lint(
        e,
        Finding::new(INVALID_ATOMIC_ORDERING, cx.span(arg), message).help(help),
    );
}

/// `for x in option`
pub fn for_loop(cx: &BodyCx<'_>, e: ExprId) {
    if !cx.wants(FOR_LOOPS_OVER_FALLIBLES) {
        return;
    }
    let Some(ForLoop { pat, iter, .. }) = cx.for_loop(e) else {
        return;
    };
    let ty = cx.ty(iter);
    let (article, name, variant) = match (cx.peel_refs(ty), cx.std_ty(cx.peel_refs(ty))) {
        (_, Some("Option")) => ("an", "Option", "Some"),
        (_, Some("Result")) => ("a", "Result", "Ok"),
        _ => return,
    };
    let (start, end) = match ty.kind() {
        Kind::Ref(_, Mutability::Mut) => ("&mut ", ""),
        Kind::Ref(..) => ("&", ""),
        _ => ("", ""),
    };
    let _ = end;
    let shown = format!("{start}{name}");
    let message = format!(
        "for loop over {} `{shown}`. This is more readably written as an `if let` statement",
        if start.is_empty() { article } else { "a" }
    );
    let pat = cx.snippet(cx.pat_span(pat));
    let mut finding = Finding::new(FOR_LOOPS_OVER_FALLIBLES, cx.span(iter), message);
    let head = cx.span(e).with_hi(cx.span(iter).lo);
    if !head.from_expansion() {
        let next = cx
            .method(iter)
            .filter(|_| cx.std_call(iter) == Some("Iterator::next"));
        let keyword = if next.is_some() { "while" } else { "if" };
        let help = match keyword {
            "while" => "to iterate over the result of `next` use `while let`",
            _ => "consider using `if let` to clear intent",
        };
        finding = finding.suggest(
            help,
            head,
            format!("{keyword} let {variant}({pat}) = "),
            Applicability::Maybe,
        );
    }
    cx.lint(e, finding);
}

/// `let _ = mutex.lock();`
pub fn ignored(cx: &BodyCx<'_>, stmt: &Stmt) {
    let StmtKind::Let {
        pat,
        init: Some(init),
        ..
    } = &stmt.kind
    else {
        return;
    };
    if !cx.wants(RUSTC_LET_UNDERSCORE_LOCK)
        || !matches!(cx.pat(*pat), PatKind::Wild)
        || is_place(cx, *init)
    {
        return;
    }
    // `mutex.lock()` is a `Result` of one.
    let ty = match cx.ty(*init) {
        ty if cx.is(ty, "Result") => match ty.kind() {
            Kind::Adt(_, args) => args.ty(0),
            _ => ty,
        },
        ty => ty,
    };
    let is_lock = matches!(
        cx.std_ty(ty),
        Some("MutexGuard" | "RwLockReadGuard" | "RwLockWriteGuard")
    );
    if is_lock {
        let message = "non-binding let on a synchronization lock";
        let finding = Finding::new(RUSTC_LET_UNDERSCORE_LOCK, cx.pat_span(*pat), message)
            .label("this lock is not assigned to a binding and is immediately dropped");
        cx.lint_pat(
            *pat,
            finding.help(
                "consider binding to an unused variable to avoid immediately dropping the value",
            ),
        );
    }
}

fn is_place(cx: &BodyCx<'_>, e: ExprId) -> bool {
    matches!(
        cx.kind(e),
        ExprKind::Path(_)
            | ExprKind::Field(..)
            | ExprKind::Index(..)
            | ExprKind::Unary(UnOp::Deref, _)
    )
}

/// `if let x = y`
pub fn irrefutable(cx: &BodyCx<'_>, e: ExprId, pat: PatId) {
    let is_guard = cx.role(e) == Role::Guard;
    if !(is_guard || cx.role(e) == Role::Cond)
        || !cx.wants(IRREFUTABLE_LET_PATTERNS)
        || cx.is_refutable(pat)
    {
        return;
    }
    let is_loop = cx
        .around(e)
        .any(|around| cx.while_loop(around).is_some_and(|(cond, _)| cond == e));
    let what = if is_loop { "while let" } else { "if let" };
    let span = cx.span(e);
    if span.from_expansion() {
        return;
    }
    let what = if is_guard {
        "if let` guard".to_owned()
    } else {
        format!("{what}`")
    };
    let finding = Finding::new(
        IRREFUTABLE_LET_PATTERNS,
        span,
        format!("irrefutable `{what} pattern"),
    );
    cx.lint(
        e,
        finding.note(format!(
            "this pattern will always match, so the `{what} is useless"
        )),
    );
}

pub fn irrefutable_else(cx: &BodyCx<'_>, stmt: &Stmt) {
    let StmtKind::Let {
        pat,
        els: Some(_),
        init,
        ..
    } = &stmt.kind
    else {
        return;
    };
    if !cx.wants(IRREFUTABLE_LET_PATTERNS) || cx.is_refutable(*pat) || stmt.span.from_expansion() {
        return;
    }
    let end = init.map_or(cx.pat_span(*pat).hi, |init| cx.span(init).hi);
    let finding = Finding::new(
        IRREFUTABLE_LET_PATTERNS,
        stmt.span.with_hi(end),
        "unreachable `else` clause",
    );
    cx.lint_pat(
        *pat,
        finding.note("this pattern always matches, so the else clause is unreachable"),
    );
}

/// `Point { x: x }` in a pattern.
pub fn shorthand(cx: &BodyCx<'_>, p: PatId) {
    let PatKind::Struct { fields, .. } = cx.pat(p) else {
        return;
    };
    if !cx.wants(NON_SHORTHAND_FIELD_PATTERNS) || cx.pat_span(p).from_expansion() {
        return;
    }
    for field in fields {
        let PatKind::Binding {
            local,
            sub: None,
            mode,
            ..
        } = cx.pat(field.pat)
        else {
            continue;
        };
        let name = cx.body.local(*local).name;
        let is_written =
            field.name.span.hi <= cx.pat_span(field.pat).lo && !field.name.span.from_expansion();
        if name.name != field.name.name || !is_written || name.span.from_expansion() {
            continue;
        }
        let start = match mode {
            BindingMode::Value { mutable: false } => "",
            BindingMode::Value { mutable: true } => "mut ",
            BindingMode::Ref { mutable: false } => "ref ",
            BindingMode::Ref { mutable: true } => "ref mut ",
        };
        let span = field.name.span.with_hi(cx.pat_span(field.pat).hi);
        let finding = Finding::new(
            NON_SHORTHAND_FIELD_PATTERNS,
            span,
            format!("the `{}:` in this pattern is redundant", field.name),
        );
        cx.lint_pat(
            field.pat,
            finding.suggest(
                "use shorthand field pattern",
                span,
                format!("{start}{}", field.name),
                Applicability::Exact,
            ),
        );
    }
}

/// `unsafe` where nothing asks for it.
pub fn idle_unsafe(cx: &BodyCx<'_>) {
    if !cx.wants(UNUSED_UNSAFE) {
        return;
    }
    for &span in &cx.types.idle_unsafe {
        // It can be for some of what the macro is given.
        if span.from_expansion() {
            continue;
        }
        let block = (0..cx.body.exprs.len() as u32).map(ExprId).find(|&e| {
            matches!(cx.kind(e), ExprKind::Block(block, _) if block.unsafe_ && block.span == span)
        });
        let Some(block) = block else { continue };
        let asks = |e: ExprId| {
            // Whether the function has the feature isn't looked at elsewhere.
            let callee = cx.callee(e).and_then(|def| cx.hir.get_item(def));
            callee.is_some_and(|item| !item.attrs.target_features.is_empty())
                || matches!(cx.kind(e), ExprKind::Match { .. } | ExprKind::Let { .. })
                    && cx.takes_union_apart(e)
        };
        if crate::tree::any(cx.body, block, &mut |e| asks(e)) {
            continue;
        }
        let keyword = cx.span(block).with_hi(cx.span(block).lo + 6);
        cx.lint(
            block,
            Finding::new(UNUSED_UNSAFE, keyword, "unnecessary `unsafe` block")
                .label("unnecessary `unsafe` block"),
        );
    }
}

impl BodyCx<'_> {
    /// Whether patterns read the fields of a union.
    fn takes_union_apart(&self, e: ExprId) -> bool {
        let mut left: Vec<PatId> = match self.kind(e) {
            ExprKind::Match { arms, .. } => arms.iter().map(|arm| arm.pat).collect(),
            ExprKind::Let { pat, .. } => vec![*pat],
            _ => return false,
        };
        while let Some(p) = left.pop() {
            if matches!(self.pat(p), PatKind::Struct { .. })
                && matches!(*self.types.pat_tys[p.index()].kind(), Kind::Adt(def, _) if self.tcx.adt_def(def).is_union())
            {
                return true;
            }
            left.extend(self.body.pat_children(p));
        }
        false
    }
}

pub fn unreachable_patterns(cx: &BodyCx<'_>) {
    if !cx.wants(UNREACHABLE_PATTERNS) {
        return;
    }
    let mut found = urc_ty::unreachable_patterns(cx.tcx, cx.id);
    found.sort();
    found.dedup();
    for p in found {
        let span = cx.pat_span(p);
        let label = match cx.pat(p) {
            PatKind::Wild | PatKind::Binding { .. } => "no value can reach this",
            _ => "",
        };
        cx.lint_pat(
            p,
            Finding::new(UNREACHABLE_PATTERNS, span, "unreachable pattern").label(label),
        );
    }
}

/// `mem::zeroed::<&T>()`
pub fn invalid_value(cx: &BodyCx<'_>, e: ExprId) {
    if !cx.wants(INVALID_VALUE) {
        return;
    }
    let is_zeroed = match cx.std_call(e) {
        Some("mem::zeroed") => true,
        Some("mem::uninitialized") => false,
        Some("MaybeUninit::assume_init") => {
            let Some(m) = cx.method(e) else { return };
            match cx.std_call(m.receiver) {
                Some("MaybeUninit::zeroed") => true,
                Some("MaybeUninit::uninit") => false,
                _ => return,
            }
        }
        Some("mem::transmute" | "intrinsics::transmute") => match cx.kind(e) {
            ExprKind::Call(_, args) if args.len() == 1 && cx.is_lit(args[0], 0) => true,
            _ => return,
        },
        _ => return,
    };
    let ty = cx.ty(e);
    if let Some(why) = refuses(cx, ty, is_zeroed, 0) {
        let how = if is_zeroed {
            "zero-initialization"
        } else {
            "being left uninitialized"
        };
        let finding = Finding::new(
            INVALID_VALUE,
            cx.span(e),
            format!("the type `{ty}` does not permit {how}"),
        );
        cx.lint(
            e,
            finding
                .label("this code causes undefined behavior when executed")
                .note(why),
        );
    }
}

fn refuses(cx: &BodyCx<'_>, ty: Type, is_zeroed: bool, depth: u32) -> Option<String> {
    if depth > 8 {
        return None;
    }
    let not = |why: &str| Some(why.to_owned());
    match *ty.kind() {
        Kind::Ref(..) => not("references must be non-null"),
        Kind::FnPtr(_) => not("function pointers must be non-null"),
        Kind::Never => not("the `!` type has no valid value"),
        Kind::RawPtr(to, _) if matches!(to.kind(), Kind::Dynamic(_)) => {
            not("the vtable of a wide raw pointer must be non-null")
        }
        Kind::Int(_) | Kind::Uint(_) if !is_zeroed => not("integers must be initialized"),
        Kind::Float(_) if !is_zeroed => not("floats must be initialized"),
        Kind::RawPtr(..) if !is_zeroed => not("raw pointers must be initialized"),
        Kind::Bool if !is_zeroed => not("booleans must be either `true` or `false`"),
        Kind::Char if !is_zeroed => not("characters must be a valid Unicode codepoint"),
        Kind::Tuple(types) => types
            .as_slice()
            .iter()
            .find_map(|&ty| refuses(cx, ty, is_zeroed, depth + 1)),
        Kind::Array(item, len) if len.try_to_usize().is_some_and(|len| len > 0) => {
            refuses(cx, item, is_zeroed, depth + 1)
        }
        Kind::Adt(def, args) => {
            match cx.std_ty(ty) {
                Some("Box") => return not("`Box` must be non-null"),
                Some("NonNull" | "NonZero") => return Some(format!("`{ty}` must be non-null")),
                Some("MaybeUninit" | "UnsafeCell" | "ManuallyDrop") if !is_zeroed => return None,
                _ => {}
            }
            let adt = cx.tcx.adt_def(def);
            if adt.is_union() {
                return None;
            }
            if adt.is_enum() {
                return match adt.variants.len() {
                    0 => not("enums with no inhabited variants have no valid value"),
                    1 => None,
                    _ if !is_zeroed => not("enums have to be initialized to a variant"),
                    _ => None,
                };
            }
            (adt.non_enum_variant().fields.iter()).find_map(|field| {
                refuses(cx, cx.normalize(field.ty.subst(args)), is_zeroed, depth + 1)
            })
        }
        _ => None,
    }
}
