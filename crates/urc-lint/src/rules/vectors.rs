//! Making and filling collections. After clippy's `useless_vec`, `vec_init_then_push`,
//! `slow_vector_initialization`, `reserve_after_initialization`, `repeat_vec_with_capacity`,
//! `rc_clone_in_vec_init`, `single_range_in_vec_init`, `zero_repeat_side_effects`,
//! `cloned_ref_to_slice_refs`, `uninit_vec`, `methods::manual_clear` and
//! `operators::new_instead_of_clear`.

use super::methods::strings::macro_name;
use crate::consts::Value;
use crate::cx::{BodyCx, Method, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{Role, SpanExt, any};
use urc_hir::*;
use urc_span::Span;
use urc_ty::{Ty as Type, TyKind as Kind};

/// What's in the brackets of `vec![…]`.
#[derive(Clone, Copy)]
pub enum Items<'a> {
    List(&'a [ExprId]),
    Repeat(ExprId, ExprId),
}

/// A call of `vec!`, with where it's written.
pub fn vec<'a>(cx: &BodyCx<'a>, e: ExprId) -> Option<(Items<'a>, Span)> {
    if macro_name(cx, e) != Some("vec") || !cx.is(cx.ty(e), "Vec") {
        return None;
    }
    let expn = cx.span(e).ctxt.outer_expn().data();
    let mut items = None;
    match cx.kind(e) {
        ExprKind::Call(_, args) if cx.std_call(e) == Some("vec::from_elem") => {
            items = Some(Items::Repeat(args[0], args[1]));
        }
        ExprKind::Call(_, args) if args.is_empty() => items = Some(Items::List(&[])),
        _ => {
            any(cx.body, e, &mut |e| {
                if items.is_none()
                    && let ExprKind::Array(all) = cx.kind(e)
                {
                    items = Some(Items::List(all));
                }
                items.is_some()
            });
        }
    }
    Some((items?, expn.call_site))
}

fn is_repeat(cx: &BodyCx<'_>, count: ExprId) -> Option<i128> {
    match cx.constant(count) {
        Some(Value::Int(value)) => Some(value),
        _ => None,
    }
}

pub fn expression(cx: &BodyCx<'_>, e: ExprId) {
    if let Some((items, span)) = vec(cx, e)
        && !span.from_expansion()
    {
        useless(cx, e, items, span);
        elements(cx, e, items, span, "Vec");
        return;
    }
    match cx.kind(e) {
        ExprKind::Array(items) if !cx.span(e).from_expansion() => {
            elements(cx, e, Items::List(items), cx.span(e), "an array");
        }
        ExprKind::Repeat(item, _) => {
            // A constant may be another one some day.
            if let Kind::Array(_, len) = cx.ty(e).kind()
                && len.try_to_usize() == Some(0)
                && !cx.span(e).from_expansion()
                && cx
                    .snippet(cx.span(e))
                    .trim_end_matches(']')
                    .trim_end()
                    .rsplit(';')
                    .next()
                    .is_some_and(|len| len.trim().starts_with('0'))
            {
                side_effects(cx, e, *item, cx.span(e));
            }
        }
        _ => {}
    }
}

fn elements(cx: &BodyCx<'_>, e: ExprId, items: Items<'_>, span: Span, kind: &str) {
    match items {
        Items::List(&[only]) => single_range(cx, e, only, span, kind),
        Items::List(_) => {}
        Items::Repeat(item, count) => {
            if cx.is_lit(count, 0) {
                side_effects(cx, e, item, span);
            }
            let made = cx.std_call(item);
            if made == Some("Vec::with_capacity") {
                capacity(
                    cx,
                    e,
                    span,
                    "vec![x; n]",
                    "if you intended to initialize multiple `Vec`s with an initial capacity, try",
                    |cx| {
                        let (item, count) = (cx.text_in(item, span), cx.text_in(count, span));
                        format!("(0..{count}).map(|_| {item}).collect::<Vec<_>>()")
                    },
                );
            }
            shared(cx, e, item, count, span);
        }
    }
}

fn capacity(
    cx: &BodyCx<'_>,
    e: ExprId,
    span: Span,
    kind: &str,
    help: &str,
    text: impl Fn(&BodyCx<'_>) -> String,
) {
    let message =
        format!("repeating `Vec::with_capacity` using `{kind}`, which does not retain capacity");
    let finding = Finding::new(REPEAT_VEC_WITH_CAPACITY, span, message);
    let finding = finding.note("only the last `Vec` will have the capacity");
    cx.lint(
        e,
        finding.suggest(help, span, text(cx), Applicability::Maybe),
    );
}

/// `vec![Rc::new(…); n]`
fn shared(cx: &BodyCx<'_>, e: ExprId, item: ExprId, count: ExprId, span: Span) {
    let (made, ty) = (cx.std_call(item), cx.ty(item));
    let Some(name @ ("Rc" | "Arc" | "Weak")) = cx.std_ty(ty) else {
        return;
    };
    if !matches!(
        made,
        Some("Rc::new" | "Arc::new" | "Weak::new" | "Rc::downgrade" | "Arc::downgrade")
    ) {
        return;
    }
    if matches!(is_repeat(cx, count), Some(0 | 1)) {
        return;
    }
    let indent = cx.indent(span);
    let (item, count) = (cx.text_in(item, span), cx.text_in(count, span));
    let message = "initializing a reference-counted pointer in `vec![elem; len]`";
    let each = format!(
        "{{\n{indent}    let mut v = Vec::with_capacity({count});\n{indent}    (0..{count}).for_each(|_| v.push({item}));\n{indent}    v\n{indent}}}"
    );
    let one =
        format!("{{\n{indent}    let data = {item};\n{indent}    vec![data; {count}]\n{indent}}}");
    let finding = Finding::new(RC_CLONE_IN_VEC_INIT, span, message)
        .note(format!("each element will point to the same `{name}` instance"))
        .suggest(format!("consider initializing each `{name}` element individually"), span, each, Applicability::Placeholders)
        .suggest(
            format!("or if this is intentional, consider extracting the `{name}` initialization to a variable"),
            span,
            one,
            Applicability::Placeholders,
        );
    cx.lint(e, finding);
}

/// `vec![0..200]`
fn single_range(cx: &BodyCx<'_>, e: ExprId, only: ExprId, span: Span, kind: &str) {
    if !cx.wants(SINGLE_RANGE_IN_VEC_INIT) || cx.span(only).from_expansion() {
        return;
    }
    let Some(range) = cx.range(only) else { return };
    let (Some(start), Some(end)) = (range.start, range.end) else {
        return;
    };
    if cx.int_range(cx.ty(start)).is_none() {
        return;
    }
    // Where it's meant: something expects a list of ranges.
    let is_typed = match cx.role(e) {
        Role::Init => cx.let_of(e).is_some_and(|(_, ty)| ty.is_some()),
        Role::Stmt { .. } => false,
        _ => true,
    };
    if is_typed {
        return;
    }
    let dots = if range.closed { "..=" } else { ".." };
    let ty = if kind == "Vec" { "a `Vec`" } else { "an array" };
    let (start, end) = (cx.text_in(start, span), cx.text_in(end, span));
    let mut finding = Finding::new(
        SINGLE_RANGE_IN_VEC_INIT,
        span,
        format!("{ty} of `Range` that is only one element"),
    );
    finding = finding.suggest(
        "if you wanted a `Vec` that contains the entire range, try",
        span,
        format!(
            "({start}{dots}{end}).collect::<std::vec::Vec<{}>>()",
            cx.ty(range.start.unwrap_or(only))
        ),
        Applicability::Maybe,
    );
    cx.lint(e, finding);
}

/// `[f(); 0]`
fn side_effects(cx: &BodyCx<'_>, e: ExprId, item: ExprId, span: Span) {
    if !cx.wants(ZERO_REPEAT_SIDE_EFFECTS) {
        return;
    }
    // Constructors of enums and structs have none.
    let calls = any(cx.body, item, &mut |e| match cx.kind(e) {
        ExprKind::Call(f, _) => !cx.path_def(*f).is_some_and(|def| {
            matches!(
                cx.hir.def_kind(def),
                DefKind::Ctor(..) | DefKind::Struct | DefKind::Variant
            )
        }),
        ExprKind::MethodCall { .. } | ExprKind::InlineAsm(..) => true,
        _ => false,
    });
    if !calls {
        return;
    }
    let message =
        "expression with side effects as the initial value in a zero-sized array initializer";
    cx.lint(
        e,
        Finding::new(ZERO_REPEAT_SIDE_EFFECTS, span, message)
            .help("consider performing the side effect separately"),
    );
}

/// The length and size of what a `vec!` has, if an array could have it.
fn is_small(cx: &BodyCx<'_>, items: Items<'_>, item: Type) -> bool {
    let count = match items {
        Items::List(items) => items.len() as u64,
        Items::Repeat(value, count) => {
            // An array repeats only what's `Copy`.
            if !cx.is_copy(cx.ty(value)) || !cx.is_constant(count) {
                return false;
            }
            match is_repeat(cx, count).and_then(|count| u64::try_from(count).ok()) {
                Some(count) => count,
                None => return false,
            }
        }
    };
    let Some(size) = cx.size_of(item) else {
        return false;
    };
    count.saturating_mul(size) <= cx.inputs.conf.too_large_for_stack
}

/// `for x in vec![1, 2]`, `&vec![1, 2]` as a slice
fn useless(cx: &BodyCx<'_>, e: ExprId, items: Items<'_>, span: Span) {
    if !cx.wants(USELESS_VEC) || cx.inputs.conf.allow_useless_vec_in_tests && cx.is_test() {
        return;
    }
    let Kind::Adt(_, args) = cx.ty(e).kind() else {
        return;
    };
    if !is_small(cx, items, args.ty(0)) {
        return;
    }
    let inside = {
        let text = cx.snippet(span);
        let Some(bang) = text.find('!') else { return };
        let text = text[bang + 1..].trim_start();
        format!("[{}]", text.get(1..text.len() - 1).unwrap_or_default())
    };
    let is_slice = |ty: Type| match ty.kind() {
        Kind::Ref(to, m) | Kind::RawPtr(to, m) => matches!(to.kind(), Kind::Slice(_)).then_some(*m),
        _ => None,
    };
    let report = |span: Span, mutability: Option<Mutability>| {
        let (what, prefix) = match mutability {
            Some(Mutability::Mut) => ("a slice", "&mut "),
            Some(Mutability::Not) => ("a slice", "&"),
            None => ("an array", ""),
        };
        let finding = Finding::new(USELESS_VEC, span, "useless use of `vec!`");
        let help = format!("you can use {what} directly");
        cx.lint(
            e,
            finding.suggest(
                help,
                span,
                format!("{prefix}{inside}"),
                Applicability::Exact,
            ),
        );
    };
    // The macro around it may need a `Vec`.
    let is_in_macro = cx.around(e).any(|up| {
        let around = cx.span(up);
        around.from_expansion() && {
            let expn = around.ctxt.outer_expn().data();
            let site = expn.call_site;
            !cx.inputs.std_names.is_std_crate(expn.def_crate)
                && site.lo <= span.lo
                && span.hi <= site.hi
        }
    });
    if is_in_macro {
        return;
    }
    let is_empty = matches!(items, Items::List([]));
    let Some(parent) = cx.parent(e) else { return };
    // `&vec![…]` as a slice
    if let ExprKind::AddrOf(BorrowKind::Ref, _, _) = cx.kind(parent) {
        let looped = cx
            .around(parent)
            .skip(1)
            .take(2)
            .any(|up| cx.for_loop(up).is_some_and(|l| l.iter == parent));
        if cx.span(parent).from_expansion() {
            return;
        }
        if let Some(mutability) = is_slice(cx.ty_adjusted(parent)) {
            report(cx.span(parent), Some(mutability));
        } else if looped && !is_empty {
            report(cx.span(parent), Some(Mutability::Not));
        }
        return;
    }
    // `vec![…].iter()`
    if cx.role(e) == Role::Receiver {
        if is_slice(cx.ty_adjusted(e)).is_some() && cx.std_call(parent).is_some() {
            report(span, None);
        }
        return;
    }
    if cx
        .around(e)
        .skip(1)
        .take(2)
        .any(|up| cx.for_loop(up).is_some_and(|l| l.iter == e))
    {
        if !is_empty && cx.msrv(1, 53) {
            report(span, None);
        }
        return;
    }
    // A variable that's only used as a slice.
    let Some((pat, None)) = cx.let_of(e) else {
        return;
    };
    let Some(local) = cx.pat_local(pat) else {
        return;
    };
    let mut uses = 0;
    let is_fine = (0..cx.body.exprs.len() as u32)
        .map(ExprId)
        .filter(|&u| cx.local(u) == Some(local))
        .all(|u| {
            uses += 1;
            if cx.span(u).from_expansion() {
                return false;
            }
            let Some(parent) = cx.parent(u) else {
                return false;
            };
            match cx.kind(parent) {
                ExprKind::MethodCall {
                    receiver, segment, ..
                } if *receiver == u => {
                    // The same methods of an array are other ones.
                    is_slice(cx.ty_adjusted(u)).is_some()
                        || matches!(segment.ident.as_str(), "len" | "as_ptr" | "is_empty")
                            && cx
                                .std_call(parent)
                                .is_some_and(|name| name.starts_with("Vec::"))
                }
                ExprKind::Index(base, ..) => *base == u,
                _ => false,
            }
        });
    if is_fine && uses > 0 && !(is_empty && cx.ty(e).has_infer()) {
        report(span, None);
    }
}

pub fn method(cx: &BodyCx<'_>, e: ExprId) {
    let (Some(name), Some(m)) = (cx.std_call(e), cx.method(e)) else {
        return;
    };
    match name {
        "Vec::truncate" | "VecDeque::truncate" | "String::truncate" | "OsString::truncate"
            if cx.is_lit(m.args[0], 0) && !cx.span(e).from_expansion() =>
        {
            let span = cx.call_span(e, &m);
            let finding = Finding::new(MANUAL_CLEAR, cx.span(e), "truncating to zero length");
            cx.lint(
                e,
                finding.suggest(
                    "use `clear()` instead",
                    span,
                    "clear()",
                    Applicability::Exact,
                ),
            );
        }
        _ => {}
    }
}

pub fn call(cx: &BodyCx<'_>, e: ExprId, args: &[ExprId]) {
    if matches!(cx.std_call(e), Some("repeat::repeat" | "iter::repeat"))
        && cx.std_call(args[0]) == Some("Vec::with_capacity")
        && cx.msrv(1, 28)
        && !cx.span(e).from_expansion()
    {
        let help = "if you intended to create an iterator that yields `Vec`s with an initial capacity, try";
        capacity(cx, e, cx.span(e), "iter::repeat", help, |cx| {
            format!(
                "{}::iter::repeat_with(|| {})",
                cx.std(),
                cx.text_in(args[0], cx.span(e))
            )
        });
    }
}

/// `&[x.clone()]`
pub fn borrow(cx: &BodyCx<'_>, e: ExprId, mutability: Mutability, place: ExprId) {
    let ExprKind::Array(items) = cx.kind(place) else {
        return;
    };
    let &[only] = items.as_slice() else { return };
    if mutability == Mutability::Mut
        || cx.span(e).from_expansion()
        || !cx.wants(CLONED_REF_TO_SLICE_REFS)
        || !cx.msrv(1, 28)
    {
        return;
    }
    if !matches!(cx.ty_adjusted(e).kind(), Kind::Ref(to, _) if matches!(to.kind(), Kind::Slice(_)))
    {
        return;
    }
    let Some(m) = cx.method(only).filter(|_| {
        matches!(
            cx.std_call(only),
            Some("Clone::clone" | "ToOwned::to_owned")
        )
    }) else {
        return;
    };
    let ty = cx.ty(m.receiver);
    let is_same = match ty.kind() {
        Kind::Ref(to, _) => *to == cx.ty(only),
        _ => ty == cx.ty(only),
    };
    if !is_same || cx.in_const(e) || !cx.is_pure(m.receiver) {
        return;
    }
    let borrow = if matches!(ty.kind(), Kind::Ref(..)) {
        ""
    } else {
        "&"
    };
    let text = format!(
        "{}::slice::from_ref({borrow}{})",
        cx.std(),
        cx.text_in(m.receiver, cx.span(e))
    );
    let message = format!(
        "unnecessary use of `{}` to create a slice from a reference",
        m.name
    );
    cx.replace(CLONED_REF_TO_SLICE_REFS, e, &message, "try", text);
}

/// `v = Vec::new();`
pub fn assign(cx: &BodyCx<'_>, e: ExprId, place: ExprId, value: ExprId) {
    if !cx.wants(NEW_INSTEAD_OF_CLEAR) || cx.span(e).from_expansion() {
        return;
    }
    let ty = cx.ty(place);
    let known = [
        "Vec",
        "HashMap",
        "HashSet",
        "VecDeque",
        "BinaryHeap",
        "String",
        "BTreeMap",
        "BTreeSet",
        "LinkedList",
    ];
    // `Vec::<u8>::new()` and an alias may say what the variable's type is.
    let is_bare = match cx.kind(value) {
        ExprKind::Call(f, _) => match cx.kind(*f) {
            ExprKind::Path(QPath::TypeRelative(of, _)) => match &of.kind {
                TyKind::Path(QPath::Resolved(None, path)) => {
                    matches!(path.res, Res::Def(DefKind::Struct, _))
                        && path.segments.iter().all(|segment| segment.args.is_none())
                }
                _ => false,
            },
            _ => false,
        },
        _ => false,
    };
    let is_new = match vec(cx, value) {
        Some((Items::List([]), _)) => true,
        Some((Items::Repeat(_, count), _)) => cx.is_lit(count, 0),
        _ => {
            is_bare
                && cx.std_ty(ty).is_some_and(|name| known.contains(&name))
                && cx
                    .std_call(value)
                    .is_some_and(|name| name.ends_with("::new"))
        }
    };
    if !is_new || cx.span(value).from_expansion() && vec(cx, value).is_none() {
        return;
    }
    let mut root = place;
    while let ExprKind::Field(of, _) | ExprKind::Unary(UnOp::Deref, of) = cx.kind(root) {
        // A smart pointer may have its own `clear`.
        if matches!(cx.kind(root), ExprKind::Unary(..))
            && !matches!(cx.ty(*of).kind(), Kind::Ref(..))
        {
            return;
        }
        root = *of;
    }
    let Some(local) = cx.local(root) else { return };
    // It had a value before, that wasn't moved out.
    let is_set = cx
        .let_with(cx.body.local(local).pat)
        .is_none_or(|(init, _)| init.is_some());
    if !is_set || cx.is_moved(local) {
        return;
    }
    let place = match cx.kind(place) {
        ExprKind::Unary(UnOp::Deref, inner) => cx.text_at(*inner, Prec::Postfix, cx.span(e)),
        _ => cx.text_at(place, Prec::Postfix, cx.span(e)),
    };
    let finding = Finding::new(
        NEW_INSTEAD_OF_CLEAR,
        cx.span(e),
        "assigning a new empty collection",
    );
    let finding = finding.suggest(
        "consider using `.clear()` instead",
        cx.span(e),
        format!("{place}.clear()"),
        Applicability::Maybe,
    );
    cx.lint(
        e,
        finding.note("`.clear()` retains the allocated memory for reuse"),
    );
}

/// The variable a statement sets, and to what.
fn sets(cx: &BodyCx<'_>, stmt: &Stmt) -> Option<(LocalId, ExprId, bool)> {
    match &stmt.kind {
        StmtKind::Let {
            pat,
            init: Some(init),
            els: None,
            ..
        } => Some((cx.pat_local(*pat)?, *init, true)),
        StmtKind::Expr(e) => match cx.kind(*e) {
            ExprKind::Assign(place, value) if stmt.semi => Some((cx.local(*place)?, *value, false)),
            _ => None,
        },
        _ => None,
    }
}

fn call_on<'a>(cx: &BodyCx<'a>, stmt: &Stmt, local: LocalId) -> Option<(ExprId, Method<'a>)> {
    let StmtKind::Expr(mut e) = stmt.kind else {
        return None;
    };
    e = cx.peel_unsafe(e);
    if let ExprKind::Block(block, _) = cx.kind(e)
        && let [only] = block.stmts.as_slice()
        && block.tail.is_none()
        && let StmtKind::Expr(inner) = only.kind
    {
        e = inner;
    }
    let m = cx.method(e)?;
    (cx.local(m.receiver) == Some(local)).then_some((e, m))
}

pub fn block(cx: &BodyCx<'_>, block: &Block) {
    for (index, stmt) in block.stmts.iter().enumerate() {
        let after = &block.stmts[index + 1..];
        if let Some((local, init, is_let)) = sets(cx, stmt) {
            filled(cx, stmt, after, block.tail, local, init, is_let);
        }
        if let Some(next) = after.first()
            && let StmtKind::Expr(e) = stmt.kind
            && let Some(m) = cx.std_method(e, "Vec::reserve")
            && let Some(local) = cx.local(m.receiver)
        {
            uninit(cx, next, local, e, cx.ty(m.receiver), false);
        }
    }
}

fn uninit(cx: &BodyCx<'_>, next: &Stmt, local: LocalId, made: ExprId, ty: Type, is_new: bool) {
    if !cx.wants(UNINIT_VEC) {
        return;
    }
    let Some((e, m)) = call_on(cx, next, local).filter(|(_, m)| m.name == "set_len") else {
        return;
    };
    if cx.std_call(e) != Some("Vec::set_len") || cx.is_lit(m.args[0], 0) {
        return;
    }
    let Kind::Adt(_, args) = cx.peel_refs(ty).kind() else {
        return;
    };
    let item = args.ty(0);
    if super::memory::may_be_uninit(cx, item)
        || cx.size_of(item) == Some(0)
        || item.has_params() && !is_new
    {
        return;
    }
    let (message, help) = match is_new {
        true => (
            "calling `set_len()` on empty `Vec` creates out-of-bound values",
            "",
        ),
        false => (
            "calling `set_len()` immediately after reserving a buffer creates uninitialized values",
            "initialize the buffer or wrap the content in `MaybeUninit`",
        ),
    };
    let finding = Finding::new(UNINIT_VEC, cx.span(made), message).also(cx.span(e), "");
    cx.lint(
        e,
        if help.is_empty() {
            finding
        } else {
            finding.help(help)
        },
    );
}

fn filled(
    cx: &BodyCx<'_>,
    stmt: &Stmt,
    after: &[Stmt],
    tail: Option<ExprId>,
    local: LocalId,
    init: ExprId,
    is_let: bool,
) {
    let ty = cx.ty(init);
    if !cx.is(ty, "Vec")
        || cx.span(init).from_expansion() && vec(cx, init).is_none()
        || stmt.span.from_expansion()
    {
        return;
    }
    let capacity = match cx.kind(init) {
        ExprKind::Call(_, args) if cx.std_call(init) == Some("Vec::with_capacity") => Some(args[0]),
        _ => None,
    };
    let is_empty = matches!(vec(cx, init), Some((Items::List([]), _)))
        || matches!(cx.std_call(init), Some("Vec::new")) && !cx.span(init).from_expansion()
        || cx.std_call(init) == Some("Default::default");
    if capacity.is_none() && !is_empty {
        return;
    }
    if let Some(next) = after.first() {
        uninit(cx, next, local, init, ty, is_empty);
        zeroed(cx, next, local, init, capacity);
        if let Some((e, m)) = call_on(cx, next, local)
            && is_empty
            && cx.std_call(e) == Some("Vec::reserve")
            && !cx.span(e).from_expansion()
        {
            let end = next.span.hi;
            let text = match is_let {
                true => {
                    let before = cx.snippet(stmt.span.with_hi(cx.span_in(init, stmt.span).lo));
                    format!("{before}Vec::with_capacity({});", cx.text(m.args[0]))
                }
                false => format!(
                    "{} = Vec::with_capacity({});",
                    cx.body.local(local).name,
                    cx.text(m.args[0])
                ),
            };
            let span = stmt.span.with_hi(end);
            let finding = Finding::new(
                RESERVE_AFTER_INITIALIZATION,
                span,
                "call to `reserve` immediately after creation",
            );
            let help = "consider using `Vec::with_capacity(/* Space hint */)`";
            cx.lint(
                init,
                finding.suggest(help, span, text, Applicability::Placeholders),
            );
        }
    }
    pushes(cx, stmt, after, tail, local, init, capacity, is_let);
}

/// `let mut v = Vec::new(); v.push(1);`
#[expect(clippy::too_many_arguments)]
fn pushes(
    cx: &BodyCx<'_>,
    stmt: &Stmt,
    after: &[Stmt],
    tail: Option<ExprId>,
    local: LocalId,
    init: ExprId,
    capacity: Option<ExprId>,
    is_let: bool,
) {
    if !cx.wants(VEC_INIT_THEN_PUSH) {
        return;
    }
    let is_push = |stmt: &&Stmt| {
        stmt.semi
            && !stmt.span.from_expansion()
            && call_on(cx, stmt, local).is_some_and(|(e, m)| {
                cx.std_call(e) == Some("Vec::push")
                    && !m.name_span.from_expansion()
                    && !cx.uses(m.args[0], local)
            })
    };
    let count = after.iter().take_while(is_push).count();
    if count == 0 {
        return;
    }
    let end = after[count - 1].span.hi;
    // What's done with it later decides whether the list is all there'll be.
    let mut later = Vec::new();
    for e in after[count..]
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Expr(e) => Some(*e),
            StmtKind::Let { init, .. } => *init,
        })
        .chain(tail)
    {
        any(cx.body, e, &mut |u| {
            if cx.local(u) == Some(local) {
                later.push(u);
            }
            false
        });
    }
    // Another way of adding to it, or a branch: the first items are a start only.
    let first = later.iter().min_by_key(|&&u| cx.span(u).lo).copied();
    let grows = later.iter().any(|&u| {
        cx.parent(u).is_some_and(|p| {
            cx.method(p).is_some_and(|m| {
                m.receiver == u
                    && matches!(
                        m.name,
                        "push"
                            | "extend"
                            | "append"
                            | "insert"
                            | "extend_from_slice"
                            | "resize"
                            | "reserve"
                            | "extend_from_within"
                    )
            })
        }) || cx
            .parent(u)
            .is_some_and(|p| matches!(cx.kind(p), ExprKind::AddrOf(_, Mutability::Mut, _)))
    });
    match capacity.map(|capacity| cx.constant(capacity)) {
        Some(Some(Value::Int(capacity))) => {
            if (count as i128) < capacity || first.is_some_and(|_| grows) {
                return;
            }
        }
        Some(_) => return,
        None => {
            let needed = 4;
            if grows && count < needed {
                return;
            }
            // Only ever written to: a start again.
            if later.is_empty() && !is_let {
                return;
            }
        }
    }
    let name = cx.body.local(local).name;
    let is_changed = later.iter().any(|&u| {
        cx.parent(u)
            .is_some_and(|p| matches!(cx.kind(p), ExprKind::AddrOf(_, Mutability::Mut, _)))
            || matches!(cx.ty_adjusted(u).kind(), Kind::Ref(_, Mutability::Mut))
            || cx.parent(u).is_some_and(|p| {
                matches!(cx.kind(p), ExprKind::Assign(..)) && cx.role(u) == Role::Left
            })
    });
    let text = match is_let {
        true => {
            let ty = cx.let_of(init).and_then(|(_, ty)| ty);
            let ty = ty.map_or(String::new(), |ty| format!(": {}", cx.snippet(ty.span)));
            format!(
                "let {}{name}{ty} = vec![..];",
                if is_changed { "mut " } else { "" }
            )
        }
        false => format!("{name} = vec![..];"),
    };
    let span = stmt.span.with_hi(end);
    let finding = Finding::new(
        VEC_INIT_THEN_PUSH,
        span,
        "calls to `push` immediately after creation",
    );
    cx.lint(
        init,
        finding.suggest(
            "consider using the `vec![]` macro",
            span,
            text,
            Applicability::Placeholders,
        ),
    );
}

/// `let mut v = Vec::with_capacity(n); v.resize(n, 0);`
fn zeroed(cx: &BodyCx<'_>, next: &Stmt, local: LocalId, init: ExprId, capacity: Option<ExprId>) {
    if !cx.wants(SLOW_VECTOR_INITIALIZATION) {
        return;
    }
    let Some((e, m)) = call_on(cx, next, local) else {
        return;
    };
    let same = |len: ExprId| {
        capacity.is_none_or(|capacity| cx.same(len, capacity))
            || cx.std_call(len) == Some("Vec::capacity")
    };
    let len = match cx.std_call(e) {
        Some("Vec::resize") if cx.is_lit(m.args[1], 0) && same(m.args[0]) => {
            match cx.std_call(m.args[0]) {
                Some("Vec::capacity") => capacity,
                _ => Some(m.args[0]),
            }
        }
        Some("Vec::extend" | "Extend::extend") => {
            let Some(take) = cx
                .std_method(m.args[0], "Iterator::take")
                .filter(|take| same(take.args[0]))
            else {
                return;
            };
            let ExprKind::Call(_, args) = cx.kind(take.receiver) else {
                return;
            };
            let is_zero = matches!(
                cx.std_call(take.receiver),
                Some("repeat::repeat" | "iter::repeat")
            ) && cx.is_lit(args[0], 0);
            if !is_zero || capacity.is_none() {
                return;
            }
            capacity
        }
        _ => return,
    };
    let Some(len) = len else { return };
    let span = cx.span(init).with_hi(cx.span(e).hi);
    let finding = Finding::new(
        SLOW_VECTOR_INITIALIZATION,
        span,
        "slow zero-filling initialization",
    );
    let text = format!("vec![0; {}]", cx.text(len));
    cx.lint(
        init,
        finding.suggest(
            "consider replacing this with",
            span,
            text,
            Applicability::Maybe,
        ),
    );
}
