//! Loops. After clippy's `loops`.

mod counters;
mod indexing;
mod never;

use crate::cx::{BodyCx, ForLoop, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{self, Role, SpanExt};
use urc_hir::*;
use urc_span::hygiene::ExpnId;
use urc_span::{Span, Symbol};
use urc_ty::typeck::Adjust;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn check(cx: &BodyCx<'_>, e: ExprId) {
    if let Some(found) = cx.for_loop(e) {
        if !cx.span(found.body).from_expansion() {
            for_(cx, e, &found);
        }
        return;
    }
    if cx.span(e).from_expansion() || cx.is_made_up(e) {
        return;
    }
    let ExprKind::Loop { body, id, source } = cx.kind(e) else {
        return;
    };
    never::check(cx, e, *id, None);
    match source {
        LoopSource::Loop => {
            empty(cx, e, body);
            could_be_while_let(cx, e, body, *id);
        }
        LoopSource::While => {
            let Some((cond, body)) = cx.while_loop(e) else {
                return;
            };
            if let ExprKind::Let { pat, init } = cx.kind(cond) {
                while_let_next(cx, e, *pat, *init, body);
            }
            if !matches!(cx.kind(cond), ExprKind::Let { .. }) {
                immutable_condition(cx, cond, body);
            }
            float_condition(cx, cond);
            spin(cx, cond, body);
            while_pop(cx, cond, body);
        }
        LoopSource::ForLoop => {}
    }
}

fn for_(cx: &BodyCx<'_>, e: ExprId, found: &ForLoop) {
    never::check(cx, e, found.id, Some(found));
    if cx.span(e).from_expansion() {
        return;
    }
    if !indexing::copy(cx, e, found) {
        fill(cx, e, found);
        indexing::check(cx, found);
        counters::check(cx, e, found);
    }
    explicit_iter(cx, found);
    map_parts(cx, found);
    range_bound(cx, found);
    single_element(cx, e, found);
    same_push(cx, found);
    flatten(cx, e, found);
    find(cx, e, found);
    unused_index(cx, found.pat, found.iter, found.body, None);
    char_positions(cx, found);
}

/// What a loop goes through, as an iterator that methods can be called on.
pub fn iterator_text(cx: &BodyCx<'_>, iter: ExprId, outer: Span) -> String {
    let ty = cx.ty(iter);
    if cx.implements(ty, "Iterator") {
        return cx.text_at(iter, Prec::Postfix, outer);
    }
    if let Kind::Ref(inner, mutability) = *cx.ty_adjusted(iter).kind()
        && has_iter(cx, inner)
    {
        let method = if mutability == Mutability::Mut {
            "iter_mut"
        } else {
            "iter"
        };
        let base = match cx.kind(iter) {
            ExprKind::AddrOf(BorrowKind::Ref, _, base) => *base,
            _ => iter,
        };
        return format!("{}.{method}()", cx.text_at(base, Prec::Postfix, outer));
    }
    format!("{}.into_iter()", cx.text_at(iter, Prec::Postfix, outer))
}

fn has_iter(cx: &BodyCx<'_>, ty: Type) -> bool {
    matches!(ty.kind(), Kind::Slice(_) | Kind::Array(..))
        || matches!(
            cx.std_ty(ty),
            Some(
                "Vec"
                    | "VecDeque"
                    | "LinkedList"
                    | "HashMap"
                    | "HashSet"
                    | "BTreeMap"
                    | "BTreeSet"
                    | "BinaryHeap"
                    | "Option"
                    | "Result"
                    | "Path"
                    | "PathBuf"
            )
        )
}

/// `_`, or a name that says so and isn't used.
pub fn is_wild(cx: &BodyCx<'_>, pat: PatId, body: ExprId) -> bool {
    match cx.pat(pat) {
        PatKind::Wild => true,
        PatKind::Binding {
            local, sub: None, ..
        } => cx.body.local(*local).name.as_str().starts_with('_') && !cx.uses(body, *local),
        _ => false,
    }
}

/// The expression that a block consists of, as its value or its only statement.
fn only(cx: &BodyCx<'_>, e: ExprId) -> ExprId {
    cx.peel_stmt_block(e)
}

/// The first place in `e` where a variable or something in it is changed or lent out for that.
pub fn mutation(cx: &BodyCx<'_>, e: ExprId, local: LocalId) -> Option<ExprId> {
    let mut found = None;
    tree::any(cx.body, e, &mut |e| {
        if cx.local(e) != Some(local) {
            return false;
        }
        let mut at = e;
        loop {
            let steps = cx.types.adjustments.get(&at).into_iter().flatten();
            if steps.into_iter().any(|step| {
                matches!(
                    step.kind,
                    Adjust::Borrow(Mutability::Mut) | Adjust::RawBorrow(Mutability::Mut)
                )
            }) {
                found = Some(at);
                return true;
            }
            let Some(parent) = cx.parent(at) else {
                return false;
            };
            match (cx.kind(parent), cx.role(at)) {
                (ExprKind::Field(..) | ExprKind::Unary(UnOp::Deref, _), _)
                | (ExprKind::Index(..), Role::Receiver) => at = parent,
                (ExprKind::Assign(..) | ExprKind::AssignOp(..), Role::Left)
                | (ExprKind::AddrOf(_, Mutability::Mut, _), _) => {
                    found = Some(parent);
                    return true;
                }
                (
                    ExprKind::Match { .. } | ExprKind::Let { .. },
                    Role::Scrutinee | Role::LetInit,
                )
                | (_, Role::Init) => {
                    // A pattern could have `ref mut` in it.
                    if cx
                        .types
                        .binding_modes
                        .values()
                        .any(|mode| matches!(mode, BindingMode::Ref { mutable: true }))
                    {
                        found = Some(at);
                    }
                    return found.is_some();
                }
                _ => return false,
            }
        }
    });
    found
}

/// Where a variable is used before and after `e`, in the order things are written.
pub fn uses_around(cx: &BodyCx<'_>, e: ExprId, local: LocalId) -> (Vec<ExprId>, Vec<ExprId>) {
    fn walk(
        cx: &BodyCx<'_>,
        at: ExprId,
        e: ExprId,
        local: LocalId,
        is_after: &mut bool,
        found: &mut (Vec<ExprId>, Vec<ExprId>),
    ) {
        if at == e {
            *is_after = true;
            return;
        }
        if cx.local(at) == Some(local) {
            if *is_after {
                &mut found.1
            } else {
                &mut found.0
            }
            .push(at);
        }
        tree::children(cx.body, at, &mut |child, _| {
            walk(cx, child, e, local, is_after, found)
        });
    }
    let mut found = (Vec::new(), Vec::new());
    walk(cx, cx.body.value, e, local, &mut false, &mut found);
    found
}

/// The innermost loop or closure around something.
pub fn enclosing_loop(cx: &BodyCx<'_>, e: ExprId) -> Option<ExprId> {
    cx.around(e)
        .find(|&at| matches!(cx.kind(at), ExprKind::Loop { .. } | ExprKind::Closure(_)))
}

fn is_declared_in(cx: &BodyCx<'_>, local: LocalId, e: ExprId) -> bool {
    let (place, span) = (cx.pat_span(cx.body.local(local).pat), cx.span(e));
    span.lo <= place.lo && place.hi <= span.hi
}

fn has_jump(cx: &BodyCx<'_>, e: ExprId) -> bool {
    tree::any_here(cx.body, e, &mut |e| {
        matches!(
            cx.kind(e),
            ExprKind::Break { .. } | ExprKind::Continue { .. }
        ) && !cx.is_made_up(e)
    })
}

fn empty(cx: &BodyCx<'_>, e: ExprId, body: &Block) {
    if !cx.wants(EMPTY_LOOP) || !body.stmts.is_empty() || body.tail.is_some() {
        return;
    }
    let is_no_std = cx.inputs.is_no_std();
    let help = match is_no_std {
        true => {
            "you should either use `panic!()` or add a call pausing or sleeping the thread to the loop body"
        }
        false => {
            "you should either use `panic!()` or add `std::thread::sleep(..);` to the loop body"
        }
    };
    if is_no_std && crate::attrs::has(cx.inputs.attributes_of(cx.def), "panic_handler") {
        return;
    }
    cx.lint(
        e,
        Finding::new(EMPTY_LOOP, cx.span(e), "empty `loop {}` wastes CPU cycles").help(help),
    );
}

/// `loop { let Some(x) = y else { break }; … }`
fn could_be_while_let(cx: &BodyCx<'_>, e: ExprId, body: &Block, id: LoopId) {
    if !cx.wants(WHILE_LET_LOOP) {
        return;
    }
    let is_break = |mut e: ExprId| {
        loop {
            match cx.kind(e) {
                ExprKind::Break {
                    target,
                    value: None,
                } => return *target == Some(id),
                ExprKind::Block(block, None) => match (block.stmts.as_slice(), block.tail) {
                    (
                        [
                            Stmt {
                                kind: StmtKind::Expr(only),
                                ..
                            },
                        ],
                        None,
                    ) => e = *only,
                    ([], Some(tail)) => e = tail,
                    _ => return false,
                },
                _ => return false,
            }
        }
    };
    let is_break_block = |block: &Block| match (block.stmts.as_slice(), block.tail) {
        (
            [
                Stmt {
                    kind: StmtKind::Expr(only),
                    ..
                },
            ],
            None,
        ) => is_break(*only),
        ([], Some(tail)) => is_break(tail),
        _ => false,
    };
    let (init, bound, els) = match (body.stmts.first(), body.tail) {
        (
            Some(Stmt {
                kind:
                    StmtKind::Let {
                        pat,
                        ty,
                        init: Some(init),
                        els,
                        ..
                    },
                ..
            }),
            _,
        ) => (*init, Some((*pat, ty)), els.as_ref()),
        (
            Some(Stmt {
                kind: StmtKind::Expr(e),
                ..
            }),
            _,
        ) => (*e, None, None),
        (None, Some(e)) => (e, None, None),
        _ => return,
    };
    let has_more = body.stmts.len() + usize::from(body.tail.is_some()) > 1;
    let (pat, value, inner) = match cx.kind(init) {
        _ if cx.span(init).from_expansion() => return,
        _ if els.is_some_and(is_break_block) => (bound.unwrap().0, init, None),
        ExprKind::If {
            cond,
            then,
            els: Some(els),
        } if is_break(*els) => match cx.kind(*cond) {
            ExprKind::Let { pat, init } => (*pat, *init, Some(*then)),
            _ => return,
        },
        ExprKind::Match {
            scrutinee,
            arms,
            source: MatchSource::Normal,
        } => match arms.as_slice() {
            [a, b] if a.guard.is_none() && b.guard.is_none() && is_break(b.body) => {
                let is_rest = match cx.pat(b.pat) {
                    _ if !cx.is_refutable(b.pat) => true,
                    PatKind::Path(_) => cx.is(cx.ty(*scrutinee), "Option"),
                    PatKind::TupleStruct { pats, .. } => {
                        matches!(cx.std_ty(cx.ty(*scrutinee)), Some("Option" | "Result"))
                            && !pats.iter().any(|&p| cx.is_refutable(p))
                    }
                    _ => false,
                };
                if !is_rest {
                    return;
                }
                (a.pat, *scrutinee, Some(a.body))
            }
            _ => return,
        },
        _ => return,
    };
    if has_more && (cx.has_significant_drop(cx.ty(value)) || cx.leaves_temporary(value)) {
        return;
    }
    let outer = cx.span(e);
    let content = match (bound, inner) {
        (Some((pat, ty)), Some(inner))
            if !cx.mirrors(pat, cx.peel_blocks(inner)) || ty.is_some() =>
        {
            let indent = cx.indent(outer);
            let ty = ty
                .as_ref()
                .map(|ty| format!(": {}", cx.snippet(ty.span)))
                .unwrap_or_default();
            let (pat, init) = (
                cx.snippet(cx.pat_span(pat)),
                cx.text_in(cx.peel_blocks(inner), outer),
            );
            format!("\n{indent}    let {pat}{ty} = {init};\n{indent}    ..\n{indent}")
        }
        _ => " .. ".to_owned(),
    };
    let label = label(cx, id);
    let text = format!(
        "{label}while let {} = {} {{{content}}}",
        cx.snippet(cx.pat_span(pat)),
        cx.text_in(value, outer)
    );
    let message = "this loop could be written as a `while let` loop";
    cx.lint(
        e,
        Finding::new(WHILE_LET_LOOP, outer, message).suggest(
            "try",
            outer,
            text,
            Applicability::Placeholders,
        ),
    );
}

pub fn label(cx: &BodyCx<'_>, id: LoopId) -> String {
    (cx.body.loops[id.index()].label.as_ref())
        .map(|label| format!("{}: ", label.name))
        .unwrap_or_default()
}

/// The variable an expression is a part of, with the names of the fields from there.
fn field_path(cx: &BodyCx<'_>, mut e: ExprId) -> Option<(LocalId, Vec<Symbol>, bool)> {
    let mut fields = Vec::new();
    let mut can_move = true;
    loop {
        let steps = cx.types.adjustments.get(&e).into_iter().flatten();
        if steps
            .into_iter()
            .any(|step| matches!(step.kind, Adjust::Deref(Some(_))))
        {
            can_move = false;
            fields.clear();
        }
        match cx.kind(e) {
            ExprKind::Path(_) => {
                fields.reverse();
                return Some((cx.local(e)?, fields, can_move));
            }
            ExprKind::Field(base, name) => {
                fields.push(name.name);
                e = *base;
            }
            ExprKind::Unary(UnOp::Deref, base) => {
                if !matches!(cx.ty(*base).kind(), Kind::Ref(..)) {
                    can_move = false;
                    fields.clear();
                }
                e = *base;
            }
            ExprKind::Index(base, index, _) if cx.is_pure(*index) => {
                can_move = false;
                fields.clear();
                e = *base;
            }
            ExprKind::AddrOf(_, _, base) => e = *base,
            _ => return None,
        }
    }
}

/// `while let Some(x) = iter.next()`
fn while_let_next(cx: &BodyCx<'_>, e: ExprId, pat: PatId, init: ExprId, body: ExprId) {
    if !cx.wants(WHILE_LET_ON_ITERATOR)
        || cx.std_call(init) != Some("Iterator::next")
        || cx.span(init).from_expansion()
    {
        return;
    }
    let Some(next) = cx.method(init) else { return };
    let PatKind::TupleStruct { path, pats, .. } = cx.pat(pat) else {
        return;
    };
    if cx.variant(path) != Some("Some") || pats.iter().any(|&p| cx.is_refutable(p)) {
        return;
    }
    let iter = next.receiver;
    let Some((local, fields, can_move)) = field_path(cx, iter) else {
        return;
    };
    // Whether it or a part of it, or what it's a part of, is used.
    let is_touched = |at: ExprId| {
        let mut used = Vec::new();
        let mut at = at;
        while let Some(parent) = cx.parent(at)
            && let ExprKind::Field(_, name) = cx.kind(parent)
        {
            used.push(name.name);
            at = parent;
        }
        used.iter().zip(&fields).all(|(a, b)| a == b)
    };
    let mut is_used = false;
    tree::any(cx.body, body, &mut |at| {
        is_used |= cx.local(at) == Some(local) && is_touched(at);
        is_used
    });
    if is_used {
        return;
    }
    let (_, after) = uses_around(cx, e, local);
    let is_again = enclosing_loop(cx, e).is_some_and(|outer| !is_declared_in(cx, local, outer));
    let ty = cx.ty(iter);
    let by_ref = matches!(ty.kind(), Kind::Ref(_, Mutability::Mut))
        || !can_move
        || !fields.is_empty()
        || is_again
        || after.iter().any(|&at| is_touched(at));
    let outer = cx.span(e);
    let target = cx.ty_adjusted(iter);
    let text = match target.kind() {
        _ if !by_ref => cx.text_in(iter, outer).to_owned(),
        Kind::Ref(inner, _) if !cx.is_sized(*inner) => {
            let derefs = cx.types.adjustments.get(&iter).into_iter().flatten();
            let derefs = derefs
                .filter(|step| matches!(step.kind, Adjust::Deref(_)))
                .count();
            format!(
                "&mut {}{}",
                "*".repeat(derefs),
                cx.text_at(iter, Prec::Prefix, outer)
            )
        }
        _ => format!("{}.by_ref()", cx.text_at(iter, Prec::Postfix, outer)),
    };
    let var = pats.first().map_or("_", |&p| cx.snippet(cx.pat_span(p)));
    let ExprKind::Loop { id, .. } = cx.kind(e) else {
        return;
    };
    let span = outer.with_hi(cx.span(init).hi);
    let finding = Finding::new(
        WHILE_LET_ON_ITERATOR,
        span,
        "this loop could be written as a `for` loop",
    );
    cx.lint(
        e,
        finding.suggest(
            "try",
            span,
            format!("{}for {var} in {text}", label(cx, *id)),
            Applicability::Exact,
        ),
    );
}

fn immutable_condition(cx: &BodyCx<'_>, cond: ExprId, body: ExprId) {
    if !cx.wants(WHILE_IMMUTABLE_CONDITION) || cx.constant(cond).is_some() || cx.is_constant(cond) {
        return;
    }
    let mut locals = Vec::new();
    let is_open = tree::any(cx.body, cond, &mut |e| {
        if let Some(local) = cx.local(e) {
            locals.push(local);
        }
        match cx.kind(e) {
            ExprKind::Call(..)
            | ExprKind::MethodCall { .. }
            | ExprKind::Await(_)
            | ExprKind::Err => true,
            ExprKind::Unary(UnOp::Deref, inner) => !matches!(cx.ty(*inner).kind(), Kind::Ref(..)),
            ExprKind::Path(_) => match cx.path_def(e) {
                Some(def) => matches!(
                    cx.hir.get_item(def).map(|item| &item.kind),
                    Some(ItemKind::Static { mutable: true, .. })
                ),
                None => false,
            },
            _ => cx.types.overloaded.contains_key(&e),
        }
    });
    let in_closure = |local: LocalId| {
        // One made before could change it.
        cx.around(cond)
            .any(|e| matches!(cx.kind(e), ExprKind::Closure(_)) && !is_declared_in(cx, local, e))
    };
    if is_open
        || locals.is_empty()
        || locals.iter().any(|&local| {
            in_closure(local)
                || mutation(cx, cond, local).is_some()
                || mutation(cx, body, local).is_some()
        })
        || tree::any(cx.body, body, &mut |e| {
            matches!(cx.kind(e), ExprKind::InlineAsm(_))
        })
    {
        return;
    }
    let message = "variables in the condition are not mutated in the loop body";
    let mut finding = Finding::new(WHILE_IMMUTABLE_CONDITION, cx.span(cond), message)
        .note("this may lead to an infinite or to a never running loop");
    if tree::any(cx.body, body, &mut |e| {
        matches!(cx.kind(e), ExprKind::Break { .. } | ExprKind::Return(_))
    }) {
        finding = finding
            .note("this loop contains `return`s or `break`s")
            .help("rewrite it as `if cond { loop { } }`");
    }
    cx.lint(cond, finding);
}

fn float_condition(cx: &BodyCx<'_>, cond: ExprId) {
    if cx.wants(WHILE_FLOAT)
        && let ExprKind::Binary(_, a, b) = cx.kind(cond)
        && [*a, *b]
            .iter()
            .all(|&e| matches!(cx.ty(e).kind(), Kind::Float(_)))
    {
        cx.lint(
            cond,
            Finding::new(
                WHILE_FLOAT,
                cx.span(cond),
                "while condition comparing floats",
            ),
        );
    }
}

/// `while !flag.load(Ordering::Acquire) {}`
fn spin(cx: &BodyCx<'_>, cond: ExprId, body: ExprId) {
    fn call(cx: &BodyCx<'_>, e: ExprId) -> ExprId {
        match cx.kind(e) {
            ExprKind::Block(
                Block {
                    stmts,
                    tail: Some(tail),
                    ..
                },
                _,
            ) if stmts.is_empty() => call(cx, *tail),
            ExprKind::Unary(_, inner) => call(cx, *inner),
            ExprKind::Binary(_, a, b) => match call(cx, *a) {
                a if matches!(cx.kind(a), ExprKind::MethodCall { .. }) => a,
                _ => call(cx, *b),
            },
            _ => e,
        }
    }
    if !cx.wants(MISSING_SPIN_LOOP)
        || !matches!(cx.kind(body), ExprKind::Block(block, _) if block.stmts.is_empty() && block.tail.is_none())
    {
        return;
    }
    let Some(method) = cx.method(call(cx, cond)) else {
        return;
    };
    if matches!(
        method.name,
        "load" | "compare_exchange" | "compare_exchange_weak"
    ) && cx
        .std_ty(cx.peel_refs(cx.ty(method.receiver)))
        .is_some_and(|name| name.starts_with("Atomic"))
    {
        let span = cx.span(body);
        let finding = Finding::new(
            MISSING_SPIN_LOOP,
            span,
            "busy-waiting loop should at least have a spin loop hint",
        );
        cx.lint(
            body,
            finding.suggest(
                "try",
                span,
                format!("{{ {}::hint::spin_loop() }}", cx.std()),
                Applicability::Exact,
            ),
        );
    }
}

/// `while !vec.is_empty() { let x = vec.pop().unwrap(); … }`
fn while_pop(cx: &BodyCx<'_>, cond: ExprId, body: ExprId) {
    if !cx.wants(MANUAL_WHILE_LET_SOME) {
        return;
    }
    let ExprKind::Unary(UnOp::Not, inner) = cx.kind(cond) else {
        return;
    };
    let Some(is_empty) = cx.std_method(*inner, "Vec::is_empty") else {
        return;
    };
    let is_pop = |e: ExprId| {
        matches!(cx.std_call(e), Some("Option::unwrap" | "Option::expect"))
            && (cx
                .method(e)
                .and_then(|m| cx.std_method(m.receiver, "Vec::pop")))
            .is_some_and(|pop| cx.same(pop.receiver, is_empty.receiver))
    };
    let ExprKind::Block(block, _) = cx.kind(body) else {
        return;
    };
    let (popped, pat, instead) = match block.stmts.first() {
        Some(Stmt {
            kind:
                StmtKind::Let {
                    pat,
                    init: Some(init),
                    ..
                },
            span,
            ..
        }) if is_pop(*init) => (*span, cx.snippet(cx.pat_span(*pat)), ""),
        Some(Stmt {
            kind: StmtKind::Expr(e),
            ..
        }) => {
            let (ExprKind::Call(_, args) | ExprKind::MethodCall { args, .. }) = cx.kind(*e) else {
                return;
            };
            let Some(&arg) = args.iter().find(|&&arg| is_pop(arg)) else {
                return;
            };
            (cx.span(arg), "element", "element")
        }
        _ => return,
    };
    let whole = cx.span(cond);
    let edits = vec![
        (
            whole,
            format!(
                "let Some({pat}) = {}.pop()",
                cx.text_in(is_empty.receiver, whole)
            ),
        ),
        (popped, instead.to_owned()),
    ];
    let finding = Finding::new(
        MANUAL_WHILE_LET_SOME,
        popped,
        "you seem to be trying to pop elements from a `Vec` in a loop",
    );
    cx.lint(
        cond,
        finding.suggest_all(
            "consider using a `while..let` loop",
            edits,
            Applicability::Exact,
        ),
    );
}

/// `for i in 0..x.len() { x[i] = 0 }` and `for x in &mut y { *x = 0 }`
fn fill(cx: &BodyCx<'_>, e: ExprId, found: &ForLoop) {
    if !cx.wants(MANUAL_SLICE_FILL) || !cx.msrv(1, 50) {
        return;
    }
    let ExprKind::Assign(to, value) = cx.kind(only(cx, found.body)) else {
        return;
    };
    let Some(local) = cx.pat_local(found.pat) else {
        return;
    };
    let is_slice = |ty: Type| {
        let ty = cx.peel_refs(ty);
        matches!(ty.kind(), Kind::Slice(_) | Kind::Array(..)) || cx.is(ty, "Vec")
    };
    if cx.span(*value).from_expansion()
        || !cx.is_pure(*value)
        || cx.uses(*value, local)
        || !cx.implements(cx.ty(*value), "Clone")
    {
        return;
    }
    let (slice, ty) = match cx.kind(*to) {
        ExprKind::Index(slice, index, _) if cx.local(*index) == Some(local) => {
            let Some(range) = cx.range(found.iter) else {
                return;
            };
            let (Some(start), Some(end)) = (range.start, range.end) else {
                return;
            };
            let is_whole = cx.method(end).is_some_and(|m| {
                m.name == "len"
                    && cx.local(m.receiver).is_some()
                    && cx.local(m.receiver) == cx.local(*slice)
            });
            if range.closed || !cx.is_lit(start, 0) || !is_whole || !is_slice(cx.ty(*slice)) {
                return;
            }
            (*slice, cx.ty(*slice))
        }
        ExprKind::Unary(UnOp::Deref, inner) if cx.local(*inner) == Some(local) => {
            let Kind::Ref(over, Mutability::Mut) = *cx.ty(found.iter).kind() else {
                return;
            };
            if !is_slice(over) {
                return;
            }
            match cx.kind(found.iter) {
                ExprKind::AddrOf(_, _, base) => (*base, over),
                _ => (found.iter, over),
            }
        }
        _ => return,
    };
    if !cx.implements(ty, "Clone") {
        return;
    }
    let span = cx.span(e);
    let how = if cx.has_comment(cx.span(found.body)) {
        Applicability::Maybe
    } else {
        Applicability::Exact
    };
    let text = format!(
        "{}.fill({});",
        cx.text_at(slice, Prec::Postfix, span),
        cx.text_in(*value, span)
    );
    cx.lint(
        e,
        Finding::new(MANUAL_SLICE_FILL, span, "manually filling a slice")
            .suggest("try", span, text, how),
    );
}

/// `for x in y.iter()`
fn explicit_iter(cx: &BodyCx<'_>, found: &ForLoop) {
    let iter = found.iter;
    let span = cx.span(iter);
    let Some(method) = cx.method(iter) else {
        return;
    };
    if span.from_expansion() || !method.args.is_empty() {
        return;
    }
    let steps = cx
        .types
        .adjustments
        .get(&method.receiver)
        .map_or(&[][..], |steps| steps);
    let ty = cx.ty(method.receiver);
    match method.name {
        "next" if cx.std_call(iter) == Some("Iterator::next") => {
            let message = "you are iterating over `Iterator::next()` which is an Option; this will compile but is \
                           probably not what you want";
            cx.lint(iter, Finding::new(ITER_NEXT_LOOP, span, message));
        }
        "into_iter"
            if cx.wants(EXPLICIT_INTO_ITER_LOOP)
                && cx.std_call(iter) == Some("IntoIterator::into_iter") =>
        {
            let borrow = |mutability| {
                if mutability == Mutability::Mut {
                    "&mut "
                } else {
                    "&"
                }
            };
            let prefix = match steps {
                [] => String::new(),
                [step] => match step.kind {
                    Adjust::Borrow(mutability) => borrow(mutability).to_owned(),
                    _ => return,
                },
                [first, second] => match (&first.kind, &second.kind) {
                    (Adjust::Deref(_), Adjust::Borrow(Mutability::Not)) if second.target == ty => {
                        String::new()
                    }
                    (Adjust::Deref(_), Adjust::Borrow(mutability)) => {
                        format!("{}*", borrow(*mutability))
                    }
                    _ => return,
                },
                _ => return,
            };
            let message = "it is more concise to loop over containers instead of using explicit iteration methods";
            let text = format!(
                "{prefix}{}",
                cx.text_at(method.receiver, Prec::Prefix, span)
            );
            let finding = Finding::new(EXPLICIT_INTO_ITER_LOOP, span, message);
            cx.lint(
                iter,
                finding.suggest(
                    "to write this more concisely, try",
                    span,
                    text,
                    Applicability::Exact,
                ),
            );
        }
        "iter" | "iter_mut" if cx.wants(EXPLICIT_ITER_LOOP) => {
            let result = cx.ty(iter);
            let gives = |ty: Type| cx.projection("IntoIterator", "IntoIter", ty) == Some(result);
            // The method has to be one for every type that `&…` does the same for.
            let is_known = matches!(
                cx.std_call(iter),
                Some(name) if !name.starts_with("Path")
            ) || cx.callee(iter).is_some_and(|def| {
                match cx.hir.get_item(def).map(|item| &item.kind) {
                    // What it gives has to live as long as what it's called on.
                    Some(ItemKind::Fn(f)) => (f.sig.output.as_ref())
                        .is_some_and(|ty| !cx.snippet(ty.span).replace("'_", "").contains('\'')),
                    _ => false,
                }
            });
            if !is_known {
                return;
            }
            let base = cx.peel_refs(ty);
            if cx.is(base, "Box") && !cx.msrv(1, 80) {
                return;
            }
            if let Kind::Array(..) = base.kind()
                && !cx.msrv(1, 53)
            {
                return;
            }
            let mutability = if method.name == "iter_mut" {
                Mutability::Mut
            } else {
                Mutability::Not
            };
            let prefix = if cx.is_copy(ty) && gives(ty) {
                ""
            } else if !matches!(ty.kind(), Kind::Ref(..)) && gives(Type::reference(ty, mutability))
            {
                if mutability == Mutability::Mut {
                    "&mut "
                } else {
                    "&"
                }
            } else if steps.is_empty() && gives(ty) {
                ""
            } else {
                return;
            };
            let message = "it is more concise to loop over references to containers instead of using explicit iteration methods";
            let text = format!(
                "{prefix}{}",
                cx.text_at(method.receiver, Prec::Prefix, span)
            );
            let finding = Finding::new(EXPLICIT_ITER_LOOP, span, message);
            cx.lint(
                iter,
                finding.suggest(
                    "to write this more concisely, try",
                    span,
                    text,
                    Applicability::Exact,
                ),
            );
        }
        _ => {}
    }
}

/// `for (_, value) in &map`
fn map_parts(cx: &BodyCx<'_>, found: &ForLoop) {
    if !cx.wants(FOR_KV_MAP) {
        return;
    }
    let PatKind::Tuple { pats, rest: None } = cx.pat(found.pat) else {
        return;
    };
    let &[key, value] = pats.as_slice() else {
        return;
    };
    let (map, ty) = match cx.kind(found.iter) {
        ExprKind::AddrOf(BorrowKind::Ref, _, map) => (*map, cx.ty(found.iter)),
        ExprKind::MethodCall { .. }
            if let Some(m) = cx.method(found.iter)
                && m.args.is_empty()
                && matches!(m.name, "iter" | "iter_mut") =>
        {
            (m.receiver, cx.ty_adjusted(m.receiver))
        }
        _ => (found.iter, cx.ty(found.iter)),
    };
    let Kind::Ref(over, mutability) = *ty.kind() else {
        return;
    };
    if !matches!(cx.std_ty(over), Some("HashMap" | "BTreeMap"))
        || cx.span(found.iter).from_expansion()
    {
        return;
    }
    let (pat, what, mutability) = if is_wild(cx, key, found.body) {
        (value, "value", mutability)
    } else if is_wild(cx, value, found.body) {
        (key, "key", Mutability::Not)
    } else {
        return;
    };
    let end = if mutability == Mutability::Mut {
        "_mut"
    } else {
        ""
    };
    let span = cx.span(found.iter);
    let edits = vec![
        (
            cx.pat_span(found.pat),
            cx.snippet(cx.pat_span(pat)).to_owned(),
        ),
        (
            span,
            format!("{}.{what}s{end}()", cx.text_at(map, Prec::Postfix, span)),
        ),
    ];
    let finding = Finding::new(
        FOR_KV_MAP,
        span,
        format!("you seem to want to iterate on a map's {what}s"),
    );
    cx.lint(
        found.iter,
        finding.suggest_all("use the corresponding method", edits, Applicability::Exact),
    );
}

/// `for i in 0..end { end = 5; }`
fn range_bound(cx: &BodyCx<'_>, found: &ForLoop) {
    if !cx.wants(MUT_RANGE_BOUND) {
        return;
    }
    let Some(range) = cx.range(found.iter) else {
        return;
    };
    let (Some(start), Some(end)) = (range.start, range.end) else {
        return;
    };
    for bound in [start, end] {
        let Some(local) = cx
            .local(bound)
            .filter(|&local| cx.body.local(local).mutable)
        else {
            continue;
        };
        let Some(at) = mutation(cx, found.body, local) else {
            continue;
        };
        // It leaves the loop right away.
        let block = cx.around(at).find_map(|e| match cx.kind(e) {
            ExprKind::Block(block, _) => Some(block),
            _ => None,
        });
        let leaves = block.is_some_and(|block| {
            let next = block
                .stmts
                .iter()
                .map(|stmt| stmt.span)
                .chain(block.tail.map(|tail| cx.span(tail)));
            next.into_iter()
                .find(|span| span.lo >= cx.span(at).hi)
                .is_some_and(|span| cx.snippet(span).starts_with("break"))
        });
        if !leaves {
            let finding = Finding::new(
                MUT_RANGE_BOUND,
                cx.span(at),
                "attempt to mutate range bound within loop",
            );
            cx.lint(at, finding.note("the range of the loop is unchanged"));
        }
    }
}

/// `for x in [y]`
fn single_element(cx: &BodyCx<'_>, e: ExprId, found: &ForLoop) {
    if !cx.wants(SINGLE_ELEMENT_LOOP) || cx.span(found.iter).from_expansion() {
        return;
    }
    let element = |e: ExprId| match cx.kind(e) {
        ExprKind::Array(elements) if elements.len() == 1 => Some(elements[0]),
        _ => None,
    };
    let (element, prefix) = match cx.kind(found.iter) {
        ExprKind::AddrOf(BorrowKind::Ref, mutability, array) => (
            element(*array),
            if *mutability == Mutability::Mut {
                "&mut "
            } else {
                "&"
            },
        ),
        ExprKind::Array(_) if cx.hir.edition_of(cx.def) >= urc_span::Edition::E2021 => {
            (element(found.iter), "")
        }
        ExprKind::MethodCall { .. } => {
            let Some(m) = cx.method(found.iter).filter(|m| m.args.is_empty()) else {
                return;
            };
            let prefix = match m.name {
                "iter" => "&",
                "iter_mut" => "&mut ",
                "into_iter" => "",
                _ => return,
            };
            (element(m.receiver), prefix)
        }
        _ => return,
    };
    let Some(element) = element else { return };
    let ExprKind::Block(block, _) = cx.kind(found.body) else {
        return;
    };
    if block.stmts.is_empty() && block.tail.is_none() || has_jump(cx, found.body) {
        return;
    }
    let span = cx.span(e);
    let pat_span = cx.pat_span(found.pat);
    let pat = match cx.pat(found.pat) {
        PatKind::Or(_) => format!("({})", cx.snippet(pat_span)),
        _ => cx.snippet(pat_span).to_owned(),
    };
    if let Some(range) = cx.range(element) {
        if range.start.is_some() {
            let text = cx.text_in(element, span);
            let message = format!("this loops only once with `{pat}` being `{text}`");
            let finding = Finding::new(SINGLE_ELEMENT_LOOP, cx.span(found.iter), message);
            let help = "did you mean to iterate over the range instead?";
            cx.lint(
                e,
                finding.suggest(help, cx.span(found.iter), text, Applicability::Unspecified),
            );
        } else {
            cx.lint(
                e,
                Finding::new(SINGLE_ELEMENT_LOOP, span, "for loop over a single element"),
            );
        }
        return;
    }
    let value = match prefix {
        "" => cx.text_in(element, span).to_owned(),
        _ => cx.text_at(element, Prec::Postfix, span),
    };
    let body = cx.text(found.body);
    let body = body
        .strip_prefix('{')
        .and_then(|body| body.strip_suffix('}'))
        .unwrap_or(body);
    let first = block
        .stmts
        .first()
        .map(|stmt| stmt.span)
        .or(block.tail.map(|tail| cx.span(tail)));
    let indent = first.map(|span| cx.indent(span)).unwrap_or_default();
    let text = format!("{{\n{indent}let {pat} = {prefix}{value};{body}}}");
    let finding = Finding::new(SINGLE_ELEMENT_LOOP, span, "for loop over a single element");
    cx.lint(e, finding.suggest("try", span, text, Applicability::Exact));
}

/// `for _ in x { vec.push(0) }`
fn same_push(cx: &BodyCx<'_>, found: &ForLoop) {
    if !cx.wants(SAME_ITEM_PUSH) || !matches!(cx.pat(found.pat), PatKind::Wild) {
        return;
    }
    let ExprKind::Block(block, _) = cx.kind(found.body) else {
        return;
    };
    let mut push = None;
    let mut others = Vec::new();
    for stmt in &block.stmts {
        match &stmt.kind {
            StmtKind::Expr(e) => match cx.std_method(*e, "Vec::push").filter(|_| stmt.semi) {
                Some(_) if push.is_some() => return,
                Some(m) => push = Some(m),
                None => others.push(*e),
            },
            StmtKind::Let { init, .. } => others.extend(init),
        }
    }
    others.extend(block.tail);
    let Some(push) = push else { return };
    let Some(vec) = cx.local(push.receiver) else {
        return;
    };
    let is_open = others.iter().any(|&e| {
        cx.uses(e, vec)
            || tree::any(cx.body, e, &mut |e| {
                matches!(
                    cx.kind(e),
                    ExprKind::Loop { .. } | ExprKind::Match { .. } | ExprKind::If { .. }
                )
            })
    });
    let item = push.args[0];
    let is_const = |e: ExprId| {
        matches!(cx.kind(e), ExprKind::Lit(_))
            || matches!(cx.path_res(e), Some(Res::Def(DefKind::Const, _)))
    };
    let is_same = is_const(item)
        || cx.local(item).is_some_and(|local| {
            let pat = cx.body.local(local).pat;
            !cx.body.local(local).mutable
                && matches!(cx.let_with(pat), Some((Some(init), _)) if is_const(init))
        });
    if is_open || !is_same || !cx.implements(cx.ty(item), "Clone") {
        return;
    }
    let outer = cx.span(found.body);
    let (vec, item) = (cx.text_in(push.receiver, outer), cx.text_in(item, outer));
    let other = match cx.msrv(1, 82) {
        true => format!(
            "or `{vec}.extend({}::iter::repeat_n({item}, SIZE))`",
            cx.std()
        ),
        false => format!("or `{vec}.resize(NEW_SIZE, {item})`"),
    };
    let message = "it looks like the same item is being pushed into this `Vec`";
    let finding = Finding::new(SAME_ITEM_PUSH, cx.span(push.receiver), message);
    cx.lint(
        push.receiver,
        finding
            .help(format!("consider using `vec![{item};SIZE]`"))
            .help(other),
    );
}

/// `for x in y { if let Some(x) = x { … } }`
fn flatten(cx: &BodyCx<'_>, e: ExprId, found: &ForLoop) {
    if !cx.wants(MANUAL_FLATTEN) || !cx.msrv(1, 29) || cx.span(found.iter).from_expansion() {
        return;
    }
    let inner = only(cx, found.body);
    let ExprKind::If {
        cond,
        then,
        els: None,
    } = cx.kind(inner)
    else {
        return;
    };
    let ExprKind::Let { pat, init } = cx.kind(*cond) else {
        return;
    };
    let PatKind::Binding { local, .. } = cx.pat(found.pat) else {
        return;
    };
    let PatKind::TupleStruct { path, pats, .. } = cx.pat(*pat) else {
        return;
    };
    let (Some(name @ ("Some" | "Ok")), [value]) = (cx.variant(path), pats.as_slice()) else {
        return;
    };
    if cx.local(*init) != Some(*local)
        || cx.uses(*then, *local)
        || cx.is_refutable(*value)
        || cx.span(*then).from_expansion()
    {
        return;
    }
    let span = cx.span(e);
    let copied = match cx.ty(*init).kind() {
        Kind::Ref(inner, _) if matches!(inner.kind(), Kind::Ref(..)) => ".copied()",
        _ => "",
    };
    let body = cx.span(found.body);
    let how = if cx.has_comment(body) {
        Applicability::Maybe
    } else {
        Applicability::Exact
    };
    let edits = vec![
        (
            cx.span(found.iter),
            format!("{}{copied}.flatten()", iterator_text(cx, found.iter, span)),
        ),
        (
            cx.pat_span(found.pat),
            cx.snippet(cx.pat_span(*value)).to_owned(),
        ),
        (body, dedent(cx.text(*then))),
    ];
    let message = format!(
        "unnecessary `if let` since only the `{name}` variant of the iterator element is used"
    );
    let help = "try `.flatten()` and remove the `if let` statement in the for loop";
    let finding = Finding::new(MANUAL_FLATTEN, span, message).note_at(cx.span(inner), help);
    cx.lint(e, finding.suggest_all("try", edits, how));
}

/// One level less of indentation, but for the first line.
pub fn dedent(text: &str) -> String {
    if text.contains("\"\n") || text.matches('"').count() % 2 == 1 {
        return text.to_owned();
    }
    let mut lines = text.lines();
    let mut out = lines.next().unwrap_or_default().to_owned();
    for line in lines {
        out.push('\n');
        out.push_str(
            line.strip_prefix("    ")
                .or(line.strip_prefix('\t'))
                .unwrap_or(line),
        );
    }
    out
}

/// `for x in y { if f(x) { return Some(x) } } None`
fn find(cx: &BodyCx<'_>, e: ExprId, found: &ForLoop) {
    if !cx.wants(MANUAL_FIND) {
        return;
    }
    let ExprKind::If {
        cond,
        then,
        els: None,
    } = cx.kind(only(cx, found.body))
    else {
        return;
    };
    let &[local] = cx.bindings(found.pat).as_slice() else {
        return;
    };
    let ExprKind::Block(then, None) = cx.kind(*then) else {
        return;
    };
    let (
        [
            Stmt {
                kind: StmtKind::Expr(ret),
                semi: true,
                ..
            },
        ],
        None,
    ) = (then.stmts.as_slice(), then.tail)
    else {
        return;
    };
    let ExprKind::Return(Some(value)) = cx.kind(*ret) else {
        return;
    };
    let Some(("Some", inner)) = cx.wrapped(*value) else {
        return;
    };
    let by_value = cx.body.pats.iter().all(|pat| !matches!(pat.kind, PatKind::Binding { mode: BindingMode::Ref { .. }, local: l, .. } if l == local));
    if cx.local(inner) != Some(local)
        || !by_value
        || cx.can_leave(*cond)
        || cx.is_refutable(found.pat)
        || matches!(cx.kind(*cond), ExprKind::Let { .. })
        || cx.body.local(local).mutable
    {
        return;
    }
    // Nothing but `None` comes after it.
    let Some(block) = cx.parent(e) else { return };
    let ExprKind::Block(body, None) = cx.kind(block) else {
        return;
    };
    let is_closure = cx.role(block) == Role::Closure;
    if !is_closure && (block != cx.body.value || !matches!(cx.body.kind, BodyKind::Fn)) {
        return;
    }
    let is_stmt = |stmt: Option<&Stmt>| matches!(stmt, Some(Stmt { kind: StmtKind::Expr(found), .. }) if *found == e);
    let last = match (body.stmts.as_slice(), body.tail) {
        ([.., _], Some(tail)) if is_stmt(body.stmts.last()) => tail,
        (
            [
                ..,
                before,
                Stmt {
                    kind: StmtKind::Expr(ret),
                    ..
                },
            ],
            None,
        ) if is_stmt(Some(before)) => match cx.kind(*ret) {
            ExprKind::Return(Some(value)) => *value,
            _ => return,
        },
        _ => return,
    };
    if !cx.is_none(last) {
        return;
    }
    let outer = cx.span(e);
    let end = match cx.stmt_of(last) {
        Some(span) => span,
        None => match cx.real_parent(last) {
            Some(parent) if parent != block => cx.stmt_of(parent).unwrap_or(cx.span(parent)),
            _ => cx.span(last),
        },
    };
    let (name, test) = (cx.text_in(inner, outer), cx.text_in(*cond, outer));
    let mut text = iterator_text(cx, found.iter, outer);
    let deref = matches!(cx.pat(found.pat), PatKind::Ref(inner, _) if matches!(cx.pat(*inner), PatKind::Binding { .. }));
    if !matches!(cx.pat(found.pat), PatKind::Binding { .. }) && !deref {
        text += &format!(".map(|{}| {name})", cx.snippet(cx.pat_span(found.pat)));
    }
    let is_copy = cx.is_copy(cx.ty(inner));
    let how = if is_copy {
        Applicability::Exact
    } else {
        Applicability::Maybe
    };
    let refs = match (is_copy, deref) {
        (true, true) => "&&",
        (true, false) => "&",
        _ => "",
    };
    text += &format!(".find(|{refs}{name}| {test})");
    if is_copy && deref {
        text += ".copied()";
    }
    if cx.is_adjusted(inner) {
        text += ".map(|v| v as _)";
    }
    let span = outer.with_hi(end.hi);
    let mut finding = Finding::new(
        MANUAL_FIND,
        span,
        "manual implementation of `Iterator::find`",
    );
    if !is_copy {
        finding = finding.note("you may need to dereference some variables");
    }
    cx.lint(
        e,
        finding.suggest("replace with an iterator", span, text, how),
    );
}

/// `for (_, x) in y.enumerate()`, and the same for `y.enumerate().map(|(_, x)| …)`.
pub fn unused_index(cx: &BodyCx<'_>, pat: PatId, iter: ExprId, body: ExprId, param: Option<&Ty>) {
    if !cx.wants(UNUSED_ENUMERATE_INDEX) || !cx.is(cx.ty(iter), "Enumerate") {
        return;
    }
    let PatKind::Tuple { pats, rest: None } = cx.pat(pat) else {
        return;
    };
    let &[index, value] = pats.as_slice() else {
        return;
    };
    let call = cx.initializer(iter);
    let Some(m) = cx.std_method(call, "Iterator::enumerate") else {
        return;
    };
    if !is_wild(cx, index, body) || cx.span(call).from_expansion() {
        return;
    }
    if call != iter {
        // It has to be the only use.
        let Some(local) = cx.local(iter) else { return };
        if cx.count_uses(cx.body.value, local) != 1 {
            return;
        }
    }
    let mut edits = vec![
        (cx.pat_span(pat), cx.snippet(cx.pat_span(value)).to_owned()),
        (cx.span(call).with_lo(cx.span(m.receiver).hi), String::new()),
    ];
    match param.map(|ty| &ty.kind) {
        None | Some(TyKind::Infer) => {}
        Some(TyKind::Tup(tys)) if tys.len() == 2 => {
            edits.push((param.unwrap().span, cx.snippet(tys[1].span).to_owned()))
        }
        _ => return,
    }
    let span = cx.span(call).with_lo(m.name_span.lo);
    let finding = Finding::new(
        UNUSED_ENUMERATE_INDEX,
        span,
        "you seem to use `.enumerate()` and immediately discard the index",
    );
    cx.lint(
        call,
        finding.suggest_all(
            "remove the `.enumerate()` call",
            edits,
            Applicability::Exact,
        ),
    );
}

/// `y.enumerate().map(|(_, x)| …)`
pub fn adapter(cx: &BodyCx<'_>, e: ExprId, m: &crate::cx::Method<'_>) {
    let Some(name) = cx
        .std_call(e)
        .and_then(|name| name.strip_prefix("Iterator::"))
    else {
        return;
    };
    let f = match name {
        "for_each" | "all" | "any" | "filter_map" | "find_map" | "flat_map" | "map"
        | "try_for_each" | "reduce" => m.args.first(),
        "fold" | "try_fold" => m.args.get(1),
        _ => return,
    };
    let Some(&f) = f else { return };
    let ExprKind::Closure(id) = cx.kind(f) else {
        return;
    };
    let closure = &cx.body.closures[id.index()];
    if let [(pat, ty)] = closure.params.as_slice()
        && !matches!(name, "reduce" | "try_for_each")
    {
        unused_index(cx, *pat, m.receiver, closure.body, ty.as_ref());
    }
    if matches!(
        name,
        "for_each" | "all" | "any" | "try_for_each" | "reduce" | "fold" | "try_fold"
    ) && cx.wants(NEVER_LOOP)
    {
        never::adapter(cx, e, m.receiver, closure.body);
    }
}

/// `for (i, c) in s.chars().enumerate() { s[i..] }`
fn char_positions(cx: &BodyCx<'_>, found: &ForLoop) {
    if !cx.wants(CHAR_INDICES_AS_BYTE_INDICES) {
        return;
    }
    let Some(enumerate) = cx.std_method(found.iter, "Iterator::enumerate") else {
        return;
    };
    let Some(chars) = cx.std_method(enumerate.receiver, "str::chars") else {
        return;
    };
    let (index, is_pair) = match cx.pat(found.pat) {
        PatKind::Tuple { pats, rest: None } if pats.len() == 2 => (cx.pat_local(pats[0]), false),
        PatKind::Binding { .. } => (cx.pat_local(found.pat), true),
        _ => return,
    };
    let Some(index) = index else { return };
    let mut uses = Vec::new();
    tree::any(cx.body, found.body, &mut |e| {
        match cx.kind(e) {
            ExprKind::Field(base, name)
                if is_pair && name.name.as_str() == "0" && cx.local(*base) == Some(index) =>
            {
                uses.push(e)
            }
            _ if !is_pair && cx.local(e) == Some(index) => uses.push(e),
            _ => {}
        }
        false
    });
    for used in uses {
        let mut at = used;
        let mut parent = cx.parent(at);
        while let Some(e) = parent
            && cx.range(e).is_some()
        {
            at = e;
            parent = cx.parent(e);
        }
        let Some(parent) = parent else { continue };
        let is_text = |e: ExprId| {
            let ty = cx.peel_refs(cx.ty_adjusted(e));
            matches!(ty.kind(), Kind::Str) || cx.is(ty, "String")
        };
        let message = match cx.kind(parent) {
            ExprKind::Index(base, ..)
                if cx.role(at) != Role::Receiver
                    && is_text(*base)
                    && cx.same(*base, chars.receiver) =>
            {
                "indexing into a string with a character position where a byte index is expected"
            }
            ExprKind::MethodCall {
                receiver, segment, ..
            } if at != *receiver
                && is_text(*receiver)
                && cx.same(*receiver, chars.receiver)
                && matches!(
                    segment.ident.as_str(),
                    "ceil_char_boundary"
                        | "floor_char_boundary"
                        | "get"
                        | "get_mut"
                        | "get_unchecked"
                        | "get_unchecked_mut"
                        | "index"
                        | "index_mut"
                        | "is_char_boundary"
                        | "slice_mut_unchecked"
                        | "slice_unchecked"
                        | "split_at"
                        | "split_at_checked"
                        | "split_at_mut"
                        | "split_at_mut_checked"
                ) =>
            {
                "passing a character position to a method that expects a byte index"
            }
            _ => continue,
        };
        let calls = cx.span(found.iter).with_lo(chars.name_span.lo);
        let finding = Finding::new(CHAR_INDICES_AS_BYTE_INDICES, cx.span(used), message)
            .note("a character can take up more than one byte, so they are not interchangeable")
            .note_at(calls, "position comes from the enumerate iterator")
            .suggest(
                "consider using `.char_indices()` instead",
                calls,
                "char_indices()",
                Applicability::Maybe,
            );
        cx.lint(used, finding);
    }
}

/// `todo!()` and the like say that the loop isn't finished.
fn is_todo(cx: &BodyCx<'_>, e: ExprId) -> bool {
    let mut expn = cx.span(e).ctxt.outer_expn();
    while expn != ExpnId::ROOT {
        let data = expn.data();
        if data.name.as_str() == "todo" {
            return cx.inputs.std_names.is_std_crate(data.def_crate);
        }
        expn = data.parent;
    }
    false
}
