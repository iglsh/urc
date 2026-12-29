//! Loops over the indices of something.

use super::counters::{Counter, counters};
use super::{is_declared_in, mutation};
use crate::cx::{BodyCx, ForLoop, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree;
use urc_hir::*;
use urc_span::Span;
use urc_ty::{Ty as Type, TyKind as Kind};

#[derive(Clone, Copy, PartialEq)]
enum Root {
    Local(LocalId),
    Def(DefId),
}

struct Uses<'b, 'a> {
    cx: &'b BodyCx<'a>,
    var: LocalId,
    /// What's indexed by just the variable, and where.
    direct: Vec<(Root, ExprId, Span)>,
    is_indirect: bool,
    referenced: Vec<Root>,
    mutated: Vec<Root>,
    is_used_otherwise: bool,
}

fn root(cx: &BodyCx<'_>, e: ExprId) -> Option<Root> {
    match cx.path_res(e)? {
        Res::Local(local) => Some(Root::Local(LocalId(local))),
        Res::Def(DefKind::Static { .. } | DefKind::Const, def) => Some(Root::Def(def)),
        _ => None,
    }
}

impl Uses<'_, '_> {
    /// Whether what's inside has to be looked at too.
    fn index(&mut self, e: ExprId, base: ExprId, index: ExprId, mutable: bool) -> bool {
        let cx = self.cx;
        let mut used = 0;
        let mut is_direct = true;
        let mut span = cx.span(e);
        let mut note = |index: ExprId| {
            let is_used = cx.uses(index, self.var);
            if is_used {
                used += 1;
                is_direct &= matches!(cx.kind(index), ExprKind::Path(_));
            }
            is_used
        };
        note(index);
        let mut nested = base;
        while let ExprKind::Index(inner, index, _) = cx.kind(nested)
            && note(*index)
        {
            span = cx.span(nested);
            nested = *inner;
        }
        let mut at = nested;
        while let ExprKind::Index(inner, ..) | ExprKind::Field(inner, _) = cx.kind(at) {
            at = *inner;
        }
        match used {
            0 => return true,
            1 => {}
            _ => self.is_used_otherwise = true,
        }
        if let Some(root) = root(cx, at) {
            if mutable {
                self.mutated.push(root);
            }
            if !is_direct {
                self.is_indirect = true;
            } else if !self
                .direct
                .iter()
                .any(|(of, e, _)| *of == root && cx.same(*e, nested))
            {
                self.direct.push((root, nested, span));
            }
            return false;
        }
        if matches!(cx.kind(at), ExprKind::Repeat(..) | ExprKind::Array(_)) {
            self.is_indirect = true;
            return false;
        }
        true
    }

    fn walk(&mut self, e: ExprId, mutable: bool) {
        let cx = self.cx;
        match cx.kind(e) {
            ExprKind::MethodCall { receiver, args, .. }
                if matches!(cx.std_call(e), Some("Index::index" | "IndexMut::index_mut"))
                    && !self.index(e, *receiver, args[0], mutable) =>
            {
                return;
            }
            ExprKind::Index(base, index, _) if !self.index(e, *base, *index, mutable) => return,
            ExprKind::Path(_) => {
                if cx.local(e) == Some(self.var) {
                    self.is_used_otherwise = true;
                } else if let Some(root) = root(cx, e) {
                    self.referenced.push(root);
                }
                return;
            }
            _ => {}
        }
        let is_mut = |ty: Type| matches!(ty.kind(), Kind::Ref(_, Mutability::Mut));
        match cx.kind(e) {
            ExprKind::Assign(a, b) | ExprKind::AssignOp(_, a, b) => {
                self.walk(*a, true);
                self.walk(*b, false);
            }
            ExprKind::AddrOf(_, mutability, inner) => {
                self.walk(*inner, mutable || *mutability == Mutability::Mut)
            }
            ExprKind::Call(f, args) => {
                self.walk(*f, mutable);
                args.iter()
                    .for_each(|&arg| self.walk(arg, is_mut(cx.ty_adjusted(arg))));
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.walk(*receiver, is_mut(cx.ty_adjusted(*receiver)));
                args.iter()
                    .for_each(|&arg| self.walk(arg, is_mut(cx.ty_adjusted(arg))));
            }
            _ => {
                let mut inside = Vec::new();
                tree::children(cx.body, e, &mut |child, _| inside.push(child));
                inside
                    .into_iter()
                    .for_each(|child| self.walk(child, mutable));
            }
        }
    }
}

/// `for i in 0..x.len() { x[i] }`
pub fn check(cx: &BodyCx<'_>, found: &ForLoop) {
    if !cx.wants(NEEDLESS_RANGE_LOOP) {
        return;
    }
    let Some(range) = cx.range(found.iter) else {
        return;
    };
    let Some(start) = range.start else { return };
    let PatKind::Binding { local: var, .. } = cx.pat(found.pat) else {
        return;
    };
    let mut uses = Uses {
        cx,
        var: *var,
        direct: Vec::new(),
        is_indirect: false,
        referenced: Vec::new(),
        mutated: Vec::new(),
        is_used_otherwise: false,
    };
    uses.walk(found.body, false);
    let &[(indexed, e, at)] = uses.direct.as_slice() else {
        return;
    };
    if uses.is_indirect || uses.referenced.contains(&indexed) {
        return;
    }
    if matches!(indexed, Root::Local(local) if is_declared_in(cx, local, found.body)) {
        return;
    }
    let ty = cx.ty(e);
    let inner = cx.peel_refs(ty);
    if !matches!(inner.kind(), Kind::Slice(_) | Kind::Array(..))
        && !matches!(
            cx.std_ty(inner),
            Some("Vec" | "VecDeque" | "HashMap" | "BTreeMap")
        )
    {
        return;
    }
    let is_mutated = uses.mutated.contains(&indexed);
    let mentions = |e: ExprId| tree::any(cx.body, e, &mut |e| root(cx, e) == Some(indexed));
    let outer = cx.span(found.iter);
    let is_zero = cx.is_lit(start, 0);
    let skip = match is_zero {
        true => String::new(),
        false if is_mutated && mentions(start) => return,
        false => format!(".skip({})", cx.text_in(start, outer)),
    };
    let mut is_sum = false;
    let take = match range.end {
        Some(end) => {
            let mut count = end;
            if let ExprKind::Binary(BinOpKind::Add, a, b) = cx.kind(end) {
                if cx.same(start, *a) {
                    (count, is_sum) = (*b, true);
                } else if cx.same(start, *b) {
                    (count, is_sum) = (*a, true);
                }
            }
            let is_len = cx
                .method(end)
                .is_some_and(|m| m.name == "len" && root(cx, m.receiver) == Some(indexed));
            let is_whole = match (cx.int_lit(end), ty.kind()) {
                (Some(end), Kind::Array(_, len)) => len
                    .try_to_usize()
                    .is_some_and(|len| end + u128::from(range.closed) >= len as u128),
                _ => false,
            };
            if is_len || is_whole {
                String::new()
            } else if is_mutated && mentions(count) {
                return;
            } else if range.closed {
                format!(".take({} + 1)", cx.text_at(count, Prec::Sum, outer))
            } else {
                format!(".take({})", cx.text_in(count, outer))
            }
        }
        None => String::new(),
    };
    let (borrow, method) = if is_mutated {
        ("mut ", "iter_mut")
    } else {
        ("", "iter")
    };
    let is_all = take.is_empty();
    let (first, second) = if is_sum { (skip, take) } else { (take, skip) };
    let name = cx.body.local(*var).name.as_str();
    let what = cx.text_in(e, cx.span(found.body));
    let only = if uses.is_used_otherwise { "" } else { "only " };
    let message = format!("the loop variable `{name}` is {only}used to index `{what}`");
    let finding =
        Finding::new(NEEDLESS_RANGE_LOOP, outer, message).note_at(at, "for this index operation");
    let pat = cx.pat_span(found.pat);
    let finding = if uses.is_used_otherwise {
        let edits = vec![
            (pat, format!("({name}, <item>)")),
            (
                outer,
                format!("{what}.{method}().enumerate(){first}{second}"),
            ),
        ];
        finding.suggest_all(
            "consider using an iterator and `.enumerate()`",
            edits,
            Applicability::Placeholders,
        )
    } else {
        let iter = match is_zero && is_all {
            true => format!("&{borrow}{what}"),
            false => format!("{what}.{method}(){first}{second}"),
        };
        finding.suggest_all(
            "consider using an iterator",
            vec![(pat, "<item>".to_owned()), (outer, iter)],
            Applicability::Placeholders,
        )
    };
    cx.lint(found.iter, finding);
}

/// What's added to or taken from an index.
struct Offset {
    text: String,
    is_minus: bool,
}

fn plus(a: &str, b: &str) -> String {
    match (a, b) {
        ("0", _) => b.to_owned(),
        (_, "0") => a.to_owned(),
        _ => format!("{a} + {b}"),
    }
}

fn minus(a: &str, b: &str) -> String {
    match (a, b) {
        (_, "0") => a.to_owned(),
        _ if a == b => "0".to_owned(),
        _ if b.contains(' ') => format!("{a} - ({b})"),
        _ => format!("{a} - {b}"),
    }
}

/// `for i in a..b { x[i] = y[i + 1] }`
pub fn copy(cx: &BodyCx<'_>, e: ExprId, found: &ForLoop) -> bool {
    if !cx.wants(MANUAL_MEMCPY) {
        return false;
    }
    let Some(range) = cx.range(found.iter) else {
        return false;
    };
    let (Some(start), Some(end)) = (range.start, range.end) else {
        return false;
    };
    let Some(var) = cx.pat_local(found.pat) else {
        return false;
    };
    let mut assignments = Vec::new();
    match cx.kind(found.body) {
        ExprKind::Block(block, _) => {
            assignments.extend(block.stmts.iter().filter_map(|stmt| match stmt.kind {
                StmtKind::Expr(e) => Some(e),
                _ => None,
            }));
            assignments.extend(block.tail);
        }
        _ => assignments.push(found.body),
    }
    if !assignments
        .iter()
        .any(|&e| matches!(cx.kind(e), ExprKind::Assign(..)))
    {
        return false;
    }
    let counters = counters(cx, e, found);
    assignments.retain(|&e| {
        !matches!(cx.kind(e), ExprKind::AssignOp(_, to, _) if cx.local(*to).is_some_and(|to| counters.iter().any(|c| c.local == to)))
    });
    let copies: Option<Vec<String>> = assignments
        .iter()
        .map(|&e| copied(cx, e, var, &counters, start, end, range.closed))
        .collect();
    let Some(copies) = copies.filter(|copies| !copies.is_empty()) else {
        return false;
    };
    let span = cx.span(e);
    let finding = Finding::new(
        MANUAL_MEMCPY,
        span,
        "it looks like you're manually copying between slices",
    );
    cx.lint(
        e,
        finding.suggest(
            "try replacing the loop by",
            span,
            copies.join("\n    "),
            Applicability::Unspecified,
        ),
    );
    true
}

fn copied(
    cx: &BodyCx<'_>,
    e: ExprId,
    var: LocalId,
    counters: &[Counter],
    start: ExprId,
    end: ExprId,
    closed: bool,
) -> Option<String> {
    let ExprKind::Assign(to, from) = cx.kind(e) else {
        return None;
    };
    let from = match cx.method(*from) {
        Some(m) if m.name == "clone" && m.args.is_empty() => m.receiver,
        _ => *from,
    };
    let outer = cx.span(e);
    let (ExprKind::Index(to, to_index, _), ExprKind::Index(from, from_index, _)) =
        (cx.kind(*to), cx.kind(from))
    else {
        return None;
    };
    let element = |e: ExprId| {
        let ty = cx.peel_refs(cx.ty(e));
        match *ty.kind() {
            Kind::Slice(ty) | Kind::Array(ty, _) => Some(ty),
            Kind::Adt(_, args) if cx.is(ty, "Vec") => Some(args.ty(0)),
            _ => None,
        }
    };
    let (ty, _) = (element(*to)?, element(*from)?);
    if cx.uses(*to, var) || cx.uses(*from, var) || cx.local(*to) == cx.local(*from) {
        return None;
    }
    // The variables of the loop: itself, or one that counts from somewhere else.
    let base = |e: ExprId| -> Option<Option<ExprId>> {
        let local = cx.local(e)?;
        if local == var {
            return Some(None);
        }
        counters
            .iter()
            .find(|counter| counter.local == local)
            .map(|counter| Some(counter.start))
    };
    let offset = |e: ExprId, is_minus: bool| match cx.kind(e) {
        ExprKind::Lit(_) => cx.int_lit(e).map(|value| Offset {
            text: value.to_string(),
            is_minus,
        }),
        ExprKind::Path(_) if base(e).is_none() => Some(Offset {
            text: cx.text_in(e, outer).to_owned(),
            is_minus,
        }),
        _ => None,
    };
    let split = |index: ExprId| match cx.kind(index) {
        ExprKind::Binary(BinOpKind::Add, a, b) => match (base(*a), base(*b)) {
            (Some(of), _) => Some((of, offset(*b, false)?)),
            (_, Some(of)) => Some((of, offset(*a, false)?)),
            _ => None,
        },
        ExprKind::Binary(BinOpKind::Sub, a, b) => Some((base(*a)?, offset(*b, true)?)),
        ExprKind::Path(_) => Some((
            base(index)?,
            Offset {
                text: "0".to_owned(),
                is_minus: false,
            },
        )),
        _ => None,
    };
    let around = cx.span(start);
    let (first, last) = (cx.text_in(start, around), cx.text_in(end, cx.span(end)));
    let part = |slice: ExprId, index: ExprId| -> Option<(String, bool)> {
        let (of, offset) = split(index)?;
        let apply = |text: &str| {
            if offset.is_minus {
                minus(text, &offset.text)
            } else {
                plus(text, &offset.text)
            }
        };
        let (from, mut to) = match of {
            None => (apply(first), apply(last)),
            Some(counter) => {
                let counter = cx.text_in(counter, cx.span(counter));
                (apply(counter), minus(&plus(&apply(last), counter), first))
            }
        };
        let is_len = cx.method(end).is_some_and(|m| {
            m.name == "len"
                && cx.local(m.receiver).is_some()
                && cx.local(m.receiver) == cx.local(slice)
        });
        if is_len {
            if to == last {
                to.clear();
            }
        } else if closed {
            to = plus(&to, "1");
        }
        let from = if from == "0" { String::new() } else { from };
        let paren = |text: String| {
            if text.contains(' ') {
                format!("({text})")
            } else {
                text
            }
        };
        let text = cx.text_in(slice, outer);
        let is_array = match (
            cx.peel_refs(cx.ty(slice)).kind(),
            cx.int_lit(start),
            cx.int_lit(end),
        ) {
            (Kind::Array(_, len), Some(a), Some(b)) => {
                len.try_to_usize().map(|len| len as u128)
                    == Some((b + u128::from(closed)).saturating_sub(a))
            }
            _ => false,
        };
        Some(match is_array || from.is_empty() && to.is_empty() {
            true => (text.to_owned(), true),
            false => (format!("{text}[{}..{}]", paren(from), paren(to)), false),
        })
    };
    let (to_text, _) = part(*to, *to_index)?;
    let (from_text, is_whole) = part(*from, *from_index)?;
    let from_text =
        match is_whole && !matches!(cx.peel_refs(cx.ty(*from)).kind(), Kind::Array(_, _)) {
            true => format!("{from_text}[..]"),
            false => from_text,
        };
    // Something else in the loop could change what's copied.
    if cx
        .local(*from)
        .is_some_and(|local| mutation(cx, *to, local).is_some())
    {
        return None;
    }
    let method = if cx.is_copy(ty) {
        "copy_from_slice"
    } else {
        "clone_from_slice"
    };
    Some(format!("{to_text}.{method}(&{from_text});"))
}
