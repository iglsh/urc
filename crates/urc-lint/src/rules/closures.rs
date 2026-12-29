//! Closures that only call something. After clippy's `eta_reduction` and `redundant_closure_call`.

use super::loops::{enclosing_loop, uses_around};
use crate::cx::{BodyCx, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree;
use urc_hir::*;
use urc_ty::collect::ClosureKind as Calls;
use urc_ty::{FnSig as Sig, Predicate, Ty as Type, TyKind as Kind};

/// Looks at the closures among the arguments of a call.
pub fn arguments(cx: &BodyCx<'_>, e: ExprId) {
    if !cx.wants(REDUNDANT_CLOSURE) && !cx.wants(REDUNDANT_CLOSURE_FOR_METHOD_CALLS) {
        return;
    }
    let (args, skip) = match cx.kind(e) {
        ExprKind::Call(_, args) => (args, 0),
        ExprKind::MethodCall { args, .. } => (args, 1),
        _ => return,
    };
    for (at, &arg) in args.iter().enumerate() {
        if let ExprKind::Closure(id) = cx.kind(arg)
            && !cx.is_macro(arg)
        {
            closure(cx, e, at + skip, arg, &cx.body.closures[id.index()]);
        }
    }
}

/// What a function asks of the closures it's given: their inputs, as it writes them.
fn expected(cx: &BodyCx<'_>, call: ExprId, at: usize) -> Option<(Calls, Vec<Type>)> {
    let def = cx.callee(call)?;
    if !matches!(cx.hir.def_kind(def), DefKind::Fn | DefKind::AssocFn) {
        return None;
    }
    let &param = cx.tcx.fn_sig(def).inputs().get(at)?;
    if let Kind::FnPtr(sig) = param.kind() {
        return Some((Calls::Fn, sig.inputs().to_vec()));
    }
    let mut owner = Some(def);
    while let Some(def) = owner {
        for predicate in cx.tcx.predicates_of(def).iter() {
            if let Predicate::Trait(of) = predicate
                && of.self_ty() == param
                && let Some(calls) = cx.tcx.fn_trait_kind(of.def)
                && let Kind::Tuple(inputs) = of.args.ty(1).kind()
            {
                return Some((calls, inputs.as_slice().to_vec()));
            }
        }
        owner = cx
            .hir
            .parent(def)
            .filter(|&of| matches!(cx.hir.def_kind(of), DefKind::Impl { .. } | DefKind::Trait));
    }
    None
}

/// Whether a type could have lifetimes in it.
fn has_lifetimes(cx: &BodyCx<'_>, ty: Type) -> bool {
    let mut found = false;
    ty.walk(&mut |ty| {
        found |= match *ty.kind() {
            Kind::Ref(..) | Kind::Dynamic(..) => true,
            Kind::Adt(def, _) => match cx.hir.get_item(def).map(|item| &item.kind) {
                Some(
                    ItemKind::Struct { generics, .. }
                    | ItemKind::Union { generics, .. }
                    | ItemKind::Enum { generics, .. },
                ) => !generics.lifetimes.is_empty(),
                _ => true,
            },
            _ => false,
        }
    });
    found
}

/// Whether a function takes any lifetime where one is asked for, which it doesn't if it's
/// a lifetime of its type, or one of a type parameter.
fn takes_any(cx: &BodyCx<'_>, def: DefId, sig: Sig, wanted: &[Type]) -> bool {
    if !wanted.iter().any(|&ty| has_lifetimes(cx, ty)) {
        return true;
    }
    let Some(ItemKind::Fn(f)) = cx.hir.get_item(def).map(|item| &item.kind) else {
        return false;
    };
    let fits = |wanted: Type, taken: Type, written: &Ty| {
        if !has_lifetimes(cx, wanted) {
            return true;
        }
        let mut is_general = false;
        taken.walk(&mut |ty| is_general |= matches!(ty.kind(), Kind::Param(..) | Kind::Alias(..)));
        let mut wants_general = false;
        wanted.walk(&mut |ty| {
            wants_general |= matches!(ty.kind(), Kind::Param(..) | Kind::Alias(..))
        });
        // `&T` asked for and `&U` taken: the lifetime is the reference's.
        let both_refs = matches!((wanted.kind(), taken.kind()), (Kind::Ref(a, _), Kind::Ref(b, _))
            if !has_lifetimes(cx, *a) && !matches!(b.kind(), Kind::Alias(..)));
        if is_general && !both_refs && !(wants_general && wanted.kind() == taken.kind()) {
            return false;
        }
        let text = cx.snippet(written.span);
        !text.is_empty() && lifetimes(text).all(|name| name == "'_" || is_late(cx, f, name))
    };
    let written = &f.sig.inputs;
    written.len() == wanted.len()
        && wanted
            .iter()
            .zip(sig.inputs())
            .zip(written)
            .all(|((&wanted, &taken), written)| fits(wanted, taken, written))
        && f.sig
            .output
            .as_ref()
            .is_none_or(|output| !cx.snippet(output.span).contains("'static"))
}

fn lifetimes(text: &str) -> impl Iterator<Item = &str> {
    text.match_indices('\'').map(|(at, _)| {
        let end = text[at + 1..]
            .find(|c: char| !c.is_alphanumeric() && c != '_')
            .map_or(text.len(), |len| at + 1 + len);
        &text[at..end]
    })
}

/// Whether it's one of the function's lifetimes that nothing else says something about.
fn is_late(cx: &BodyCx<'_>, f: &FnItem, name: &str) -> bool {
    let is_bound = |bound: &GenericBound| match bound {
        GenericBound::Outlives(_) | GenericBound::Captures(_) => true,
        GenericBound::Trait { trait_ref, .. } => cx.snippet(trait_ref.path.span).contains(name),
    };
    f.generics
        .lifetimes
        .iter()
        .any(|lifetime| lifetime.as_str() == name || lifetime.as_str() == &name[1..])
        && f.generics.outlives.is_empty()
        && !f
            .generics
            .predicates
            .iter()
            .any(|predicate| match predicate {
                WherePredicate::Bound { ty, bounds } => {
                    cx.snippet(ty.span).contains(name) || bounds.iter().any(is_bound)
                }
                WherePredicate::Eq { .. } => true,
            })
}

fn closure(cx: &BodyCx<'_>, call: ExprId, at: usize, e: ExprId, closure: &ClosureData) {
    if closure.ret.is_some() || closure.kind != ClosureKind::Closure || closure.of_closure {
        return;
    }
    if closure.params.iter().any(|(_, ty)| {
        ty.as_ref()
            .is_some_and(|ty| !matches!(ty.kind, TyKind::Infer))
    }) {
        return;
    }
    let (span, body) = (cx.span(e), closure.body);
    if cx.is_macro(body) {
        let is_vec = closure.params.is_empty()
            && cx.text(e).split_whitespace().collect::<String>() == "||vec![]";
        if is_vec && cx.is(cx.ty(body), "Vec") {
            let krate = if cx.inputs.is_no_std() {
                "alloc"
            } else {
                "std"
            };
            let finding = Finding::new(REDUNDANT_CLOSURE, span, "redundant closure");
            let help = "replace the closure with `Vec::new`";
            cx.lint(
                e,
                finding.suggest(
                    help,
                    span,
                    format!("{krate}::vec::Vec::new"),
                    Applicability::Exact,
                ),
            );
        }
        return;
    }
    if cx.is_adjusted(body) || cx.has_comment(span) {
        return;
    }
    let is_passed = |(pat, arg): (&(PatId, Option<Ty>), ExprId)| {
        let is_plain = matches!(cx.pat(pat.0), PatKind::Binding { mode: BindingMode::Value { mutable: false }, local, sub: None }
            if cx.local(arg) == Some(*local));
        is_plain && cx.ty(arg) == cx.ty_adjusted(arg)
    };
    match cx.kind(body) {
        ExprKind::Call(f, args)
            if matches!(
                cx.kind(*f),
                ExprKind::Path(QPath::Resolved(..) | QPath::TypeRelative(..))
            ) =>
        {
            if closure.params.len() == args.len()
                && closure
                    .params
                    .iter()
                    .zip(args.iter().copied())
                    .all(is_passed)
            {
                function(cx, call, at, e, body, *f);
            }
        }
        ExprKind::MethodCall {
            receiver,
            args,
            segment,
            ..
        } => {
            let given = std::iter::once(*receiver).chain(args.iter().copied());
            if closure.params.len() == 1 + args.len()
                && closure.params.iter().zip(given).all(is_passed)
            {
                method(cx, call, at, e, body, segment);
            }
        }
        _ => {}
    }
}

fn is_plain_fn(cx: &BodyCx<'_>, def: DefId, sig: Sig) -> bool {
    !sig.unsafe_ && !crate::attrs::has(cx.inputs.attributes_of(def), "track_caller")
}

/// Whether a function gives something that lives longer than what the call it's for does with it.
fn wants_shorter(cx: &BodyCx<'_>, call: ExprId, def: DefId) -> bool {
    let is_open = matches!(cx.kind(call), ExprKind::MethodCall { receiver, .. } if !matches!(cx.kind(*receiver), ExprKind::Path(_)));
    is_open
        && matches!(cx.hir.get_item(def).map(|item| &item.kind), Some(ItemKind::Fn(f))
            if f.sig.output.as_ref().is_some_and(|output| cx.snippet(output.span).contains("'static")))
}

/// `|x| f(x)`
fn function(cx: &BodyCx<'_>, call: ExprId, at: usize, e: ExprId, body: ExprId, f: ExprId) {
    if !cx.wants(REDUNDANT_CLOSURE) {
        return;
    }
    let raw = cx.ty(f);
    let ty = cx.peel_refs(raw);
    if matches!(cx.std_ty(ty), Some("Arc" | "Rc")) || cx.ty(body).is_never() {
        return;
    }
    let wanted = expected(cx, call, at);
    let mut kind = Calls::Fn;
    let what = match *ty.kind() {
        Kind::FnDef(def, args) => {
            let sig = cx.tcx.fn_sig(def);
            let mut is_open = false;
            args.walk_tys(&mut |ty| is_open |= matches!(ty.kind(), Kind::Param(..)));
            if !is_plain_fn(cx, def, sig) || is_open || wants_shorter(cx, call, def) {
                return;
            }
            match &wanted {
                Some((_, wanted)) if takes_any(cx, def, sig, wanted) => {}
                None if !sig
                    .subst(args)
                    .inputs()
                    .iter()
                    .any(|&ty| has_lifetimes(cx, ty)) => {}
                _ => return,
            }
            match cx.hir.def_kind(def) {
                DefKind::Ctor(CtorOf::Variant, _) => "tuple variant",
                DefKind::Ctor(CtorOf::Struct, _) => "tuple struct",
                DefKind::AssocFn => match cx.hir.get_item(def).map(|item| &item.kind) {
                    Some(ItemKind::Fn(f)) if f.sig.has_self => "method",
                    _ => "associated function",
                },
                _ => "function",
            }
        }
        Kind::FnPtr(sig) if !sig.unsafe_ => "function",
        Kind::Closure(of, _) => {
            let Some(Some(made)) = cx
                .types
                .closures
                .get(of.index as usize)
                .filter(|_| of.owner == cx.body.owner)
            else {
                return;
            };
            kind = made.kind;
            // It has lifetimes of its own.
            if wanted
                .as_ref()
                .is_none_or(|(_, wanted)| wanted.iter().any(|&ty| has_lifetimes(cx, ty)))
            {
                return;
            }
            "function"
        }
        Kind::Param(..) | Kind::Adt(..) | Kind::Dynamic(..) => {
            let Some((_, wanted)) = &wanted else { return };
            if wanted.iter().any(|&ty| has_lifetimes(cx, ty))
                || matches!(ty.kind(), Kind::Adt(..)) && !cx.is(ty, "Box")
            {
                return;
            }
            let inputs: Vec<Type> = match cx.kind(body) {
                ExprKind::Call(_, args) => args.iter().map(|&arg| cx.ty(arg)).collect(),
                _ => return,
            };
            let inputs = Type::tuple(&inputs);
            let calls = |name: &str| {
                cx.tcx
                    .lang_item(name)
                    .is_some_and(|trait_| cx.holds(trait_, ty, &[inputs]))
            };
            kind = match () {
                _ if calls("fn") => Calls::Fn,
                _ if calls("fn_mut") => Calls::FnMut,
                _ if calls("fn_once") => Calls::FnOnce,
                _ => return,
            };
            "function"
        }
        _ => return,
    };
    let mut text = cx.text_in(f, cx.span(e)).to_owned();
    if let Some(local) = cx.local(f) {
        let (_, after) = uses_around(cx, e, local);
        let place = cx.pat_span(cx.body.local(local).pat);
        let is_again = enclosing_loop(cx, e).is_some_and(|outer| {
            let span = cx.span(outer);
            !(span.lo <= place.lo && place.hi <= span.hi)
        });
        if !after.is_empty() || is_again {
            match kind {
                Calls::FnMut => text = format!("&mut {text}"),
                Calls::Fn
                    if !matches!(raw.kind(), Kind::Ref(..))
                        && !matches!(ty.kind(), Kind::FnPtr(_)) =>
                {
                    text = format!("&{text}")
                }
                _ => {}
            }
        }
    }
    let span = cx.span(e);
    let help = format!("replace the closure with the {what} itself");
    cx.lint(
        e,
        Finding::new(REDUNDANT_CLOSURE, span, "redundant closure").suggest(
            help,
            span,
            text,
            Applicability::Exact,
        ),
    );
}

/// `|x| x.f()`
fn method(
    cx: &BodyCx<'_>,
    call: ExprId,
    at: usize,
    e: ExprId,
    body: ExprId,
    segment: &PathSegment,
) {
    if !cx.wants(REDUNDANT_CLOSURE_FOR_METHOD_CALLS) {
        return;
    }
    let Some(callee) = cx.types.type_dependent.get(&body) else {
        return;
    };
    let sig = cx.tcx.fn_sig(callee.def);
    if !is_plain_fn(cx, callee.def, sig) {
        return;
    }
    match expected(cx, call, at) {
        Some((_, wanted)) if takes_any(cx, callee.def, sig, &wanted) => {}
        None if !sig
            .subst(callee.args)
            .inputs()
            .iter()
            .any(|&ty| has_lifetimes(cx, ty)) => {}
        _ => return,
    }
    let Some(of) = cx.hir.parent(callee.def) else {
        return;
    };
    let (path, is_near) = match cx.hir.get_item(of).map(|item| &item.kind) {
        Some(ItemKind::Trait(_)) => (cx.hir.name(of).as_str().to_owned(), true),
        Some(ItemKind::Impl(implementation)) => {
            let ty = cx.tcx.type_of(of).subst(callee.args);
            let _ = implementation;
            match ty.kind() {
                Kind::Adt(def, _) => (
                    cx.hir.name(*def).as_str().to_owned(),
                    matches!(
                        cx.std_ty(ty),
                        Some("Option" | "Result" | "Vec" | "String" | "Box")
                    ),
                ),
                Kind::Bool
                | Kind::Char
                | Kind::Int(_)
                | Kind::Uint(_)
                | Kind::Float(_)
                | Kind::Str => (ty.to_string(), true),
                _ => (format!("<{ty}>"), !has_lifetimes(cx, ty)),
            }
        }
        _ => return,
    };
    let span = cx.span(e);
    let args = match &segment.args {
        Some(args) => format!("::{}", cx.snippet(args.span)),
        None => String::new(),
    };
    let text = format!("{path}::{}{args}", segment.ident.name);
    let how = if is_near {
        Applicability::Exact
    } else {
        Applicability::Maybe
    };
    let finding = Finding::new(
        REDUNDANT_CLOSURE_FOR_METHOD_CALLS,
        span,
        "redundant closure",
    );
    cx.lint(
        e,
        finding.suggest(
            "replace the closure with the method itself",
            span,
            text,
            how,
        ),
    );
}

/// `(|| x)()`
pub fn called(cx: &BodyCx<'_>, e: ExprId, f: ExprId) {
    if !cx.wants(REDUNDANT_CLOSURE_CALL) || cx.span(e).ctxt != cx.span(f).ctxt {
        return;
    }
    let ExprKind::Closure(id) = cx.kind(f) else {
        return;
    };
    let closure = &cx.body.closures[id.index()];
    let returns = tree::any(cx.body, closure.body, &mut |e| {
        matches!(
            cx.kind(e),
            ExprKind::Return(_)
                | ExprKind::Match {
                    source: MatchSource::Try,
                    ..
                }
        )
    });
    if closure.kind != ClosureKind::Closure
        || closure.of_closure
        || returns
        || cx.is_macro(e) && !closure.params.is_empty()
    {
        return;
    }
    let mut whole = e;
    let mut body = closure.body;
    while let Some(parent) = cx.parent(whole)
        && matches!(cx.kind(parent), ExprKind::Call(of, _) if *of == whole)
        && let ExprKind::Closure(id) = cx.kind(cx.peel_blocks(body))
    {
        whole = parent;
        body = cx.body.closures[id.index()].body;
    }
    let span = cx.span(whole);
    let finding = Finding::new(
        REDUNDANT_CLOSURE_CALL,
        span,
        "try not to call a closure in the expression where it is declared",
    );
    if !closure.params.is_empty() {
        cx.lint(whole, finding);
        return;
    }
    let text = match cx.kind(body) {
        ExprKind::Block(
            Block {
                stmts,
                tail: Some(tail),
                ..
            },
            None,
        ) if stmts.is_empty() => cx.text_at(*tail, Prec::Postfix, span),
        _ => cx.text_at(body, Prec::Prefix, span),
    };
    cx.lint(
        whole,
        finding.suggest("try doing something like", span, text, Applicability::Exact),
    );
}

/// `let f = |x| …; y = f(1);`
pub fn called_once(cx: &BodyCx<'_>, block: ExprId, stmts: &[Stmt]) {
    if !cx.wants(REDUNDANT_CLOSURE_CALL) {
        return;
    }
    for pair in stmts.windows(2) {
        if let StmtKind::Let {
            pat,
            init: Some(init),
            ..
        } = &pair[0].kind
            && let ExprKind::Closure(_) = cx.kind(*init)
            && let Some(local) = cx.pat_local(*pat)
            && let StmtKind::Expr(second) = pair[1].kind
            && let ExprKind::Assign(_, call) = cx.kind(second)
            && let ExprKind::Call(f, _) = cx.kind(*call)
            && cx.local(*f) == Some(local)
            && cx.count_uses(block, local) == 1
        {
            let message = "closure called just once immediately after it was declared";
            cx.lint(
                second,
                Finding::new(REDUNDANT_CLOSURE_CALL, cx.span(second), message),
            );
        }
    }
}
