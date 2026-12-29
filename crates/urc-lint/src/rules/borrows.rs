//! `&` and `*` that the compiler would add or undo itself. After clippy's `dereference`,
//! `needless_borrows_for_generic_args`, `needless_borrowed_ref`, `borrow_deref_ref` and
//! `reference`.

use crate::cx::{BodyCx, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{Role, SpanExt};
use urc_hir::*;
use urc_span::Symbol;
use urc_ty::typeck::{Adjust, Adjustment};
use urc_ty::{Args, GenericArg as TyArg, Predicate, Ty as Type, TyKind as Kind};

/// Where a value ends up.
struct Site<'a> {
    /// What passes it on there, or the value itself.
    child: ExprId,
    parent: Option<ExprId>,
    adjustments: &'a [Adjustment],
    /// Whether other branches have to have the same type.
    is_unified: bool,
    /// Whether it goes through a block on its way.
    is_moved: bool,
    /// Whether a macro has it in what it writes.
    is_mixed: bool,
}

/// How far the type that's wanted says itself what a coercion has to lead to.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Stability {
    None,
    Reborrow,
    Deref,
}

enum State {
    /// A `&` that's undone at once, with how many more of them may follow.
    Borrowed {
        count: usize,
        message: &'static str,
        stability: Stability,
        field: Option<Symbol>,
    },
    Borrow(Mutability),
    Reborrow(Mutability),
    /// `*` that would happen by itself, after an `&` or without.
    Deref(Option<Mutability>),
    DerefField {
        name: Symbol,
    },
    Method {
        changed: usize,
        is_function: bool,
        mutability: Mutability,
    },
}

#[derive(Clone, Copy)]
enum Op {
    Method {
        is_function: bool,
        mutability: Mutability,
    },
    Deref,
    AddrOf(Mutability),
}

fn site<'a>(cx: &'a BodyCx<'_>, e: ExprId) -> Site<'a> {
    let mut site = Site {
        child: e,
        parent: cx.parent(e),
        adjustments: &[],
        is_unified: false,
        is_moved: false,
        is_mixed: false,
    };
    loop {
        if site.adjustments.is_empty() {
            site.adjustments = steps(cx, site.child).unwrap_or_default();
        }
        let Some(parent) = site.parent else {
            return site;
        };
        match cx.role(site.child) {
            Role::Tail if matches!(cx.kind(parent), ExprKind::Block(..)) => {}
            Role::Then | Role::Else => site.is_unified = true,
            Role::Arm => {
                site.is_unified |=
                    matches!(cx.kind(parent), ExprKind::Match { arms, .. } if arms.len() > 1);
            }
            _ => return site,
        }
        site.is_moved = true;
        site.is_mixed |= cx.span(parent).ctxt != cx.span(e).ctxt;
        site.child = parent;
        site.parent = cx.parent(parent);
    }
}

fn steps<'a>(cx: &'a BodyCx<'_>, e: ExprId) -> Option<&'a [Adjustment]> {
    let steps = cx.types.adjustments.get(&e)?.as_slice();
    (!steps.is_empty()).then_some(steps)
}

fn operator(cx: &BodyCx<'_>, e: ExprId) -> Option<(Op, ExprId)> {
    match cx.kind(e) {
        ExprKind::AddrOf(BorrowKind::Ref, mutability, inner) => {
            Some((Op::AddrOf(*mutability), *inner))
        }
        ExprKind::Unary(UnOp::Deref, inner)
            if matches!(cx.ty_adjusted(*inner).kind(), Kind::Ref(..))
                || cx.types.overloaded.contains_key(&e) =>
        {
            Some((Op::Deref, *inner))
        }
        ExprKind::MethodCall { receiver, args, .. } if args.is_empty() => {
            let mutability = match cx.std_call(e)? {
                "Deref::deref" => Mutability::Not,
                "DerefMut::deref_mut" => Mutability::Mut,
                _ => return None,
            };
            Some((
                Op::Method {
                    is_function: false,
                    mutability,
                },
                *receiver,
            ))
        }
        ExprKind::Call(f, args)
            if matches!(cx.kind(*f), ExprKind::Path(QPath::Resolved(None, _))) =>
        {
            let mutability = match cx.std_call(e)? {
                "Deref::deref" => Mutability::Not,
                "DerefMut::deref_mut" => Mutability::Mut,
                _ => return None,
            };
            Some((
                Op::Method {
                    is_function: true,
                    mutability,
                },
                *args.first()?,
            ))
        }
        _ => None,
    }
}

pub fn check(cx: &BodyCx<'_>, e: ExprId) {
    if !(cx.wants(NEEDLESS_BORROW)
        || cx.wants(EXPLICIT_AUTO_DEREF)
        || cx.wants(EXPLICIT_DEREF_METHODS))
    {
        return;
    }
    if cx.is_macro(e) || operator(cx, e).is_none() {
        return;
    }
    // The outermost operator starts, and looks at those in it.
    if let Some(parent) = cx.parent(e)
        && !cx.is_macro(parent)
        && operator(cx, parent).is_some_and(|(_, inner)| inner == e)
    {
        return;
    }
    let mut state: Option<(State, ExprId, Type)> = None;
    let mut at = e;
    loop {
        let found = if cx.is_macro(at) {
            None
        } else {
            operator(cx, at)
        };
        let Some((op, inner)) = found else {
            if let Some((state, first, adjusted)) = state {
                report(cx, at, state, first, adjusted);
            }
            return;
        };
        state = step(cx, at, inner, op, state);
        at = inner;
    }
}

fn has_field(cx: &BodyCx<'_>, ty: Type, name: Symbol) -> bool {
    match *ty.kind() {
        Kind::Adt(def, _) => {
            let adt = cx.tcx.adt_def(def);
            adt.variants.len() == 1
                && adt.variants[0]
                    .fields
                    .iter()
                    .any(|field| field.name == name)
        }
        _ => false,
    }
}

/// `*x` in `(*x).name`
fn field_of(cx: &BodyCx<'_>, site: &Site<'_>) -> Option<Symbol> {
    match cx.kind(site.parent?) {
        ExprKind::Field(_, name) => Some(name.name),
        _ => None,
    }
}

fn step(
    cx: &BodyCx<'_>,
    e: ExprId,
    inner: ExprId,
    op: Op,
    state: Option<(State, ExprId, Type)>,
) -> Option<(State, ExprId, Type)> {
    let Some((state, first, adjusted)) = state else {
        return begin(cx, e, inner, op);
    };
    match (state, op) {
        (
            State::Method {
                changed,
                mutability,
                ..
            },
            Op::Method { is_function, .. },
        ) => {
            let changed = changed + !derefs_to_self(cx.ty(e), cx.ty(inner)) as usize;
            Some((
                State::Method {
                    changed,
                    is_function,
                    mutability,
                },
                first,
                adjusted,
            ))
        }
        (
            State::Borrowed {
                count,
                message,
                stability,
                field,
            },
            Op::AddrOf(_),
        ) if count != 0 => Some((
            State::Borrowed {
                count: count - 1,
                message,
                stability,
                field,
            },
            first,
            adjusted,
        )),
        (state @ State::Borrowed { stability, .. }, Op::AddrOf(mutability)) => {
            report(cx, e, state, first, adjusted);
            (stability == Stability::Deref).then_some((State::Borrow(mutability), e, adjusted))
        }
        (
            State::Borrowed {
                count,
                message,
                stability,
                field,
            },
            Op::Deref,
        ) => {
            report(
                cx,
                e,
                State::Borrowed {
                    count,
                    message,
                    stability,
                    field,
                },
                first,
                adjusted,
            );
            match field {
                Some(name) if !has_field(cx, cx.ty(inner), name) => {
                    Some((State::DerefField { name }, e, adjusted))
                }
                _ => None,
            }
        }
        (State::Borrow(mutability), Op::Deref) => {
            let state = match cx.ty(inner).kind() {
                Kind::Ref(..) => State::Reborrow(mutability),
                _ => State::Deref(Some(mutability)),
            };
            Some((state, first, adjusted))
        }
        (State::Reborrow(mutability), Op::Deref) => {
            Some((State::Deref(Some(mutability)), first, adjusted))
        }
        (state @ State::Deref(_), Op::Deref) => Some((state, first, adjusted)),
        (State::DerefField { name }, Op::Deref) if !has_field(cx, cx.ty(inner), name) => {
            Some((State::DerefField { name }, first, adjusted))
        }
        (state, _) => {
            report(cx, e, state, first, adjusted);
            None
        }
    }
}

fn derefs_to_self(result: Type, arg: Type) -> bool {
    match (result.kind(), arg.kind()) {
        (Kind::Ref(result, _), Kind::Ref(arg, _)) => result == arg,
        _ => false,
    }
}

fn is_manually_drop(cx: &BodyCx<'_>, ty: Type) -> bool {
    cx.is(ty, "ManuallyDrop")
}

/// Whether a coercion goes through a `ManuallyDrop`, which may not happen by itself.
fn through_manually_drop(cx: &BodyCx<'_>, ty: Type, steps: &[Adjustment]) -> bool {
    is_manually_drop(cx, ty) || steps.iter().any(|step| is_manually_drop(cx, step.target))
}

fn begin(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, op: Op) -> Option<(State, ExprId, Type)> {
    let site = site(cx, e);
    let adjusted = site.adjustments.last().map_or(cx.ty(e), |step| step.target);
    if site.is_mixed
        || site
            .parent
            .is_some_and(|parent| cx.span(parent).ctxt != cx.span(e).ctxt && !cx.is_made_up(parent))
    {
        return None;
    }
    let mutability = match op {
        Op::Deref => {
            if let Some(name) = field_of(cx, &site) {
                let is_plain = !site.is_moved
                    && !has_field(cx, cx.ty(inner), name)
                    && !is_manually_drop(cx, cx.ty(inner));
                return is_plain.then_some((State::DerefField { name }, e, adjusted));
            }
            let is_told = matches!(cx.ty(inner).kind(), Kind::Ref(..))
                && cx.role(site.child) != Role::Receiver
                && stability(cx, &site) == Stability::Deref;
            return is_told.then_some((State::Deref(None), e, adjusted));
        }
        Op::Method {
            is_function,
            mutability,
        } => {
            let is_wanted =
                cx.is_on(e, EXPLICIT_DEREF_METHODS) && (is_function || !is_in_chain(cx, e));
            let changed = !derefs_to_self(cx.ty(e), cx.ty(inner)) as usize;
            return is_wanted.then_some((
                State::Method {
                    changed,
                    is_function,
                    mutability,
                },
                e,
                adjusted,
            ));
        }
        Op::AddrOf(mutability) => mutability,
    };
    let mut derefs = 0;
    let mut steps = site.adjustments.iter();
    let next = loop {
        match steps.next() {
            Some(step) if !matches!(step.kind, Adjust::Deref(_)) => break Some(step),
            Some(step) => {
                derefs += 1;
                if !matches!(step.target.kind(), Kind::Ref(..)) {
                    break steps.next();
                }
            }
            None => break None,
        }
    };
    let stability = stability(cx, &site);
    let is_place = field_of(cx, &site).is_some() || is_called(cx, &site);
    let can_borrow = !site.is_moved
        && match site.parent {
            Some(_)
                if field_of(cx, &site).is_some()
                    && matches!(cx.kind(inner), ExprKind::Field(..)) =>
            {
                !through_manually_drop(cx, cx.ty(e), site.adjustments)
            }
            Some(_) if is_place => true,
            Some(call) if cx.role(site.child) == Role::Receiver => finds_same(cx, call, adjusted),
            _ => false,
        };
    let undone =
        "this expression creates a reference which is immediately dereferenced by the compiler";
    let (required, message) = match next {
        _ if can_borrow && derefs == 1 => (
            1,
            "this expression borrows a value the compiler would automatically borrow",
        ),
        _ if can_borrow => (1, undone),
        Some(step)
            if matches!(step.kind, Adjust::Borrow(Mutability::Mut))
                && stability == Stability::None =>
        {
            (3, undone)
        }
        _ => (2, undone),
    };
    if derefs >= required {
        let field = field_of(cx, &site).filter(|_| !site.is_moved);
        return Some((
            State::Borrowed {
                count: derefs - required,
                message,
                stability,
                field,
            },
            e,
            adjusted,
        ));
    }
    let is_simple = |step: &Adjustment| matches!(step.kind, Adjust::Deref(_) | Adjust::Borrow(_));
    (stability == Stability::Deref && next.is_none_or(is_simple) && steps.all(is_simple))
        .then_some((State::Borrow(mutability), e, adjusted))
}

fn is_called(cx: &BodyCx<'_>, site: &Site<'_>) -> bool {
    cx.role(site.child) == Role::Callee
}

/// Whether a method call finds the same method if the receiver's `&` goes.
fn finds_same(cx: &BodyCx<'_>, call: ExprId, adjusted: Type) -> bool {
    let Some(callee) = cx.types.type_dependent.get(&call) else {
        return false;
    };
    let Some(of) = cx
        .hir
        .parent(callee.def)
        .filter(|&of| cx.hir.def_kind(of) == DefKind::Trait)
    else {
        return true;
    };
    let &Kind::Ref(inner, _) = adjusted.kind() else {
        return true;
    };
    let takes_ref = cx
        .tcx
        .fn_sig(callee.def)
        .inputs()
        .first()
        .is_some_and(|ty| matches!(ty.kind(), Kind::Ref(..)));
    let ty = if takes_ref { inner } else { adjusted };
    let name = cx.hir.name(callee.def);
    let rest: Vec<Type> = callee
        .args
        .as_slice()
        .iter()
        .skip(1)
        .filter_map(|arg| arg.as_ty())
        .collect();
    let own = cx.tcx.generics_of(of).own_count().saturating_sub(1);
    if matches!(ty.kind(), Kind::Ref(..)) && cx.holds(of, ty, &rest[..own.min(rest.len())])
        || cx.inherent_method(ty, name.as_str()).is_some()
    {
        return false;
    }
    // Another trait may have a method with that name.
    let mut scope = Some(cx.def);
    while let Some(def) = scope {
        if let Some(traits) = cx.hir.traits_in_scope.get(&def) {
            let is_other = |of: &DefId| {
                cx.tcx
                    .assoc_item(*of, name, true)
                    .is_some_and(|found| found != callee.def)
            };
            return !traits.iter().any(is_other);
        }
        scope = cx.hir.parent(def);
    }
    true
}

fn is_in_chain(cx: &BodyCx<'_>, e: ExprId) -> bool {
    if let Some(m) = cx.method(e)
        && matches!(cx.kind(m.receiver), ExprKind::MethodCall { .. })
    {
        return true;
    }
    let Some(parent) = cx.parent(e) else {
        return false;
    };
    match cx.kind(parent) {
        ExprKind::MethodCall { .. } => cx.role(e) == Role::Receiver,
        ExprKind::Index(base, ..) => *base == e,
        ExprKind::Match {
            source: MatchSource::Try,
            ..
        }
        | ExprKind::Field(..)
        | ExprKind::Await(_) => true,
        ExprKind::Call(..) => cx.is_made_up(parent),
        _ => false,
    }
}

fn stability(cx: &BodyCx<'_>, site: &Site<'_>) -> Stability {
    let Some(parent) = site.parent else {
        return match cx.body.kind {
            BodyKind::Fn => of_type(cx.normalize(cx.tcx.fn_sig(cx.def).output()), true),
            _ => match cx.hir.get_item(cx.def).map(|item| &item.kind) {
                Some(ItemKind::Const { ty, .. } | ItemKind::Static { ty, .. }) => of_written(ty),
                _ => Stability::None,
            },
        };
    };
    match (cx.kind(parent), cx.role(site.child)) {
        (_, Role::Init) => match cx.let_of(site.child) {
            Some((_, Some(ty))) => of_written(ty),
            _ => Stability::None,
        },
        (ExprKind::Return(_), _)
            if !cx
                .around(parent)
                .any(|e| matches!(cx.kind(e), ExprKind::Closure(_))) =>
        {
            match cx.body.kind {
                BodyKind::Fn => of_type(cx.tcx.fn_sig(cx.def).output(), true),
                _ => Stability::None,
            }
        }
        (ExprKind::Call(f, _), Role::Arg(index)) => match *cx.ty(*f).kind() {
            Kind::FnDef(def, _) => cx
                .tcx
                .fn_sig(def)
                .inputs()
                .get(index as usize)
                .map_or(Stability::None, |&ty| of_type(ty, false)),
            Kind::Closure(..) => closure_param(cx, *f, index as usize),
            Kind::FnPtr(sig) => sig
                .inputs()
                .get(index as usize)
                .map_or(Stability::None, |&ty| of_type(ty, false)),
            _ => Stability::None,
        },
        (ExprKind::MethodCall { .. }, Role::Arg(index)) => match cx.callee(parent) {
            Some(def) => cx
                .tcx
                .fn_sig(def)
                .inputs()
                .get(index as usize + 1)
                .map_or(Stability::None, |&ty| of_type(ty, false)),
            None => Stability::None,
        },
        (ExprKind::Struct { fields, .. }, Role::Part) => {
            let at = fields.iter().position(|field| field.expr == site.child);
            let field = (|| {
                let index = *cx.types.struct_fields.get(&parent)?.get(at?)?;
                let (_, variant) = cx.types.variant_of_expr(parent)?;
                let Kind::Adt(def, _) = cx.ty(parent).kind() else {
                    return None;
                };
                cx.tcx
                    .adt_def(*def)
                    .variants
                    .get(variant)?
                    .fields
                    .get(index)
                    .map(|field| field.ty)
            })();
            field.map_or(Stability::None, |ty| of_type(ty, false))
        }
        _ => Stability::None,
    }
}

/// The type that a closure's parameter is written with.
fn closure_param(cx: &BodyCx<'_>, f: ExprId, index: usize) -> Stability {
    match cx.kind(cx.initializer(f)) {
        ExprKind::Closure(id) => match cx.body.closures[id.index()].params.get(index) {
            Some((_, Some(ty))) => of_written(ty),
            _ => Stability::None,
        },
        _ => Stability::None,
    }
}

fn of_type(ty: Type, is_output: bool) -> Stability {
    let Kind::Ref(mut ty, _) = *ty.kind() else {
        return Stability::None;
    };
    while let Kind::Ref(inner, _) = *ty.kind() {
        ty = inner;
    }
    match ty.kind() {
        Kind::Param(..) if is_output => Stability::Deref,
        Kind::Param(..) | Kind::Infer(..) | Kind::Error | Kind::Dynamic(..) => Stability::Reborrow,
        Kind::Alias(urc_ty::AliasKind::Projection, _) if is_output || !ty.has_params() => {
            Stability::Deref
        }
        Kind::Alias(..) => Stability::Reborrow,
        Kind::Adt(..) if !is_output && ty.has_params() => Stability::Reborrow,
        _ => Stability::Deref,
    }
}

fn of_written(ty: &Ty) -> Stability {
    let TyKind::Ref(_, _, ty) = &ty.kind else {
        return Stability::None;
    };
    let mut ty = &**ty;
    while let TyKind::Ref(_, _, inner) = &ty.kind {
        ty = inner;
    }
    match &ty.kind {
        TyKind::Path(QPath::Resolved(_, path)) => {
            match path.segments.last().and_then(|s| s.args.as_ref()) {
                Some(args) if args.args.iter().any(has_infer) => Stability::Reborrow,
                _ => Stability::Deref,
            }
        }
        TyKind::Slice(_)
        | TyKind::Array(..)
        | TyKind::Ptr(..)
        | TyKind::FnPtr(..)
        | TyKind::Never
        | TyKind::Tup(_)
        | TyKind::Path(_)
        | TyKind::Pat(..) => Stability::Deref,
        _ => Stability::Reborrow,
    }
}

fn has_infer(arg: &GenericArg) -> bool {
    fn ty(t: &Ty) -> bool {
        match &t.kind {
            TyKind::Infer | TyKind::Opaque { .. } | TyKind::Err => true,
            TyKind::Ref(_, _, t) | TyKind::Ptr(_, t) | TyKind::Slice(t) | TyKind::Array(t, _) => {
                ty(t)
            }
            TyKind::Tup(types) => types.iter().any(ty),
            TyKind::Path(QPath::Resolved(_, path)) => path
                .segments
                .iter()
                .filter_map(|s| s.args.as_ref())
                .any(|args| args.args.iter().any(has_infer)),
            _ => false,
        }
    }
    match arg {
        GenericArg::Infer => true,
        GenericArg::Type(t) => ty(t),
        _ => false,
    }
}

fn report(cx: &BodyCx<'_>, e: ExprId, state: State, first: ExprId, adjusted: Type) {
    let outer = cx.span(first);
    let text = cx.text_in(e, outer);
    let is_macro = cx.span(e).ctxt != outer.ctxt;
    match state {
        State::Borrowed { message, .. } => {
            if let ExprKind::AddrOf(_, _, place) = cx.kind(first)
                && let ExprKind::Unary(UnOp::Deref, pointer) = cx.kind(*place)
                && matches!(cx.ty_adjusted(*pointer).kind(), Kind::RawPtr(..))
            {
                return;
            }
            let prec = cx.precedence(e);
            let needs_parens = match cx
                .parent(first)
                .map(|parent| (cx.kind(parent), cx.role(first)))
            {
                Some((ExprKind::Call(..), Role::Callee)) => {
                    prec < Prec::Postfix || matches!(cx.kind(e), ExprKind::Field(..))
                }
                Some(
                    (ExprKind::MethodCall { .. }, Role::Receiver)
                    | (ExprKind::Field(..) | ExprKind::Await(_), _),
                ) => prec < Prec::Postfix,
                Some((ExprKind::Index(..), Role::Left | Role::Operand)) => prec < Prec::Postfix,
                Some((ExprKind::Unary(..) | ExprKind::AddrOf(..), _)) => prec < Prec::Prefix,
                Some((ExprKind::Binary(op, ..), _)) => prec < Prec::of(*op),
                Some((ExprKind::Cast(..), _)) => prec < Prec::Cast,
                _ => false,
            };
            let text = match needs_parens && !is_macro {
                true => format!("({text})"),
                false => text.to_owned(),
            };
            cx.replace(NEEDLESS_BORROW, first, message, "change this to", text);
        }
        State::Deref(mutability) => {
            let ty = cx.ty(e);
            if is_block(cx, e) && matches!(*adjusted.kind(), Kind::Ref(ty, _) if cx.is_sized(ty)) {
                return;
            }
            // `&&[T; N]` isn't unsized to a slice by itself.
            let refs = std::iter::successors(Some(ty), |ty| match *ty.kind() {
                Kind::Ref(inner, _) => Some(inner),
                _ => None,
            });
            if matches!(adjusted.kind(), Kind::Ref(ty, _) if matches!(ty.kind(), Kind::Slice(_)))
                && matches!(cx.cx.peel_refs(ty).kind(), Kind::Array(..))
                && refs.count() >= 3
            {
                return;
            }
            let is_ref = matches!(ty.kind(), Kind::Ref(..));
            let (prefix, needs_parens) = match mutability {
                Some(Mutability::Not) if !is_ref => ("&", cx.precedence(e) < Prec::Prefix),
                Some(Mutability::Mut) if !is_ref => ("&mut ", cx.precedence(e) < Prec::Prefix),
                None if !is_ref && matches!(adjusted.kind(), Kind::Ref(..)) => ("&", false),
                _ => ("", false),
            };
            let text = match needs_parens && !is_macro {
                true => format!("{prefix}({text})"),
                false => format!("{prefix}{text}"),
            };
            cx.replace(
                EXPLICIT_AUTO_DEREF,
                first,
                "deref which would be done by auto-deref",
                "try",
                text,
            );
        }
        State::DerefField { .. } => {
            if is_manually_drop(cx, cx.cx.peel_refs(cx.ty(e)))
                || through_manually_drop(cx, cx.ty(first), steps(cx, first).unwrap_or(&[]))
            {
                return;
            }
            let text = match cx.precedence(e) < Prec::Postfix && !is_macro {
                true => format!("({text})"),
                false => text.to_owned(),
            };
            cx.replace(
                EXPLICIT_AUTO_DEREF,
                first,
                "deref which would be done by auto-deref",
                "try",
                text,
            );
        }
        State::Method {
            changed,
            is_function,
            mutability,
        } => {
            let in_deref = cx.hir.name(cx.def).as_str();
            if matches!(in_deref, "deref" | "deref_mut") {
                return;
            }
            let ty = cx.ty(e);
            let mut refs = 0;
            let mut inner = ty;
            while let Kind::Ref(ty, _) = *inner.kind() {
                (refs, inner) = (refs + 1, ty);
            }
            let derefs = "*".repeat(if changed >= refs && refs != 0 {
                changed + 1
            } else {
                changed
            });
            let borrow = match mutability {
                _ if changed < refs => match (mutability, ty.kind()) {
                    (Mutability::Not, Kind::Ref(_, Mutability::Mut)) => "&*",
                    _ => "",
                },
                Mutability::Mut => "&mut ",
                Mutability::Not => "&",
            };
            let text = match is_function && !is_macro && cx.precedence(e) < Prec::Prefix {
                true => format!("({text})"),
                false => text.to_owned(),
            };
            let message = match mutability {
                Mutability::Not => "explicit `deref` method call",
                Mutability::Mut => "explicit `deref_mut` method call",
            };
            cx.replace(
                EXPLICIT_DEREF_METHODS,
                first,
                message,
                "try",
                format!("{borrow}{derefs}{text}"),
            );
        }
        State::Borrow(_) | State::Reborrow(_) => {}
    }
}

fn is_block(cx: &BodyCx<'_>, e: ExprId) -> bool {
    matches!(
        cx.kind(e),
        ExprKind::Block(..)
            | ExprKind::ConstBlock(_)
            | ExprKind::If { .. }
            | ExprKind::Loop { .. }
            | ExprKind::Match { .. }
    ) && cx.tried(e).is_none()
}

// -------------------------------------------------------------------------------------------
// `f(&x)` where `x` would do for an `impl Trait`

pub fn generic_arg(cx: &BodyCx<'_>, e: ExprId, inner: ExprId) {
    if !cx.wants(NEEDLESS_BORROWS_FOR_GENERIC_ARGS) || cx.is_macro(e) || cx.is_adjusted(e) {
        return;
    }
    let site = site(cx, e);
    let (Some(call), Role::Arg(index), false) = (site.parent, cx.role(site.child), site.is_unified)
    else {
        return;
    };
    if cx.span(call).ctxt != cx.span(e).ctxt || cx.is_made_up(call) || !site.adjustments.is_empty()
    {
        return;
    }
    let (def, args, index) = match cx.kind(call) {
        ExprKind::MethodCall { segment, .. } if segment.args.is_none() => {
            match cx.types.type_dependent.get(&call) {
                Some(callee) => (callee.def, callee.args, index as usize + 1),
                None => return,
            }
        }
        ExprKind::Call(f, _) => {
            let has_args = match cx.kind(*f) {
                ExprKind::Path(QPath::Resolved(_, path)) => {
                    path.segments.last().is_none_or(|s| s.args.is_some())
                }
                ExprKind::Path(QPath::TypeRelative(_, segment)) => segment.args.is_some(),
                _ => true,
            };
            match *cx.ty(*f).kind() {
                Kind::FnDef(def, args) if !has_args => (def, args, index as usize),
                _ => return,
            }
        }
        _ => return,
    };
    let sig = cx.tcx.fn_sig(def);
    let Some(&wanted) = sig.inputs().get(index) else {
        return;
    };
    let Kind::Param(param, _) = *wanted.kind() else {
        return;
    };
    let predicates = predicates(cx, def);
    let mut count = 0;
    let (mut reference, mut referent) = (e, inner);
    while can_pass(
        cx,
        def,
        &sig,
        &predicates,
        args,
        index,
        (wanted, param as usize),
        referent,
    ) {
        count += 1;
        reference = referent;
        match cx.kind(referent) {
            ExprKind::AddrOf(BorrowKind::Ref, _, inner) => referent = *inner,
            _ => break,
        }
    }
    if count != 0 {
        let text = cx.text_in(reference, cx.span(e)).to_owned();
        let message = "the borrowed expression implements the required traits";
        cx.replace(
            NEEDLESS_BORROWS_FOR_GENERIC_ARGS,
            e,
            message,
            "change this to",
            text,
        );
    }
}

/// What has to hold to call something, with what its trait or impl asks for.
fn predicates(cx: &BodyCx<'_>, def: DefId) -> Vec<Predicate> {
    let mut found: Vec<Predicate> = cx.tcx.predicates_of(def).to_vec();
    if let Some(parent) = cx.hir.parent(def)
        && matches!(
            cx.hir.def_kind(parent),
            DefKind::Trait | DefKind::Impl { .. }
        )
    {
        found.extend(cx.tcx.predicates_of(parent).iter().copied());
    }
    found
}

fn can_pass(
    cx: &BodyCx<'_>,
    def: DefId,
    sig: &urc_ty::FnSig,
    predicates: &[Predicate],
    args: Args,
    index: usize,
    (wanted, param): (Type, usize),
    referent: ExprId,
) -> bool {
    let ty = cx.ty(referent);
    if ty.has_errors() || ty.has_infer() || !cx.is_sized(ty) {
        return false;
    }
    // It would move out of what has a destructor.
    if let ExprKind::Field(base, _) = cx.kind(referent)
        && let Kind::Adt(def, _) = *cx.ty(*base).kind()
        && cx.tcx.has_drop_impl(def)
    {
        return false;
    }
    if !(cx.is_copy(ty)
        || matches!(
            cx.kind(referent),
            ExprKind::Call(..) | ExprKind::MethodCall { .. }
        ))
    {
        return false;
    }
    let contains = |ty: Type, wanted: Type| {
        let mut found = false;
        ty.walk(&mut |ty| found |= ty == wanted);
        found
    };
    // Other uses of the parameter would have to change too.
    let is_elsewhere = sig
        .inputs()
        .iter()
        .enumerate()
        .any(|(i, &ty)| i != index && contains(ty, wanted))
        || contains(sig.output(), wanted);
    if is_elsewhere {
        return false;
    }
    if param >= args.as_slice().len() {
        return false;
    }
    let mut replaced: Vec<TyArg> = args.as_slice().to_vec();
    replaced[param] = TyArg::Ty(ty);
    let mut others = vec![wanted];
    let mut asks = false;
    for predicate in predicates {
        match predicate {
            Predicate::Trait(of) if of.self_ty() == wanted => {
                let name = cx.std_name(of.def).unwrap_or("");
                if matches!(
                    name,
                    "marker::Sized" | "any::Any" | "marker::Destruct" | "marker::MetaSized"
                ) {
                    continue;
                }
                asks = true;
                let changes_self = cx.tcx.assoc_items(of.def).iter().any(|&item| {
                    cx.hir.def_kind(item) == DefKind::AssocFn
                        && cx.tcx.fn_sig(item).inputs().first().is_some_and(|ty| matches!(ty.kind(), Kind::Ref(ty, Mutability::Mut) if *ty == Type::param(0, Symbol::intern("Self"))))
                });
                if changes_self && !matches!(ty.kind(), Kind::Ref(_, Mutability::Mut)) {
                    return false;
                }
                if name == "collect::IntoIterator"
                    && matches!(ty.kind(), Kind::Array(..))
                    && !cx.msrv(1, 53)
                {
                    return false;
                }
            }
            // What it gives may be told apart by the type.
            Predicate::Projection(alias, term)
                if alias.args.as_slice().first().and_then(|arg| arg.as_ty()) == Some(wanted) =>
            {
                // `I: IntoIterator<Item = S>`: `S` becomes another type too.
                if let &Kind::Param(other, _) = term.kind() {
                    let is_used = sig.inputs().iter().any(|&ty| contains(ty, *term))
                        || contains(sig.output(), *term);
                    let of_fn = other as usize
                        >= args.as_slice().len() - cx.tcx.generics_of(def).own_count();
                    if is_used || !of_fn {
                        return false;
                    }
                    let given: Vec<TyArg> =
                        alias.args.subst(Args::new(&replaced)).as_slice().to_vec();
                    let given = urc_ty::AliasTy {
                        args: Args::new(&given),
                        ..*alias
                    };
                    let projected = Type::new(Kind::Alias(urc_ty::AliasKind::Projection, given));
                    let found = cx.normalize(projected);
                    if found == projected || found.has_infer() || found.has_errors() {
                        return false;
                    }
                    others.push(*term);
                    replaced[other as usize] = TyArg::Ty(found);
                }
            }
            _ => {}
        }
    }
    if !asks {
        return false;
    }
    let replaced = Args::new(&replaced);
    predicates.iter().all(|predicate| match predicate {
        Predicate::Trait(of) => {
            let of = of.subst(replaced);
            let rest: Vec<Type> = of
                .args
                .as_slice()
                .iter()
                .skip(1)
                .filter_map(|arg| arg.as_ty())
                .collect();
            let has_all = rest.len() + 1 == of.args.as_slice().len();
            !others.iter().any(|&ty| mentions(predicate, ty))
                || has_all && cx.holds(of.def, of.self_ty(), &rest)
        }
        Predicate::Projection(..) if others.iter().any(|&ty| mentions(predicate, ty)) => {
            cx.satisfies(predicate.subst(replaced))
        }
        _ => true,
    })
}

fn mentions(predicate: &Predicate, wanted: Type) -> bool {
    let args = match predicate {
        Predicate::Trait(of) | Predicate::NegTrait(of) => of.args,
        Predicate::Projection(alias, _) => alias.args,
        Predicate::MaybeSized(_) => return false,
    };
    args.as_slice()
        .iter()
        .filter_map(|arg| arg.as_ty())
        .any(|ty| {
            let mut found = false;
            ty.walk(&mut |ty| found |= ty == wanted);
            found
        })
}

// -------------------------------------------------------------------------------------------
// `&*x`, `*&x`, `&ref x`

pub fn deref_of_borrow(cx: &BodyCx<'_>, e: ExprId, inner: ExprId) {
    let ExprKind::AddrOf(_, _, place) = cx.kind(inner) else {
        return;
    };
    let ctxt = cx.span(e).ctxt;
    if cx.is_macro(e)
        || cx.span(inner).ctxt != ctxt
        || cx.span(*place).from_expansion()
        || matches!(cx.kind(*place), ExprKind::Array(_))
        || !cx.wants(DEREF_ADDROF)
    {
        return;
    }
    let mut base = *place;
    while let ExprKind::Field(inner, _) | ExprKind::Index(inner, ..) = cx.kind(base) {
        if matches!(*cx.ty_adjusted(*inner).kind(), Kind::Adt(def, _) if cx.hir.def_kind(def) == DefKind::Union)
        {
            return;
        }
        base = *inner;
    }
    let text = match cx.parent(e).map(|parent| cx.kind(parent)) {
        Some(ExprKind::MethodCall { .. } | ExprKind::Field(..) | ExprKind::Index(..)) => {
            cx.text_at(*place, Prec::Postfix, cx.span(e))
        }
        _ => cx.text_at(*place, Prec::Prefix, cx.span(e)),
    };
    cx.replace(
        DEREF_ADDROF,
        e,
        "immediately dereferencing a reference",
        "try",
        text,
    );
}

pub fn borrow_of_deref(cx: &BodyCx<'_>, e: ExprId, place: ExprId) {
    let ExprKind::Unary(UnOp::Deref, inner) = cx.kind(place) else {
        return;
    };
    let &Kind::Ref(pointee, Mutability::Not) = cx.ty(*inner).kind() else {
        return;
    };
    if cx.is_macro(e)
        || cx.span(place).from_expansion()
        || cx.span(*inner).from_expansion()
        || matches!(cx.kind(*inner), ExprKind::Unary(UnOp::Deref, _))
        || !cx.wants(BORROW_DEREF_REF)
    {
        return;
    }
    let is_changed = match cx.parent(e).map(|parent| (parent, cx.kind(parent))) {
        Some((parent, ExprKind::Unary(UnOp::Deref, _))) => cx.is_on(parent, DEREF_ADDROF),
        Some((_, ExprKind::AddrOf(_, Mutability::Mut, _))) => is_place(cx, *inner),
        _ => false,
    };
    let is_mut = matches!(cx.ty_adjusted(e).kind(), Kind::Ref(_, Mutability::Mut));
    let is_ref_mut = cx.let_of(e).is_some_and(|(pat, _)| {
        matches!(
            cx.pat(pat),
            PatKind::Binding {
                mode: BindingMode::Ref { mutable: true },
                ..
            }
        )
    });
    // In a closure it says to capture what's behind it.
    let in_closure = cx
        .around(e)
        .any(|e| matches!(cx.kind(e), ExprKind::Closure(_)))
        && is_place(cx, *inner);
    if is_changed || is_mut || is_ref_mut || in_closure {
        return;
    }
    let span = cx.span(e);
    let text = cx.text_in(*inner, span);
    let mut finding = Finding::new(BORROW_DEREF_REF, span, "deref on an immutable reference")
        .suggest(
            "if you would like to reborrow, try removing `&*`",
            span,
            text,
            Applicability::Exact,
        );
    if cx.implements(pointee, "Deref") {
        let help = "if you would like to deref, try using `&**`";
        finding = finding.suggest(help, span, format!("&**{text}"), Applicability::Maybe);
    }
    cx.lint(e, finding);
}

fn is_place(cx: &BodyCx<'_>, e: ExprId) -> bool {
    matches!(
        cx.kind(e),
        ExprKind::Path(..)
            | ExprKind::Field(..)
            | ExprKind::Index(..)
            | ExprKind::Unary(UnOp::Deref, _)
    )
}

pub fn pattern(cx: &BodyCx<'_>, p: PatId) {
    let PatKind::Ref(inner, Mutability::Not) = cx.pat(p) else {
        return;
    };
    let span = cx.pat_span(p);
    if !cx.wants(NEEDLESS_BORROWED_REFERENCE) || span.from_expansion() || cx.levels.is_mixed(span) {
        return;
    }
    let is_ref = |p: PatId| {
        matches!(
            cx.pat(p),
            PatKind::Binding {
                mode: BindingMode::Ref { mutable: false },
                sub: None,
                ..
            }
        )
    };
    let (message, parts) = match cx.pat(*inner) {
        PatKind::Binding { .. } if is_ref(*inner) => (
            "this pattern takes a reference on something that is being dereferenced",
            Vec::new(),
        ),
        PatKind::Slice {
            before,
            after,
            rest,
            ..
        } if rest.is_none_or(|rest| matches!(cx.pat(rest), PatKind::Wild)) => (
            "dereferencing a slice pattern where every element takes a reference",
            before.iter().chain(after).copied().collect(),
        ),
        PatKind::Tuple { pats, .. } | PatKind::TupleStruct { pats, .. } => (
            "dereferencing a tuple pattern where every element takes a reference",
            pats.clone(),
        ),
        PatKind::Struct { fields, .. } => (
            "dereferencing a struct pattern where every field's pattern takes a reference",
            fields.iter().map(|field| field.pat).collect(),
        ),
        _ => return,
    };
    let is_single = is_ref(*inner);
    if !is_single
        && (!parts.iter().any(|&p| is_ref(p))
            || !parts
                .iter()
                .all(|&p| is_ref(p) || matches!(cx.pat(p), PatKind::Wild)))
    {
        return;
    }
    let is_in_or = cx.body.pats.iter().any(|or| {
        matches!(or.kind, PatKind::Or(_)) && or.span.lo <= span.lo && span.hi <= or.span.hi
    });
    if is_in_or {
        return;
    }
    let inner_span = cx.pat_span(*inner);
    let mut edits = vec![(span.with_hi(inner_span.lo), String::new())];
    let refs = if is_single { vec![*inner] } else { parts };
    for part in refs.into_iter().filter(|&p| is_ref(p)) {
        let part = cx.pat_span(part);
        let text = cx.snippet(part);
        let name = text.strip_prefix("ref").map_or(text, str::trim_start);
        edits.push((part.with_hi(part.hi - name.len() as u32), String::new()));
    }
    let help = match is_single {
        true => "try removing the `&ref` part",
        false => "try removing the `&` and `ref` parts",
    };
    let finding = Finding::new(NEEDLESS_BORROWED_REFERENCE, span, message);
    cx.lint_pat(p, finding.suggest_all(help, edits, Applicability::Exact));
}
