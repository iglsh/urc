//! Values that are dropped although they are there to be used.

use crate::cx::BodyCx;
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::SpanExt;
use urc_hir::*;
use urc_ty::ty::Predicate;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn statement(cx: &BodyCx<'_>, stmt: &Stmt) {
    let StmtKind::Expr(e) = &stmt.kind else {
        return;
    };
    let mut e = *e;
    if !stmt.semi || cx.is_made_up(e) {
        return;
    }
    while let ExprKind::Block(
        Block {
            tail: Some(tail), ..
        },
        None,
    ) = cx.kind(e)
    {
        e = *tail;
    }
    if let ExprKind::Path(_) = cx.kind(e) {
        path(cx, stmt, e);
    }
    if !cx.wants(UNUSED_MUST_USE) {
        return;
    }
    let of_type = of_type(cx, cx.ty(e));
    let is_future = of_type
        .as_ref()
        .is_some_and(|(what, _)| what.contains("`Future`"));
    if is_future && let Some(also) = of_call(cx, e) {
        report(cx, e, also);
    }
    if let Some(unused) = of_type
        .or_else(|| of_call(cx, e))
        .or_else(|| of_operator(cx, e))
    {
        report(cx, e, unused);
    }
}

fn report(cx: &BodyCx<'_>, e: ExprId, (what, note): (String, &str)) {
    let span = cx.span(e);
    let mut finding = Finding::new(
        UNUSED_MUST_USE,
        span,
        format!("unused {what} that must be used"),
    );
    if !note.is_empty() {
        finding = finding.note(note);
    }
    // Its value is looked at by nobody: closures and futures have to be run instead.
    if !matches!(cx.ty(e).kind(), Kind::Closure(..) | Kind::Coroutine(..)) && !span.from_expansion()
    {
        let help = "use `let _ = ...` to ignore the resulting value";
        finding = finding.suggest(
            help,
            span.with_hi(span.lo),
            "let _ = ",
            Applicability::Maybe,
        );
    }
    cx.lint(e, finding);
}

fn path(cx: &BodyCx<'_>, stmt: &Stmt, e: ExprId) {
    if !cx.wants(PATH_STATEMENTS) || cx.span(e).from_expansion() {
        return;
    }
    let finding = match cx.needs_drop(cx.ty(e)) {
        true => Finding::new(PATH_STATEMENTS, stmt.span, "path statement drops value").suggest(
            "use `drop` to clarify the intent",
            stmt.span,
            format!("drop({});", cx.text(e)),
            Applicability::Exact,
        ),
        false => Finding::new(PATH_STATEMENTS, stmt.span, "path statement with no effect"),
    };
    cx.lint(e, finding);
}

/// Whether there's nothing in a value of the type, or never one.
fn is_nothing(cx: &BodyCx<'_>, ty: Type) -> bool {
    match *ty.kind() {
        Kind::Never => true,
        Kind::Tuple(types) => types.as_slice().is_empty(),
        // `Result<(), !>`
        Kind::Adt(_, args) if matches!(cx.std_ty(ty), Some("Result" | "ControlFlow")) => {
            let [a, b] = args.as_slice() else {
                return false;
            };
            let (good, bad) = if cx.is(ty, "Result") { (a, b) } else { (b, a) };
            good.as_ty().is_some_and(Type::is_unit)
                && bad.as_ty().is_some_and(|ty| is_empty(cx, ty))
        }
        _ => is_empty(cx, ty),
    }
}

fn is_empty(cx: &BodyCx<'_>, ty: Type) -> bool {
    match *ty.kind() {
        Kind::Never => true,
        Kind::Adt(def, _) => {
            let adt = cx.tcx.adt_def(def);
            adt.is_enum() && adt.variants.is_empty()
        }
        _ => false,
    }
}

fn of_type(cx: &BodyCx<'_>, ty: Type) -> Option<(String, &'static str)> {
    const LAZY: &str = "futures do nothing unless you `.await` or poll them";
    let is_marked = |def: DefId| cx.hir.get_item(def).is_some_and(|item| item.attrs.must_use);
    let name = |def: DefId| cx.hir.name(def);
    match *ty.kind() {
        _ if is_nothing(cx, ty) => None,
        Kind::Adt(_, args) if cx.is(ty, "Box") => {
            let (what, note) = of_type(cx, args.as_slice()[0].as_ty()?)?;
            Some((format!("boxed {what}"), note))
        }
        Kind::Adt(_, args) if cx.is(ty, "Pin") => {
            let (what, note) = of_type(cx, args.as_slice()[0].as_ty()?)?;
            Some((format!("pinned {what}"), note))
        }
        Kind::Adt(def, _) if is_marked(def) => {
            let note = match cx.std_ty(ty) {
                Some("Result") => "this `Result` may be an `Err` variant, which should be handled",
                _ => "",
            };
            Some((format!("`{}`", name(def)), note))
        }
        Kind::Tuple(types) => {
            let mut types = types.as_slice().iter().zip(0..);
            types.find_map(|(&ty, index)| {
                let (what, note) = of_type(cx, ty)?;
                Some((format!("{what} in tuple element {index}"), note))
            })
        }
        Kind::Array(item, len) if len.try_to_usize() != Some(0) => {
            let (what, note) = of_type(cx, item)?;
            Some((format!("array of {what}"), note))
        }
        Kind::Closure(..) => Some((
            "closure".into(),
            "closures are lazy and do nothing unless called",
        )),
        Kind::Coroutine(..) => Some(("implementer of `Future`".into(), LAZY)),
        Kind::Alias(urc_ty::AliasKind::Opaque, alias) => {
            (cx.tcx.opaque_bounds(alias.def, alias.index).iter()).find_map(|bound| match bound {
                // Not one on an associated type.
                Predicate::Trait(bound)
                    if matches!(
                        bound.args.ty(0).kind(),
                        Kind::Alias(urc_ty::AliasKind::Opaque, _)
                    ) =>
                {
                    let mut traits = vec![bound.def];
                    traits.extend(cx.traits_above(bound.def));
                    let def = traits.into_iter().find(|&def| is_marked(def))?;
                    let note = if name(def).as_str() == "Future" {
                        LAZY
                    } else {
                        ""
                    };
                    Some((format!("implementer of `{}`", name(def)), note))
                }
                _ => None,
            })
        }
        Kind::Dynamic(preds) => {
            let (def, _) = preds.principal()?;
            is_marked(def).then(|| (format!("`{}` trait object", name(def)), ""))
        }
        _ => None,
    }
}

fn of_call(cx: &BodyCx<'_>, e: ExprId) -> Option<(String, &'static str)> {
    if let ExprKind::Await(future) = cx.kind(e) {
        let def = cx.callee(*future)?;
        // The future of a trait's method is opaque.
        if cx
            .hir
            .parent(def)
            .is_some_and(|parent| matches!(cx.hir.def_kind(parent), DefKind::Trait))
        {
            return None;
        }
        let item = cx.hir.get_item(def)?;
        let is_async = matches!(&item.kind, ItemKind::Fn(f) if f.sig.is_async);
        return (is_async && item.attrs.must_use).then(|| {
            (
                format!("output of future returned by `{}`", cx.hir.name(def)),
                "",
            )
        });
    }
    let def = cx.callee(e)?;
    let is_marked = cx.hir.get_item(def).is_some_and(|item| item.attrs.must_use);
    is_marked.then(|| {
        let name = match cx.hir.parent(def) {
            Some(parent) if matches!(cx.hir.def_kind(parent), DefKind::Trait) => {
                format!("{}::{}", cx.hir.name(parent), cx.hir.name(def))
            }
            _ => cx
                .std_name(def)
                .map_or_else(|| cx.hir.name(def).to_string(), str::to_owned),
        };
        (format!("return value of `{name}`"), "")
    })
}

fn of_operator(cx: &BodyCx<'_>, e: ExprId) -> Option<(String, &'static str)> {
    use BinOpKind as B;
    let what = match cx.kind(e) {
        ExprKind::Binary(op, ..) => match op {
            B::Eq | B::Ne | B::Lt | B::Le | B::Gt | B::Ge => "comparison",
            B::And | B::Or => "logical operation",
            B::Add | B::Sub | B::Mul | B::Div | B::Rem => "arithmetic operation",
            B::BitXor | B::BitAnd | B::BitOr | B::Shl | B::Shr => "bitwise operation",
        },
        ExprKind::Unary(UnOp::Not | UnOp::Neg | UnOp::Deref, _) => "unary operation",
        ExprKind::AddrOf(..) => "borrow",
        ExprKind::OffsetOf(..) => "`offset_of` call",
        _ => return None,
    };
    Some((what.into(), ""))
}
