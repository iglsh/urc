//! What can't run while compiling: calls of functions that aren't `const`.

use super::{def_name, type_name};
use crate::TyCtxt;
use crate::infer::InferCtxt;
use crate::traits::{NoClosures, ParamEnv, SelectResult, SelectionKind, Solver};
use crate::ty::*;
use crate::typeck::{Callee, TypeckResults};
use urc_hir as hir;
use urc_hir::{BodyId, BodyKind, DefId, DefKind, ExprId, ExprKind, ItemKind};
use urc_span::{Diag, Span};

/// Where only `const` functions can be called.
#[derive(Clone, Copy)]
struct Place(&'static str);

pub(super) fn check_body(tcx: &TyCtxt<'_>, id: BodyId, results: &TypeckResults) {
    if results.tainted_by_errors {
        return;
    }
    let body = tcx.hir.body(id);
    let place = match body.kind {
        BodyKind::Const | BodyKind::AnonConst | BodyKind::FieldDefault { .. } => {
            Some(Place("constants"))
        }
        BodyKind::Static => Some(Place("statics")),
        BodyKind::Fn => match tcx.hir.get_item(body.owner).map(|item| &item.kind) {
            Some(ItemKind::Fn(f)) if f.sig.is_const => Some(Place("constant functions")),
            _ => None,
        },
    };
    let checker = Checker { tcx, body, results };
    if let Some(place) = place {
        // The standard library says itself what it can do, and uses what's not stable.
        if !tcx.hir.has_feature_for(body.owner, "const_trait_impl") {
            checker.check(body.value, place);
        }
        return;
    }
    for expr in &body.exprs {
        if let ExprKind::ConstBlock(inner) = expr.kind
            && !tcx.hir.has_feature_for(body.owner, "const_trait_impl")
        {
            checker.check(inner, Place("constants"));
        }
    }
}

struct Checker<'a, 'h> {
    tcx: &'a TyCtxt<'h>,
    body: &'a hir::Body,
    results: &'a TypeckResults,
}

impl Checker<'_, '_> {
    /// Everything that runs along with an expression, which isn't what's in closures.
    fn check(&self, root: ExprId, place: Place) {
        let mut open = vec![root];
        while let Some(id) = open.pop() {
            let expr = self.body.expr(id);
            match &expr.kind {
                ExprKind::Closure(_) => continue,
                ExprKind::Call(callee, _) => {
                    if let Some(&Callee { def, args }) = self.results.overloaded.get(&id) {
                        self.call(def, args, expr.span, place);
                    } else {
                        let ty = self.results.expr_tys[callee.index()];
                        match *ty.kind() {
                            TyKind::FnDef(def, args) => self.call(def, args, expr.span, place),
                            TyKind::FnPtr(_) => self.tcx.emit(
                                Diag::error(format!(
                                    "function pointer calls are not allowed in {}",
                                    place.0
                                ))
                                .span(expr.span, ""),
                            ),
                            _ => {}
                        }
                    }
                }
                ExprKind::MethodCall { segment, .. } => {
                    if let Some(&Callee { def, args }) = self.results.type_dependent.get(&id) {
                        let span = Span {
                            lo: segment.ident.span.lo,
                            ..expr.span
                        };
                        let span = if segment.ident.span.ctxt == expr.span.ctxt {
                            span
                        } else {
                            expr.span
                        };
                        self.call(def, args, span, place);
                    }
                }
                ExprKind::Binary(..) | ExprKind::Unary(..) | ExprKind::AssignOp(..) => {
                    if let Some(&Callee { def, args }) = self.results.overloaded.get(&id)
                        && !self.is_const(def, args)
                    {
                        self.emit(
                            format!("cannot call non-const operator in {}", place.0),
                            expr.span,
                            place,
                        );
                    }
                }
                _ => {}
            }
            match &expr.kind {
                ExprKind::Block(block, _) | ExprKind::Loop { body: block, .. } => {
                    self.reached(block, &mut open);
                }
                kind => open.extend(crate::typeck::closure::expr_children(kind)),
            }
        }
    }

    /// What a block runs, up to where it can't go on.
    fn reached(&self, block: &hir::Block, open: &mut Vec<ExprId>) {
        let diverges = |id: ExprId| self.results.expr_tys[id.index()] == Ty::NEVER;
        for stmt in &block.stmts {
            let value = match &stmt.kind {
                hir::StmtKind::Let { init, els, .. } => {
                    if let Some(els) = els {
                        self.reached(els, open);
                    }
                    *init
                }
                hir::StmtKind::Expr(value) => Some(*value),
            };
            open.extend(value);
            if value.is_some_and(diverges) {
                return;
            }
        }
        open.extend(block.tail);
    }

    /// Whether a function can be called, or whether that can't be told.
    fn is_const(&self, def: DefId, args: Args) -> bool {
        let Some(item) = self.tcx.hir.get_item(def) else {
            return true;
        };
        let ItemKind::Fn(f) = &item.kind else {
            return true;
        };
        if f.sig.is_const || item.attrs.rustc_intrinsic {
            return true;
        }
        let Some(container) = f.container else {
            return false;
        };
        match self.tcx.hir.get_item(container).map(|item| &item.kind) {
            Some(ItemKind::Trait(declared)) => {
                declared.is_const && self.is_impl_const(container, args)
            }
            Some(ItemKind::Impl(header)) => {
                header.is_const
                    || (header.of_trait.as_ref()).is_some_and(|of| match of.path.res {
                        hir::Res::Def(DefKind::Trait, def) => matches!(
                            self.tcx.hir.get_item(def).map(|item| &item.kind),
                            Some(ItemKind::Trait(declared)) if declared.is_const
                        ),
                        _ => true,
                    })
            }
            _ => true,
        }
    }

    /// Whether the impl of a trait's method is `const`, or can't be told.
    fn is_impl_const(&self, trait_: DefId, args: Args) -> bool {
        let tcx = self.tcx;
        let count = tcx.generics_of(trait_).count() as usize;
        if args.len() < count {
            return true;
        }
        let tr = TraitRef::new(trait_, args.truncate(count));
        if tr.args.flags() & !flags::HAS_UNEVALUATED != 0 {
            return true;
        }
        let env = ParamEnv::for_item(tcx, self.body.owner);
        let infcx = InferCtxt::new(tcx);
        match Solver::new(tcx, &infcx, &env, &NoClosures).select(tr) {
            SelectResult::Ok(selection) => match selection.kind {
                SelectionKind::Impl { def, .. } => {
                    !matches!(tcx.hir.get_item(def).map(|item| &item.kind),
                        Some(ItemKind::Impl(header)) if !header.is_const)
                }
                _ => true,
            },
            _ => true,
        }
    }

    fn call(&self, def: DefId, args: Args, span: Span, place: Place) {
        if !matches!(self.tcx.hir.def_kind(def), DefKind::Fn | DefKind::AssocFn)
            || self.is_const(def, args)
        {
            return;
        }
        let tcx = self.tcx;
        let Some(ItemKind::Fn(f)) = tcx.hir.get_item(def).map(|item| &item.kind) else {
            return;
        };
        let kind = match (f.container, f.sig.has_self) {
            (None, _) => "function",
            (Some(_), true) => "method",
            (Some(_), false) => "associated function",
        };
        let own = tcx.hir.name(def);
        let name = match f.container {
            Some(container) if tcx.hir.def_kind(container) == DefKind::Trait => {
                let self_ty = args.as_slice().first().and_then(|arg| arg.as_ty());
                match self_ty {
                    Some(ty) => format!(
                        "<{} as {}>::{own}",
                        type_name(tcx, ty),
                        def_name(tcx, container)
                    ),
                    None => def_name(tcx, def),
                }
            }
            Some(container) => {
                let count = tcx.generics_of(container).count() as usize;
                let ty = tcx.type_of(container);
                let ty = if args.len() >= count {
                    ty.subst(args.truncate(count))
                } else {
                    ty
                };
                format!("{}::{own}", type_name(tcx, ty)).replacen('<', "::<", 1)
            }
            None => def_name(tcx, def),
        };
        self.emit(
            format!("cannot call non-const {kind} `{name}` in {}", place.0),
            span,
            place,
        );
    }

    fn emit(&self, message: String, span: Span, place: Place) {
        let mut diag = Diag::error(message)
            .code("E0015")
            .span(span, "")
            .note(format!(
                "calls in {} are limited to constant functions, tuple structs and tuple variants",
                place.0
            ));
        if place.0 == "statics" {
            diag = diag
                .note("consider wrapping this expression in `std::sync::LazyLock::new(|| ...)`");
        }
        self.tcx.emit(diag);
    }
}
