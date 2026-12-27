//! Which scope a temporary or variable belongs to, and what is dropped when control leaves
//! one (the rules of rustc's `region_scope_tree`).
//!
//! A temporary lives until the end of the innermost *terminating* scope: a statement, the
//! body of a function or loop, a branch, a match arm, a condition, an operand of `&&` and
//! `||`, and since the 2024 edition a block's tail expression and an `if let` before its
//! `else`. `let x = &temporary();` extends the temporary's life to that of `x`.

use super::Builder;
use crate::mir::*;
use urc_hir::{self as hir, ExprId, ExprKind, PatId, PatKind};
use urc_span::{Edition, Span};
use urc_ty::{Ty, TyKind};

/// Where the scopes in use were, to go back to.
#[derive(Clone, Copy)]
pub(super) struct Outer {
    temporaries: usize,
    variables: usize,
}

impl Builder<'_, '_> {
    /// Declares a temporary the compiler needs, gone at the end of the terminating scope.
    pub(crate) fn temp(&mut self, ty: Ty, span: Span) -> Local {
        let local = self.new_local(ty, None, span, true);
        self.scopes[self.temporaries].push(local);
        local
    }

    /// Evaluates `e`, without its adjustments, into a temporary. It's dropped before the
    /// temporaries its own evaluation needed.
    pub(super) fn value_temp(
        &mut self,
        block: BasicBlock,
        e: ExprId,
        ty: Ty,
    ) -> (BasicBlock, Place) {
        let local = self.new_local(ty, None, self.hir.expr(e).span, true);
        let block = self.expr_into_unadjusted(Place::local(local), block, e);
        let scope = self.scope_of(e);
        self.scopes[scope].push(local);
        (block, Place::local(local))
    }

    /// The scope of the temporary that holds the value of `e`.
    pub(super) fn scope_of(&self, e: ExprId) -> usize {
        self.extended.get(&e).copied().unwrap_or(self.temporaries)
    }

    /// Enters a terminating scope, which has variables of its own if `variables`.
    pub(super) fn enter_scope(&mut self, variables: bool) -> Outer {
        let outer = Outer {
            temporaries: self.temporaries,
            variables: self.variables,
        };
        self.scopes.push(Vec::new());
        self.temporaries = self.scopes.len() - 1;
        if variables {
            self.variables = self.temporaries;
        }
        outer
    }

    /// Enters a scope for variables only: temporaries still belong to the one around it.
    pub(super) fn enter_variable_scope(&mut self) -> Outer {
        let outer = self.enter_scope(true);
        self.temporaries = outer.temporaries;
        outer
    }

    /// Enters the scope of an expression's operands. Until the expression takes them they
    /// are dropped, when control leaves it, before the temporaries around it.
    pub(super) fn enter_operands(&mut self) -> Outer {
        let outer = Outer {
            temporaries: self.temporaries,
            variables: self.variables,
        };
        self.scopes.push(Vec::new());
        outer
    }

    /// Leaves the innermost scope at the end of `block`.
    pub(super) fn leave_scope(&mut self, block: BasicBlock, outer: Outer, span: Span) {
        self.end_scopes(block, self.scopes.len() - 1, span);
        self.forget_scope(outer);
    }

    /// Leaves the innermost scope, whose exits were all taken care of.
    pub(super) fn forget_scope(&mut self, outer: Outer) {
        let ended = self.scopes.pop().unwrap_or_default();
        self.drop_order.extend(ended.into_iter().rev());
        self.temporaries = outer.temporaries;
        self.variables = outer.variables;
    }

    /// Evaluates `e` into `dest`; its temporaries are dropped right after.
    pub(super) fn terminating_into(
        &mut self,
        dest: Place,
        block: BasicBlock,
        e: ExprId,
    ) -> BasicBlock {
        let outer = self.enter_scope(false);
        let end = self.expr_into(dest, block, e);
        self.leave_scope(end, outer, self.hir.expr(e).span);
        end
    }

    /// Ends the scopes from `depth` inwards, on an edge that leaves them.
    pub(crate) fn end_scopes(&mut self, block: BasicBlock, depth: usize, span: Span) {
        let locals: Vec<_> = self
            .scopes
            .iter()
            .skip(depth)
            .rev()
            .flat_map(|locals| locals.iter().rev().copied())
            .collect();
        for local in locals {
            self.push(block, StatementKind::StorageDead(local), span);
        }
    }

    /// Ends every scope but the outermost (`finish` ends that one), for an early `return`.
    pub(super) fn end_scopes_for_return(&mut self, block: BasicBlock, span: Span) {
        let locals: Vec<_> = self
            .scopes
            .iter()
            .skip(1)
            .rev()
            .flat_map(|locals| locals.iter().rev().copied())
            .filter(|local| !trivial_drop(self.locals[local.index()].ty))
            .collect();
        for local in locals {
            self.push(block, StatementKind::StorageDead(local), span);
        }
    }

    /// Whether code at `span` follows the 2024 edition's rules for temporaries.
    pub(super) fn drops_temporaries_early(&self, span: Span) -> bool {
        let krate = self.tcx.hir.def_krates[self.hir.owner.0 as usize];
        span.expn_edition()
            .unwrap_or(self.tcx.hir.crate_editions[krate as usize])
            >= Edition::E2024
    }

    // ---------------------------------------------------------------------------------------
    // Extended temporaries

    /// The initializer of a `let` whose variables are in `scope`.
    pub(super) fn extend_initializer(&mut self, init: ExprId, pat: Option<PatId>, scope: usize) {
        self.extend_borrowed(init, scope);
        if pat.is_some_and(|pat| self.pattern_borrows(pat)) {
            self.extend_operand(init, scope);
        }
    }

    /// Extends the temporaries `e` borrows from: `&temp()`, `Some(&temp())`, `{ …; &temp() }`.
    fn extend_borrowed(&mut self, e: ExprId, scope: usize) {
        let hir = self.hir;
        match &hir.expr(e).kind {
            ExprKind::AddrOf(_, _, x) => {
                self.extend_borrowed(*x, scope);
                self.extend_operand(*x, scope);
            }
            ExprKind::Struct { fields, .. } => {
                for field in fields {
                    self.extend_borrowed(field.expr, scope);
                }
            }
            ExprKind::Array(items) | ExprKind::Tuple(items) => {
                for &x in items {
                    self.extend_borrowed(x, scope);
                }
            }
            ExprKind::Cast(x, _) => self.extend_borrowed(*x, scope),
            ExprKind::Block(block, _) => {
                if let Some(tail) = block.tail {
                    self.extend_borrowed(tail, scope);
                }
                for stmt in &block.stmts {
                    if let hir::StmtKind::Let {
                        pat, super_: true, ..
                    } = stmt.kind
                    {
                        self.extended_super_lets.insert(pat, scope);
                    }
                }
            }
            ExprKind::If { then, els, .. } => {
                self.extend_borrowed(*then, scope);
                if let Some(els) = els {
                    self.extend_borrowed(*els, scope);
                }
            }
            ExprKind::Match { arms, .. } => {
                for arm in arms {
                    self.extend_borrowed(arm.body, scope);
                }
            }
            ExprKind::Call(f, args) if self.is_constructor(*f) => {
                for &x in args {
                    self.extend_borrowed(x, scope);
                }
            }
            // `format_args!` borrows its arguments.
            ExprKind::FormatArgs(format) => {
                self.extended.insert(e, scope);
                for &x in &format.args {
                    self.extend_borrowed(x, scope);
                    self.extend_operand(x, scope);
                }
            }
            _ => {}
        }
    }

    /// Extends the temporary `e` is, or is a part of.
    fn extend_operand(&mut self, e: ExprId, scope: usize) {
        self.extended.insert(e, scope);
        match self.hir.expr(e).kind {
            ExprKind::AddrOf(_, _, x)
            | ExprKind::Unary(hir::UnOp::Deref, x)
            | ExprKind::Field(x, _)
            | ExprKind::Index(x, ..) => self.extend_operand(x, scope),
            _ => {}
        }
    }

    fn is_constructor(&self, f: ExprId) -> bool {
        matches!(&self.hir.expr(f).kind, ExprKind::Path(hir::QPath::Resolved(None, path))
            if matches!(path.res, hir::Res::SelfCtor(_) | hir::Res::Def(hir::DefKind::Ctor(_, hir::CtorKind::Fn), _)))
    }

    /// Whether a pattern has an explicit `ref` binding.
    fn pattern_borrows(&self, pat: PatId) -> bool {
        match &self.hir.pat(pat).kind {
            PatKind::Binding { mode, .. } => matches!(mode, hir::BindingMode::Ref { .. }),
            PatKind::Box(pat) | PatKind::Deref(pat) => self.pattern_borrows(*pat),
            PatKind::Struct { fields, .. } => {
                fields.iter().any(|field| self.pattern_borrows(field.pat))
            }
            PatKind::Tuple { pats, .. } | PatKind::TupleStruct { pats, .. } | PatKind::Or(pats) => {
                pats.iter().any(|&pat| self.pattern_borrows(pat))
            }
            PatKind::Slice {
                before,
                rest,
                after,
                ..
            } => before
                .iter()
                .chain(after)
                .chain(rest)
                .any(|&pat| self.pattern_borrows(pat)),
            _ => false,
        }
    }
}

/// Types that visibly own nothing.
fn trivial_drop(ty: Ty) -> bool {
    match ty.kind() {
        TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::RawPtr(..)
        | TyKind::Ref(..)
        | TyKind::FnDef(..)
        | TyKind::FnPtr(_)
        | TyKind::Never => true,
        TyKind::Tuple(types) => types.as_slice().is_empty(),
        _ => false,
    }
}
