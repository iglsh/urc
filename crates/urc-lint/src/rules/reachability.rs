//! Code that nothing leads to. Follows what rustc's type checker does for `unreachable_code`.

use crate::cx::BodyCx;
use crate::diag::Finding;
use crate::lint::*;
use urc_hir::*;
use urc_span::hygiene::ExpnKind;
use urc_span::{FxHashSet, Span};

/// Reports them, and gives the expressions that are never evaluated.
pub fn check(cx: &BodyCx<'_>) -> FxHashSet<ExprId> {
    let mut walk = Walk {
        cx,
        state: State::Reached,
        broken: Vec::new(),
        is_dead: false,
        dead: FxHashSet::default(),
    };
    let is_wanted = [UNREACHABLE_CODE, UNUSED_VARIABLES, UNUSED_ASSIGNMENTS]
        .into_iter()
        .any(|lint| cx.wants(lint));
    if is_wanted && cx.types.expr_tys.iter().any(|ty| ty.is_never()) {
        walk.expr(cx.body.value);
    }
    walk.dead
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum State {
    Reached,
    /// Not reached, because of what's there.
    Left(ExprId),
    /// That has been said.
    Told,
}

struct Walk<'a> {
    cx: &'a BodyCx<'a>,
    state: State,
    /// The loops and blocks that something breaks out of.
    broken: Vec<LoopId>,
    /// Whether something around isn't reached.
    is_dead: bool,
    dead: FxHashSet<ExprId>,
}

impl Walk<'_> {
    fn warn(&mut self, e: ExprId, span: Span, what: &str) {
        let State::Left(by) = self.state else { return };
        if self.cx.is_made_up(e) {
            return;
        }
        self.state = State::Told;
        let span = self.outside(span);
        let finding = Finding::new(UNREACHABLE_CODE, span, format!("unreachable {what}"))
            .label(format!("unreachable {what}"))
            .also(
                self.cx.span(by),
                "any code following this expression is unreachable",
            );
        self.cx.lint(e, finding);
    }

    /// Where a macro of another crate was used, for what's in it.
    fn outside(&self, mut span: Span) -> Span {
        while span.from_expansion() {
            let expn = span.ctxt.outer_expn().data();
            if expn.kind != ExpnKind::Macro || expn.def_crate == self.cx.inputs.krate.0 {
                break;
            }
            span = expn.call_site;
        }
        span
    }

    fn block(&mut self, e: ExprId, block: &Block) {
        for stmt in &block.stmts {
            let first = match &stmt.kind {
                StmtKind::Let { init, .. } => init.unwrap_or(e),
                StmtKind::Expr(e) => *e,
            };
            self.warn(first, stmt.span, "statement");
            let before = std::mem::replace(&mut self.state, State::Reached);
            let was_dead = self.is_dead;
            self.is_dead |= before != State::Reached;
            match &stmt.kind {
                StmtKind::Let { init, els, .. } => {
                    init.iter().for_each(|&init| self.expr(init));
                    if let Some(els) = els {
                        let after = self.state;
                        self.state = State::Reached;
                        self.block(e, els);
                        self.state = after;
                    }
                }
                StmtKind::Expr(e) => self.expr(*e),
            }
            self.is_dead = was_dead;
            self.state = self.state.max(before);
        }
        if let Some(tail) = block.tail {
            self.expr(tail);
        }
    }

    /// Goes over one of several ways, and gives what's known after it.
    fn branch(&mut self, e: ExprId, is_dead: bool) -> State {
        self.state = State::Reached;
        let was_dead = self.is_dead;
        self.is_dead |= is_dead;
        self.expr(e);
        self.is_dead = was_dead;
        self.state
    }

    fn expr(&mut self, e: ExprId) {
        let cx = self.cx;
        let kind = cx.kind(e);
        let is_control = matches!(
            kind,
            ExprKind::Block(..)
                | ExprKind::If { .. }
                | ExprKind::Let { .. }
                | ExprKind::Loop { .. }
                | ExprKind::Match { .. }
        );
        // A cast can be there to give `!` a type.
        if !is_control {
            self.warn(e, cx.span(e), "expression");
        }
        let before = std::mem::replace(&mut self.state, State::Reached);
        let was_dead = self.is_dead;
        self.is_dead |= before != State::Reached;
        if self.is_dead {
            self.dead.insert(e);
        }
        match kind {
            ExprKind::Block(block, label) => {
                self.block(e, block);
                if label.is_some_and(|label| self.broken.contains(&label)) {
                    self.state = State::Reached;
                }
            }
            ExprKind::If { cond, then, els } => {
                self.expr(*cond);
                self.warn(*then, cx.span(*then), "block in `if` or `while` expression");
                let after = self.state;
                let is_dead = after != State::Reached;
                let then = self.branch(*then, is_dead);
                let els = els.map_or(State::Reached, |els| self.branch(els, is_dead));
                self.state = after.max(then.min(els));
            }
            ExprKind::Let { init, .. } => self.expr(*init),
            ExprKind::Loop { body, id, .. } => {
                self.block(e, body);
                self.state = match self.broken.contains(id) {
                    true => State::Reached,
                    false => State::Left(e),
                };
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.expr(*scrutinee);
                if !cx.is_made_up(e) {
                    arms.iter()
                        .for_each(|arm| self.warn(arm.body, cx.span(arm.body), "arm"));
                }
                let after = self.state;
                self.is_dead |= after != State::Reached;
                let mut all = if arms.is_empty() {
                    State::Left(e)
                } else {
                    State::Told
                };
                for arm in arms {
                    self.state = State::Reached;
                    if let Some(guard) = arm.guard {
                        self.expr(guard);
                    }
                    self.expr(arm.body);
                    all = all.min(self.state);
                }
                self.state = after.max(all);
            }
            ExprKind::Binary(BinOpKind::And | BinOpKind::Or, a, b) => {
                self.expr(*a);
                let after = self.state;
                self.expr(*b);
                self.state = after;
            }
            ExprKind::Closure(id) => {
                self.expr(cx.body.closures[id.index()].body);
                self.state = State::Reached;
            }
            ExprKind::Assign(place, value) => {
                self.expr(*value);
                self.expr(*place);
            }
            ExprKind::Break { target, value } => {
                value.iter().for_each(|&value| self.expr(value));
                if matches!(self.state, State::Reached) {
                    self.broken.extend(*target);
                }
            }
            _ => {
                let mut inside = Vec::new();
                crate::tree::children(cx.body, e, &mut |child, _| inside.push(child));
                inside.into_iter().for_each(|child| self.expr(child));
            }
        }
        match kind {
            _ if is_control => {}
            ExprKind::Call(f, _) => self.warn(e, cx.span(*f), "call"),
            ExprKind::MethodCall { segment, .. } => self.warn(e, segment.ident.span, "call"),
            ExprKind::Cast(..) if self.state != State::Reached => {}
            ExprKind::ConstBlock(_) => self.state = State::Reached,
            _ => self.warn(e, cx.span(e), "expression"),
        }
        self.is_dead = was_dead;
        let is_place = matches!(
            kind,
            ExprKind::Path(_) | ExprKind::Field(..) | ExprKind::Index(..)
        );
        if self.state == State::Reached && cx.ty(e).is_never() && !is_place {
            self.state = State::Left(e);
        }
        self.state = self.state.max(before);
    }
}
