//! Checks that the bodies of a crate use their variables soundly: nothing is used after it
//! moved or before it's initialized, moved out of where it can't be, or written without `mut`.
//!
//! It accepts what it can't judge. Each body is built for it apart from the one that is
//! compiled, with the variables a closure captures under their own names.

mod access;
mod describe;
mod lifetimes;
mod loans;
mod moves;
mod patterns;
mod regions;

use crate::build::{Checkable, checkable};
use crate::mir::*;
use rayon::prelude::*;
use std::cell::RefCell;
use std::sync::Arc;
use urc_hir::{self as hir, BodyId, BodyKind, ClosureId};
use urc_span::{Diag, FxHashMap, Span};
use urc_ty::regions::{Flows, Known};
use urc_ty::traits::Eval;
use urc_ty::{Args, ClosureRef, Ty, TyCtxt, TyKind};

/// Checks every body of the crates being compiled and reports what is wrong with them.
pub fn check_bodies(tcx: &TyCtxt<'_>) {
    let known = Known::default();
    let bodies = 0..tcx.hir.bodies.len();
    let checked = (bodies.clone())
        .filter(|&i| tcx.hir.is_checked(tcx.hir.body(BodyId(i as u32)).owner))
        .count();
    let check = |i| {
        let id = BodyId(i as u32);
        let body = tcx.hir.body(id);
        let code = matches!(body.kind, BodyKind::Fn | BodyKind::Const | BodyKind::Static);
        if !code || !tcx.hir.is_checked(body.owner) || is_special(tcx, body.owner) {
            return Vec::new();
        }
        // Those in a closure come before it: where they put things is known then.
        let mut diags = Vec::new();
        for closure in 0..body.closures.len() {
            diags.extend(self::check(
                tcx,
                &known,
                id,
                Some(ClosureId(closure as u32)),
            ));
        }
        diags.extend(self::check(tcx, &known, id, None));
        diags.sort_by_key(|diag| diag.primary_span().map(|span| span.lo));
        diags
    };
    let found: Vec<Vec<Diag>> =
        urc_syntax::workers::wide(checked, || bodies.into_par_iter().map(check).collect());
    for diag in found.into_iter().flatten() {
        tcx.emit(diag);
    }
}

/// Whether a body isn't what it looks like, or is for features whose rules aren't known here.
fn is_special(tcx: &TyCtxt<'_>, owner: hir::DefId) -> bool {
    let unknown = [
        "custom_mir",
        "deref_patterns",
        "ergonomic_clones",
        "loop_match",
        "reborrow",
    ];
    let mut unknown = unknown.iter();
    unknown.any(|feature| tcx.hir.has_feature_for(owner, feature))
        || tcx.hir.get_item(owner).is_some_and(|item| {
            item.attrs.naked || matches!(item.kind, hir::ItemKind::GlobalAsm(_))
        })
}

fn check(tcx: &TyCtxt<'_>, known: &Known, id: BodyId, closure: Option<ClosureId>) -> Vec<Diag> {
    let Some(checkable) = checkable(tcx, id, closure) else {
        return Vec::new();
    };
    let mut checker = Checker::new(tcx, id, checkable);
    checker.find_flow();
    checker.check_moves();
    checker.check_accesses();
    if closure.is_none() {
        checker.check_patterns();
    }
    if checker.diags.is_empty() {
        checker.check_loans(known);
    }
    checker.diags
}

/// Where a closure puts what it gets.
fn flows(tcx: &TyCtxt<'_>, known: &Known, closure: ClosureRef) -> Option<Arc<Flows>> {
    if let Some(flows) = known.flows(closure) {
        return Some(flows);
    }
    thread_local! {
        /// A closure can call itself through the function that returns it.
        static FINDING: RefCell<Vec<ClosureRef>> = const { RefCell::new(Vec::new()) };
    }
    if FINDING.with_borrow(|finding| finding.contains(&closure)) {
        return None;
    }
    let id = BodyId(closure.body);
    let checkable = checkable(tcx, id, Some(ClosureId(closure.index)))?;
    let mut checker = Checker::new(tcx, id, checkable);
    FINDING.with_borrow_mut(|finding| finding.push(closure));
    checker.find_flow();
    checker.relate_regions(known);
    FINDING.with_borrow_mut(|finding| finding.pop());
    known.flows(closure)
}

/// Whether `inner` is `outer` or something in it.
fn is_within(inner: &Place, outer: &Place) -> bool {
    inner.local == outer.local
        && inner.projection.len() >= outer.projection.len()
        && (inner.projection.iter())
            .zip(&outer.projection)
            .all(|(a, b)| match (a, b) {
                (PlaceElem::Field(a, _), PlaceElem::Field(b, _)) => a == b,
                (PlaceElem::Index(_), _) | (_, PlaceElem::Index(_)) => false,
                (a, b) => a == b,
            })
}

/// Where in a body: a block, and one of its statements or, after them, its terminator.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct At {
    block: usize,
    index: usize,
}

impl At {
    /// Instead of a block: the index is that of a type that the program writes for a place.
    const WRITTEN: usize = usize::MAX;
}

struct Checker<'a, 'h> {
    tcx: &'a TyCtxt<'h>,
    id: BodyId,
    hir: &'h hir::Body,
    c: Checkable<'h>,
    /// For each block that can be reached, how much of it can and what follows.
    flow: Vec<Option<Flow>>,
    /// The blocks that can be reached, in reverse postorder.
    order: Vec<usize>,
    empty: RefCell<FxHashMap<Ty, bool>>,
    diags: Vec<Diag>,
    /// Where there's an error already.
    wrong: Vec<At>,
}

struct Flow {
    /// How many statements run. The terminator does if it's all of them.
    statements: usize,
    next: Vec<BasicBlock>,
}

impl<'a, 'h> Checker<'a, 'h> {
    fn new(tcx: &'a TyCtxt<'h>, id: BodyId, c: Checkable<'h>) -> Self {
        Checker {
            tcx,
            id,
            hir: tcx.hir.body(id),
            flow: c.body.blocks.iter().map(|_| None).collect(),
            c,
            order: Vec::new(),
            empty: RefCell::default(),
            diags: Vec::new(),
            wrong: Vec::new(),
        }
    }

    // ---------------------------------------------------------------------------------------
    // Control flow

    fn find_flow(&mut self) {
        let mut stack = vec![(self.c.entry, 0)];
        self.flow[self.c.entry.index()] = Some(self.flow_of(self.c.entry));
        while let Some((block, next)) = stack.last_mut() {
            let flow = self.flow[block.index()].as_ref().unwrap();
            let Some(&successor) = flow.next.get(*next) else {
                self.order.push(block.index());
                stack.pop();
                continue;
            };
            *next += 1;
            if self.flow[successor.index()].is_none() {
                self.flow[successor.index()] = Some(self.flow_of(successor));
                stack.push((successor, 0));
            }
        }
        self.order.reverse();
    }

    fn flow_of(&self, block: BasicBlock) -> Flow {
        let data = &self.c.body.blocks[block.index()];
        // What makes a value of a type without values doesn't return.
        let diverges = data.stmts.iter().position(|statement| {
            matches!(&statement.kind, StatementKind::Assign(place, _)
                if place.is_local() && self.c.body.local_ty(place.local).is_never())
        });
        if let Some(last) = diverges {
            return Flow {
                statements: last,
                next: Vec::new(),
            };
        }
        let statements = data.stmts.len();
        if let Some(&to) = self.c.resumes.get(&block) {
            let next = vec![to];
            return Flow { statements, next };
        }
        let next = match data.terminator.as_ref().map(|terminator| &terminator.kind) {
            Some(TerminatorKind::Call {
                func, destination, ..
            }) if {
                let output = self.place_ty(destination);
                never_returns(self.tcx, func) || self.is_empty(output, 0)
            } =>
            {
                Vec::new()
            }
            Some(kind) => kind.successors(),
            None => Vec::new(),
        };
        Flow { statements, next }
    }

    /// Whether a type visibly has no values.
    fn is_empty(&self, ty: Ty, depth: usize) -> bool {
        match *ty.kind() {
            TyKind::Never => return true,
            TyKind::Adt(..) | TyKind::Tuple(_) if depth < 4 => {}
            _ => return false,
        }
        if let Some(&known) = self.empty.borrow().get(&ty) {
            return known;
        }
        self.empty.borrow_mut().insert(ty, false);
        let result = match *ty.kind() {
            TyKind::Adt(def, args) => {
                let adt = self.tcx.adt_def(def);
                !adt.is_union()
                    && (adt.is_enum() || !adt.variants.is_empty())
                    && adt.variants.iter().all(|variant| {
                        (variant.fields.iter())
                            .any(|field| self.is_empty(field.ty.subst(args), depth + 1))
                    })
            }
            TyKind::Tuple(types) => types
                .as_slice()
                .iter()
                .any(|&ty| self.is_empty(ty, depth + 1)),
            _ => false,
        };
        self.empty.borrow_mut().insert(ty, result);
        result
    }

    // ---------------------------------------------------------------------------------------
    // Types and places

    fn place_ty(&self, place: &Place) -> Ty {
        self.part_ty(place, place.projection.len())
    }

    /// The type of the place the first `count` projections lead to.
    fn part_ty(&self, place: &Place, count: usize) -> Ty {
        (place.projection[..count].iter()).fold(self.c.body.local_ty(place.local), |ty, element| {
            crate::mono::projection_ty(self.tcx, ty, element)
        })
    }

    /// Whether values of a type move for sure: it's known, and isn't `Copy`.
    fn moves(&self, ty: Ty) -> bool {
        if ty.has_errors() || ty.has_infer() {
            return false;
        }
        let Some(copy) = self.tcx.lang_item("copy") else {
            return false;
        };
        let infcx = urc_ty::infer::InferCtxt::new(self.tcx);
        let env = urc_ty::traits::ParamEnv::for_item(self.tcx, self.hir.owner);
        let solver =
            urc_ty::traits::Solver::new(self.tcx, &infcx, &env, &urc_ty::traits::NoClosures);
        let copy = urc_ty::TraitRef::new(copy, Args::from_tys(&[ty]));
        solver.evaluate(urc_ty::Predicate::Trait(copy)) == Eval::Fails
    }

    /// The variable a local is.
    fn variable(&self, local: Local) -> Option<&'h hir::Local> {
        let variable = self.c.variables.get(local.index()).copied().flatten()?;
        Some(self.hir.local(variable))
    }

    /// Whether a local is of a coroutine's own machinery.
    fn is_frame(&self, local: Local) -> bool {
        self.c.is_coroutine && matches!(local.0, 1 | 2)
    }

    // ---------------------------------------------------------------------------------------
    // Positions

    fn statement(&self, at: At) -> Option<&Statement> {
        self.c.body.blocks[at.block].stmts.get(at.index)
    }

    fn terminator(&self, at: At) -> Option<&Terminator> {
        let block = &self.c.body.blocks[at.block];
        block
            .terminator
            .as_ref()
            .filter(|_| at.index == block.stmts.len())
    }

    fn span_at(&self, at: At) -> Span {
        match (self.statement(at), self.terminator(at)) {
            (Some(statement), _) => statement.span,
            (_, Some(terminator)) => terminator.span,
            _ => self.c.body.span,
        }
    }

    /// Where a local that `at` is about goes away: scopes end with a brace.
    fn end_span(&self, at: At) -> Span {
        let span = self.span_at(at);
        let is_block = |e: &hir::Expr| matches!(e.kind, hir::ExprKind::Block(..)) && e.span == span;
        match self.hir.exprs.iter().any(is_block) {
            true => Span {
                lo: span.hi - 1,
                ..span
            },
            false => span,
        }
    }

    /// Where a closure uses what it borrows at `at`: the first place in it that names it.
    fn capture_span(&self, at: At, place: &Place) -> Span {
        let closure = self.span_at(at);
        let within = |span: Span| closure.lo <= span.lo && span.hi <= closure.hi;
        let variable = self.c.variables.get(place.local.index()).copied().flatten();
        let is_it = |e: &hir::Expr| match &e.kind {
            hir::ExprKind::Path(hir::QPath::Resolved(None, path)) => {
                matches!(path.res, hir::Res::Local(local) if variable.is_some_and(|v| v.0 == local))
            }
            _ => false,
        };
        let all = self.hir.exprs.iter().enumerate();
        let named = all.filter(|(_, e)| within(e.span) && is_it(e));
        let Some((mut index, first)) = named.min_by_key(|(_, e)| e.span.lo) else {
            return closure;
        };
        let mut span = first.span;
        let fields = place.projection.iter();
        for _ in fields.filter(|element| matches!(element, PlaceElem::Field(..))) {
            let of = |e: &hir::Expr| matches!(e.kind, hir::ExprKind::Field(of, _) if of.0 as usize == index);
            let Some(outer) = self.hir.exprs.iter().position(of) else {
                break;
            };
            index = outer;
            span = self.hir.exprs[outer].span;
        }
        span
    }

    /// Where the program names `local` for what happens at `at`.
    fn operand_span(&self, at: At, local: Local) -> Span {
        let whole = self.span_at(at);
        if self.looks_at_variant(at) {
            return self.scrutinee_span(whole);
        }
        if matches!(self.statement(at).map(|s| &s.kind),
            Some(StatementKind::Assign(_, value))
                if !matches!(value, Rvalue::Aggregate(..) | Rvalue::BinaryOp(..) | Rvalue::CheckedBinaryOp(..)))
        {
            return whole;
        }
        let named = (self.c.facts.operands.iter())
            .filter(|(block, of, _)| block.index() == at.block && *of == local)
            .map(|&(_, _, span)| span);
        let distance = |span: Span| {
            let outside = !(whole.lo <= span.lo && span.hi <= whole.hi);
            (outside, span.lo.abs_diff(whole.lo))
        };
        named.min_by_key(|&span| distance(span)).unwrap_or(whole)
    }

    /// Whether it's found out at `at` which variant something is.
    fn looks_at_variant(&self, at: At) -> bool {
        matches!(
            self.statement(at).map(|statement| &statement.kind),
            Some(StatementKind::Assign(_, Rvalue::Discriminant(_)))
        )
    }

    /// What the `match` around the pattern at `span` is about, or that itself.
    fn scrutinee_span(&self, span: Span) -> Span {
        let within = |outer: Span| outer.lo <= span.lo && span.hi <= outer.hi;
        let matches = self.hir.exprs.iter().filter_map(|e| match e.kind {
            hir::ExprKind::Match { scrutinee, .. } if within(e.span) => {
                let of = self.hir.expr(scrutinee).span;
                (!within(of)).then_some((e.span.hi - e.span.lo, of))
            }
            _ => None,
        });
        matches
            .min_by_key(|&(size, _)| size)
            .map_or(span, |(_, of)| of)
    }

    /// Whether what happens at `at` is an assignment the program spells out.
    fn is_assignment(&self, at: At) -> bool {
        (self.c.facts.assigns).contains_key(&(BasicBlock(at.block as u32), at.index))
    }

    /// Where to point for the assignment at `at`.
    fn assignment_span(&self, at: At) -> Span {
        let target = (self.c.facts.assigns).get(&(BasicBlock(at.block as u32), at.index));
        if let Some(&target) = target
            && let Some(Statement {
                kind: StatementKind::Assign(place, _),
                ..
            }) = self.statement(at)
        {
            // It begins with dropping the old value.
            let layout = crate::layout::LayoutCx::for_frame_drop_analysis(self.tcx);
            if layout.needs_drop(self.place_ty(place)) {
                return target;
            }
        }
        self.span_at(at)
    }

    fn is_capture(&self, at: At) -> bool {
        (self.c.facts.captures).contains(&(BasicBlock(at.block as u32), at.index))
    }
}

/// Whether a function is declared to return `!`.
fn never_returns(tcx: &TyCtxt<'_>, func: &Operand) -> bool {
    matches!(func, Operand::Constant(constant)
        if matches!(*constant.ty.kind(), TyKind::FnDef(def, _)
            if tcx.fn_sig(def).output().is_never()))
}
