//! Building MIR from typed HIR.

mod asm;
pub mod coroutine;
pub mod coroutine_drop;
mod coroutine_liveness;
mod expr;
mod format;
mod matches;
mod promote;
mod scopes;

use crate::mir::*;
use std::sync::Arc;
use urc_hir as hir;
use urc_hir::{BodyId, ClosureId, ExprId, LocalId, LoopId, Mutability};
use urc_span::{FxHashMap, FxHashSet, Span};
use urc_ty::regions::{Callee, Written};
use urc_ty::typeck::{CaptureKind, CaptureProj, TypeckResults};
use urc_ty::{Args, ClosureRef, Ty, TyCtxt, TyKind};

pub(crate) struct LoopScope {
    pub break_block: BasicBlock,
    pub continue_block: BasicBlock,
    pub dest: Place,
    pub scope_depth: usize,
}

// Type-check errors may leave unresolved inference variables in the results.
// Stop before normalizing them in a new inference context. The collector sees
// the diagnostics and never emits this placeholder body.
fn failed_body(source: MirSource, span: Span) -> Body {
    Body {
        source,
        locals: vec![LocalDecl {
            ty: Ty::ERROR,
            mutable: true,
            name: None,
            span,
        }],
        arg_count: 0,
        blocks: vec![BasicBlockData {
            scope: Scope::default(),
            stmts: Vec::new(),
            terminator: Some(Terminator {
                kind: TerminatorKind::Unreachable,
                span,
            }),
        }],
        span,
        c_variadic: false,
        unwind: None,
        required: Vec::new(),
        drop_order: Vec::new(),
    }
}

pub(crate) struct Builder<'a, 'h> {
    pub tcx: &'a TyCtxt<'h>,
    pub hir: &'h hir::Body,
    pub body_id: BodyId,
    pub tr: Arc<TypeckResults>,
    pub locals: Vec<LocalDecl>,
    pub blocks: Vec<BasicBlockData>,
    /// HIR locals → MIR places (usually a local; in closures, captured variables are
    /// places in the environment).
    pub var_map: FxHashMap<LocalId, Place>,
    pub loops: FxHashMap<LoopId, LoopScope>,
    pub span: Span,
    /// Generating a closure body: which closure, and its environment argument's form.
    pub closure: Option<(ClosureId, ClosureRef)>,
    pub overflow_checks: bool,
    pub coroutine: Option<coroutine::Suspensions>,
    /// In a closure: stand-ins for the variables from outside, and what the closure has of
    /// them. The body is built with the stand-ins; `finish` puts in the captured places.
    outside: Vec<Local>,
    captured: Vec<Captured>,
    /// The scopes being built, outermost first: what each drops, in order of creation.
    scopes: Vec<Vec<Local>>,
    /// The locals of the scopes that ended, in the order they're dropped.
    drop_order: Vec<Local>,
    /// Which scope new temporaries and new variables go in.
    temporaries: usize,
    variables: usize,
    /// Expressions whose temporary outlives its usual scope (`let x = &temp();`).
    extended: FxHashMap<ExprId, usize>,
    extended_super_lets: FxHashMap<hir::PatId, usize>,
    /// Constants borrowed in part, whose whole lives forever (`&CONST[i]`).
    promoted_bases: Vec<ExprId>,
    /// What the move checker needs to know, when the body is for it.
    facts: Option<Facts<'h>>,
}

/// What [`crate::check`] needs to know of a body beyond its MIR.
#[derive(Default)]
pub(crate) struct Facts<'h> {
    /// The statements that are assignments the program spells out, and what it assigns to.
    pub assigns: FxHashMap<(BasicBlock, usize), Span>,
    /// The statements that borrow for a closure.
    pub captures: FxHashSet<(BasicBlock, usize)>,
    /// The variables a closure may capture more of than it should: all of an enum with one
    /// variant instead of the fields it uses.
    pub captured_enums: FxHashSet<Local>,
    /// The order in which the fields of a struct get their values, where it's another than
    /// that of their declarations.
    pub orders: FxHashMap<(BasicBlock, usize), Vec<usize>>,
    /// Where the program names what an operand of a block is read from.
    pub operands: Vec<(BasicBlock, Local, Span)>,
    /// The statements that borrow something that is in use from then on, unlike the receiver of
    /// a method, which is from the call on.
    pub at_once: FxHashSet<(BasicBlock, usize)>,
    /// The statements that stand for a `let` being done, and the variable it gave a value.
    pub declared: FxHashMap<(BasicBlock, usize), Local>,
    /// The whole expressions of the methods that blocks call.
    pub calls: FxHashMap<BasicBlock, Span>,
    /// How the functions that blocks call are written.
    pub callees: FxHashMap<BasicBlock, Callee<'h>>,
    /// The types that are written for places, and whether they have just those or only fit them.
    pub types: Vec<(Place, &'h hir::Ty, bool)>,
    /// The type that's written for the value of an assignment.
    pub values: FxHashMap<(BasicBlock, usize), Written<'h>>,
}

/// A body being built, complete but for what [`Builder::finish`] does.
pub(crate) struct Built<'a, 'h> {
    builder: Builder<'a, 'h>,
    source: MirSource,
    arg_count: usize,
    c_variadic: bool,
}

/// A body for [`crate::check`]. A closure's names the variables from outside themselves.
pub(crate) struct Checkable<'h> {
    pub body: Body,
    pub facts: Facts<'h>,
    pub entry: BasicBlock,
    /// The variable each local is.
    pub variables: Vec<Option<LocalId>>,
    /// The locals that stand for variables from outside.
    pub outside: Vec<Local>,
    /// The places in them that the closure captures, and whether it borrows them.
    pub captured: Vec<(Place, bool)>,
    /// Where a coroutine goes on after the blocks that suspend it.
    pub resumes: FxHashMap<BasicBlock, BasicBlock>,
    pub is_coroutine: bool,
}

/// The body of a function, constant or static for the move checker, or that of a closure in
/// it. `None` if there's nothing to check.
pub(crate) fn checkable<'h>(
    tcx: &TyCtxt<'h>,
    body_id: BodyId,
    closure: Option<ClosureId>,
) -> Option<Checkable<'h>> {
    let hb = tcx.hir.body(body_id);
    let tr = tcx.typeck(body_id);
    if tr.tainted_by_errors {
        return None;
    }
    let facts = Some(Facts::default());
    let (built, resumes, is_coroutine) = match closure {
        None => {
            let is_async = matches!(tcx.hir.get_item(hb.owner).map(|item| &item.kind),
                Some(hir::ItemKind::Fn(function)) if function.sig.is_async);
            if is_async {
                let TyKind::Coroutine(c, _) = *tcx.own_output(hb.owner).kind() else {
                    return None;
                };
                let (built, resumes) = coroutine::built(tcx, c, false, facts)?;
                (built, resumes, true)
            } else {
                (built(tcx, body_id, false, facts), Vec::new(), false)
            }
        }
        Some(id) => match *tr.closures[id.index()].as_ref()?.ty.kind() {
            TyKind::Closure(c, _) => (built_closure(tcx, c, false, facts), Vec::new(), false),
            TyKind::Coroutine(c, _) => {
                let (built, resumes) = coroutine::built(tcx, c, false, facts)?;
                (built, resumes, true)
            }
            _ => return None,
        },
    };
    let mut builder = built.builder;
    let mut variables = vec![None; builder.locals.len()];
    for (&variable, place) in &builder.var_map {
        if place.is_local() {
            variables[place.local.index()] = Some(variable);
        }
    }
    let outside = std::mem::take(&mut builder.outside);
    let facts = builder.facts.take()?;
    let captured = std::mem::take(&mut builder.captured).into_iter();
    let captured = captured.map(|c| {
        let borrowed = c.env.projection.last() == Some(&PlaceElem::Deref);
        (c.place, borrowed)
    });
    let captured = captured.collect();
    Some(Checkable {
        body: builder.finish(built.source, built.arg_count, built.c_variadic),
        facts,
        // The first block of a coroutine is for the state it's in.
        entry: BasicBlock(is_coroutine as u32),
        variables,
        outside,
        captured,
        resumes: resumes.into_iter().collect(),
        is_coroutine,
    })
}

/// A place in a variable from outside a closure, and where the closure has it.
struct Captured {
    place: Place,
    env: Place,
}

/// Builds the MIR of a body (a function, constant or static).
pub fn build(tcx: &TyCtxt<'_>, body_id: BodyId, overflow_checks: bool) -> Body {
    let hb = tcx.hir.body(body_id);
    if let Some(item) = tcx.hir.get_item(hb.owner)
        && matches!(&item.kind, hir::ItemKind::Fn(function) if function.sig.is_async)
    {
        return coroutine::constructor(tcx, body_id);
    }
    let tr = tcx.typeck(body_id);
    if tr.tainted_by_errors || tcx.dcx.has_errors() {
        return failed_body(MirSource::Item(hb.owner), hb.span);
    }
    built(tcx, body_id, overflow_checks, None).finish()
}

fn built<'a, 'h>(
    tcx: &'a TyCtxt<'h>,
    body_id: BodyId,
    overflow_checks: bool,
    facts: Option<Facts<'h>>,
) -> Built<'a, 'h> {
    let hb = tcx.hir.body(body_id);
    let tr = tcx.typeck(body_id);
    let mut b = Builder::new(tcx, hb, body_id, tr, overflow_checks);
    b.facts = facts;
    let source = match hb.kind {
        hir::BodyKind::AnonConst | hir::BodyKind::FieldDefault { .. } => {
            MirSource::AnonConst(hb.owner, body_id.0)
        }
        _ => MirSource::Item(hb.owner),
    };
    let ret_ty = match hb.kind {
        hir::BodyKind::Fn => b.tcx.fn_sig(hb.owner).output(),
        hir::BodyKind::Const | hir::BodyKind::Static => b.tcx.type_of(hb.owner),
        hir::BodyKind::AnonConst => b.tr.expr_ty(hb.value),
        hir::BodyKind::FieldDefault { variant, field } => {
            b.tcx.adt_def(hb.owner).variants[variant as usize].fields[field as usize].ty
        }
    };
    let ret_ty = crate::normalize_in(tcx, hb.owner, ret_ty);
    b.new_local(ret_ty, None, hb.span, true);
    // Pattern types have already been peeled by match ergonomics. The ABI
    // receives the declared types; binding patterns perform those dereferences.
    let param_tys: Vec<Ty> = if hb.kind == hir::BodyKind::Fn {
        tcx.fn_sig(hb.owner).inputs().to_vec()
    } else {
        hb.params.iter().map(|p| b.tr.pat_ty(*p)).collect()
    };
    let mut c_variadic = false;
    if hb.kind == hir::BodyKind::Fn {
        c_variadic = tcx.fn_sig(hb.owner).c_variadic;
    }
    let args = b.declare_params(&hb.params.clone(), &param_tys);
    let start = b.new_block();
    let mut block = start;
    block = b.bind_params(block, &hb.params.clone(), &args);
    // `mem::drop` delegates to parameter cleanup in core's source. Until general
    // scope elaboration exists, preserve its explicit destruction semantics in
    // the body, including calls through a reified function pointer.
    if args.len() == 1 && tcx.def_path(hb.owner) == "core::mem::drop" {
        let end = b.new_block();
        b.terminate(
            block,
            TerminatorKind::Drop {
                place: Place::local(args[0]),
                target: end,
                shallow: false,
            },
            hb.span,
        );
        b.terminate(end, TerminatorKind::Return, hb.span);
        return b.built(source, param_tys.len(), c_variadic);
    }
    let value = hb.value;
    if hb.kind != hir::BodyKind::Fn {
        // What a constant's value borrows from is never dropped.
        b.extend_initializer(value, None, 0);
    }
    let end = b.terminating_into(Place::ret(), block, value);
    if hb.kind != hir::BodyKind::Fn {
        b.scopes[0].clear();
    }
    b.terminate(end, TerminatorKind::Return, hb.span);
    b.built(source, param_tys.len(), c_variadic)
}

/// Builds an inline constant without lowering the surrounding runtime function: the value
/// of `expr`, with its adjustments if `adjusted`.
pub fn build_const_expr(
    tcx: &TyCtxt<'_>,
    body_id: BodyId,
    expr: hir::ExprId,
    adjusted: bool,
) -> Body {
    let hb = tcx.hir.body(body_id);
    let tr = tcx.typeck(body_id);
    if tr.tainted_by_errors {
        return failed_body(MirSource::AnonConst(hb.owner, expr.0), hb.span);
    }
    let ty = if adjusted {
        tr.expr_ty_adjusted(expr)
    } else {
        tr.expr_ty(expr)
    };
    let ret_ty = crate::normalize_in(tcx, hb.owner, ty);
    let mut b = Builder::new(tcx, hb, body_id, tr, true);
    b.new_local(ret_ty, None, hb.expr(expr).span, true);
    let start = b.new_block();
    b.extend_initializer(expr, None, 0);
    let outer = b.enter_scope(false);
    let end = if adjusted {
        b.expr_into(Place::ret(), start, expr)
    } else {
        b.expr_into_unadjusted(Place::ret(), start, expr)
    };
    b.leave_scope(end, outer, hb.expr(expr).span);
    b.scopes[0].clear();
    b.terminate(end, TerminatorKind::Return, hb.expr(expr).span);
    b.finish(MirSource::AnonConst(hb.owner, expr.0), 0, false)
}

/// Builds the MIR of a closure in a body. Parameters: the environment (`self`), then the
/// closure's own parameters.
pub fn build_closure(tcx: &TyCtxt<'_>, cref: ClosureRef, overflow_checks: bool) -> Body {
    let body_id = BodyId(cref.body);
    let hb = tcx.hir.body(body_id);
    if tcx.typeck(body_id).tainted_by_errors || tcx.dcx.has_errors() {
        return failed_body(MirSource::Item(hb.owner), hb.span);
    }
    built_closure(tcx, cref, overflow_checks, None).finish()
}

fn built_closure<'a, 'h>(
    tcx: &'a TyCtxt<'h>,
    cref: ClosureRef,
    overflow_checks: bool,
    facts: Option<Facts<'h>>,
) -> Built<'a, 'h> {
    let body_id = BodyId(cref.body);
    let id = ClosureId(cref.index);
    let hb = tcx.hir.body(body_id);
    let tr = tcx.typeck(body_id);
    let mut b = Builder::new(tcx, hb, body_id, tr.clone(), overflow_checks);
    b.facts = facts;
    let data = &hb.closures[id.index()];
    let result = tr.closures[id.index()]
        .clone()
        .expect("closure was type checked");
    b.closure = Some((id, cref));
    let output = if cref.by_move {
        urc_ty::traits::by_move_coroutine(cref, result.sig.output(), |t| t)
            .expect("a closure whose coroutine borrows from it")
    } else {
        result.sig.output()
    };
    b.new_local(output, None, data.span, true);
    // The environment: by value for `FnOnce`, else by reference.
    let kind = if cref.by_move {
        urc_ty::collect::ClosureKind::FnOnce
    } else {
        result.kind
    };
    let env_ty = match kind {
        urc_ty::collect::ClosureKind::FnOnce => result.ty,
        urc_ty::collect::ClosureKind::FnMut => Ty::reference(result.ty, Mutability::Mut),
        urc_ty::collect::ClosureKind::Fn => Ty::reference(result.ty, Mutability::Not),
    };
    let env = b.new_local(env_ty, None, data.span, false);
    let env_place = if kind == urc_ty::collect::ClosureKind::FnOnce {
        Place::local(env)
    } else {
        Place::local(env).deref()
    };
    let pats: Vec<hir::PatId> = data.params.iter().map(|(p, _)| *p).collect();
    let param_tys: Vec<Ty> = result.sig.inputs().to_vec();
    let args = b.declare_params(&pats, &param_tys);
    for (&local, (_, written)) in args.iter().zip(&data.params) {
        b.note_type(&Place::local(local), written.as_ref(), true);
    }
    b.note_type(&Place::ret(), data.ret.as_ref(), true);
    b.bind_captures(&result, &env_place, cref.by_move);
    let start = b.new_block();
    let block = b.bind_params(start, &pats, &args);
    let end = b.terminating_into(Place::ret(), block, data.body);
    b.terminate(end, TerminatorKind::Return, data.span);
    b.built(MirSource::Closure(cref), param_tys.len() + 1, false)
}

impl Built<'_, '_> {
    fn finish(self) -> Body {
        self.builder
            .finish(self.source, self.arg_count, self.c_variadic)
    }
}

impl<'a, 'h> Builder<'a, 'h> {
    fn new(
        tcx: &'a TyCtxt<'h>,
        hir: &'h hir::Body,
        body_id: BodyId,
        tr: Arc<TypeckResults>,
        overflow_checks: bool,
    ) -> Self {
        Builder {
            tcx,
            hir,
            body_id,
            tr,
            locals: Vec::new(),
            blocks: Vec::new(),
            var_map: FxHashMap::default(),
            loops: FxHashMap::default(),
            span: hir.span,
            closure: None,
            overflow_checks,
            coroutine: None,
            outside: Vec::new(),
            captured: Vec::new(),
            scopes: vec![Vec::new()],
            drop_order: Vec::new(),
            temporaries: 0,
            variables: 0,
            extended: FxHashMap::default(),
            extended_super_lets: FxHashMap::default(),
            promoted_bases: Vec::new(),
            facts: None,
        }
    }

    fn built(self, source: MirSource, arg_count: usize, c_variadic: bool) -> Built<'a, 'h> {
        Built {
            builder: self,
            source,
            arg_count,
            c_variadic,
        }
    }

    /// Reports an error, unless the body is only for the move checker: the one that is
    /// compiled reports it.
    fn emit(&self, diag: urc_span::Diag) {
        if self.facts.is_none() {
            self.tcx.emit(diag);
        }
    }

    /// Notes that the last statement of `block` is an assignment to `target`.
    fn note_assign(&mut self, block: BasicBlock, target: ExprId) {
        let span = self.hir.expr(target).span;
        let last = self.blocks[block.index()].stmts.len();
        if let (Some(facts), Some(last)) = (&mut self.facts, last.checked_sub(1)) {
            facts.assigns.insert((block, last), span);
        }
    }

    /// Notes that what the last statement of `block` borrows is in use at once.
    fn note_borrow(&mut self, block: BasicBlock) {
        let last = self.blocks[block.index()].stmts.len();
        if let (Some(facts), Some(last)) = (&mut self.facts, last.checked_sub(1)) {
            facts.at_once.insert((block, last));
        }
    }

    /// Notes that a `let` with this pattern is done at the end of `block`.
    fn note_declared(&mut self, block: BasicBlock, pat: hir::PatId) {
        let next = self.blocks[block.index()].stmts.len();
        if self.facts.is_some()
            && let hir::PatKind::Binding { local, .. } = self.hir.pat(pat).kind
        {
            let place = self.var_place(local);
            // A statement of its own: temporaries go away after it.
            let span = self.hir.pat(pat).span;
            self.push(block, StatementKind::Nop, span);
            let facts = self.facts.as_mut().unwrap();
            facts.declared.insert((block, next), place.local);
        }
    }

    /// Notes the type that's written for what the last statement of `block` assigns.
    fn note_value(&mut self, block: BasicBlock, written: Written<'h>) {
        let last = self.blocks[block.index()].stmts.len();
        if let (Some(facts), Some(last)) = (&mut self.facts, last.checked_sub(1)) {
            facts.values.insert((block, last), written);
        }
    }

    /// Notes the type that's written for a place, and whether it has just that or only fits it.
    fn note_type(&mut self, place: &Place, written: Option<&'h hir::Ty>, exact: bool) {
        if let (Some(facts), Some(written)) = (&mut self.facts, written) {
            facts.types.push((place.clone(), written, exact));
        }
    }

    fn note_operand(&mut self, block: BasicBlock, operand: &Operand, e: ExprId) {
        if let (Some(facts), Some(place)) = (&mut self.facts, operand.place()) {
            let span = self.hir.expr(e).span;
            facts.operands.push((block, place.local, span));
        }
    }

    /// The outside variables a closure's body names stand for what it captured of them.
    fn bind_captures(
        &mut self,
        result: &urc_ty::typeck::ClosureResult,
        env: &Place,
        by_move: bool,
    ) {
        let mut stand_ins = FxHashMap::default();
        let captured = result.upvars.iter().map(|up| up.local);
        for variable in result.mentioned.iter().copied().chain(captured) {
            if !stand_ins.contains_key(&variable) {
                let ty = self.norm(self.tr.local_tys[variable.index()]);
                let local = self.new_local(ty, None, self.hir.local(variable).span, true);
                stand_ins.insert(variable, local);
                self.outside.push(local);
                self.var_map.insert(variable, Place::local(local));
            }
        }
        for (i, up) in result.upvars.iter().enumerate() {
            let kind = if by_move { up.by_move_kind() } else { up.kind };
            let field = env.field(i as u32, self.norm(up.field_ty(kind)));
            self.captured.push(Captured {
                place: self.capture_place(Place::local(stand_ins[&up.local]), up),
                env: match kind {
                    CaptureKind::ByValue => field,
                    CaptureKind::ByRef(_) => field.deref(),
                },
            });
        }
    }

    /// The place `up` captures, in the variable at `root`.
    pub(crate) fn capture_place(&self, root: Place, up: &urc_ty::typeck::Upvar) -> Place {
        up.projs.iter().fold(root, |place, proj| match *proj {
            CaptureProj::Deref(_) => place.deref(),
            CaptureProj::Field(i, ty) => place.field(i, self.norm(ty)),
        })
    }

    /// Replaces the stand-ins for outside variables by the captured places.
    fn resolve_captures(&mut self) {
        if self.outside.is_empty() {
            return;
        }
        let mut missing = None;
        let mut resolve = |place: &mut Place, _moved: bool| {
            if !self.outside.contains(&place.local) {
                return;
            }
            let capture = self.captured.iter().find(|c| {
                c.place.local == place.local
                    && c.place.projection.len() <= place.projection.len()
                    && c.place
                        .projection
                        .iter()
                        .zip(&place.projection)
                        .all(|(a, b)| match (a, b) {
                            (PlaceElem::Field(a, _), PlaceElem::Field(b, _)) => a == b,
                            _ => a == b,
                        })
            });
            let Some(capture) = capture else {
                missing = Some(place.clone());
                return;
            };
            let rest = place.projection.split_off(capture.place.projection.len());
            *place = capture.env.clone();
            place.projection.extend(rest);
        };
        for block in &mut self.blocks {
            for statement in &mut block.stmts {
                coroutine::visit_statement(statement, &mut resolve);
            }
            if let Some(terminator) = &mut block.terminator {
                coroutine::visit_terminator(terminator, &mut resolve);
            }
        }
        for local in &self.outside {
            self.locals[local.index()].ty = Ty::UNIT;
        }
        if let Some(place) = missing {
            let message = format!("compiler bug: a closure uses `{place:?}` without capturing it");
            self.emit(urc_span::Diag::error(message).span(self.span, ""));
        }
    }

    fn finish(mut self, source: MirSource, arg_count: usize, c_variadic: bool) -> Body {
        self.resolve_captures();
        let mut drop_order = self.drop_order;
        for scope in self.scopes.iter().rev() {
            drop_order.extend(scope.iter().rev());
        }
        let mut blocks = self.blocks;
        // Blocks left open (after `return` or `break`) are unreachable.
        for b in blocks.iter_mut() {
            if matches!(
                b.terminator.as_ref().map(|term| &term.kind),
                Some(TerminatorKind::Return)
            ) {
                for local in self
                    .scopes
                    .iter()
                    .rev()
                    .flat_map(|scope| scope.iter().rev())
                {
                    b.stmts.push(Statement {
                        kind: StatementKind::StorageDead(*local),
                        span: self.span,
                    });
                }
            }
            if b.terminator.is_none() {
                b.terminator = Some(Terminator {
                    kind: TerminatorKind::Unreachable,
                    span: self.span,
                });
            }
        }
        Body {
            source,
            locals: self.locals,
            arg_count,
            blocks,
            span: self.span,
            c_variadic,
            unwind: None,
            required: Vec::new(),
            drop_order,
        }
    }

    /// Normalizes a type from typeck results (projections the body's where-clauses fix).
    pub(crate) fn norm(&self, t: Ty) -> Ty {
        crate::normalize_in(self.tcx, self.hir.owner, t)
    }

    pub(crate) fn expr_ty(&self, e: ExprId) -> Ty {
        self.norm(self.tr.expr_ty(e))
    }

    pub(crate) fn expr_ty_adjusted(&self, e: ExprId) -> Ty {
        self.norm(self.tr.expr_ty_adjusted(e))
    }

    pub(crate) fn new_local(
        &mut self,
        ty: Ty,
        name: Option<urc_span::Symbol>,
        span: Span,
        mutable: bool,
    ) -> Local {
        self.locals.push(LocalDecl {
            ty,
            mutable,
            name,
            span,
        });
        Local(self.locals.len() as u32 - 1)
    }

    pub(crate) fn new_block(&mut self) -> BasicBlock {
        self.blocks.push(BasicBlockData {
            scope: Scope::default(),
            stmts: Vec::new(),
            terminator: None,
        });
        BasicBlock(self.blocks.len() as u32 - 1)
    }

    pub(crate) fn push(&mut self, block: BasicBlock, kind: StatementKind, span: Span) {
        let b = &mut self.blocks[block.index()];
        if b.terminator.is_none() {
            b.stmts.push(Statement { kind, span });
        }
    }

    pub(crate) fn assign(&mut self, block: BasicBlock, place: Place, rv: Rvalue, span: Span) {
        self.push(block, StatementKind::Assign(place, rv), span);
    }

    pub(crate) fn terminate(&mut self, block: BasicBlock, kind: TerminatorKind, span: Span) {
        let b = &mut self.blocks[block.index()];
        if b.terminator.is_none() {
            b.terminator = Some(Terminator { kind, span });
        }
    }

    pub(crate) fn goto(&mut self, from: BasicBlock, to: BasicBlock, span: Span) {
        self.terminate(from, TerminatorKind::Goto(to), span);
    }

    fn declare_params(&mut self, pats: &[hir::PatId], tys: &[Ty]) -> Vec<Local> {
        let mut out = Vec::new();
        for (i, &p) in pats.iter().enumerate() {
            let ty = self.norm(tys.get(i).copied().unwrap_or(Ty::ERROR));
            let name = match &self.hir.pat(p).kind {
                hir::PatKind::Binding {
                    local, sub: None, ..
                } => Some(self.hir.local(*local).name.name),
                _ => None,
            };
            let l = self.new_local(ty, name, self.hir.pat(p).span, true);
            out.push(l);
        }
        out
    }

    fn bind_params(
        &mut self,
        mut block: BasicBlock,
        pats: &[hir::PatId],
        args: &[Local],
    ) -> BasicBlock {
        // What a pattern binds goes after later arguments and before earlier ones, which are
        // locals of their own for that.
        let drops = crate::layout::LayoutCx::for_frame_drop_analysis(self.tcx);
        let apart = pats.iter().zip(args).enumerate().any(|(i, (&p, &arg))| {
            !matches!(
                self.hir.pat(p).kind,
                hir::PatKind::Binding { .. } | hir::PatKind::Wild
            ) && drops.needs_drop(self.locals[arg.index()].ty)
                && (args[i + 1..].iter())
                    .any(|later| drops.needs_drop(self.locals[later.index()].ty))
        });
        for (&p, &arg) in pats.iter().zip(args) {
            let mut arg = arg;
            if apart {
                let decl = self.locals[arg.index()].clone();
                let own = self.new_local(decl.ty, decl.name, decl.span, decl.mutable);
                self.scopes[self.variables].push(own);
                let value = self.operand_from_place(Place::local(arg), decl.ty);
                self.assign(block, Place::local(own), Rvalue::Use(value), decl.span);
                arg = own;
            }
            match &self.hir.pat(p).kind {
                // A plain binding is the argument itself.
                hir::PatKind::Binding {
                    mode: hir::BindingMode::Value { .. },
                    local,
                    sub: None,
                } if !self.tr.pat_adjustments.contains_key(&p) => {
                    self.var_map.insert(*local, Place::local(arg));
                }
                _ => {
                    block = self.bind_irrefutable(block, p, Place::local(arg));
                }
            }
        }
        block
    }

    /// The MIR place of a HIR local, declaring it on first use.
    pub(crate) fn var_place(&mut self, l: LocalId) -> Place {
        if let Some(p) = self.var_map.get(&l) {
            return p.clone();
        }
        let data = self.hir.local(l);
        let ty = self.norm(self.tr.local_tys[l.index()]);
        let local = self.new_local(ty, Some(data.name.name), data.span, data.mutable);
        self.scopes[self.variables].push(local);
        let p = Place::local(local);
        self.var_map.insert(l, p.clone());
        p
    }

    /// Whether an overloaded operator on a place can be the mutable one, for a place that is
    /// written to. It's the other one if there's no impl, which the checker then objects to.
    pub(super) fn has_mutable(&self, trait_: &str, args: Args) -> bool {
        if self.facts.is_none() {
            return true;
        }
        let Some(trait_) = self.tcx.lang_item(trait_) else {
            return true;
        };
        match *args.ty(0).kind() {
            TyKind::Adt(def, _) => self.tcx.may_implement(trait_, def),
            _ => true,
        }
    }

    /// Is a type `Copy` (so reading a place copies rather than moves)?
    pub(crate) fn is_copy(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::RawPtr(..)
            | TyKind::FnDef(..)
            | TyKind::FnPtr(_)
            | TyKind::Never => true,
            TyKind::Ref(_, Mutability::Not) => true,
            TyKind::Ref(_, Mutability::Mut) => false,
            _ => {
                let Some(copy) = self.tcx.lang_item("copy") else {
                    return false;
                };
                let infcx = urc_ty::infer::InferCtxt::new(self.tcx);
                let env = urc_ty::traits::ParamEnv::for_item(self.tcx, self.hir.owner);
                let solver = urc_ty::traits::Solver::new(
                    self.tcx,
                    &infcx,
                    &env,
                    &urc_ty::traits::NoClosures,
                );
                solver.evaluate(urc_ty::Predicate::Trait(urc_ty::TraitRef::new(
                    copy,
                    Args::from_tys(&[t]),
                ))) == urc_ty::traits::Eval::Holds
            }
        }
    }

    pub(crate) fn operand_from_place(&self, p: Place, ty: Ty) -> Operand {
        if self.is_copy(ty) {
            Operand::Copy(p)
        } else {
            Operand::Move(p)
        }
    }
}
