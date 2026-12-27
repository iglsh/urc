//! Stackless async lowering. Captures and suspended MIR locals live in the
//! pinned future value; poll's Context is supplied anew on every invocation.
use super::*;

#[derive(Clone)]
pub struct CoroutineBody {
    pub body: Arc<Body>,
    /// Captures, state, saved locals, then one initialization flag per value (`()` for one
    /// that needs none).
    pub fields: Vec<Ty>,
    /// For each saved local, the saved ones that can't be in the same place.
    pub conflicts: Vec<Vec<bool>>,
    pub captures: usize,
    pub saved: usize,
    pub drops: Vec<super::coroutine_drop::DropNode>,
}

pub struct Suspensions {
    /// What polling gave: nothing of it is left once it's looked at.
    pub polled: Vec<Local>,
    pub pending: Vec<(BasicBlock, BasicBlock)>,
    /// The blocks in front of those that begin with an assignment, where the old value goes.
    pub replaced: Vec<BasicBlock>,
    /// A generator's `Option` of what it yields: its result slot always holds the next
    /// item, `None` once it's done. `None` here for a future.
    pub generator: Option<Generator>,
}

#[derive(Clone, Copy)]
pub struct Generator {
    option: hir::DefId,
    args: Args,
    some: u32,
    none: u32,
}

impl Generator {
    fn new(tcx: &TyCtxt<'_>, option: Ty) -> Generator {
        let TyKind::Adt(def, args) = *option.kind() else {
            panic!("Iterator::next must return Option")
        };
        let variant = |name| variant_named(tcx, def, name);
        Generator {
            option: def,
            args,
            some: variant("Some"),
            none: variant("None"),
        }
    }
    fn done(self) -> Rvalue {
        Rvalue::Aggregate(
            AggregateKind::Adt(self.option, self.none, self.args, None),
            Vec::new(),
        )
    }
    fn item(self, value: Operand) -> Rvalue {
        Rvalue::Aggregate(
            AggregateKind::Adt(self.option, self.some, self.args, None),
            vec![value],
        )
    }
}

fn variant_named(tcx: &TyCtxt<'_>, def: hir::DefId, name: &str) -> u32 {
    tcx.adt_def(def)
        .variants
        .iter()
        .position(|variant| tcx.hir.name(variant.def).as_str() == name)
        .expect("a variant of Poll or Option") as u32
}

/// What runs the body of `c` until it next suspends: `Future::poll` or `Iterator::next`.
pub fn resume_method(tcx: &TyCtxt<'_>, c: ClosureRef) -> Option<hir::DefId> {
    if tcx.coroutine_kind(c) == hir::ClosureKind::Gen {
        return tcx.assoc_item(
            tcx.lang_item("iterator")?,
            urc_span::Symbol::intern("next"),
            true,
        );
    }
    poll_method(tcx)
}

pub fn poll_method(tcx: &TyCtxt<'_>) -> Option<hir::DefId> {
    tcx.assoc_item(
        tcx.lang_item("future_trait")?,
        urc_span::Symbol::intern("poll"),
        true,
    )
}
pub(super) fn future_ty(tcx: &TyCtxt<'_>, c: ClosureRef) -> Ty {
    if c.index == u32::MAX {
        tcx.own_output(c.owner)
    } else {
        let ty = tcx.typeck(BodyId(c.body)).closures[c.index as usize]
            .as_ref()
            .unwrap()
            .ty;
        if !c.by_move {
            return ty;
        }
        let closure = ClosureRef {
            index: c.index + 1,
            by_move: false,
            ..c
        };
        urc_ty::traits::by_move_coroutine(closure, ty, |t| t).expect("a lending coroutine")
    }
}
fn captures(ty: Ty) -> Vec<Ty> {
    let TyKind::Coroutine(_, args) = *ty.kind() else {
        return Vec::new();
    };
    urc_ty::traits::closure_upvars_from_args(args).unwrap_or_default()
}
fn scalar(ty: Ty, value: u128) -> Operand {
    Operand::constant(ty, ConstValue::Scalar(value))
}
pub(super) fn env(tcx: &TyCtxt<'_>, ty: Ty) -> Place {
    if let TyKind::Coroutine(c, _) = *ty.kind()
        && tcx.coroutine_kind(c) == hir::ClosureKind::Gen
    {
        // Iterator::next receives &mut Self.
        return Place::local(Local(1)).deref();
    }
    // Future::poll receives Pin<&mut Self>, a transparent wrapper around its pointer.
    Place::local(Local(1))
        .field(0, Ty::reference(ty, Mutability::Mut))
        .deref()
}

pub fn constructor(tcx: &TyCtxt<'_>, body_id: BodyId) -> Body {
    let hb = tcx.hir.body(body_id);
    let sig = tcx.fn_sig(hb.owner);
    let future = tcx.own_output(hb.owner);
    let TyKind::Coroutine(c, args) = *future.kind() else {
        unreachable!()
    };
    let mut locals = vec![LocalDecl {
        ty: future,
        mutable: true,
        name: None,
        span: hb.span,
    }];
    locals.extend(sig.inputs().iter().map(|ty| LocalDecl {
        ty: *ty,
        mutable: true,
        name: None,
        span: hb.span,
    }));
    let operands = (1..locals.len())
        .map(|i| Operand::Move(Place::local(Local(i as u32))))
        .collect();
    Body {
        source: MirSource::Item(hb.owner),
        arg_count: sig.inputs().len(),
        locals,
        span: hb.span,
        c_variadic: false,
        unwind: None,
        required: Vec::new(),
        drop_order: Vec::new(),
        blocks: vec![BasicBlockData {
            scope: Scope::default(),
            stmts: vec![Statement {
                kind: StatementKind::Assign(
                    Place::ret(),
                    Rvalue::Aggregate(AggregateKind::Coroutine(c, args), operands),
                ),
                span: hb.span,
            }],
            terminator: Some(Terminator {
                kind: TerminatorKind::Return,
                span: hb.span,
            }),
        }],
    }
}

/// The types of what a coroutine keeps while it's suspended, besides its captures. `None` if
/// there are errors in it.
pub fn kept_types(tcx: &TyCtxt<'_>, c: ClosureRef) -> Option<Vec<Ty>> {
    let kept = build_parts(tcx, c, tcx.overflow_checks, true).fields;
    (!kept.iter().any(|ty| ty.has_errors())).then_some(kept)
}

pub fn build(tcx: &TyCtxt<'_>, c: ClosureRef, overflow_checks: bool) -> CoroutineBody {
    build_parts(tcx, c, overflow_checks, false)
}

/// The body of `c` for the move checker, and where it goes on after what suspends it.
pub(super) fn built<'a, 'h>(
    tcx: &'a TyCtxt<'h>,
    c: ClosureRef,
    overflow_checks: bool,
    facts: Option<Facts<'h>>,
) -> Option<(Built<'a, 'h>, Vec<(BasicBlock, BasicBlock)>)> {
    if c.body == u32::MAX {
        return None;
    }
    resume_method(tcx, c)?;
    let mut b = lowered(tcx, c, overflow_checks, facts);
    let pending = b.coroutine.take()?.pending;
    Some((b.built(MirSource::Closure(c), 2, false), pending))
}

/// The body of `c` as MIR, before it's a state machine.
fn lowered<'a, 'h>(
    tcx: &'a TyCtxt<'h>,
    c: ClosureRef,
    overflow_checks: bool,
    facts: Option<Facts<'h>>,
) -> Builder<'a, 'h> {
    let hb = tcx.hir.body(BodyId(c.body));
    let tr = tcx.typeck(BodyId(c.body));
    let ty = future_ty(tcx, c);
    let is_gen = tcx.coroutine_kind(c) == hir::ClosureKind::Gen;
    let poll = resume_method(tcx, c).expect("Future::poll or Iterator::next lang item");
    let sig = tcx.fn_sig(poll).subst(Args::from_tys(&[ty]));
    let poll_ty = crate::normalize_in(tcx, c.owner, sig.output());
    let output = if is_gen {
        poll_ty
    } else if c.index == u32::MAX {
        let TyKind::Coroutine(_, args) = *ty.kind() else {
            unreachable!()
        };
        urc_ty::traits::closure_sig_from_args(args)
            .unwrap()
            .output()
    } else {
        tr.closures[c.index as usize].as_ref().unwrap().sig.output()
    };
    let mut b = Builder::new(tcx, hb, BodyId(c.body), tr.clone(), overflow_checks);
    b.facts = facts;
    b.new_local(b.norm(output), None, hb.span, true);
    b.new_local(b.norm(sig.inputs()[0]), None, hb.span, false);
    // The poll's Context. Generators have no argument here, only an unused local.
    let context = sig.inputs().get(1).copied().unwrap_or(Ty::UNIT);
    b.new_local(b.norm(context), None, hb.span, false);
    let generator = is_gen.then(|| Generator::new(tcx, poll_ty));
    b.coroutine = Some(Suspensions {
        pending: Vec::new(),
        polled: Vec::new(),
        replaced: Vec::new(),
        generator,
    });
    // bb0 is the state dispatch, bb1 the initial execution path.
    b.new_block();
    let mut block = b.new_block();
    let value;
    if c.index == u32::MAX {
        let params = hb.params.clone();
        let inputs = tcx.fn_sig(c.owner).inputs().to_vec();
        // One after the other: what a pattern binds goes before earlier arguments do.
        for (i, param) in params.iter().enumerate() {
            let arg = b.declare_params(&[*param], &inputs[i..]);
            b.scopes[b.variables].push(arg[0]);
            b.assign(
                block,
                Place::local(arg[0]),
                Rvalue::Use(Operand::Move(env(tcx, ty).field(i as u32, inputs[i]))),
                hb.span,
            );
            block = b.bind_params(block, &[*param], &arg);
        }
        value = hb.value;
    } else {
        let data = &hb.closures[c.index as usize];
        b.closure = Some((ClosureId(c.index), c));
        let result = tr.closures[c.index as usize].as_ref().unwrap();
        let env = env(tcx, ty);
        b.bind_captures(result, &env, c.by_move);
        if !data.params.is_empty() {
            b.emit(
                urc_span::Diag::error("async closure calls with parameters aren't supported yet")
                    .span(data.span, ""),
            );
        }
        value = data.body;
    }
    let end = match generator {
        Some(_) => {
            let unit = b.temp(Ty::UNIT, hb.span);
            let end = b.terminating_into(Place::local(unit), block, value);
            b.finish_generator(end, hb.span)
        }
        None => b.terminating_into(Place::ret(), block, value),
    };
    b.terminate(end, TerminatorKind::Return, hb.span);
    b
}

/// With `only_kept`, the fields are only what [`kept_types`] asks for.
fn build_parts(
    tcx: &TyCtxt<'_>,
    c: ClosureRef,
    overflow_checks: bool,
    only_kept: bool,
) -> CoroutineBody {
    if c.body == u32::MAX {
        let span = tcx
            .hir
            .get_item(c.owner)
            .map_or(Span::DUMMY, |item| item.span);
        tcx.emit(
            urc_span::Diag::error("an abstract async trait method has no concrete future body")
                .span(span, ""),
        );
        return CoroutineBody {
            body: Arc::new(super::failed_body(MirSource::Closure(c), span)),
            fields: vec![Ty::ERROR],
            conflicts: Vec::new(),
            captures: 0,
            saved: 0,
            drops: Vec::new(),
        };
    }
    let hb = tcx.hir.body(BodyId(c.body));
    let tr = tcx.typeck(BodyId(c.body));
    if tr.tainted_by_errors || tcx.dcx.has_errors() {
        return CoroutineBody {
            body: Arc::new(super::failed_body(MirSource::Closure(c), hb.span)),
            fields: vec![Ty::ERROR],
            conflicts: Vec::new(),
            captures: 0,
            saved: 0,
            drops: Vec::new(),
        };
    }
    let ty = future_ty(tcx, c);
    let cap = captures(ty);
    let is_gen = tcx.coroutine_kind(c) == hir::ClosureKind::Gen;
    let poll = resume_method(tcx, c).expect("Future::poll or Iterator::next lang item");
    let sig = tcx.fn_sig(poll).subst(Args::from_tys(&[ty]));
    let poll_ty = crate::normalize_in(tcx, c.owner, sig.output());
    let mut b = lowered(tcx, c, overflow_checks, None);
    let Suspensions {
        pending,
        polled,
        replaced,
        generator,
    } = b.coroutine.take().unwrap();
    let mut body = b.finish(MirSource::Closure(c), if is_gen { 1 } else { 2 }, false);
    // The last two states are those of a coroutine that is done for.
    let (state_ty, last) = if pending.len() < 254 {
        (Ty::U8, u32::from(u8::MAX))
    } else {
        (Ty::U32, u32::MAX)
    };
    let (returned, panicked) = (last, last - 1);
    let mut raw_tys: Vec<_> = body.locals.iter().map(|local| local.ty).collect();
    let (saved_locals, conflicts) =
        super::coroutine_liveness::saved_locals(tcx, &body, &pending, &polled, is_gen, only_kept);
    if only_kept {
        // The address of a static isn't something the coroutine has.
        let statics: Vec<Local> = (body.blocks.iter())
            .flat_map(|block| &block.stmts)
            .filter_map(|statement| match &statement.kind {
                StatementKind::Assign(place, Rvalue::Use(Operand::Constant(value)))
                    if matches!(value.kind, ConstValue::StaticRef(_)) =>
                {
                    Some(place.local)
                }
                _ => None,
            })
            .collect();
        let kept = saved_locals.iter().filter(|local| !statics.contains(local));
        return CoroutineBody {
            fields: kept.map(|local| raw_tys[local.index()]).collect(),
            body: Arc::new(body),
            conflicts,
            captures: 0,
            saved: 0,
            drops: Vec::new(),
        };
    }
    let saved = saved_locals.len();
    let mut fields = cap.clone();
    fields.push(state_ty);
    let mut saved_map = vec![None; raw_tys.len()];
    for local in saved_locals {
        saved_map[local.index()] = Some(fields.len());
        fields.push(raw_tys[local.index()]);
    }
    // Local 0 becomes what `poll` returns.
    let mut result_local = Local(0);
    if saved_map[0].is_none() {
        result_local = Local(body.locals.len() as u32);
        body.locals.push(body.locals[0].clone());
        raw_tys.push(raw_tys[0]);
        saved_map.push(None);
        let mut rename = |place: &mut Place, _| {
            if place.local == Local(0) {
                place.local = result_local;
            }
        };
        for block in &mut body.blocks {
            for statement in &mut block.stmts {
                visit_statement(statement, &mut rename);
            }
            if let Some(terminator) = &mut block.terminator {
                visit_terminator(terminator, &mut rename);
            }
        }
    }
    let base = env(tcx, ty);
    let env_len = base.projection.len();
    let saved_field = |local: Local| saved_map[local.index()];
    let state = base.field(cap.len() as u32, state_ty);
    let root_path = |place: &Place| -> Option<(usize, Vec<PlaceElem>)> {
        if place.local.0 == 0 || place.local.0 >= 3 {
            saved_field(place.local).map(|field| (field - 1, place.projection.clone()))
        } else if place.local.0 == 1 && place.projection.len() > env_len {
            if let PlaceElem::Field(i, _) = place.projection[env_len]
                && (i as usize) < cap.len()
            {
                return Some((i as usize, place.projection[env_len + 1..].to_vec()));
            }
            None
        } else {
            None
        }
    };
    let roots: Vec<_> = fields
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != cap.len())
        .map(|(i, ty)| (base.field(i as u32, *ty), *ty))
        .collect();
    let mut paths =
        super::coroutine_drop::MovePaths::new(tcx, roots, base.clone(), cap.len() + 1 + saved);
    // Discover all partial paths before generating initialization statements:
    // a whole-value assignment must reset even paths moved later in the body.
    for bb in &body.blocks {
        for stmt in &bb.stmts {
            if let StatementKind::Assign(place, _) = &stmt.kind
                && let Some((root, path)) = root_path(place)
            {
                paths.route(root, &path);
            }
            let mut stmt = stmt.clone();
            visit_statement(&mut stmt, &mut |place, moved| {
                if moved && let Some((root, path)) = root_path(place) {
                    paths.route(root, &path);
                }
            });
        }
        if let Some(term) = &bb.terminator {
            if let TerminatorKind::Call { destination, .. } = &term.kind
                && let Some((root, path)) = root_path(destination)
            {
                paths.route(root, &path);
            }
            if let TerminatorKind::Drop { place, .. } = &term.kind
                && let Some((root, path)) = root_path(place)
            {
                paths.route(root, &path);
            }
            let mut term = term.clone();
            visit_terminator(&mut term, &mut |place, moved| {
                if moved && let Some((root, path)) = root_path(place) {
                    paths.route(root, &path);
                }
            });
        }
    }
    let mut initializations: Vec<(BasicBlock, Vec<usize>, Span)> = Vec::new();
    let mut indices = urc_span::FxHashSet::default();
    let mut replacements = Vec::new();
    for block in replaced {
        let terminator = body.blocks[block.index()].terminator.as_ref().unwrap();
        let (TerminatorKind::Goto(next), span) = (&terminator.kind, terminator.span) else {
            unreachable!("an assignment follows")
        };
        let next = *next;
        let StatementKind::Assign(place, _) = &body.blocks[next.index()].stmts[0].kind else {
            unreachable!("an assignment follows")
        };
        let place = place.clone();
        // The rest are locals of one `poll`, which drop elaboration takes care of.
        let Some((root, path)) = root_path(&place) else {
            continue;
        };
        let known = (0..=path.len())
            .rev()
            .find_map(|length| Some((length, paths.route(root, &path[..length])?)));
        let Some((length, route)) = known else {
            continue;
        };
        let around = paths.nodes[*route.last().unwrap()].ty;
        if path.get(length) == Some(&PlaceElem::Deref)
            && matches!(around.kind(), TyKind::Ref(..) | TyKind::RawPtr(..))
        {
            // Not the coroutine's own: there's a value for sure.
            let kind = TerminatorKind::Drop {
                place,
                target: next,
                shallow: false,
            };
            body.blocks[block.index()].terminator = Some(Terminator { kind, span });
            continue;
        }
        let (mut old, mut before) = (place, Vec::new());
        promote(
            &mut old,
            &base,
            &raw_tys,
            &saved_field,
            &mut before,
            &mut indices,
            span,
        );
        replacements.push((block, next, old, before, route, length == path.len()));
    }
    for bb in &mut body.blocks {
        let mut rewritten = Vec::new();
        for mut stmt in std::mem::take(&mut bb.stmts) {
            let mut before = Vec::new();
            let write = match &stmt.kind {
                StatementKind::Assign(p, _) => {
                    root_path(p).and_then(|(root, path)| paths.route(root, &path))
                }
                _ => None,
            };
            let span = stmt.span;
            visit_statement(&mut stmt, &mut |place, moved| {
                if moved && let Some((root, path)) = root_path(place) {
                    paths.consume(root, &path, &mut before, span);
                }
                promote(
                    place,
                    &base,
                    &raw_tys,
                    &saved_field,
                    &mut before,
                    &mut indices,
                    span,
                );
            });
            rewritten.extend(before);
            rewritten.push(stmt.clone());
            if let Some(route) = write {
                paths.initialize(&route, &mut rewritten, stmt.span);
            }
        }
        if let Some(term) = &mut bb.terminator {
            let mut before = Vec::new();
            match &term.kind {
                TerminatorKind::Call {
                    destination,
                    target: Some(target),
                    ..
                } => {
                    if let Some(route) =
                        root_path(destination).and_then(|(root, path)| paths.route(root, &path))
                    {
                        initializations.push((*target, route, term.span));
                    }
                }
                TerminatorKind::Drop { place, .. } => {
                    if let Some((root, path)) = root_path(place) {
                        paths.consume(root, &path, &mut before, term.span);
                    }
                }
                _ => {}
            }
            let span = term.span;
            visit_terminator(term, &mut |place, moved| {
                if moved && let Some((root, path)) = root_path(place) {
                    paths.consume(root, &path, &mut before, span);
                }
                promote(
                    place,
                    &base,
                    &raw_tys,
                    &saved_field,
                    &mut before,
                    &mut indices,
                    span,
                );
            });
            rewritten.extend(before);
        }
        bb.stmts = rewritten;
    }
    let layout = crate::layout::LayoutCx::for_frame_drop_analysis(tcx);
    let cleanup = super::coroutine_drop::Cleanup {
        nodes: &paths.nodes,
        frame: base.clone(),
        flag_base: cap.len() + 1 + saved,
        env_len,
    };
    for (block, next, old, before, route, whole) in replacements {
        let span = body.blocks[block.index()].terminator.as_ref().unwrap().span;
        let needs_drop = |ty| layout.needs_drop(ty);
        let first = cleanup.replaced(&mut body, old, &route, whole, next, span, &needs_drop);
        // The assignment comes right after dropping, with the same indices.
        body.blocks[next.index()].stmts.drain(..before.len());
        let block = &mut body.blocks[block.index()];
        block.stmts.extend(before);
        block.terminator.as_mut().unwrap().kind = TerminatorKind::Goto(first);
    }
    for (bb, route, span) in initializations {
        let mut initialized = Vec::new();
        paths.initialize(&route, &mut initialized, span);
        body.blocks[bb.index()].stmts.splice(0..0, initialized);
    }
    let TyKind::Adt(poll_def, poll_args) = *poll_ty.kind() else {
        panic!("poll must return Poll")
    };
    let result = |frame: &Place| {
        Operand::Move(match saved_field(result_local) {
            Some(field) => frame.clone().field(field as u32, raw_tys[0]),
            None => Place::local(result_local),
        })
    };
    let pending_blocks: urc_span::FxHashSet<_> = pending.iter().map(|p| p.0).collect();
    let completed_return = BasicBlock(body.blocks.len() as u32);
    for (i, bb) in body.blocks.iter_mut().enumerate() {
        if !pending_blocks.contains(&BasicBlock(i as u32))
            && matches!(
                bb.terminator.as_ref().map(|t| &t.kind),
                Some(TerminatorKind::Return)
            )
        {
            let value = if is_gen {
                Rvalue::Use(result(&base))
            } else {
                let ready = variant_named(tcx, poll_def, "Ready");
                Rvalue::Aggregate(
                    AggregateKind::Adt(poll_def, ready, poll_args, None),
                    vec![result(&base)],
                )
            };
            bb.stmts.push(Statement {
                kind: StatementKind::Assign(Place::ret(), value),
                span: hb.span,
            });
            if saved_field(result_local).is_some() {
                paths.clear(cap.len(), &mut bb.stmts, hb.span);
            }
            bb.stmts.push(Statement {
                kind: StatementKind::Assign(
                    state.clone(),
                    Rvalue::Use(scalar(state_ty, u128::from(returned))),
                ),
                span: hb.span,
            });
            // Completion moves out the result, then destroys all remaining
            // owned frame values now, even if the executor retains the future.
            bb.terminator = Some(Terminator {
                kind: TerminatorKind::Drop {
                    place: base.clone(),
                    target: completed_return,
                    shallow: false,
                },
                span: hb.span,
            });
        }
    }
    body.blocks.push(BasicBlockData {
        scope: Scope::default(),
        stmts: Vec::new(),
        terminator: Some(Terminator {
            kind: TerminatorKind::Return,
            span: hb.span,
        }),
    });
    let mut targets = vec![(0, BasicBlock(1))];
    for (i, (bb, resume)) in pending.into_iter().enumerate() {
        let state_id = (i + 1) as u128;
        targets.push((state_id, resume));
        let block = &mut body.blocks[bb.index()];
        block.stmts.push(Statement {
            kind: StatementKind::Assign(state.clone(), Rvalue::Use(scalar(state_ty, state_id))),
            span: hb.span,
        });
        let value = if is_gen {
            Rvalue::Use(result(&base))
        } else {
            let waiting = variant_named(tcx, poll_def, "Pending");
            Rvalue::Aggregate(
                AggregateKind::Adt(poll_def, waiting, poll_args, None),
                Vec::new(),
            )
        };
        block.stmts.push(Statement {
            kind: StatementKind::Assign(Place::ret(), value),
            span: hb.span,
        });
        if is_gen {
            if saved_field(result_local).is_some() {
                paths.clear(cap.len(), &mut block.stmts, hb.span);
            }
        }
        block.terminator = Some(Terminator {
            kind: TerminatorKind::Return,
            span: hb.span,
        });
    }
    // Generators are fused.
    for (state_id, message) in [
        (returned, AssertKind::ResumedAfterReturn),
        (panicked, AssertKind::ResumedAfterPanic),
    ] {
        let block = BasicBlock(body.blocks.len() as u32);
        targets.push((u128::from(state_id), block));
        let (stmts, kind) = match generator {
            Some(generator) => (
                vec![Statement {
                    kind: StatementKind::Assign(Place::ret(), generator.done()),
                    span: hb.span,
                }],
                TerminatorKind::Return,
            ),
            None => (
                Vec::new(),
                TerminatorKind::Assert {
                    cond: scalar(Ty::BOOL, 0),
                    expected: true,
                    msg: message,
                    target: block,
                },
            ),
        };
        body.blocks.push(BasicBlockData {
            scope: Scope::default(),
            stmts,
            terminator: Some(Terminator {
                kind,
                span: hb.span,
            }),
        });
    }
    let invalid = BasicBlock(body.blocks.len() as u32);
    body.blocks.push(BasicBlockData {
        scope: Scope::default(),
        stmts: Vec::new(),
        terminator: Some(Terminator {
            kind: TerminatorKind::Unreachable,
            span: hb.span,
        }),
    });
    body.blocks[0].terminator = Some(Terminator {
        kind: TerminatorKind::SwitchInt {
            discr: Operand::Copy(state.clone()),
            targets,
            otherwise: invalid,
        },
        span: hb.span,
    });
    elaborate_scoped_drops(
        &mut body,
        &super::coroutine_drop::Cleanup {
            nodes: &paths.nodes,
            frame: base.clone(),
            flag_base: cap.len() + 1 + saved,
            env_len,
        },
        &saved_map,
        tcx,
    );
    // What the frame still owns when the body panics goes at once, like when it returns.
    let entry = body.blocks.len() as u32;
    body.unwind = Some(BasicBlock(entry));
    body.blocks.push(BasicBlockData {
        scope: Scope::default(),
        stmts: Vec::new(),
        terminator: Some(Terminator {
            kind: TerminatorKind::SwitchInt {
                discr: Operand::Copy(state.clone()),
                targets: vec![(u128::from(returned), BasicBlock(entry + 2))],
                otherwise: BasicBlock(entry + 1),
            },
            span: hb.span,
        }),
    });
    body.blocks.push(BasicBlockData {
        scope: Scope::default(),
        stmts: vec![Statement {
            kind: StatementKind::Assign(state, Rvalue::Use(scalar(state_ty, u128::from(panicked)))),
            span: hb.span,
        }],
        terminator: Some(Terminator {
            kind: TerminatorKind::Drop {
                place: base,
                target: BasicBlock(entry + 2),
                shallow: false,
            },
            span: hb.span,
        }),
    });
    body.blocks.push(BasicBlockData {
        scope: Scope::default(),
        stmts: Vec::new(),
        terminator: Some(Terminator {
            kind: TerminatorKind::Resume,
            span: hb.span,
        }),
    });
    body.locals[0].ty = poll_ty;
    for i in 3..body.locals.len() {
        if saved_map[i].is_some() && !indices.contains(&Local(i as u32)) {
            body.locals[i].ty = Ty::UNIT;
        }
    }
    CoroutineBody {
        body: Arc::new(body),
        fields: {
            let flag = |node: &super::coroutine_drop::DropNode| {
                if node.tracked { Ty::BOOL } else { Ty::UNIT }
            };
            fields.extend(paths.nodes.iter().map(flag));
            fields
        },
        conflicts,
        drops: paths.nodes,
        captures: cap.len(),
        saved,
    }
}

fn elaborate_scoped_drops(
    body: &mut Body,
    cleanup: &super::coroutine_drop::Cleanup<'_>,
    saved_map: &[Option<usize>],
    tcx: &TyCtxt<'_>,
) {
    let layout = crate::layout::LayoutCx::for_frame_drop_analysis(tcx);
    let root = |statement: &Statement| match statement.kind {
        StatementKind::StorageDead(local) => saved_map[local.index()]
            .map(|field| field - 1)
            .filter(|&root| layout.needs_drop(cleanup.nodes[root].ty)),
        _ => None,
    };
    for i in 0..body.blocks.len() {
        if !body.blocks[i]
            .stmts
            .iter()
            .any(|statement| root(statement).is_some())
        {
            continue;
        }
        let statements = std::mem::take(&mut body.blocks[i].stmts);
        let terminator = body.blocks[i].terminator.take();
        let mut current = BasicBlock(i as u32);
        for statement in statements {
            if let Some(root) = root(&statement) {
                let next = BasicBlock(body.blocks.len() as u32);
                body.blocks.push(BasicBlockData {
                    scope: Scope::default(),
                    stmts: Vec::new(),
                    terminator: None,
                });
                let first = cleanup.node(body, root, next, statement.span, &|ty| {
                    layout.needs_drop(ty)
                });
                body.blocks[current.index()].terminator = Some(Terminator {
                    kind: TerminatorKind::Goto(first),
                    span: statement.span,
                });
                current = next;
            } else {
                body.blocks[current.index()].stmts.push(statement);
            }
        }
        body.blocks[current.index()].terminator = terminator;
    }
}

fn promote(
    p: &mut Place,
    base: &Place,
    tys: &[Ty],
    field: &impl Fn(Local) -> Option<usize>,
    before: &mut Vec<Statement>,
    indices: &mut urc_span::FxHashSet<Local>,
    span: Span,
) {
    for projection in &p.projection {
        if let PlaceElem::Index(index) = projection
            && let Some(field) = field(*index)
        {
            indices.insert(*index);
            before.push(Statement {
                kind: StatementKind::Assign(
                    Place::local(*index),
                    Rvalue::Use(Operand::Copy(base.field(field as u32, tys[index.index()]))),
                ),
                span,
            });
        }
    }
    if let Some(field) = field(p.local) {
        let mut mapped = base.field(field as u32, tys[p.local.index()]);
        mapped.projection.append(&mut p.projection);
        *p = mapped;
    }
}
fn operand(op: &mut Operand, f: &mut impl FnMut(&mut Place, bool)) {
    match op {
        Operand::Copy(p) => f(p, false),
        Operand::Move(p) => f(p, true),
        _ => {}
    }
}
pub(super) fn visit_statement(s: &mut Statement, f: &mut impl FnMut(&mut Place, bool)) {
    match &mut s.kind {
        StatementKind::Assign(p, r) => {
            match r {
                Rvalue::Use(a)
                | Rvalue::Repeat(a, _)
                | Rvalue::Cast(_, a, _)
                | Rvalue::UnaryOp(_, a) => operand(a, f),
                Rvalue::BinaryOp(_, a, b)
                | Rvalue::CheckedBinaryOp(_, a, b)
                | Rvalue::BytesEq(a, b) => {
                    operand(a, f);
                    operand(b, f);
                }
                Rvalue::Ref(_, p)
                | Rvalue::RawPtr(_, p)
                | Rvalue::Len(p)
                | Rvalue::Discriminant(p)
                | Rvalue::CopyForDeref(p) => f(p, false),
                Rvalue::Aggregate(_, ops) => {
                    for op in ops {
                        operand(op, f)
                    }
                }
                _ => {}
            }
            f(p, false);
        }
        StatementKind::SetDiscriminant(p, _) => f(p, false),
        StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {}
    }
}
pub(super) fn visit_terminator(t: &mut Terminator, f: &mut impl FnMut(&mut Place, bool)) {
    match &mut t.kind {
        TerminatorKind::SwitchInt { discr, .. } => operand(discr, f),
        TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } => {
            operand(func, f);
            for arg in args {
                operand(arg, f)
            }
            f(destination, false);
        }
        TerminatorKind::Drop { place, .. } => f(place, false),
        TerminatorKind::Assert { cond, msg, .. } => {
            operand(cond, f);
            for value in msg.operands_mut() {
                operand(value, f);
            }
        }
        TerminatorKind::InlineAsm { operands, .. } => {
            for asm in operands {
                match asm {
                    AsmOperand::In { value, .. } => operand(value, f),
                    AsmOperand::Out { place, .. } => {
                        if let Some(place) = place {
                            f(place, false);
                        }
                    }
                    AsmOperand::InOut { value, place, .. } => {
                        operand(value, f);
                        if let Some(place) = place {
                            f(place, false);
                        }
                    }
                    AsmOperand::Const(_) | AsmOperand::Sym(_) | AsmOperand::Label(_) => {}
                }
            }
        }
        _ => {}
    }
}

impl Builder<'_, '_> {
    /// The generator is done: the next item is `None`.
    pub(crate) fn finish_generator(&mut self, block: BasicBlock, span: Span) -> BasicBlock {
        let generator = self.coroutine.as_ref().and_then(|c| c.generator);
        let generator = generator.expect("a generator body");
        self.assign(block, Place::ret(), generator.done(), span);
        block
    }

    pub(crate) fn in_generator(&self) -> bool {
        self.coroutine
            .as_ref()
            .is_some_and(|c| c.generator.is_some())
    }

    pub(crate) fn yield_into(
        &mut self,
        dest: Place,
        block: BasicBlock,
        value: Option<ExprId>,
        span: Span,
    ) -> BasicBlock {
        let Some(generator) = self.coroutine.as_ref().and_then(|c| c.generator) else {
            // Reported by type checking.
            return block;
        };
        let (block, value) = match value {
            Some(value) => self.as_operand(block, value),
            None => (block, Operand::unit()),
        };
        let suspend = self.new_block();
        self.goto(block, suspend, span);
        self.assign(suspend, Place::ret(), generator.item(value), span);
        self.terminate(suspend, TerminatorKind::Unreachable, span);
        let resume = self.new_block();
        self.coroutine
            .as_mut()
            .unwrap()
            .pending
            .push((suspend, resume));
        self.assign(resume, dest, Rvalue::Use(Operand::unit()), span);
        resume
    }

    pub(crate) fn await_into(
        &mut self,
        dest: Place,
        block: BasicBlock,
        expr: ExprId,
        span: Span,
    ) -> BasicBlock {
        if self.coroutine.is_none() || self.in_generator() {
            self.emit(urc_span::Diag::error("`.await` outside an async body").span(span, ""));
            return block;
        }
        let (block, value) = self.as_operand(block, expr);
        let input_ty = self.expr_ty_adjusted(expr);
        let into = self
            .tcx
            .lang_item("into_future")
            .expect("IntoFuture::into_future");
        let args = Args::from_tys(&[input_ty]);
        let future_ty = self.norm(self.tcx.fn_sig(into).subst(args).output());
        let future = self.temp(future_ty, span);
        let block = self.emit_call(
            block,
            Place::local(future),
            Operand::constant(Ty::fn_def(into, args), ConstValue::ZeroSized),
            vec![value],
            span,
        );
        let head = self.new_block();
        self.goto(block, head, span);
        let poll = poll_method(self.tcx).expect("Future::poll");
        let args = Args::from_tys(&[future_ty]);
        let sig = self.tcx.fn_sig(poll).subst(args);
        let pin_ty = self.norm(sig.inputs()[0]);
        let pin = self.temp(pin_ty, span);
        let reference_ty = Ty::reference(future_ty, Mutability::Mut);
        let reference = self.temp(reference_ty, span);
        self.assign(
            head,
            Place::local(reference),
            Rvalue::Ref(Mutability::Mut, Place::local(future)),
            span,
        );
        let TyKind::Adt(pin_def, pin_args) = *pin_ty.kind() else {
            panic!("poll receiver must be Pin")
        };
        self.assign(
            head,
            Place::local(pin),
            Rvalue::Aggregate(
                AggregateKind::Adt(pin_def, 0, pin_args, None),
                vec![Operand::Move(Place::local(reference))],
            ),
            span,
        );
        let result_ty = self.norm(sig.output());
        let result = self.temp(result_ty, span);
        let after = self.emit_call(
            head,
            Place::local(result),
            Operand::constant(Ty::fn_def(poll, args), ConstValue::ZeroSized),
            vec![
                Operand::Move(Place::local(pin)),
                Operand::Copy(Place::local(Local(2))),
            ],
            span,
        );
        let TyKind::Adt(def, _) = *result_ty.kind() else {
            panic!("poll result must be Poll")
        };
        let adt = self.tcx.adt_def(def);
        let ready = adt
            .variants
            .iter()
            .position(|v| self.tcx.hir.name(v.def).as_str() == "Ready")
            .unwrap() as u32;
        let ready_bb = self.new_block();
        let pending = self.new_block();
        let discriminant = self.temp(Ty::ISIZE, span);
        self.assign(
            after,
            Place::local(discriminant),
            Rvalue::Discriminant(Place::local(result)),
            span,
        );
        self.terminate(
            after,
            TerminatorKind::SwitchInt {
                discr: Operand::Copy(Place::local(discriminant)),
                targets: vec![(ready as u128, ready_bb)],
                otherwise: pending,
            },
            span,
        );
        self.coroutine
            .as_mut()
            .unwrap()
            .pending
            .push((pending, head));
        self.coroutine.as_mut().unwrap().polled.push(result);
        self.terminate(pending, TerminatorKind::Unreachable, span);
        let output = self.norm(
            self.tcx.adt_def(def).variants[ready as usize].fields[0]
                .ty
                .subst(match *result_ty.kind() {
                    TyKind::Adt(_, a) => a,
                    _ => Args::EMPTY,
                }),
        );
        self.assign(
            ready_bb,
            dest,
            Rvalue::Use(Operand::Move(
                Place::local(result)
                    .project(PlaceElem::Downcast(ready))
                    .field(0, output),
            )),
            span,
        );
        let next = self.new_block();
        self.terminate(
            ready_bb,
            TerminatorKind::Drop {
                place: Place::local(future),
                target: next,
                shallow: false,
            },
            span,
        );
        next
    }
}
