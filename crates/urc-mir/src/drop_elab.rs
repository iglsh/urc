//! Conditional cleanup of owned parameters and lexical bindings. Flags follow
//! moves, so normal returns, early returns and loop exits do not destroy a
//! value twice. Run after substitution, before hyprlift optimizes the CFG.
use crate::{layout::LayoutCx, mir::*};
use urc_span::FxHashMap;
use urc_ty::{Args, Ty, TyCtxt, TyKind};

struct Flag {
    place: Place,
    local: Local,
    shallow: bool,
    guards: Vec<VariantGuard>,
    /// An operand on its way into a call or value: only a panic can leave it behind.
    operand: bool,
}

#[derive(Clone)]
struct VariantGuard {
    place: Place,
    ty: Ty,
    value: u128,
}

type Leaf = (Place, bool, Vec<VariantGuard>);

fn overlaps(a: &Place, b: &Place) -> bool {
    a.local == b.local
        && a.projection
            .iter()
            .zip(&b.projection)
            .all(|(a, b)| same_part(a, b) || same_part(b, a))
}
/// Whether two projections of one place can reach the same value. Elements of an array
/// with an ownership flag each give its length as their `min_length`.
fn same_part(a: &PlaceElem, b: &PlaceElem) -> bool {
    match (a, b) {
        (PlaceElem::Field(a, _), PlaceElem::Field(b, _)) => a == b,
        (
            PlaceElem::ConstantIndex {
                offset: a,
                from_end: false,
                ..
            },
            PlaceElem::ConstantIndex {
                offset: b,
                from_end: false,
                ..
            },
        ) => a == b,
        (
            PlaceElem::ConstantIndex {
                offset,
                min_length,
                from_end: false,
            },
            PlaceElem::Subslice {
                from,
                to,
                from_end: false,
            },
        ) => (*from..min_length.saturating_sub(*to)).contains(offset),
        _ => a == b,
    }
}
fn covers(a: &Place, b: &Place) -> bool {
    a.projection.len() <= b.projection.len() && overlaps(a, b)
}
// Only Box dereferences keep ownership rooted in this MIR local. References
// and raw pointers point at storage owned elsewhere, whose initialized value
// must be destroyed on assignment independently of this function's flags.
fn owns_place(tcx: &TyCtxt<'_>, args: Args, body: &Body, place: &Place) -> bool {
    if !place.projection.contains(&PlaceElem::Deref) {
        return true;
    }
    let mut ty = crate::monomorphize(tcx, args, body.local_ty(place.local));
    for element in &place.projection {
        if *element == PlaceElem::Deref
            && !matches!(*ty.kind(), TyKind::Adt(def, _) if tcx.adt_def(def).is_box)
        {
            return false;
        }
        ty = crate::monomorphize(tcx, args, crate::mono::projection_ty(tcx, ty, element));
    }
    true
}

fn set(local: Local, value: bool, span: urc_span::Span) -> Statement {
    Statement {
        kind: StatementKind::Assign(
            Place::local(local),
            Rvalue::Use(Operand::constant(
                Ty::BOOL,
                ConstValue::Scalar(value as u128),
            )),
        ),
        span,
    }
}
fn append(
    body: &mut Body,
    stmts: Vec<Statement>,
    kind: TerminatorKind,
    span: urc_span::Span,
) -> BasicBlock {
    let id = BasicBlock(body.blocks.len() as u32);
    body.blocks.push(BasicBlockData {
        stmts,
        terminator: Some(Terminator { kind, span }),
    });
    id
}
fn cleanup(
    body: &mut Body,
    mut at: BasicBlock,
    flags: impl IntoIterator<Item = usize>,
    all: &[Flag],
    span: urc_span::Span,
) -> BasicBlock {
    for index in flags {
        let flag = &all[index];
        let next = append(body, vec![], TerminatorKind::Unreachable, span);
        let drop = append(
            body,
            if flag.guards.is_empty() {
                vec![set(flag.local, false, span)]
            } else {
                vec![]
            },
            TerminatorKind::Drop {
                place: flag.place.clone(),
                target: next,
                shallow: flag.shallow,
            },
            span,
        );
        let mut guarded = drop;
        // Inspect enclosing variants before projecting into their payloads.
        // A nested guard can dereference a Box belonging to the outer variant.
        for guard in flag.guards.iter().rev() {
            let discr = Local(body.locals.len() as u32);
            body.locals.push(LocalDecl {
                ty: guard.ty,
                mutable: true,
                name: None,
                span,
            });
            guarded = append(
                body,
                vec![Statement {
                    kind: StatementKind::Assign(
                        Place::local(discr),
                        Rvalue::Discriminant(guard.place.clone()),
                    ),
                    span,
                }],
                TerminatorKind::SwitchInt {
                    discr: Operand::Copy(Place::local(discr)),
                    targets: vec![(guard.value, guarded)],
                    otherwise: next,
                },
                span,
            );
        }
        // Consume the flag even when the variant is inactive. Repeated scope
        // cleanup must not inspect an already-freed boxed payload's tag.
        let active = if flag.guards.is_empty() {
            guarded
        } else {
            append(
                body,
                vec![set(flag.local, false, span)],
                TerminatorKind::Goto(guarded),
                span,
            )
        };
        body.blocks[at.index()].terminator = Some(Terminator {
            kind: TerminatorKind::SwitchInt {
                discr: Operand::Copy(Place::local(flag.local)),
                targets: vec![(1, active)],
                otherwise: next,
            },
            span,
        });
        body.blocks[next.index()].terminator = None;
        at = next;
    }
    at
}
struct ProjectedMoves<'a> {
    blocks: &'a [BasicBlockData],
    tracked: &'a [bool],
    index: Option<FxHashMap<Local, Vec<Place>>>,
}

impl ProjectedMoves<'_> {
    fn below(&mut self, place: &Place, strict: bool) -> bool {
        if self.index.is_none() {
            let mut index: FxHashMap<Local, Vec<Place>> = FxHashMap::default();
            let mut record = |operand: &Operand| {
                if let Operand::Move(place) = operand
                    && !place.is_local()
                    && self.tracked[place.local.index()]
                {
                    index.entry(place.local).or_default().push(place.clone());
                }
            };
            for block in self.blocks {
                for statement in &block.stmts {
                    if let StatementKind::Assign(_, value) = &statement.kind {
                        crate::mono::for_each_operand(value, &mut record);
                    }
                }
                if let Some(Terminator {
                    kind: TerminatorKind::Call { func, args, .. },
                    ..
                }) = &block.terminator
                {
                    record(func);
                    for arg in args {
                        record(arg);
                    }
                }
            }
            self.index = Some(index);
        }
        self.index
            .as_ref()
            .unwrap()
            .get(&place.local)
            .is_some_and(|moves| {
                moves.iter().any(|m| {
                    (!strict || m.projection.len() > place.projection.len()) && covers(place, m)
                })
            })
    }
}

fn leaves(
    tcx: &TyCtxt<'_>,
    lcx: &LayoutCx<'_, '_>,
    place: Place,
    ty: Ty,
    moves: &mut ProjectedMoves<'_>,
    guards: &mut Vec<VariantGuard>,
    out: &mut Vec<Leaf>,
) {
    if !lcx.needs_drop(ty) {
        return;
    }
    let fields = match *ty.kind() {
        TyKind::Tuple(types) => Some(types.as_slice().to_vec()),
        TyKind::Closure(_, args) if moves.below(&place, true) => {
            urc_ty::traits::closure_upvars_from_args(args)
        }
        TyKind::Array(element, length)
            if moves.below(&place, true)
                && let Some(length) = length.try_to_usize() =>
        {
            for offset in 0..length {
                let element_place = place.project(PlaceElem::ConstantIndex {
                    offset,
                    min_length: length,
                    from_end: false,
                });
                leaves(tcx, lcx, element_place, element, moves, guards, out);
            }
            return;
        }
        TyKind::Adt(def, args) => {
            let adt = tcx.adt_def(def);
            if adt.is_box {
                let pointee = place.clone().deref();
                if !moves.below(&pointee, false) {
                    // Ordinary boxes keep one cleanup flag and the full drop
                    // glue; only move-out sites need separate ownership states.
                    out.push((place, false, guards.clone()));
                    return;
                }
                // Moving *box consumes its contents, but the allocation and
                // allocator still belong to this scope. Destroy contents first.
                leaves(tcx, lcx, pointee, args.ty(0), moves, guards, out);
                out.push((place, true, guards.clone()));
                return;
            }
            let own_drop = tcx.has_drop_impl(def);
            if adt.is_enum() && !own_drop && moves.below(&place, true) {
                // A partial move consumes only the selected payload field.
                // Keep independent ownership for the remaining fields, guarded
                // by the active variant rather than reading inactive payloads.
                let ty = crate::discriminant_ty(&adt);
                let bits = urc_ty::consteval::int_bits(ty, tcx.pointer_width);
                let mask = u128::MAX >> (128 - bits);
                let values = crate::discriminants(tcx, &adt);
                for (index, variant) in adt.variants.iter().enumerate() {
                    guards.push(VariantGuard {
                        place: place.clone(),
                        ty,
                        value: values[index] as u128 & mask,
                    });
                    let payload = place.project(PlaceElem::Downcast(index as u32));
                    for (field_index, field) in variant.fields.iter().enumerate() {
                        let field_ty = crate::normalize_erasing(tcx, field.ty.subst(args));
                        leaves(
                            tcx,
                            lcx,
                            payload.field(field_index as u32, field_ty),
                            field_ty,
                            moves,
                            guards,
                            out,
                        );
                    }
                    guards.pop();
                }
                return;
            }
            if adt.is_struct() && !own_drop && !adt.is_manually_drop && !adt.is_box {
                Some(
                    adt.non_enum_variant()
                        .fields
                        .iter()
                        .map(|field| crate::normalize_erasing(tcx, field.ty.subst(args)))
                        .collect(),
                )
            } else {
                None
            }
        }
        _ => None,
    };
    if let Some(fields) = fields {
        for (i, field) in fields.into_iter().enumerate() {
            leaves(
                tcx,
                lcx,
                place.field(i as u32, field),
                field,
                moves,
                guards,
                out,
            );
        }
    } else {
        out.push((place, false, guards.clone()));
    }
}

fn may_unwind(block: &BasicBlockData) -> bool {
    matches!(
        block.terminator.as_ref().map(|t| &t.kind),
        Some(
            TerminatorKind::Call { .. }
                | TerminatorKind::Drop { .. }
                | TerminatorKind::Assert { .. }
        )
    )
}

/// The locals that hold a value while something that can panic runs, as far as a scan of
/// the code after each assignment tells: those used up right away aren't among them.
fn left_by_panic(body: &Body) -> Vec<Local> {
    let mut found = vec![false; body.locals.len()];
    // The locals assigned since the last call, and not used since.
    let mut fresh: Vec<Local> = Vec::new();
    let used = |operand: &Operand, fresh: &mut Vec<Local>| {
        if let Some(place) = operand.place()
            && place.is_local()
        {
            fresh.retain(|local| *local != place.local);
        }
    };
    let mut results: FxHashMap<BasicBlock, Vec<Local>> = FxHashMap::default();
    for block in &body.blocks {
        if let Some(Terminator {
            kind:
                TerminatorKind::Call {
                    destination,
                    target: Some(target),
                    ..
                },
            ..
        }) = &block.terminator
        {
            let locals = results.entry(*target).or_default();
            locals.push(destination.local);
        }
    }
    for (index, block) in body.blocks.iter().enumerate() {
        fresh.clear();
        fresh.extend(results.get(&BasicBlock(index as u32)).into_iter().flatten());
        for statement in &block.stmts {
            if let StatementKind::Assign(place, value) = &statement.kind {
                crate::mono::for_each_operand(value, &mut |operand| used(operand, &mut fresh));
                fresh.push(place.local);
            }
        }
        if let Some(Terminator {
            kind: TerminatorKind::Call { func, args, .. },
            ..
        }) = &block.terminator
        {
            used(func, &mut fresh);
            args.iter().for_each(|arg| used(arg, &mut fresh));
        }
        if !matches!(
            block.terminator.as_ref().map(|t| &t.kind),
            Some(TerminatorKind::Return | TerminatorKind::Unreachable)
        ) {
            fresh.iter().for_each(|local| found[local.index()] = true);
        }
    }
    (1..found.len())
        .filter(|&i| found[i])
        .map(|i| Local(i as u32))
        .collect()
}

pub fn elaborate(
    tcx: &TyCtxt<'_>,
    lcx: &LayoutCx<'_, '_>,
    args: Args,
    body: &mut Body,
    unwinding: bool,
) -> Vec<Local> {
    let count = body.locals.len();
    // A coroutine's frame already has its drops: what it left on the stack are operands.
    let coroutine = body.unwind;
    let calls = body.blocks.iter().any(may_unwind);
    let mut tracked = vec![false; count];
    for (i, decl) in body.locals.iter().enumerate().skip(1) {
        tracked[i] = coroutine.is_none() && (i <= body.arg_count || decl.name.is_some());
    }
    // Every way out of a scope ends its locals: they are gone when the function returns.
    let mut scoped = vec![false; count];
    for block in &body.blocks {
        for statement in &block.stmts {
            if let StatementKind::StorageDead(local) = statement.kind
                && coroutine.is_none()
            {
                tracked[local.index()] = true;
                scoped[local.index()] = true;
            }
        }
    }
    let mut operands = vec![false; count];
    if unwinding && calls {
        for local in left_by_panic(body) {
            if !tracked[local.index()]
                && lcx.needs_drop(crate::monomorphize(tcx, args, body.local_ty(local)))
            {
                tracked[local.index()] = true;
                operands[local.index()] = true;
            }
        }
    }
    // Inspect projected moves only when a box, enum or closure must distinguish
    // its owned parts. Scalar/reference-only functions and ordinary destructors
    // need no move index or extra prepass allocation.
    let mut moves = ProjectedMoves {
        blocks: &body.blocks,
        tracked: &tracked,
        index: None,
    };
    let mut flags = Vec::new();
    for local in (1..count).rev() {
        if !tracked[local] {
            continue;
        }
        let ty = crate::monomorphize(tcx, args, body.locals[local].ty);
        let mut places = Vec::new();
        leaves(
            tcx,
            lcx,
            Place::local(Local(local as u32)),
            ty,
            &mut moves,
            &mut Vec::new(),
            &mut places,
        );
        for (place, shallow, guards) in places {
            let flag = Local(body.locals.len() as u32);
            body.locals.push(LocalDecl {
                ty: Ty::BOOL,
                mutable: true,
                name: None,
                span: body.span,
            });
            flags.push(Flag {
                place,
                local: flag,
                shallow,
                guards,
                operand: operands[local],
            });
        }
    }
    drop(moves);
    if flags.is_empty()
        && (coroutine.is_some() || !body.blocks.iter().any(|block| block.stmts.iter().any(|statement| {
            matches!(&statement.kind, StatementKind::Assign(place, _)
                if place.projection.contains(&PlaceElem::Deref)
                    && lcx.needs_drop(crate::monomorphize(tcx, args, crate::mono::place_ty(tcx, body, place))))
        })))
    {
        return Vec::new();
    }
    let original = body.blocks.len();
    let affected = |place: &Place| {
        flags
            .iter()
            .enumerate()
            .filter_map(|(i, flag)| overlaps(place, &flag.place).then_some(i))
            .collect::<Vec<_>>()
    };
    let clear_moves = |body: &mut Body, at: BasicBlock, operand: &Operand, span| {
        let copied = matches!(operand, Operand::Copy(_));
        if let Operand::Move(place) | Operand::Copy(place) = operand {
            for index in affected(place) {
                // Operands are copied where moving them makes no difference.
                if copied
                    && !(flags[index].operand
                        && lcx.needs_drop(crate::monomorphize(
                            tcx,
                            args,
                            crate::mono::place_ty(tcx, body, place),
                        )))
                {
                    continue;
                }
                if flags[index].shallow && !covers(place, &flags[index].place) {
                    continue;
                }
                body.blocks[at.index()]
                    .stmts
                    .push(set(flags[index].local, false, span));
            }
        }
    };
    for block in 0..original {
        let mut at = BasicBlock(block as u32);
        let statements = std::mem::take(&mut body.blocks[block].stmts);
        let mut terminator = body.blocks[block].terminator.take().unwrap();
        for statement in statements {
            let span = statement.span;
            match &statement.kind {
                StatementKind::Assign(place, value) => {
                    crate::mono::for_each_operand(value, &mut |operand| {
                        clear_moves(body, at, operand, span)
                    });
                    let owned = owns_place(tcx, args, body, place);
                    let writes = if !owned {
                        vec![]
                    } else {
                        flags
                            .iter()
                            .enumerate()
                            .filter_map(|(i, flag)| covers(place, &flag.place).then_some(i))
                            .collect()
                    };
                    if writes.is_empty()
                        && coroutine.is_none()
                        && !place.is_local()
                        && lcx.needs_drop(crate::monomorphize(
                            tcx,
                            args,
                            crate::mono::place_ty(tcx, body, place),
                        ))
                    {
                        let parent = owned
                            .then(|| {
                                flags.iter().find(|flag| {
                                    !flag.shallow && !flag.operand && covers(&flag.place, place)
                                })
                            })
                            .flatten();
                        // An owned field uses its enclosing initialized flag.
                        // A borrowed destination is initialized by its caller;
                        // no local ownership flag can suppress its destruction.
                        if parent.is_some() || !owned {
                            let next = append(body, vec![], TerminatorKind::Unreachable, span);
                            let drop = append(
                                body,
                                vec![],
                                TerminatorKind::Drop {
                                    place: place.clone(),
                                    target: next,
                                    shallow: false,
                                },
                                span,
                            );
                            let kind = match parent {
                                Some(parent) => TerminatorKind::SwitchInt {
                                    discr: Operand::Copy(Place::local(parent.local)),
                                    targets: vec![(1, drop)],
                                    otherwise: next,
                                },
                                None => TerminatorKind::Goto(drop),
                            };
                            body.blocks[at.index()].terminator = Some(Terminator { kind, span });
                            body.blocks[next.index()].terminator = None;
                            at = next;
                        }
                    }
                    let old = writes.iter().copied().filter(|&i| !flags[i].operand);
                    at = cleanup(body, at, old, &flags, span);
                    body.blocks[at.index()].stmts.push(statement.clone());
                    // A copied `Box` or the like is there to be looked through, not to own.
                    let copied = matches!(
                        value,
                        Rvalue::Use(Operand::Copy(_)) | Rvalue::CopyForDeref(_)
                    );
                    for i in writes {
                        let owns = !(copied && flags[i].operand);
                        body.blocks[at.index()]
                            .stmts
                            .push(set(flags[i].local, owns, span));
                    }
                }
                StatementKind::StorageDead(local) => {
                    at = cleanup(body, at, affected(&Place::local(*local)), &flags, span);
                }
                StatementKind::StorageLive(local) => {
                    for i in affected(&Place::local(*local)) {
                        body.blocks[at.index()]
                            .stmts
                            .push(set(flags[i].local, false, span));
                    }
                }
                _ => body.blocks[at.index()].stmts.push(statement),
            }
        }
        let span = terminator.span;
        match &mut terminator.kind {
            TerminatorKind::Return => {
                let left = (0..flags.len())
                    .filter(|&i| !flags[i].operand && !scoped[flags[i].place.local.index()]);
                at = cleanup(body, at, left, &flags, span);
            }
            TerminatorKind::Call {
                func,
                args: call_args,
                destination,
                target,
            } => {
                clear_moves(body, at, func, span);
                for argument in call_args {
                    clear_moves(body, at, argument, span);
                }
                if owns_place(tcx, args, body, destination)
                    && let Some(next) = target
                {
                    let statements = flags
                        .iter()
                        .filter(|flag| covers(destination, &flag.place))
                        .map(|flag| set(flag.local, true, span))
                        .collect();
                    *next = append(body, statements, TerminatorKind::Goto(*next), span);
                }
            }
            TerminatorKind::Drop { place, .. } => {
                for i in affected(place) {
                    body.blocks[at.index()]
                        .stmts
                        .push(set(flags[i].local, false, span));
                }
            }
            _ => {}
        }
        body.blocks[at.index()].terminator = Some(terminator);
    }
    let initial: Vec<_> = flags
        .iter()
        .map(|flag| {
            set(
                flag.local,
                flag.place.local.index() <= body.arg_count,
                body.span,
            )
        })
        .collect();
    body.blocks[0].stmts.splice(0..0, initial);
    // Dropping one value can panic with others left.
    if unwinding && !flags.is_empty() && (calls || flags.len() > 1) {
        let span = body.span;
        let entry = append(body, vec![], TerminatorKind::Unreachable, span);
        let end = cleanup(body, entry, 0..flags.len(), &flags, span);
        body.blocks[end.index()].terminator = Some(Terminator {
            kind: coroutine.map_or(TerminatorKind::Resume, TerminatorKind::Goto),
            span,
        });
        body.unwind = Some(entry);
    }
    flags.into_iter().map(|flag| flag.local).collect()
}
