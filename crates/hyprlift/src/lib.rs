//! Hyprlift, the MIR optimizer. Work is bounded by the size of one body: there is no
//! whole-program IR and no alias speculation. Inlining hands it bodies to simplify.
//!
//! This is an optimizer, not a Rust safety checker. Its input must eventually
//! come from an ownership-checked frontend. Never use optimization as evidence
//! that the current experimental frontend enforces borrowing or lifetimes.

use urc_mir::mir::*;
use urc_mir::visit::edges_mut;
use urc_span::FxHashMap;
use urc_ty::TyKind;

mod memory;
pub mod rotate;
pub mod select;
pub mod simplify;

#[derive(Clone, Copy, Debug, Default)]
pub struct Statistics {
    pub functions: usize,
    pub blocks_before: usize,
    pub blocks_after: usize,
    pub branches_folded: usize,
    pub threaded_edges: usize,
}

impl std::ops::AddAssign for Statistics {
    fn add_assign(&mut self, rhs: Self) {
        self.functions += rhs.functions;
        self.blocks_before += rhs.blocks_before;
        self.blocks_after += rhs.blocks_after;
        self.branches_folded += rhs.branches_folded;
        self.threaded_edges += rhs.threaded_edges;
    }
}

/// Always remove unreachable blocks and thread empty jumps. Release additionally
/// propagates block-local scalar copies. Assertions, drops, calls, storage events,
/// pointer operations and arithmetic retain their original semantics.
pub fn optimize(body: &mut Body, release: bool) -> Statistics {
    optimize_with_drop_flags(body, release, &[])
}

/// Drop flags are compiler-owned booleans whose addresses are never exposed.
/// Their values survive calls, unlike ordinary potentially aliased user data.
pub fn optimize_with_drop_flags(body: &mut Body, release: bool, flags: &[Local]) -> Statistics {
    let mut stats = Statistics {
        functions: 1,
        blocks_before: body.blocks.len(),
        ..Statistics::default()
    };
    if body.blocks.is_empty() {
        return stats;
    }
    fold_drop_flags(body, flags, &mut stats);
    if release {
        propagate_scalars(body, &mut stats);
    }
    thread_jumps(body, &mut stats);
    prune_blocks(body);
    stats.blocks_after = body.blocks.len();
    stats
}

/// The last changes to an optimized body before it becomes code, if there are any.
pub fn shape(body: &Body, size: &dyn Fn(urc_ty::Ty) -> Option<u64>) -> Option<Body> {
    let selected = select::select_values(body, size);
    let rotated = rotate::rotate_loops(selected.as_ref().unwrap_or(body));
    rotated.or(selected)
}

fn fold_drop_flags(body: &mut Body, flags: &[Local], stats: &mut Statistics) {
    use std::collections::VecDeque;
    // Bound temporary memory and work even for unusually large functions.
    if flags.is_empty() || body.blocks.len().saturating_mul(flags.len()) > 1_000_000 {
        return;
    }
    let mut index = vec![None; body.locals.len()];
    for (i, flag) in flags.iter().enumerate() {
        index[flag.index()] = Some(i);
    }
    if body.blocks.iter().flat_map(|block| &block.stmts).any(|statement|
        matches!(&statement.kind, StatementKind::Assign(_, Rvalue::Ref(_,place) | Rvalue::RawPtr(_,place))
            if index[place.local.index()].is_some())) {return;}
    let transfer = |block: &BasicBlockData, state: &mut Vec<u8>| {
        for statement in &block.stmts {
            if let StatementKind::Assign(dest, value) = &statement.kind
                && dest.is_local()
                && let Some(i) = index[dest.local.index()]
            {
                state[i] = match value {
                    Rvalue::Use(Operand::Constant(value)) => match value.kind {
                        ConstValue::Scalar(0) => 0,
                        ConstValue::Scalar(1) => 1,
                        _ => 2,
                    },
                    Rvalue::Use(Operand::Copy(place)) if place.is_local() => {
                        index[place.local.index()].map_or(2, |i| state[i])
                    }
                    _ => 2,
                };
            }
        }
    };
    let choice = |term: &TerminatorKind, state: &[u8]| {
        if let TerminatorKind::SwitchInt {
            discr: Operand::Copy(place),
            targets,
            otherwise,
        } = term
            && place.is_local()
            && let Some(i) = index[place.local.index()]
            && state[i] != 2
        {
            Some(
                targets
                    .iter()
                    .find(|(v, _)| *v == state[i] as u128)
                    .map_or(*otherwise, |(_, target)| *target),
            )
        } else {
            None
        }
    };
    let mut incoming = vec![None; body.blocks.len()];
    let mut queue = VecDeque::new();
    let mut queued = vec![false; body.blocks.len()];
    for entry in body.unwind.into_iter().chain([BasicBlock::START]) {
        incoming[entry.index()] = Some(vec![2; flags.len()]);
        queued[entry.index()] = true;
        queue.push_back(entry.index());
    }
    let mut work = 0;
    while let Some(block) = queue.pop_front() {
        work += 1;
        if work > body.blocks.len().saturating_mul(8) + 4096 {
            return;
        }
        queued[block] = false;
        let mut state = incoming[block].clone().unwrap();
        transfer(&body.blocks[block], &mut state);
        let Some(term) = &body.blocks[block].terminator else {
            continue;
        };
        let next = choice(&term.kind, &state)
            .map_or_else(|| term.kind.successors(), |target| vec![target]);
        let cleanup = match body.blocks[block].scope.unwind {
            Unwind::Cleanup(entry) if term.kind.may_unwind() => Some(entry),
            _ => None,
        };
        for target in next.into_iter().chain(cleanup) {
            let target = target.index();
            let changed = if let Some(old) = &mut incoming[target] {
                let mut changed = false;
                for (old, new) in old.iter_mut().zip(&state) {
                    if *old != *new && *old != 2 {
                        *old = 2;
                        changed = true;
                    }
                }
                changed
            } else {
                incoming[target] = Some(state.clone());
                true
            };
            if changed && !queued[target] {
                queued[target] = true;
                queue.push_back(target);
            }
        }
    }
    for (block, state) in body.blocks.iter_mut().zip(incoming) {
        let Some(mut state) = state else { continue };
        transfer(block, &mut state);
        if let Some(term) = &mut block.terminator
            && let Some(target) = choice(&term.kind, &state)
        {
            term.kind = TerminatorKind::Goto(target);
            stats.branches_folded += 1;
        }
    }
}

fn replace_copy(op: &mut Operand, known: &FxHashMap<Local, Constant>) {
    if let Operand::Copy(place) = op
        && place.is_local()
        && let Some(value) = known.get(&place.local)
    {
        *op = Operand::Constant(Box::new(value.clone()));
    }
}

fn propagate_scalars(body: &mut Body, stats: &mut Statistics) {
    // A local whose address is ever formed can change through an alias, even
    // when the write appears to target a different local. Exclude it globally.
    let mut addressed = vec![false; body.locals.len()];
    for block in &body.blocks {
        for statement in &block.stmts {
            if let StatementKind::Assign(_, Rvalue::Ref(_, p) | Rvalue::RawPtr(_, p)) =
                &statement.kind
            {
                addressed[p.local.index()] = true;
            }
        }
    }
    let mut known = FxHashMap::default();
    for block in &mut body.blocks {
        // No facts cross a join, backedge, call, or assembly boundary. Reuse the
        // map rather than allocating a locals-sized table for every block.
        known.clear();
        for statement in &mut block.stmts {
            match &mut statement.kind {
                StatementKind::Assign(dest, rv) => {
                    match rv {
                        Rvalue::Use(op)
                        | Rvalue::Repeat(op, _)
                        | Rvalue::Cast(_, op, _)
                        | Rvalue::UnaryOp(_, op) => replace_copy(op, &known),
                        Rvalue::BinaryOp(_, a, b)
                        | Rvalue::CheckedBinaryOp(_, a, b)
                        | Rvalue::BytesEq(a, b) => {
                            replace_copy(a, &known);
                            replace_copy(b, &known);
                        }
                        Rvalue::Aggregate(_, ops) => {
                            for op in ops {
                                replace_copy(op, &known);
                            }
                        }
                        _ => {}
                    }
                    known.remove(&dest.local);
                    if dest.is_local()
                        && !addressed[dest.local.index()]
                        && let Rvalue::Use(Operand::Constant(c)) = rv
                        && matches!(c.kind, ConstValue::Scalar(_))
                        && c.ty == body.locals[dest.local.index()].ty
                        && matches!(
                            c.ty.kind(),
                            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_)
                        )
                    {
                        known.insert(dest.local, (**c).clone());
                    }
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    known.remove(local);
                }
                StatementKind::SetDiscriminant(place, _) => {
                    known.remove(&place.local);
                }
                StatementKind::Nop => {}
            }
        }
        let Some(term) = &mut block.terminator else {
            continue;
        };
        match &mut term.kind {
            TerminatorKind::SwitchInt {
                discr,
                targets,
                otherwise,
            } => {
                replace_copy(discr, &known);
                if let Operand::Constant(c) = discr
                    && let ConstValue::Scalar(value) = c.kind
                {
                    let target = targets
                        .iter()
                        .find(|(v, _)| *v == value)
                        .map_or(*otherwise, |(_, target)| *target);
                    term.kind = TerminatorKind::Goto(target);
                    stats.branches_folded += 1;
                }
            }
            TerminatorKind::Call { args, .. } => {
                for arg in args {
                    replace_copy(arg, &known);
                }
            }
            TerminatorKind::Assert { cond, msg, .. } => {
                replace_copy(cond, &known);
                for operand in msg.operands_mut() {
                    replace_copy(operand, &known);
                }
            }
            // Moves, drops, reference formation and asm inputs stay explicit.
            _ => {}
        }
    }
}

pub(crate) fn thread_jumps(body: &mut Body, stats: &mut Statistics) {
    let count = body.blocks.len();
    let mut resolved = vec![None; count];
    let mut visiting = vec![false; count];
    let mut path = Vec::new();
    for start in 0..count {
        if resolved[start].is_some() {
            continue;
        }
        let mut current = start;
        let target = loop {
            if let Some(target) = resolved[current] {
                break target;
            }
            // A jump cycle is an infinite loop, not an unreachable instruction.
            if visiting[current] {
                break BasicBlock(current as u32);
            }
            visiting[current] = true;
            path.push(current);
            let block = &body.blocks[current];
            if block
                .stmts
                .iter()
                .all(|s| matches!(s.kind, StatementKind::Nop))
                && let Some(Terminator {
                    kind: TerminatorKind::Goto(next),
                    ..
                }) = &block.terminator
            {
                current = next.index();
            } else {
                break BasicBlock(current as u32);
            }
        };
        for index in path.drain(..) {
            resolved[index] = Some(target);
            visiting[index] = false;
        }
    }
    for block in &mut body.blocks {
        if let Unwind::Cleanup(entry) = &mut block.scope.unwind {
            *entry = resolved[entry.index()].unwrap();
        }
        if let Some(term) = &mut block.terminator {
            edges_mut(&mut term.kind, &mut |edge| {
                let target = resolved[edge.index()].unwrap();
                if *edge != target {
                    *edge = target;
                    stats.threaded_edges += 1;
                }
            });
        }
    }
}

pub(crate) fn prune_blocks(body: &mut Body) {
    let mut live = vec![false; body.blocks.len()];
    let mut work = vec![BasicBlock::START];
    live[0] = true;
    if let Some(unwind) = body.unwind {
        live[unwind.index()] = true;
        work.push(unwind);
    }
    while let Some(block) = work.pop() {
        let block = &mut body.blocks[block.index()];
        if let Some(term) = &mut block.terminator {
            // Only a panic needs to know where it goes.
            if let Unwind::Cleanup(entry) = block.scope.unwind {
                if !term.kind.may_unwind() {
                    block.scope.unwind = Unwind::Continue;
                } else if !live[entry.index()] {
                    live[entry.index()] = true;
                    work.push(entry);
                }
            }
            edges_mut(&mut term.kind, &mut |next| {
                if !live[next.index()] {
                    live[next.index()] = true;
                    work.push(*next);
                }
            });
        }
    }
    let mut remap = vec![BasicBlock(0); body.blocks.len()];
    let mut next = 0;
    for (index, &is_live) in live.iter().enumerate() {
        if is_live {
            remap[index] = BasicBlock(next);
            next += 1;
        }
    }
    if let Some(unwind) = &mut body.unwind {
        *unwind = remap[unwind.index()];
    }
    let mut index = 0;
    body.blocks.retain_mut(|block| {
        let keep = live[index];
        index += 1;
        if keep {
            block
                .stmts
                .retain(|s| !matches!(s.kind, StatementKind::Nop));
            if let Some(term) = &mut block.terminator {
                edges_mut(&mut term.kind, &mut |target| {
                    *target = remap[target.index()]
                });
            }
            if let Unwind::Cleanup(entry) = &mut block.scope.unwind {
                *entry = remap[entry.index()];
            }
        }
        keep
    });
}

#[cfg(test)]
mod tests;
