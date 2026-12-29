//! Remembers what is behind pointers: a value that was just written or read there doesn't have
//! to be read again.
//!
//! Only parts of the same thing are known to be apart from each other: other fields behind the
//! same pointer. A write anywhere else through a pointer may change everything, and so may a
//! call that isn't just a computation.

use crate::simplify::{Context, is_pointer, same_value, successors, through_pointer};
use urc_mir::mir::*;
use urc_mir::mono::place_ty;
use urc_mir::visit::{self, PlaceUse};
use urc_ty::{Ty, TyKind};

/// How much is remembered at a time.
const MAX_KNOWN: usize = 12;

#[derive(Clone)]
enum Held {
    /// A local or a constant.
    Value(Operand),
    /// What this statement of a block has computed right into memory.
    Computed(u32, u32),
}

#[derive(Clone, Default)]
struct Memory {
    known: Vec<(Place, Held)>,
}

struct Pass<'a, 'c, 't, 'h> {
    cx: &'c Context<'t, 'h>,
    body: &'a mut Body,
    addressed: Vec<bool>,
    /// Statements whose results get locals of their own.
    split: Vec<((u32, u32), Local)>,
}

pub(crate) fn forward(body: &mut Body, cx: &Context<'_, '_>) -> bool {
    let mut addressed = vec![false; body.locals.len()];
    let mut writes = false;
    let mut behind = 0;
    let mut see = |place: &Place, usage: PlaceUse| match through_pointer(place) {
        true => {
            behind += 1;
            writes |= usage == PlaceUse::Write;
        }
        false => addressed[place.local.index()] |= usage == PlaceUse::Address,
    };
    for block in &body.blocks {
        for statement in &block.stmts {
            visit::statement_places(statement, &mut see);
        }
        if let Some(terminator) = &block.terminator {
            visit::terminator_places(&terminator.kind, &mut see);
        }
    }
    if !writes || behind < 2 {
        return false;
    }
    let count = body.blocks.len();
    let mut incoming = vec![0u32; count];
    incoming[0] = 1;
    for block in &body.blocks {
        for next in successors(block) {
            incoming[next.index()] += 1;
        }
    }
    let mut blocks = std::mem::take(&mut body.blocks);
    let mut pass = Pass {
        cx,
        body,
        addressed,
        split: Vec::new(),
    };
    let mut changed = false;
    let mut work: Vec<(u32, Memory)> = Vec::new();
    // Blocks with one way in continue with what was known there.
    let starts = (0..count).filter(|&index| index == 0 || incoming[index] != 1);
    for start in starts {
        work.push((start as u32, Memory::default()));
        while let Some((index, mut memory)) = work.pop() {
            let block = &mut blocks[index as usize];
            for (at, statement) in block.stmts.iter_mut().enumerate() {
                changed |= pass.statement(&mut memory, statement, (index, at as u32));
            }
            if let Some(terminator) = &mut block.terminator {
                changed |= pass.terminator(&mut memory, &mut terminator.kind);
            }
            for next in successors(block) {
                if next.index() != 0 && incoming[next.index()] == 1 {
                    work.push((next.0, memory.clone()));
                }
            }
        }
    }
    let mut split = pass.split;
    // From the end, so that the statements in front stay where they are.
    split.sort_by_key(|(at, _)| std::cmp::Reverse(*at));
    for ((block, at), local) in split {
        let stmts = &mut blocks[block as usize].stmts;
        let statement = &mut stmts[at as usize];
        let span = statement.span;
        let StatementKind::Assign(to, value) = &mut statement.kind else {
            unreachable!()
        };
        let copy = Rvalue::Use(Operand::Copy(Place::local(local)));
        let to = std::mem::replace(to, Place::local(local));
        debug_assert!(!matches!(value, Rvalue::Use(_)));
        let kind = StatementKind::Assign(to, copy);
        stmts.insert(at as usize + 1, Statement { kind, span });
    }
    body.blocks = blocks;
    changed
}

/// Reads an integer that is made of bytes next to each other at once.
pub(crate) fn merge_loads(body: &mut Body, cx: &Context<'_, '_>) -> bool {
    let transmute = |statement: &Statement| {
        matches!(
            statement.kind,
            StatementKind::Assign(_, Rvalue::Cast(CastKind::Transmute, ..))
        )
    };
    let mut statements = body.blocks.iter().flat_map(|block| &block.stmts);
    if !statements.any(transmute) {
        return false;
    }
    let mut writes = vec![0u32; body.locals.len()];
    let mut addressed = vec![false; body.locals.len()];
    writes[..=body.arg_count].fill(2);
    let mut see = |place: &Place, usage: PlaceUse| {
        if !through_pointer(place) {
            let written = matches!(usage, PlaceUse::Write | PlaceUse::WriteTag);
            writes[place.local.index()] += u32::from(written);
            addressed[place.local.index()] |= usage == PlaceUse::Address;
        }
    };
    for block in &body.blocks {
        for statement in &block.stmts {
            visit::statement_places(statement, &mut see);
        }
        if let Some(terminator) = &block.terminator {
            visit::terminator_places(&terminator.kind, &mut see);
        }
    }
    let once = |local: Local| writes[local.index()] == 1 && !addressed[local.index()];
    let mut found = Vec::new();
    for (index, block) in body.blocks.iter().enumerate() {
        for (at, statement) in block.stmts.iter().enumerate() {
            let StatementKind::Assign(_, Rvalue::Cast(CastKind::Transmute, from, to)) =
                &statement.kind
            else {
                continue;
            };
            if !matches!(to.kind(), TyKind::Int(_) | TyKind::Uint(_)) {
                continue;
            }
            let Some(size @ (2 | 4 | 8)) = (cx.size)(*to) else {
                continue;
            };
            // Where a local gets its value in front of this.
            let made = |operand: &Operand| {
                let place = operand.place()?;
                let local = place.is_local().then_some(place.local)?;
                if !once(local) {
                    return None;
                }
                let mut before = block.stmts[..at].iter().enumerate().rev().take(40);
                before.find_map(|(at, statement)| match &statement.kind {
                    StatementKind::Assign(to, value) if to.is_local() && to.local == local => {
                        Some((at, value))
                    }
                    _ => None,
                })
            };
            let Some((_, Rvalue::Aggregate(AggregateKind::Array(element), bytes))) = made(from)
            else {
                continue;
            };
            if *element != Ty::U8 || bytes.len() as u64 != size {
                continue;
            }
            let mut first = at;
            let mut start: Option<Place> = None;
            let adjacent = bytes.iter().enumerate().all(|(i, byte)| {
                let place = match made(byte) {
                    Some((at, Rvalue::Use(Operand::Copy(from) | Operand::Move(from)))) => {
                        first = first.min(at);
                        from
                    }
                    Some(_) => return false,
                    None => match byte.place() {
                        Some(place) => place,
                        None => return false,
                    },
                };
                let Some(PlaceElem::ConstantIndex {
                    offset,
                    from_end: false,
                    ..
                }) = place.projection.last()
                else {
                    return false;
                };
                let of = &place.projection[..place.projection.len() - 1];
                match &start {
                    None => {
                        start = Some(place.clone());
                        through_pointer(place)
                    }
                    Some(start) => {
                        let (last, first) = start.projection.split_last().unwrap();
                        let PlaceElem::ConstantIndex { offset: from, .. } = last else {
                            unreachable!()
                        };
                        start.local == place.local && first == of && *offset == from + i as u64
                    }
                }
            });
            let Some(start) = start.filter(|_| adjacent) else {
                continue;
            };
            // Nothing in between may write to memory, or change where that is.
            let quiet = block.stmts[first..at]
                .iter()
                .all(|statement| match &statement.kind {
                    StatementKind::Assign(to, _) => {
                        !through_pointer(to)
                            && !addressed[to.local.index()]
                            && !start.mentions(to.local)
                    }
                    StatementKind::Nop => true,
                    _ => false,
                });
            if quiet {
                found.push((index, at, start, *to));
            }
        }
    }
    let changed = !found.is_empty();
    // From the end, so that the others stay where they are.
    for (index, at, start, ty) in found.into_iter().rev() {
        let span = body.blocks[index].stmts[at].span;
        let mut new = |ty: Ty| {
            body.locals.push(LocalDecl {
                ty,
                mutable: false,
                name: None,
                span,
            });
            Local(body.locals.len() as u32 - 1)
        };
        let not = urc_hir::Mutability::Not;
        let to = Ty::new(TyKind::RawPtr(ty, not));
        let (address, pointer) = (new(Ty::new(TyKind::RawPtr(Ty::U8, not))), new(to));
        let stmts = &mut body.blocks[index].stmts;
        let StatementKind::Assign(_, value) = &mut stmts[at].kind else {
            unreachable!()
        };
        let mut behind = Place::local(pointer);
        behind.projection.push(PlaceElem::Deref);
        *value = Rvalue::Use(Operand::Copy(behind));
        let from = Operand::Copy(Place::local(address));
        let first = [
            (address, Rvalue::RawPtr(not, start)),
            (pointer, Rvalue::Cast(CastKind::PtrToPtr, from, to)),
        ];
        let first = first.map(|(to, value)| Statement {
            kind: StatementKind::Assign(Place::local(to), value),
            span,
        });
        stmts.splice(at..at, first);
    }
    changed
}

impl Pass<'_, '_, '_, '_> {
    fn statement(
        &mut self,
        memory: &mut Memory,
        statement: &mut Statement,
        at: (u32, u32),
    ) -> bool {
        let mut changed = false;
        match &mut statement.kind {
            StatementKind::Assign(place, value) => {
                if !memory.known.is_empty() {
                    visit::rvalue_operands_mut(value, &mut |operand| {
                        changed |= self.replace(memory, operand);
                    });
                }
                self.write(memory, place);
                self.learn(memory, place, value, at);
            }
            StatementKind::SetDiscriminant(place, _) => self.write(memory, place),
            StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                memory.forget(*local);
            }
            StatementKind::Nop => {}
        }
        changed
    }

    fn terminator(&mut self, memory: &mut Memory, terminator: &mut TerminatorKind) -> bool {
        let mut changed = false;
        if !memory.known.is_empty() {
            visit::terminator_operands_mut(terminator, &mut |operand| {
                changed |= self.replace(memory, operand);
            });
        }
        match terminator {
            TerminatorKind::Goto(_)
            | TerminatorKind::SwitchInt { .. }
            | TerminatorKind::Assert { .. } => {}
            TerminatorKind::Call { destination, .. } => {
                let destination = destination.clone();
                if (self.cx.only_computes)(terminator) {
                    self.write(memory, &destination);
                } else {
                    memory.known.clear();
                }
            }
            _ => memory.known.clear(),
        }
        changed
    }

    /// Uses a known value instead of reading memory.
    fn replace(&mut self, memory: &mut Memory, operand: &mut Operand) -> bool {
        let Some(place) = operand.place() else {
            return false;
        };
        let mut known = memory.known.iter_mut();
        let Some((place, held)) = known.find(|(known, _)| known == place) else {
            return false;
        };
        if let Held::Computed(block, at) = *held {
            let ty = place_ty(self.cx.tcx, self.body, place);
            let local = Local(self.body.locals.len() as u32);
            let span = self.body.locals[0].span;
            self.body.locals.push(LocalDecl {
                ty,
                mutable: false,
                name: None,
                span,
            });
            self.addressed.push(false);
            // Another way through the blocks may have asked for it already.
            self.split.push(((block, at), local));
            *held = Held::Value(Operand::Copy(Place::local(local)));
        }
        let Held::Value(value) = held else {
            unreachable!()
        };
        *operand = value.clone();
        true
    }

    /// Forgets what a write to a place may change.
    fn write(&self, memory: &mut Memory, to: &Place) {
        if through_pointer(to) || self.addressed[to.local.index()] {
            let known = &mut memory.known;
            known.retain(|(place, _)| self.apart(place, to));
        }
        if !through_pointer(to) {
            memory.forget(to.local);
        }
    }

    /// Whether two places are different fields of what the same pointer points to.
    fn apart(&self, a: &Place, b: &Place) -> bool {
        if a.local != b.local
            || b.projection.first() != Some(&PlaceElem::Deref)
            || b.projection[1..].contains(&PlaceElem::Deref)
        {
            return false;
        }
        let mut pairs = a.projection.iter().zip(&b.projection);
        let Some(at) = pairs.position(|(a, b)| a != b) else {
            return false;
        };
        match (&a.projection[at], &b.projection[at]) {
            (PlaceElem::Field(a, _), PlaceElem::Field(b, _)) if a != b => {}
            _ => return false,
        }
        let of = Place {
            local: b.local,
            projection: b.projection[..at].into(),
        };
        // The fields of a union are in the same place.
        match *place_ty(self.cx.tcx, self.body, &of).kind() {
            TyKind::Adt(def, _) => !self.cx.tcx.adt_def(def).is_union(),
            TyKind::Tuple(_) | TyKind::Closure(..) => true,
            _ => false,
        }
    }

    fn learn(&self, memory: &mut Memory, to: &Place, value: &Rvalue, at: (u32, u32)) {
        if memory.known.len() >= MAX_KNOWN {
            memory.known.remove(0);
        }
        if let (true, Rvalue::Use(Operand::Copy(from) | Operand::Move(from))) =
            (to.is_local(), value)
        {
            // A read says the same as a write.
            let ty = self.body.local_ty(to.local);
            let reads_itself =
                from.local == to.local || from.projection.contains(&PlaceElem::Index(to.local));
            if self.simple(from, ty) && !self.addressed[to.local.index()] && !reads_itself {
                let value = Held::Value(Operand::Copy(to.clone()));
                memory.known.push((from.clone(), value));
            }
            return;
        }
        if !through_pointer(to) {
            return;
        }
        let ty = place_ty(self.cx.tcx, self.body, to);
        if !self.simple(to, ty) {
            return;
        }
        let held = match value {
            Rvalue::Use(operand @ Operand::Constant(constant)) => {
                if !matches!(constant.kind, ConstValue::Scalar(_)) || constant.ty != ty {
                    return;
                }
                Held::Value(operand.clone())
            }
            Rvalue::Use(Operand::Copy(from) | Operand::Move(from)) => {
                if !from.is_local()
                    || self.addressed[from.local.index()]
                    || !same_value(self.body.local_ty(from.local), ty)
                {
                    return;
                }
                Held::Value(Operand::Copy(from.clone()))
            }
            _ => Held::Computed(at.0, at.1),
        };
        memory.known.push((to.clone(), held));
    }

    /// Whether a place is behind one pointer that can't change unseen, and has a value that
    /// fits in a register.
    fn simple(&self, place: &Place, ty: Ty) -> bool {
        place.projection.first() == Some(&PlaceElem::Deref)
            && !place.projection[1..].contains(&PlaceElem::Deref)
            && !self.addressed[place.local.index()]
            && place.projection.iter().all(|element| match element {
                PlaceElem::Index(local) => !self.addressed[local.index()],
                _ => true,
            })
            && (matches!(
                ty.kind(),
                TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
            ) || is_pointer(ty))
            && (self.cx.size)(ty).is_some_and(|size| size <= 8)
            && same_value(place_ty(self.cx.tcx, self.body, place), ty)
    }
}

impl Memory {
    /// Forgets what is found through a local or is in it.
    fn forget(&mut self, local: Local) {
        self.known.retain(|(place, held)| {
            place.local != local
                && !place.projection.contains(&PlaceElem::Index(local))
                && !matches!(held, Held::Value(value)
                    if value.place().is_some_and(|value| value.local == local))
        });
    }
}
