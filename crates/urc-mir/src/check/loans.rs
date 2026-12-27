//! Uses of a variable while a reference to it is still in use.
//!
//! Types don't say how long references live, so this follows the references themselves: a
//! forward dataflow tells which locals may hold which borrow, through copies, reborrows,
//! casts, values built from them, and the operators whose result borrows from their operand.
//! Where a variable of the program holds a borrow and is read again later, what was borrowed
//! can't be used in a way that conflicts with it. A reference that goes anywhere else, like
//! into a function, is no longer followed.

use super::{At, Checker};
use crate::mir::*;
use urc_hir::Mutability;
use urc_span::{Diag, Span};
use urc_ty::TyKind;

struct Loan {
    at: At,
    mutable: bool,
    place: Place,
}

/// What happens to a place that a borrow can be in the way of.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Access {
    Borrow(Mutability),
    Copy,
    Move,
    Assign,
}

struct Loans {
    loans: Vec<Loan>,
    /// The locals that may hold a borrow for a variable of the program, and their numbers.
    holders: Vec<Local>,
    number: Vec<Option<usize>>,
}

impl Loans {
    fn bit(&self, loan: usize, holder: usize) -> usize {
        loan * self.holders.len() + holder
    }
}

/// More borrows at once than are worth following.
const MOST_BITS: usize = 1 << 14;

impl Checker<'_, '_> {
    pub(super) fn check_loans(&mut self) {
        let Some(loans) = self.find_loans() else {
            return;
        };
        let holds = self.solve_holds(&loans);
        let live = self.solve_live(&loans);
        let mut diags = Vec::new();
        for &block in &self.order {
            let Some(mut state) = holds[block].clone() else {
                continue;
            };
            for index in 0..=self.end(block) {
                let at = At { block, index };
                self.accesses(at, &mut |access, place| {
                    diags.extend(self.check_access(&loans, &state, &live, at, access, place));
                });
                self.apply_holds(&loans, &mut state, at);
            }
        }
        self.diags.extend(diags);
    }

    /// The index of the last thing that runs in a block.
    fn end(&self, block: usize) -> usize {
        let statements = self.flow[block].as_ref().unwrap().statements;
        let all = statements == self.c.body.blocks[block].stmts.len();
        match all {
            true => statements,
            false => statements.saturating_sub(1),
        }
    }

    // ---------------------------------------------------------------------------------------
    // Which borrows matter

    fn find_loans(&self) -> Option<Loans> {
        let locals = self.c.body.locals.len();
        // Backwards from the variables, which locals pass a borrow on to them.
        let mut passes: Vec<(Local, Local)> = Vec::new();
        let mut candidates = Vec::new();
        // Locals that something conflicts with a borrow of: by any borrow, or a mutable one.
        let mut disturbed = vec![0u8; locals];
        for &block in &self.order {
            for index in 0..=self.end(block) {
                let at = At { block, index };
                self.accesses(at, &mut |access, place| {
                    let count = &mut disturbed[place.local.index()];
                    *count = match access {
                        Access::Borrow(Mutability::Not) | Access::Copy => (*count).max(1),
                        _ => 2.max(*count + 1),
                    };
                    *count = (*count).min(3);
                });
                let Some((to, value)) = self.passed(at) else {
                    continue;
                };
                self.sources(at, value, &mut |from| passes.push((from, to)));
                if let Some(loan) = self.loan(at) {
                    candidates.push((to, loan));
                }
            }
        }
        candidates.retain(|(_, loan)| {
            let borrows = disturbed[loan.place.local.index()];
            // A mutable borrow is itself one of what is counted.
            borrows >= if loan.mutable { 1 } else { 2 }
        });
        if candidates.is_empty() {
            return None;
        }
        let mut relevant: Vec<bool> = (0..locals)
            .map(|local| self.variable(Local(local as u32)).is_some())
            .collect();
        loop {
            let before = relevant.iter().filter(|&&r| r).count();
            for &(from, to) in passes.iter().rev() {
                relevant[from.index()] |= relevant[to.index()];
            }
            if relevant.iter().filter(|&&r| r).count() == before {
                break;
            }
        }
        candidates.retain(|(to, _)| relevant[to.index()]);
        // Forwards from the borrows, where they get to.
        let mut reached = vec![false; locals];
        for (to, _) in &candidates {
            reached[to.index()] = true;
        }
        loop {
            let before = reached.iter().filter(|&&r| r).count();
            for &(from, to) in &passes {
                reached[to.index()] |= reached[from.index()] && relevant[to.index()];
            }
            if reached.iter().filter(|&&r| r).count() == before {
                break;
            }
        }
        let mut number = vec![None; locals];
        let mut holders = Vec::new();
        for (local, reached) in reached.into_iter().enumerate() {
            if reached {
                number[local] = Some(holders.len());
                holders.push(Local(local as u32));
            }
        }
        let loans: Vec<Loan> = candidates.into_iter().map(|(_, loan)| loan).collect();
        let bits = loans.len() * holders.len();
        (bits != 0 && bits <= MOST_BITS).then_some(Loans {
            loans,
            holders,
            number,
        })
    }

    /// The borrow made at `at`, if it's of a variable and not of what a shared reference or
    /// raw pointer leads to: that stays borrowed whatever happens to the variable.
    fn loan(&self, at: At) -> Option<Loan> {
        let StatementKind::Assign(_, Rvalue::Ref(mutability, place)) = &self.statement(at)?.kind
        else {
            return None;
        };
        self.variable(place.local)?;
        if self.c.facts.captured_enums.contains(&place.local) {
            return None;
        }
        for (i, element) in place.projection.iter().enumerate() {
            if *element != PlaceElem::Deref {
                continue;
            }
            match *self.part_ty(place, i).kind() {
                TyKind::Ref(_, Mutability::Mut) => {}
                TyKind::Adt(def, _) if self.tcx.adt_def(def).is_box => {}
                _ => return None,
            }
        }
        Some(Loan {
            at,
            mutable: *mutability == Mutability::Mut,
            place: place.clone(),
        })
    }

    // ---------------------------------------------------------------------------------------
    // Where borrows go

    /// The local that gets a value at `at`, in whole or in part.
    fn passed(&self, at: At) -> Option<(Local, Option<&Rvalue>)> {
        let (place, value) = match (self.statement(at), self.terminator(at)) {
            (Some(statement), _) => match &statement.kind {
                StatementKind::Assign(place, value) => (place, Some(value)),
                _ => return None,
            },
            (_, Some(terminator)) => match &terminator.kind {
                TerminatorKind::Call { destination, .. } => (destination, None),
                _ => return None,
            },
            _ => return None,
        };
        let own = !place.projection.contains(&PlaceElem::Deref);
        own.then_some((place.local, value))
    }

    /// The locals whose borrows are surely in what `at` makes.
    fn sources(&self, at: At, value: Option<&Rvalue>, f: &mut dyn FnMut(Local)) {
        let whole = |operand: &Operand| match operand {
            Operand::Copy(place) | Operand::Move(place) if place.is_local() => Some(place.local),
            _ => None,
        };
        let is_reference =
            |local: Local| matches!(self.c.body.local_ty(local).kind(), TyKind::Ref(..));
        match value {
            Some(Rvalue::Use(operand)) => {
                whole(operand).into_iter().for_each(f);
            }
            Some(Rvalue::Cast(CastKind::Unsize | CastKind::PtrToPtr, operand, to)) => {
                let from = whole(operand).filter(|&from| is_reference(from));
                if matches!(to.kind(), TyKind::Ref(..)) {
                    from.into_iter().for_each(f);
                }
            }
            Some(Rvalue::Aggregate(kind, operands))
                if !matches!(kind, AggregateKind::RawPtr(..)) =>
            {
                operands.iter().filter_map(whole).for_each(f);
            }
            Some(Rvalue::Ref(_, place)) => {
                // A reborrow. Going through a shared reference, it's of what that refers to.
                for i in (0..place.projection.len()).rev() {
                    if place.projection[i] != PlaceElem::Deref {
                        continue;
                    }
                    match *self.part_ty(place, i).kind() {
                        TyKind::Ref(..) if i == 0 => return f(place.local),
                        TyKind::Ref(_, Mutability::Mut) => {}
                        TyKind::Adt(def, _) if self.tcx.adt_def(def).is_box => {}
                        _ => return,
                    }
                }
            }
            Some(_) => {}
            None => {
                if let Some(TerminatorKind::Call { func, args, .. }) =
                    self.terminator(at).map(|terminator| &terminator.kind)
                    && self.is_place_operator(func)
                {
                    args.first().and_then(whole).into_iter().for_each(f);
                }
            }
        }
    }

    /// Whether a function is `fn(&self, …) -> &Output` of an overloaded `*` or `[]`.
    fn is_place_operator(&self, func: &Operand) -> bool {
        let Operand::Constant(func) = func else {
            return false;
        };
        let TyKind::FnDef(def, _) = *func.ty.kind() else {
            return false;
        };
        let Some(container) = self.tcx.assoc_container(def) else {
            return false;
        };
        ["deref", "deref_mut", "index", "index_mut"]
            .iter()
            .any(|name| self.tcx.lang_item(name) == Some(container))
    }

    fn apply_holds(&self, loans: &Loans, state: &mut [u64], at: At) {
        let put = |state: &mut [u64], bit: usize, value: bool| {
            let mask = 1u64 << (bit % 64);
            match value {
                true => state[bit / 64] |= mask,
                false => state[bit / 64] &= !mask,
            }
        };
        let get = |state: &[u64], bit: usize| state[bit / 64] & (1 << (bit % 64)) != 0;
        let ended = match self.statement(at).map(|statement| &statement.kind) {
            Some(StatementKind::StorageDead(local) | StatementKind::StorageLive(local)) => {
                Some(*local)
            }
            _ => None,
        };
        let written = self.written(at);
        let mut held = Vec::new();
        if let Some((to, value)) = self.passed(at)
            && let Some(to) = loans.number[to.index()]
        {
            self.sources(at, value, &mut |from| {
                if let Some(from) = loans.number[from.index()] {
                    for loan in 0..loans.loans.len() {
                        if get(state, loans.bit(loan, from)) {
                            held.push((loan, to));
                        }
                    }
                }
            });
            let made = (loans.loans.iter()).position(|loan| loan.at == at);
            held.extend(made.map(|loan| (loan, to)));
        }
        let whole = written.filter(|place| place.is_local()).map(|p| p.local);
        for gone in ended.into_iter().chain(whole) {
            if let Some(holder) = loans.number[gone.index()] {
                for loan in 0..loans.loans.len() {
                    put(state, loans.bit(loan, holder), false);
                }
            }
        }
        // Whatever was borrowed of a place that has another value now, or none.
        for (i, loan) in loans.loans.iter().enumerate() {
            let replaced = ended == Some(loan.place.local)
                || written.is_some_and(|written| is_within(&loan.place, written));
            if replaced {
                for holder in 0..loans.holders.len() {
                    put(state, loans.bit(i, holder), false);
                }
            }
        }
        for (loan, to) in held {
            // Unless what was just written to is what it's of.
            let of = &loans.loans[loan];
            if !written.is_some_and(|written| is_within(&of.place, written)) {
                put(state, loans.bit(loan, to), true);
            }
        }
    }

    /// The place that gets a value at `at`.
    fn written(&self, at: At) -> Option<&Place> {
        match (self.statement(at), self.terminator(at)) {
            (Some(statement), _) => match &statement.kind {
                StatementKind::Assign(place, _) => Some(place),
                _ => None,
            },
            (_, Some(terminator)) => match &terminator.kind {
                TerminatorKind::Call { destination, .. } => Some(destination),
                _ => None,
            },
            _ => None,
        }
    }

    fn solve_holds(&self, loans: &Loans) -> Vec<Option<Vec<u64>>> {
        let words = (loans.loans.len() * loans.holders.len()).div_ceil(64);
        let mut states = vec![None; self.flow.len()];
        states[self.c.entry.index()] = Some(vec![0; words]);
        let mut dirty = vec![false; self.flow.len()];
        dirty[self.c.entry.index()] = true;
        while dirty.contains(&true) {
            for &block in &self.order {
                if !std::mem::take(&mut dirty[block]) {
                    continue;
                }
                let mut state = states[block].clone().unwrap();
                for index in 0..=self.end(block) {
                    self.apply_holds(loans, &mut state, At { block, index });
                }
                for next in &self.flow[block].as_ref().unwrap().next {
                    dirty[next.index()] |= join(&mut states[next.index()], &state);
                }
            }
        }
        states
    }

    // ---------------------------------------------------------------------------------------
    // Which holders are read again

    /// Goes back over what happens at `at`: which holders are read from there on.
    fn apply_live(&self, loans: &Loans, live: &mut [u64], at: At) {
        let mut put = |local: Local, value: bool| {
            if let Some(holder) = loans.number[local.index()] {
                let mask = 1u64 << (holder % 64);
                match value {
                    true => live[holder / 64] |= mask,
                    false => live[holder / 64] &= !mask,
                }
            }
        };
        if let Some(StatementKind::StorageDead(local) | StatementKind::StorageLive(local)) =
            self.statement(at).map(|statement| &statement.kind)
        {
            put(*local, false);
        }
        if let Some(place) = self.written(at)
            && place.is_local()
        {
            put(place.local, false);
        }
        self.reads(at, &mut |local| put(local, true));
    }

    /// The locals whose value is read at `at`.
    fn reads(&self, at: At, f: &mut dyn FnMut(Local)) {
        let mut read = |place: &Place, how: crate::visit::PlaceUse| {
            use crate::visit::PlaceUse;
            let through = place.projection.contains(&PlaceElem::Deref);
            if through || !matches!(how, PlaceUse::Write | PlaceUse::WriteTag) {
                f(place.local);
            }
            for element in &place.projection {
                if let PlaceElem::Index(local) = element {
                    f(*local);
                }
            }
        };
        match (self.statement(at), self.terminator(at)) {
            (Some(statement), _) => crate::visit::statement_places(statement, &mut read),
            // Dropping isn't looked into.
            (_, Some(terminator)) if !matches!(terminator.kind, TerminatorKind::Drop { .. }) => {
                crate::visit::terminator_places(&terminator.kind, &mut read);
            }
            _ => {}
        }
    }

    /// For each block, the holders that are read after it before they get another value.
    fn solve_live(&self, loans: &Loans) -> Vec<Vec<u64>> {
        let words = loans.holders.len().div_ceil(64);
        let mut after = vec![vec![0u64; words]; self.flow.len()];
        let mut before = after.clone();
        let mut changed = true;
        while changed {
            changed = false;
            for &block in self.order.iter().rev() {
                let mut live = vec![0; words];
                for next in &self.flow[block].as_ref().unwrap().next {
                    for (word, next) in live.iter_mut().zip(&before[next.index()]) {
                        *word |= next;
                    }
                }
                after[block].clone_from(&live);
                for index in (0..=self.end(block)).rev() {
                    self.apply_live(loans, &mut live, At { block, index });
                }
                if before[block] != live {
                    before[block] = live;
                    changed = true;
                }
            }
        }
        after
    }

    fn is_live_after(&self, loans: &Loans, live: &[Vec<u64>], holder: usize, at: At) -> bool {
        let mut state = live[at.block].clone();
        for index in (at.index + 1..=self.end(at.block)).rev() {
            let at = At { index, ..at };
            self.apply_live(loans, &mut state, at);
        }
        state[holder / 64] & (1 << (holder % 64)) != 0
    }

    // ---------------------------------------------------------------------------------------
    // Conflicts

    /// What happens to variables at `at` that a borrow can be in the way of.
    fn accesses(&self, at: At, f: &mut dyn FnMut(Access, &Place)) {
        let operand = |operand: &Operand, f: &mut dyn FnMut(Access, &Place)| match operand {
            Operand::Copy(place) => f(Access::Copy, place),
            Operand::Move(place) => f(Access::Move, place),
            Operand::Constant(_) => {}
        };
        let mut f = |access, place: &Place| {
            if self.variable(place.local).is_some() {
                f(access, place);
            }
        };
        match (self.statement(at), self.terminator(at)) {
            (Some(statement), _) => {
                let StatementKind::Assign(place, value) = &statement.kind else {
                    return;
                };
                crate::mono::for_each_operand(value, &mut |o| operand(o, &mut f));
                if let Rvalue::Ref(mutability, place) = value {
                    f(Access::Borrow(*mutability), place);
                }
                if self.is_assignment(at) {
                    f(Access::Assign, place);
                }
            }
            (_, Some(terminator)) => {
                if let TerminatorKind::Call { func, args, .. } = &terminator.kind {
                    for value in std::iter::once(func).chain(args) {
                        operand(value, &mut f);
                    }
                }
            }
            _ => {}
        }
    }

    fn check_access(
        &self,
        loans: &Loans,
        state: &[u64],
        live: &[Vec<u64>],
        at: At,
        access: Access,
        place: &Place,
    ) -> Option<Diag> {
        for (i, loan) in loans.loans.iter().enumerate() {
            let reads = matches!(access, Access::Copy | Access::Borrow(Mutability::Not));
            if reads && !loan.mutable || !self.conflicts(loan, access, place) {
                continue;
            }
            // A pattern's variables are bound once for the guard and again for the arm.
            if loan.at != at && self.span_at(loan.at) == self.span_at(at) {
                continue;
            }
            for (holder, &local) in loans.holders.iter().enumerate() {
                let bit = loans.bit(i, holder);
                if state[bit / 64] & (1 << (bit % 64)) == 0 || self.variable(local).is_none() {
                    continue;
                }
                // The borrow for a method's receiver counts from when the method is called.
                let from = match access {
                    Access::Borrow(Mutability::Mut) => self.activation(at, local),
                    _ => Some(at),
                };
                let Some(from) = from else {
                    continue;
                };
                let replaced = self.written(from);
                if replaced.is_some_and(|p| p.is_local() && p.local == local)
                    || !self.is_live_after(loans, live, holder, from)
                {
                    continue;
                }
                return self.conflict(loan, at, access, place, from, local);
            }
        }
        None
    }

    /// Where the mutable reference made at `at` is first used, if nothing branches before
    /// that or replaces the value of `holder`.
    fn activation(&self, at: At, holder: Local) -> Option<At> {
        let made = self.written(at)?.local;
        if self.variable(made).is_some() {
            return Some(at);
        }
        let mut from = at;
        for _ in 0..256 {
            if from.index < self.end(from.block) {
                from.index += 1;
            } else {
                let &[next] = self.flow[from.block].as_ref()?.next.as_slice() else {
                    return None;
                };
                from = At {
                    block: next.index(),
                    index: 0,
                };
            }
            let mut used = false;
            self.reads(from, &mut |local| used |= local == made);
            if used {
                return Some(from);
            }
            if self.written(from).is_some_and(|p| p.local == holder) {
                return None;
            }
        }
        None
    }

    /// Whether an access is to something that is borrowed.
    fn conflicts(&self, loan: &Loan, access: Access, place: &Place) -> bool {
        if loan.place.local != place.local {
            return false;
        }
        let same = (loan.place.projection.iter())
            .zip(&place.projection)
            .all(|(a, b)| match (a, b) {
                (PlaceElem::Field(a, _), PlaceElem::Field(b, _)) => a == b,
                (PlaceElem::Index(_), PlaceElem::Index(_)) => true,
                (a, b) => a == b,
            });
        if !same {
            return false;
        }
        let deeper = loan.place.projection.get(place.projection.len()..);
        // Assigning to a pointer leaves what it pointed to as it was.
        access != Access::Assign || !deeper.unwrap_or_default().contains(&PlaceElem::Deref)
    }

    fn conflict(
        &self,
        loan: &Loan,
        at: At,
        access: Access,
        place: &Place,
        from: At,
        holder: Local,
    ) -> Option<Diag> {
        let name = self.describe(place)?;
        let borrowed = self.describe(&loan.place)?;
        let first = self.span_at(loan.at);
        let later = self.next_read(from, holder)?;
        let kind = if loan.mutable { "mutable" } else { "immutable" };
        let diag = |code, message: String| Diag::error(message).code(code);
        Some(match access {
            Access::Borrow(Mutability::Mut) if loan.mutable => diag(
                "E0499",
                format!("cannot borrow `{name}` as mutable more than once at a time"),
            )
            .span(self.span_at(at), "second mutable borrow occurs here")
            .label(first, "first mutable borrow occurs here")
            .label(later, "first borrow later used here"),
            Access::Borrow(mutability) => {
                let new = match mutability {
                    Mutability::Mut => "mutable",
                    Mutability::Not => "immutable",
                };
                diag(
                    "E0502",
                    format!(
                        "cannot borrow `{name}` as {new} because it is also borrowed as {kind}"
                    ),
                )
                .span(self.span_at(at), format!("{new} borrow occurs here"))
                .label(first, format!("{kind} borrow occurs here"))
                .label(later, format!("{kind} borrow later used here"))
            }
            Access::Copy => diag(
                "E0503",
                format!("cannot use `{name}` because it was mutably borrowed"),
            )
            .span(
                self.operand_span(at, place.local),
                format!("use of borrowed `{borrowed}`"),
            )
            .label(first, format!("`{borrowed}` is borrowed here"))
            .label(later, "borrow later used here"),
            Access::Move => diag(
                "E0505",
                format!("cannot move out of `{name}` because it is borrowed"),
            )
            .span(
                self.operand_span(at, place.local),
                format!("move out of `{name}` occurs here"),
            )
            .label(first, format!("borrow of `{borrowed}` occurs here"))
            .label(later, "borrow later used here"),
            Access::Assign => diag(
                "E0506",
                format!("cannot assign to `{name}` because it is borrowed"),
            )
            .span(
                self.assignment_span(at),
                format!("`{name}` is assigned to here but it was already borrowed"),
            )
            .label(first, format!("`{borrowed}` is borrowed here"))
            .label(later, "borrow later used here"),
        })
    }

    /// Where a local is read next after `from`.
    fn next_read(&self, from: At, local: Local) -> Option<Span> {
        let mut seen = vec![false; self.flow.len()];
        let mut queue = std::collections::VecDeque::from([(from.block, from.index + 1)]);
        while let Some((block, start)) = queue.pop_front() {
            let read = (start..=self.end(block)).find(|&index| {
                let mut read = false;
                self.reads(At { block, index }, &mut |other| read |= other == local);
                read
            });
            if let Some(index) = read {
                return Some(self.operand_span(At { block, index }, local));
            }
            for next in &self.flow[block].as_ref()?.next {
                if !std::mem::replace(&mut seen[next.index()], true) {
                    queue.push_back((next.index(), 0));
                }
            }
        }
        None
    }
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

fn join(state: &mut Option<Vec<u64>>, new: &[u64]) -> bool {
    let Some(old) = state else {
        *state = Some(new.to_vec());
        return true;
    };
    let mut grown = false;
    for (old, new) in old.iter_mut().zip(new) {
        grown |= new & !*old != 0;
        *old |= new;
    }
    grown
}
