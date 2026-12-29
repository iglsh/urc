//! Uses of a variable while a reference to it is still in use.
//!
//! A borrow gets to locals by the lifetimes in their types ([`super::regions`]). From where
//! it's made on, for as long as one of them is read again later, what was borrowed can't be
//! used in a way that conflicts with it, and has to be there still. One that gets to what the
//! function returns, or to where it was called from, lasts for good.

use super::regions::{BodyRegions, Reach};
use super::{At, Checker, is_within};
use crate::mir::*;
use std::cell::{Cell, OnceCell};
use urc_hir::Mutability;
use urc_span::{Diag, FxHashMap, FxHashSet, Span};
use urc_ty::TyKind;
use urc_ty::regions::Known;

struct Loan {
    at: At,
    mutable: bool,
    place: Place,
    /// Whether it's of the local itself, not of what a mutable reference in it leads to.
    own: bool,
    /// Whether a destructor gets at it, although it isn't of the local itself.
    destroyed: bool,
    /// Where it begins to count as mutable: when the method is called that it's the receiver
    /// for.
    activation: Option<At>,
}

/// What happens to a place that a borrow can be in the way of.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Access {
    Borrow(Mutability),
    Copy,
    Move,
    Assign,
}

/// The locals that hold borrows, and where they are read again.
struct Holders {
    number: Vec<Option<usize>>,
    /// The same locals once more, for being dropped with a borrow that has to be there.
    dropped: Vec<Option<usize>>,
    drops: Drops,
    /// Those of them that can have a value when each block begins.
    full: Vec<FxHashSet<Local>>,
    words: usize,
    /// For each block, those that are read after it before they get another value.
    after: Vec<Vec<u64>>,
    /// The same for before each thing that happens in a block.
    before: Vec<OnceCell<Vec<Vec<u64>>>>,
}

/// Where locals that have a value are dropped.
type Drops = FxHashSet<(usize, usize)>;

/// Where a borrow is still in use.
type Places = FxHashSet<(usize, usize)>;

/// The local a function returns.
const RETURNED: Local = Local(0);

/// The borrows that begin to count as mutable, by where.
type Activations = FxHashMap<(usize, usize), Vec<usize>>;

/// Where a local is read.
#[derive(Clone, Copy)]
enum Uses {
    None,
    Once(At),
    More,
}

/// Why something still has to be there.
#[derive(Clone, Copy)]
enum Later {
    Read(Span),
    Dropped(Span, Local),
}

/// What was found so far.
#[derive(Clone, Default)]
struct Found {
    /// By where it is, with the number of the loan.
    conflicts: Vec<((usize, usize), usize, Diag)>,
    ends: Vec<Diag>,
}

impl Found {
    fn count(&self) -> usize {
        self.conflicts.len() + self.ends.len()
    }
}

impl Checker<'_, '_> {
    pub(super) fn check_loans(&mut self, known: &Known) {
        let disturbed = self.disturbed();
        let takes_references = !self.c.is_coroutine
            && matches!(self.c.body.source, MirSource::Item(_))
            && self
                .c
                .body
                .args()
                .any(|local| !self.c.body.local_ty(local).is_scalar());
        if !takes_references && !self.has_loans(&disturbed) {
            return;
        }
        let regions = self.relate_regions(known);
        self.check_lifetimes(&regions);
        self.diags.extend(regions.escapes.iter().map(|&span| {
            Diag::error("borrowed data escapes outside of closure")
                .code("E0521")
                .span(
                    span,
                    "what the closure is called with escapes its body here",
                )
                .note("the reference is only valid in the closure body")
        }));
        let loans = self.find_loans(&regions, &disturbed);
        if loans.is_empty() {
            return;
        }
        let holders = self.find_holders(&loans);
        let mut activations = Activations::default();
        let mut reserved = FxHashSet::default();
        for (index, (loan, _)) in loans.iter().enumerate() {
            if let Some(at) = loan.activation {
                (activations.entry((at.block, at.index)).or_default()).push(index);
                reserved.insert((loan.at.block, loan.at.index));
            }
        }
        let mut found = Found::default();
        let is_function = matches!(self.c.body.source, MirSource::Item(_)) && self.returns();
        for (index, (loan, reach)) in loans.iter().enumerate() {
            let follow = |lasts, places: Option<&Places>, found: &mut Found| {
                self.follow(
                    &loans,
                    index,
                    lasts,
                    places,
                    &holders,
                    &activations,
                    &reserved,
                    found,
                );
            };
            // What is returned lasts for good, whether it is on this way or not.
            let returned = reach.returned && !reach.universal && is_function;
            let lasts = returned || reach.universal;
            let mut with = found.clone();
            follow(lasts, None, &mut with);
            // A nightly compiler looks at each way for itself.
            if with.count() != found.count() && (self.tcx.is_nightly)() {
                let places = self.places(&regions, loan.at, &holders);
                with = found.clone();
                follow(lasts, Some(&places), &mut with);
            }
            found = with;
        }
        let Found { conflicts, ends } = found;
        self.diags
            .extend(conflicts.into_iter().map(|(_, _, diag)| diag));
        self.diags.extend(ends);
    }

    /// The index of the last thing that runs in a block.
    pub(super) fn end(&self, block: usize) -> usize {
        let statements = self.flow[block].as_ref().unwrap().statements;
        let all = statements == self.c.body.blocks[block].stmts.len();
        match all {
            true => statements,
            false => statements.saturating_sub(1),
        }
    }

    // ---------------------------------------------------------------------------------------
    // Which borrows matter

    /// How often variables are used in a way a borrow of them can be in the way of: 1 if only
    /// by reading them, which only a mutable one is.
    fn disturbed(&self) -> Vec<u8> {
        let mut disturbed = vec![0u8; self.c.body.locals.len()];
        for &block in &self.order {
            for index in 0..=self.end(block) {
                self.accesses(At { block, index }, &mut |access, place| {
                    let count = &mut disturbed[place.local.index()];
                    *count = match access {
                        Access::Borrow(Mutability::Not) | Access::Copy => (*count).max(1),
                        _ => 2.max(*count + 1),
                    };
                    *count = (*count).min(3);
                });
            }
        }
        disturbed
    }

    /// Whether something could be wrong with a borrow.
    fn matters(&self, loan: &Loan, disturbed: &[u8]) -> bool {
        let of = loan.place.local;
        // A mutable borrow is itself one of what is counted.
        let least = if loan.mutable { 1 } else { 2 };
        loan.own || loan.destroyed || self.variable(of).is_some() && disturbed[of.index()] >= least
    }

    fn has_loans(&self, disturbed: &[u8]) -> bool {
        self.order.iter().any(|&block| {
            (0..=self.end(block)).any(|index| {
                let loan = self.loan(At { block, index });
                loan.is_some_and(|loan| self.matters(&loan, disturbed))
            })
        })
    }

    fn find_loans(&self, regions: &BodyRegions, disturbed: &[u8]) -> Vec<(Loan, Reach)> {
        let uses = self.uses();
        let loans = regions.loans.iter().filter_map(|&(at, region)| {
            let mut loan = self.loan(at)?;
            if !self.matters(&loan, disturbed) {
                return None;
            }
            // It's over as soon as it's made if it replaces what it's of.
            if self
                .written(at)
                .is_some_and(|to| is_within(&loan.place, to))
            {
                return None;
            }
            let from = (BasicBlock(at.block as u32), at.index);
            if loan.mutable && !self.c.facts.at_once.contains(&from) {
                loan.activation = self.activation(at, &uses);
            }
            Some((loan, regions.reach(region)))
        });
        loans.collect()
    }

    /// The borrow made at `at`, if it's of a local and not of what a shared reference or raw
    /// pointer leads to: that stays borrowed whatever happens to the local.
    fn loan(&self, at: At) -> Option<Loan> {
        let StatementKind::Assign(_, Rvalue::Ref(mutability, place)) = &self.statement(at)?.kind
        else {
            return None;
        };
        if self.c.facts.captured_enums.contains(&place.local) || self.is_frame(place.local) {
            return None;
        }
        // `&mut []` is there for good, like what a constant refers to.
        let empty = self.variable(place.local).is_none()
            && matches!(*self.c.body.local_ty(place.local).kind(),
                TyKind::Array(_, length) if length.try_to_usize() == Some(0));
        let mut own = !self.c.outside.contains(&place.local) && !empty;
        // What's borrowed for the value of a constant is there for good if it can be.
        own &= self.variable(place.local).is_some() || self.returns() || self.c.is_coroutine;
        let mut destroyed = false;
        for (i, element) in place.projection.iter().enumerate() {
            if *element != PlaceElem::Deref {
                destroyed |= own
                    && matches!(element, PlaceElem::Field(..))
                    && matches!(*self.part_ty(place, i).kind(),
                        TyKind::Adt(def, _) if self.tcx.has_drop_impl(def));
                continue;
            }
            match *self.part_ty(place, i).kind() {
                TyKind::Ref(_, Mutability::Mut) => own = false,
                TyKind::Adt(def, _) if self.tcx.adt_def(def).is_box => {}
                _ => return None,
            }
        }
        Some(Loan {
            at,
            mutable: *mutability == Mutability::Mut,
            place: place.clone(),
            own,
            destroyed: destroyed && !own,
            activation: None,
        })
    }

    /// Whether the body is of something that returns: what a constant refers to stays.
    fn returns(&self) -> bool {
        let closure = matches!(self.c.body.source, MirSource::Closure(..));
        !self.c.is_coroutine && (closure || self.hir.kind == urc_hir::BodyKind::Fn)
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

    // ---------------------------------------------------------------------------------------
    // Which holders are read again

    /// Goes back over what happens at `at`: which holders are read from there on.
    fn apply_live(&self, holders: &Holders, live: &mut [u64], at: At, drops: bool) {
        let mut put_in = |number: &[Option<usize>], local: Local, value: bool| {
            if let Some(holder) = number[local.index()] {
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
            put_in(&holders.number, *local, false);
            put_in(&holders.dropped, *local, false);
        }
        if let Some(place) = self.written(at)
            && place.is_local()
        {
            put_in(&holders.number, place.local, false);
            put_in(&holders.dropped, place.local, false);
        }
        if let Some(local) = self.dropped_at(&holders.drops, at)
            && drops
        {
            put_in(&holders.dropped, local, true);
        }
        self.reads(at, &mut |local| put_in(&holders.number, local, true));
    }

    /// The local that is dropped at `at`.
    fn dropped_at(&self, drops: &Drops, at: At) -> Option<Local> {
        if !drops.contains(&(at.block, at.index)) {
            return None;
        }
        match self.statement(at).map(|statement| &statement.kind) {
            Some(StatementKind::StorageDead(local)) => Some(*local),
            _ => match self.terminator(at).map(|terminator| &terminator.kind) {
                Some(TerminatorKind::Drop { place, .. }) => Some(place.local),
                _ => self.written(at).map(|place| place.local),
            },
        }
    }

    /// Where the locals in `holders` are dropped, if they can have a value there. One is taken to
    /// have it still if only parts of it were moved.
    fn find_drops(&self, holders: &FxHashSet<Local>) -> (Drops, Vec<FxHashSet<Local>>) {
        let mut drops = Drops::default();
        let mut before: Vec<FxHashSet<Local>> = vec![FxHashSet::default(); self.flow.len()];
        let Some(&start) = self.order.first().filter(|_| !holders.is_empty()) else {
            return (drops, before);
        };
        let args = self.c.body.args().filter(|local| holders.contains(local));
        before[start].extend(args);
        let mut changed = true;
        while changed {
            changed = false;
            for &block in &self.order {
                let mut full = before[block].clone();
                for at in (0..=self.end(block)).map(|index| At { block, index }) {
                    self.apply_drops(&|local| holders.contains(&local), &mut full, at, &mut drops);
                }
                for next in &self.flow[block].as_ref().unwrap().next {
                    for &local in &full {
                        changed |= before[next.index()].insert(local);
                    }
                }
            }
        }
        (drops, before)
    }

    /// Leaves only the locals in `full` of those that are dropped later.
    fn keep_full(&self, holders: &Holders, live: &mut [u64], full: &FxHashSet<Local>) {
        for (local, holder) in holders.dropped.iter().enumerate() {
            if let Some(holder) = holder
                && !full.contains(&Local(local as u32))
            {
                live[holder / 64] &= !(1u64 << (holder % 64));
            }
        }
    }

    fn apply_drops(
        &self,
        is_holder: &dyn Fn(Local) -> bool,
        full: &mut FxHashSet<Local>,
        at: At,
        drops: &mut Drops,
    ) {
        let mut moved = |operand: &Operand| {
            if let Operand::Move(place) = operand
                && place.is_local()
            {
                full.remove(&place.local);
            }
        };
        match (self.statement(at), self.terminator(at)) {
            (Some(statement), _) => {
                if let StatementKind::Assign(_, value) = &statement.kind {
                    crate::mono::for_each_operand(value, &mut moved);
                }
            }
            (_, Some(terminator)) => {
                if let TerminatorKind::Call { func, args, .. } = &terminator.kind {
                    std::iter::once(func).chain(args).for_each(moved);
                }
            }
            _ => {}
        }
        // What an `.await` makes is dropped right after it.
        if let Some(TerminatorKind::Drop { place, .. }) =
            self.terminator(at).map(|terminator| &terminator.kind)
            && place.is_local()
            && full.remove(&place.local)
        {
            drops.insert((at.block, at.index));
        }
        match self.statement(at).map(|statement| &statement.kind) {
            Some(StatementKind::StorageDead(local)) => {
                if full.remove(local) {
                    drops.insert((at.block, at.index));
                }
            }
            Some(StatementKind::StorageLive(local)) => {
                full.remove(local);
            }
            _ => {}
        }
        if let Some(place) = self.written(at)
            && place.is_local()
            && is_holder(place.local)
            && !full.insert(place.local)
        {
            drops.insert((at.block, at.index));
        }
    }

    /// The locals whose value is read at `at`.
    fn reads(&self, at: At, f: &mut dyn FnMut(Local)) {
        let place = (BasicBlock(at.block as u32), at.index);
        if let Some(&local) = self.c.facts.declared.get(&place) {
            f(local);
        }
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
            (
                _,
                Some(Terminator {
                    kind: TerminatorKind::Return,
                    ..
                }),
            ) if !self.c.is_coroutine => {
                f(RETURNED);
            }
            // Dropping isn't reading.
            (_, Some(terminator)) if !matches!(terminator.kind, TerminatorKind::Drop { .. }) => {
                crate::visit::terminator_places(&terminator.kind, &mut read);
            }
            _ => {}
        }
    }

    fn find_holders(&self, loans: &[(Loan, Reach)]) -> Holders {
        let mut count = 0usize;
        let mut number = |locals: &mut dyn Iterator<Item = Local>| {
            let mut number = vec![None; self.c.body.locals.len()];
            for local in locals {
                if number[local.index()].is_none() {
                    number[local.index()] = Some(count);
                    count += 1;
                }
            }
            number
        };
        let reaches = || loans.iter().map(|(_, reach)| reach);
        let dropped: FxHashSet<Local> = reaches().flat_map(|r| r.dropped.clone()).collect();
        let (drops, full) = self.find_drops(&dropped);
        let number_of_dropped = match drops.is_empty() {
            true => vec![None; self.c.body.locals.len()],
            false => number(&mut dropped.into_iter()),
        };
        let number = number(&mut reaches().flat_map(|reach| reach.locals.iter().copied()));
        let words = count.div_ceil(64);
        let mut holders = Holders {
            number,
            dropped: number_of_dropped,
            drops,
            full,
            words,
            after: vec![vec![0u64; words]; self.flow.len()],
            before: self.flow.iter().map(|_| OnceCell::new()).collect(),
        };
        let mut full_after = vec![FxHashSet::default(); self.flow.len()];
        if !holders.drops.is_empty() {
            for &block in &self.order {
                full_after[block] = self.full_at(&holders, block).pop().unwrap();
            }
        }
        let mut before = holders.after.clone();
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
                if !holders.drops.is_empty() {
                    self.keep_full(&holders, &mut live, &full_after[block]);
                }
                holders.after[block].clone_from(&live);
                for index in (0..=self.end(block)).rev() {
                    self.apply_live(&holders, &mut live, At { block, index }, true);
                }
                if before[block] != live {
                    before[block] = live;
                    changed = true;
                }
            }
        }
        holders
    }

    /// Those that can have a value before each thing that happens in a block, and after all.
    fn full_at(&self, holders: &Holders, block: usize) -> Vec<FxHashSet<Local>> {
        let mut full = holders.full[block].clone();
        let mut out = vec![full.clone()];
        let is_holder = |local: Local| holders.dropped[local.index()].is_some();
        for index in 0..=self.end(block) {
            let at = At { block, index };
            self.apply_drops(&is_holder, &mut full, at, &mut Drops::default());
            out.push(full.clone());
        }
        out
    }

    /// Which holders are read at `at` or later.
    fn live_before<'s>(&self, holders: &'s Holders, at: At) -> &'s [u64] {
        let block = holders.before[at.block].get_or_init(|| {
            let mut live = holders.after[at.block].clone();
            let mut all: Vec<Vec<u64>> = (0..=self.end(at.block))
                .rev()
                .map(|index| {
                    self.apply_live(holders, &mut live, At { index, ..at }, true);
                    live.clone()
                })
                .collect();
            all.reverse();
            if !holders.drops.is_empty() {
                let full = self.full_at(holders, at.block);
                for (live, full) in all.iter_mut().zip(&full) {
                    self.keep_full(holders, live, full);
                }
            }
            all
        });
        &block[at.index]
    }

    /// Which holders are read after `at`.
    fn live_after<'s>(&self, holders: &'s Holders, at: At) -> &'s [u64] {
        let index = at.index + 1;
        match index <= self.end(at.block) {
            true => self.live_before(holders, At { index, ..at }),
            false => &holders.after[at.block],
        }
    }

    /// The expression that `at` is the last of.
    pub(super) fn whole_span(&self, at: At) -> Span {
        if at.block == At::WRITTEN {
            return self.c.facts.types[at.index].1.span;
        }
        let block = BasicBlock(at.block as u32);
        let called = (self.c.facts.calls.get(&block)).filter(|_| self.terminator(at).is_some());
        let mut span = called.copied().unwrap_or(self.span_at(at));
        // The value of a block is that of its last expression.
        let tail = |span: Span| {
            self.hir.exprs.iter().find_map(|e| match &e.kind {
                urc_hir::ExprKind::Block(block, _) if e.span == span => block.tail,
                _ => None,
            })
        };
        while let Some(tail) = tail(span).map(|tail| self.hir.expr(tail).span)
            && tail != span
        {
            span = tail;
        }
        span
    }

    /// Whether one of the holders in `mask` is read after `at`, or is what a call there is given.
    fn holds_on(&self, holders: &Holders, mask: &[u64], at: At) -> bool {
        let live = self.live_after(holders, at);
        if live.iter().zip(mask).any(|(a, b)| a & b != 0) {
            return true;
        }
        let Some(TerminatorKind::Call { args, .. }) = self.terminator(at).map(|t| &t.kind) else {
            return false;
        };
        args.iter().filter_map(|arg| arg.place()).any(|read| {
            let holder = holders.number[read.local.index()];
            holder.is_some_and(|holder| mask[holder / 64] & (1 << (holder % 64)) != 0)
        })
    }

    /// Where the borrow made at `at` is in use, looking at each way for itself.
    fn places(&self, regions: &BodyRegions, at: At, holders: &Holders) -> Places {
        let Some(&(_, region)) = regions.loans.iter().find(|(other, _)| *other == at) else {
            return Places::default();
        };
        let next = |at: At| -> Vec<At> {
            if at.index < self.end(at.block) {
                let index = at.index + 1;
                return vec![At { index, ..at }];
            }
            let next = self.flow[at.block].as_ref().unwrap().next.iter();
            next.map(|block| At {
                block: block.index(),
                index: 0,
            })
            .collect()
        };
        let before = |at: At| -> Vec<At> {
            if at.index > 0 {
                let index = at.index - 1;
                return vec![At { index, ..at }];
            }
            let leads_here = |block: &usize| {
                let next = &self.flow[*block].as_ref().unwrap().next;
                next.iter().any(|next| next.index() == at.block)
            };
            let from = self.order.iter().copied().filter(leads_here);
            from.map(|block| At {
                block,
                index: self.end(block),
            })
            .collect()
        };
        let is_live = |local: Local, dropped: bool, at: At| {
            let live = self.live_before(holders, at);
            let has = |holder: Option<usize>| {
                holder.is_some_and(|holder| live[holder / 64] & (1 << (holder % 64)) != 0)
            };
            has(holders.number[local.index()]) || dropped && has(holders.dropped[local.index()])
        };
        regions.places(at, region, &next, &before, &is_live)
    }

    /// Looks at all that happens while a borrow is in use.
    fn follow(
        &self,
        loans: &[(Loan, Reach)],
        index: usize,
        lasts: bool,
        places: Option<&Places>,
        holders: &Holders,
        activations: &Activations,
        reserved: &FxHashSet<(usize, usize)>,
        found: &mut Found,
    ) {
        let (loan, reach) = &loans[index];
        let mut mask = vec![0u64; holders.words];
        let read = (reach.locals.iter()).filter_map(|local| holders.number[local.index()]);
        let dropped = (reach.dropped.iter()).filter_map(|local| holders.dropped[local.index()]);
        for holder in read.chain(dropped) {
            mask[holder / 64] |= 1 << (holder % 64);
        }
        let starts = loan.activation.is_none();
        let mut seen = vec![[false; 2]; self.flow.len()];
        let mut stack = vec![(loan.at.block, loan.at.index + 1, starts)];
        let mut ended = false;
        // Where the function can be left by a panic, or doesn't get any further.
        let mut left = None;
        while let Some((block, start, active)) = stack.pop() {
            let active = Cell::new(active);
            let mut goes_on = true;
            for at in (start..=self.end(block)).map(|index| At { block, index }) {
                let live = self.live_before(holders, at);
                if !lasts && live.iter().zip(&mask).all(|(a, b)| a & b == 0)
                    || places.is_some_and(|places| !places.contains(&(block, at.index)))
                {
                    goes_on = false;
                    break;
                }
                let mut check = |access, reserved, made: At, place: &Place| {
                    if !lasts && !self.holds_on(holders, &mask, at) {
                        return;
                    }
                    let reads = reserved
                        || matches!(access, Access::Copy | Access::Borrow(Mutability::Not));
                    if reads && !(loan.mutable && active.get())
                        || !self.conflicts(loan, access, place)
                    {
                        return;
                    }
                    // A pattern's variables are bound once for the guard and again for the arm.
                    if loan.at != made && self.span_at(loan.at) == self.span_at(made) {
                        return;
                    }
                    let key = (made.block, made.index);
                    let known = found.conflicts.iter().position(|(other, ..)| *other == key);
                    if known.is_some_and(|known| found.conflicts[known].1 <= index) {
                        return;
                    }
                    let later = self.next_read(at, reach, &holders.drops);
                    if let Some(diag) = self.conflict(loan, made, access, place, later) {
                        // Each pattern looks at what's matched, which is wrong only once.
                        let span = diag.primary_span();
                        let mut others = found.conflicts.iter();
                        if self.looks_at_variant(made)
                            && others.any(|(_, _, other)| other.primary_span() == span)
                        {
                            return;
                        }
                        match known {
                            Some(known) => found.conflicts[known] = (key, index, diag),
                            None => found.conflicts.push((key, index, diag)),
                        }
                    }
                };
                self.accesses(at, &mut |access, place| {
                    // Until it's used, it's in the way of nothing that reads.
                    let reserved = access == Access::Borrow(Mutability::Mut)
                        && reserved.contains(&(block, at.index));
                    check(access, reserved, at, place);
                });
                // A call reads its other arguments before.
                active.set(active.get() || loan.activation == Some(at));
                for &other in activations.get(&(block, at.index)).into_iter().flatten() {
                    let (other_loan, _) = &loans[other];
                    if other != index && self.variable(other_loan.place.local).is_some() {
                        let mutable = Access::Borrow(Mutability::Mut);
                        check(mutable, false, other_loan.at, &other_loan.place);
                    }
                }
                let gone = match self.statement(at).map(|statement| &statement.kind) {
                    Some(StatementKind::StorageDead(local) | StatementKind::StorageLive(local)) => {
                        *local == loan.place.local
                    }
                    _ => false,
                };
                let dead = match (self.statement(at), self.terminator(at)) {
                    (Some(statement), _) => {
                        gone && matches!(statement.kind, StatementKind::StorageDead(_))
                    }
                    // The arguments go with the function.
                    (_, terminator) => {
                        terminator.is_some_and(|t| matches!(t.kind, TerminatorKind::Return))
                    }
                };
                if dead && loan.own && !ended {
                    let diag = self.ends(loan, reach, at, &holders.drops);
                    ended = diag.is_some();
                    found.ends.extend(diag);
                }
                if dead && loan.destroyed && !ended {
                    ended = true;
                    let later = self.next_read(at, reach, &holders.drops);
                    found.ends.push(self.destroyed(loan, at, later));
                }
                if self.terminator(at).is_some_and(|t| t.kind.may_unwind()) {
                    left = left.or(Some(at));
                }
                let replaced = self
                    .written(at)
                    .is_some_and(|to| is_within(&loan.place, to));
                // Between the old value of a variable and the new one there is none.
                let between = || {
                    let mut live = self.live_after(holders, at).to_vec();
                    self.apply_live(holders, &mut live, at, false);
                    live.iter().zip(&mask).all(|(a, b)| a & b == 0)
                };
                let is_replacing =
                    self.written(at).is_some() && self.dropped_at(&holders.drops, at).is_some();
                if gone || replaced || at == loan.at || !lasts && is_replacing && between() {
                    goes_on = false;
                    break;
                }
            }
            if !goes_on {
                continue;
            }
            for next in &self.flow[block].as_ref().unwrap().next {
                if !std::mem::replace(&mut seen[next.index()][usize::from(active.get())], true) {
                    stack.push((next.index(), 0, active.get()));
                } else {
                    let index = self.end(block);
                    left = left.or(Some(At { block, index }));
                }
            }
        }
        if let Some(at) = left
            && reach.universal
            && loan.own
            && !ended
        {
            found
                .ends
                .extend(self.outlived(loan, reach, at, &holders.drops));
        }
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
                match value {
                    Rvalue::Ref(mutability, place) | Rvalue::RawPtr(mutability, place) => {
                        f(Access::Borrow(*mutability), place);
                    }
                    // There's nothing to look at if there's a single variant.
                    Rvalue::Discriminant(place)
                        if matches!(*self.place_ty(place).kind(),
                            TyKind::Adt(def, _) if self.tcx.adt_def(def).variants.len() > 1) =>
                    {
                        f(Access::Copy, place);
                    }
                    _ => {}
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

    /// The error for a borrow that is still in use when what it's of goes away at `at`.
    fn ends(&self, loan: &Loan, reach: &Reach, at: At, drops: &Drops) -> Option<Diag> {
        if reach.locals.contains(&RETURNED)
            && self.returns()
            && (!reach.hidden || self.is_capture(loan.at))
            && let Some(got) = self.returned_at(loan, reach)
        {
            return Some(self.returned(loan, got));
        }
        self.outlived(loan, reach, at, drops)
    }

    /// Where a borrow gets into what the function returns.
    fn returned_at(&self, loan: &Loan, reach: &Reach) -> Option<At> {
        let mut seen = vec![false; self.flow.len()];
        let mut queue = std::collections::VecDeque::from([(loan.at.block, loan.at.index)]);
        while let Some((block, start)) = queue.pop_front() {
            for at in (start..=self.end(block)).map(|index| At { block, index }) {
                if self.written(at).is_none_or(|to| to.local != RETURNED) {
                    continue;
                }
                let mut from_it = at == loan.at;
                self.reads(at, &mut |local| from_it |= reach.locals.contains(&local));
                if from_it {
                    return Some(at);
                }
            }
            for next in &self.flow[block].as_ref()?.next {
                if !std::mem::replace(&mut seen[next.index()], true) {
                    queue.push_back((next.index(), 0));
                }
            }
        }
        None
    }

    /// The expression a temporary has the value of.
    fn maker_span(&self, local: Local) -> Option<Span> {
        let all = self
            .order
            .iter()
            .flat_map(|&block| (0..=self.end(block)).map(move |index| At { block, index }));
        let mut made = all.filter(|&at| self.written(at).is_some_and(|p| p.local == local));
        Some(self.span_at(made.next()?))
    }

    /// Where the value that's made at `at` comes from, through temporaries.
    fn origin(&self, mut at: At) -> At {
        for _ in 0..16 {
            let from = match self.passed(at) {
                Some((_, Some(Rvalue::Use(Operand::Copy(place) | Operand::Move(place)))))
                    if place.is_local() =>
                {
                    place.local
                }
                Some((_, Some(Rvalue::Ref(_, place))))
                    if place.projection.as_slice() == [PlaceElem::Deref] =>
                {
                    place.local
                }
                _ => break,
            };
            if self.variable(from).is_some() {
                break;
            }
            let mut written = self.order.iter().flat_map(|&block| {
                (0..=self.end(block))
                    .map(move |index| At { block, index })
                    .filter(|&at| self.written(at).is_some_and(|place| place.local == from))
            });
            match (written.next(), written.next()) {
                (Some(only), None) => at = only,
                _ => break,
            }
        }
        at
    }

    /// The error for a closure that borrows `name` and gets out of the function.
    fn escapes(&self, name: &str, closure: Span, borrow: Span) -> Diag {
        Diag::error(format!(
            "closure may outlive the current function, but it borrows `{name}`, which is owned \
             by the current function"
        ))
        .code("E0373")
        .span(closure, format!("may outlive borrowed value `{name}`"))
        .label(borrow, format!("`{name}` is borrowed here"))
    }

    /// The error for returning a borrow of something that's gone with the function.
    fn returned(&self, loan: &Loan, at: At) -> Diag {
        let span = self.whole_span(self.origin(at));
        let borrow = self.span_at(loan.at);
        let of = loan.place.local;
        let name = self.describe(&loan.place);
        if self.is_capture(loan.at)
            && let Some(name) = &name
        {
            return self.escapes(name, borrow, self.capture_span(loan.at, &loan.place));
        }
        let what = match name {
            None => "temporary value".to_string(),
            Some(name) if !loan.place.is_local() => format!("local data `{name}`"),
            Some(name) if (1..=self.c.body.arg_count).contains(&of.index()) => {
                format!("function parameter `{name}`")
            }
            Some(name) => format!("local variable `{name}`"),
        };
        if borrow == span {
            return Diag::error(format!("cannot return reference to {what}"))
                .code("E0515")
                .span(
                    span,
                    "returns a reference to data owned by the current function",
                );
        }
        let made = match self.variable(of) {
            Some(variable) => format!("`{}` is borrowed here", variable.name.name.as_str()),
            None => "temporary value created here".to_string(),
        };
        Diag::error(format!("cannot return value referencing {what}"))
            .code("E0515")
            .span(
                span,
                "returns a value referencing data owned by the current function",
            )
            .label(borrow, made)
    }

    /// The error for a borrow that's read after what it's of is gone.
    fn outlived(&self, loan: &Loan, reach: &Reach, at: At, drops: &Drops) -> Option<Diag> {
        let mut borrow = self.span_at(loan.at);
        let later = self.next_read(at, reach, drops);
        if later.is_none() && !reach.universal {
            return None;
        }
        if later.is_none()
            && self.is_capture(loan.at)
            && let Some(name) = self.describe(&loan.place)
        {
            let used = self.capture_span(loan.at, &loan.place);
            return Some(self.escapes(&name, borrow, used));
        }
        if self.is_capture(loan.at) {
            borrow = self.capture_span(loan.at, &loan.place);
        }
        if self.variable(loan.place.local).is_none() {
            borrow = self.maker_span(loan.place.local).unwrap_or(borrow);
        }
        let diag = match self.describe(&loan.place) {
            Some(name) => Diag::error(format!("`{name}` does not live long enough"))
                .code("E0597")
                .span(borrow, "borrowed value does not live long enough")
                .label(
                    self.end_span(at),
                    format!("`{name}` dropped here while still borrowed"),
                ),
            None => Diag::error("temporary value dropped while borrowed")
                .code("E0716")
                .span(
                    borrow,
                    "creates a temporary value which is freed while still in use",
                )
                .label(
                    self.end_span(at),
                    "temporary value is freed at the end of this statement",
                ),
        };
        Some(self.label_later(diag, later))
    }

    /// The error for a borrow of what a destructor that runs at `at` gets at.
    fn destroyed(&self, loan: &Loan, at: At, later: Option<Later>) -> Diag {
        let name = self.describe(&Place::local(loan.place.local));
        let what = name.map_or("a temporary value".to_string(), |name| format!("`{name}`"));
        let diag = Diag::error("borrow may still be in use when destructor runs")
            .code("E0713")
            .span(self.span_at(loan.at), "borrowed here")
            .label(
                self.end_span(at),
                format!("here, drop of {what} needs exclusive access to what is borrowed"),
            );
        self.label_later(diag, later)
    }

    fn label_later(&self, diag: Diag, later: Option<Later>) -> Diag {
        match later {
            Some(Later::Read(later)) => diag.label(later, "borrow later used here"),
            Some(Later::Dropped(later, local)) => {
                let what = match self.variable(local) {
                    Some(variable) => format!("`{}`", variable.name.name.as_str()),
                    None => "a temporary value".to_string(),
                };
                diag.label(
                    later,
                    format!("the borrow might be used here, when {what} is dropped"),
                )
            }
            None => diag.note("the borrow has to last for longer than the function runs"),
        }
    }

    /// Where the mutable reference made at `at` is used, if it's for a temporary with a single
    /// use.
    fn activation(&self, at: At, uses: &[Uses]) -> Option<At> {
        let made = self.written(at)?;
        if !made.is_local() || self.variable(made.local).is_some() {
            return None;
        }
        match uses[made.local.index()] {
            Uses::Once(at) => Some(at),
            _ => None,
        }
    }

    fn uses(&self) -> Vec<Uses> {
        let mut uses = vec![Uses::None; self.c.body.locals.len()];
        for &block in &self.order {
            for at in (0..=self.end(block)).map(|index| At { block, index }) {
                self.reads(at, &mut |local| {
                    let uses = &mut uses[local.index()];
                    *uses = match *uses {
                        Uses::None => Uses::Once(at),
                        Uses::Once(before) if before == at => Uses::Once(at),
                        _ => Uses::More,
                    };
                });
            }
        }
        uses
    }

    /// Whether an access is to something that is borrowed.
    fn conflicts(&self, loan: &Loan, access: Access, place: &Place) -> bool {
        if loan.place.local != place.local {
            return false;
        }
        let same = (loan.place.projection.iter())
            .zip(&place.projection)
            .enumerate()
            .all(|(i, (a, b))| match (a, b) {
                (PlaceElem::Field(a, _), PlaceElem::Field(b, _)) => a == b,
                (PlaceElem::Deref, _) | (_, PlaceElem::Deref) => a == b,
                (PlaceElem::Downcast(_), _) | (_, PlaceElem::Downcast(_)) => a == b,
                (a, b) => {
                    let length = match *self.part_ty(place, i).kind() {
                        TyKind::Array(_, length) => length.try_to_usize(),
                        _ => None,
                    };
                    may_be_same(a, b, length)
                }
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
        later: Option<Later>,
    ) -> Option<Diag> {
        let name = self.describe(place)?;
        let borrowed = self.describe(&loan.place)?;
        let first = self.span_at(loan.at);
        let kind = if loan.mutable { "mutable" } else { "immutable" };
        let diag = |code, message: String| Diag::error(message).code(code);
        let diag = match access {
            Access::Borrow(Mutability::Mut) if loan.mutable => diag(
                "E0499",
                format!("cannot borrow `{name}` as mutable more than once at a time"),
            )
            .span(self.span_at(at), "second mutable borrow occurs here")
            .label(first, "first mutable borrow occurs here"),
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
            }
            Access::Copy => diag(
                "E0503",
                format!("cannot use `{name}` because it was mutably borrowed"),
            )
            .span(
                self.operand_span(at, place.local),
                format!("use of borrowed `{borrowed}`"),
            )
            .label(first, format!("`{borrowed}` is borrowed here")),
            Access::Move => diag(
                "E0505",
                format!("cannot move out of `{name}` because it is borrowed"),
            )
            .span(
                self.operand_span(at, place.local),
                format!("move out of `{name}` occurs here"),
            )
            .label(first, format!("borrow of `{borrowed}` occurs here")),
            Access::Assign => diag(
                "E0506",
                format!("cannot assign to `{name}` because it is borrowed"),
            )
            .span(
                self.assignment_span(at),
                format!("`{name}` is assigned to here but it was already borrowed"),
            )
            .label(first, format!("`{borrowed}` is borrowed here")),
        };
        Some(self.label_later(diag, later))
    }

    /// Where one of the locals a borrow gets to is read or dropped next from `from` on.
    fn next_read(&self, from: At, reach: &Reach, drops: &Drops) -> Option<Later> {
        let mut seen = vec![false; self.flow.len()];
        let mut queue = std::collections::VecDeque::from([(from.block, from.index)]);
        while let Some((block, start)) = queue.pop_front() {
            let read = (start..=self.end(block)).find_map(|index| {
                let mut read = None;
                self.reads(At { block, index }, &mut |local| {
                    if read.is_none() && reach.locals.contains(&local) {
                        let span = self.operand_span(At { block, index }, local);
                        read = Some(Later::Read(span));
                    }
                });
                read.or_else(|| {
                    let at = At { block, index };
                    let local = self.dropped_at(drops, at)?;
                    let dropped = reach.dropped.contains(&local);
                    dropped.then(|| Later::Dropped(self.end_span(at), local))
                })
            });
            if read.is_some() {
                return read;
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

/// Whether two elements or parts of an array, of this length, or a slice may have something in
/// common.
fn may_be_same(a: &PlaceElem, b: &PlaceElem, length: Option<u64>) -> bool {
    use PlaceElem::{ConstantIndex, Subslice};
    let (a, b) = match (a, b) {
        (ConstantIndex { .. }, Subslice { .. }) => (b, a),
        _ => (a, b),
    };
    match (a.clone(), b.clone()) {
        (
            ConstantIndex {
                offset: a,
                min_length: a_length,
                from_end: a_end,
            },
            ConstantIndex {
                offset: b,
                min_length: b_length,
                from_end: b_end,
            },
        ) => {
            if a_end == b_end {
                return a == b;
            }
            // `a` of them come before the one, `length - b` before the other.
            let (from_end, from_start) = if a_end { (a, b) } else { (b, a) };
            from_start >= a_length.max(b_length) - from_end
        }
        (
            Subslice {
                from,
                to,
                from_end: true,
            },
            ConstantIndex {
                offset, from_end, ..
            },
        ) => match from_end {
            true => offset > to,
            false => offset >= from,
        },
        (
            Subslice {
                from,
                to,
                from_end: false,
            },
            ConstantIndex {
                offset,
                from_end: false,
                ..
            },
        ) => offset >= from && length.is_none_or(|length| offset < length - to),
        // Ranges of an array.
        (
            Subslice {
                from: a,
                to: a_end,
                from_end: false,
            },
            Subslice {
                from: b,
                to: b_end,
                from_end: false,
            },
        ) => length.is_none_or(|length| a.max(b) + a_end.max(b_end) < length),
        _ => true,
    }
}
