//! Which variables, or parts of them, may have no value where they're used.
//!
//! A forward dataflow over the parts of variables that are moved somewhere, or that are
//! declared without a value. A bit per part says that it may be without one. The immutable
//! variables that are assigned to have a bit that says they may have been before.

use super::{At, Checker};
use crate::mir::*;
use urc_span::{Diag, FxHashSet, Span};
use urc_ty::{Ty, TyKind};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    /// Of a box.
    Deref,
    Field(u32),
    Element(u64),
    Variant(u32),
}

struct Part {
    parent: Option<usize>,
    step: Option<Step>,
    children: Vec<usize>,
    place: Place,
}

/// The parts of variables that something moves, and the variables declared without a value.
#[derive(Default)]
struct Parts {
    parts: Vec<Part>,
    /// The part each local is as a whole.
    roots: Vec<Option<usize>>,
    /// Those that are unions: what goes for one field goes for all.
    unions: FxHashSet<usize>,
    /// The bit of each immutable variable that is assigned to.
    assigned: Vec<Option<usize>>,
    bits: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Read {
    Copy,
    Borrow,
    /// Its variant or length.
    Inspect,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Event {
    /// `whole`: the part itself is read, not just something in it that is no part.
    Read {
        part: usize,
        whole: bool,
        how: Read,
    },
    Move {
        part: usize,
    },
    /// It has a value again.
    Write {
        part: usize,
    },
    /// Something in it is assigned to.
    WriteInside {
        part: usize,
    },
    /// `let x;`
    Declare {
        part: usize,
    },
    /// An immutable variable has a value. `again`: the program assigns it.
    Assign {
        bit: usize,
        local: Local,
        again: bool,
    },
    /// The variable is gone.
    Forget {
        bit: usize,
    },
}

type State = Vec<u64>;

fn get(state: &State, bit: usize) -> bool {
    state[bit / 64] & (1 << (bit % 64)) != 0
}

fn put(state: &mut State, bit: usize, value: bool) {
    let mask = 1 << (bit % 64);
    match value {
        true => state[bit / 64] |= mask,
        false => state[bit / 64] &= !mask,
    }
}

impl Parts {
    /// The innermost part a place is in, and whether it's that part itself.
    fn find(&self, place: &Place) -> Option<(usize, bool)> {
        let mut at = self.roots[place.local.index()]?;
        for (i, element) in place.projection.iter().enumerate() {
            let Some(step) = step(element) else {
                return Some((at, false));
            };
            if self.unions.contains(&at) {
                return Some((at, i + 1 == place.projection.len()));
            }
            let children = &self.parts[at].children;
            match children.iter().find(|&&c| self.parts[c].step == Some(step)) {
                Some(&child) => at = child,
                None => return Some((at, false)),
            }
        }
        Some((at, true))
    }

    /// Returns the part.
    fn add(&mut self, place: &Place) -> usize {
        let root = *self.roots[place.local.index()].get_or_insert(self.parts.len());
        if root == self.parts.len() {
            self.parts.push(Part {
                parent: None,
                step: None,
                children: Vec::new(),
                place: Place::local(place.local),
            });
        }
        let mut at = root;
        for (i, element) in place.projection.iter().enumerate() {
            let Some(step) = step(element) else {
                return at;
            };
            let known = self.parts[at].children.iter().copied();
            let known = known
                .into_iter()
                .find(|&child| self.parts[child].step == Some(step));
            at = known.unwrap_or_else(|| {
                let new = self.parts.len();
                self.parts.push(Part {
                    parent: Some(at),
                    step: Some(step),
                    children: Vec::new(),
                    place: Place {
                        local: place.local,
                        projection: place.projection[..=i].to_vec(),
                    },
                });
                self.parts[at].children.push(new);
                new
            });
        }
        at
    }

    /// Sets the bits of a part and everything in it.
    fn set(&self, state: &mut State, part: usize, moved: bool) {
        put(state, part, moved);
        for &child in &self.parts[part].children {
            self.set(state, child, moved);
        }
    }

    /// Something in a part that may be without a value, or the part itself.
    fn missing(&self, state: &State, part: usize, whole: bool) -> Option<usize> {
        if get(state, part) {
            return Some(part);
        }
        let mut children = self.parts[part].children.iter().filter(|_| whole);
        children.find_map(|&child| self.missing(state, child, true))
    }

    fn contains(&self, outer: usize, mut inner: usize) -> bool {
        loop {
            if inner == outer {
                return true;
            }
            match self.parts[inner].parent {
                Some(parent) => inner = parent,
                None => return false,
            }
        }
    }

    fn apply(&self, state: &mut State, event: Event) {
        match event {
            Event::Move { part } | Event::Declare { part } => self.set(state, part, true),
            Event::Write { part } => self.set(state, part, false),
            Event::Assign { bit, .. } => put(state, bit, true),
            Event::Forget { bit } => put(state, bit, false),
            Event::Read { .. } | Event::WriteInside { .. } => {}
        }
    }
}

fn step(element: &PlaceElem) -> Option<Step> {
    match *element {
        PlaceElem::Deref => Some(Step::Deref),
        PlaceElem::Field(index, _) => Some(Step::Field(index)),
        PlaceElem::ConstantIndex {
            offset,
            from_end: false,
            ..
        } => Some(Step::Element(offset)),
        PlaceElem::Downcast(variant) => Some(Step::Variant(variant)),
        _ => None,
    }
}

/// What happens in each block that can be reached, by its index: where, and what.
type Events = Vec<Vec<(usize, Event)>>;

impl Checker<'_, '_> {
    pub(super) fn check_moves(&mut self) {
        let parts = self.find_parts();
        if parts.bits == 0 {
            return;
        }
        let mut events: Events = self.flow.iter().map(|_| Vec::new()).collect();
        for &block in &self.order {
            events[block] = self.events(&parts, block);
        }
        let states = self.solve(&parts, &events);
        self.report(&parts, &events, states);
    }

    fn find_parts(&self) -> Parts {
        let locals = self.c.body.locals.len();
        let mut parts = Parts {
            roots: vec![None; locals],
            assigned: vec![None; locals],
            ..Parts::default()
        };
        let mut moved = |operand: &Operand| {
            if let Operand::Move(place) = operand
                && self.variable(place.local).is_some()
                && !self.c.facts.captured_enums.contains(&place.local)
            {
                if self.is_own(place) {
                    parts.add(place);
                } else if let Some(union) = self.union_with(place)
                    && self.is_own(&union)
                {
                    let part = parts.add(&union);
                    parts.unions.insert(part);
                }
            }
        };
        let mut declared = Vec::new();
        for &block in &self.order {
            let data = &self.c.body.blocks[block];
            for statement in &data.stmts[..self.flow[block].as_ref().unwrap().statements] {
                match &statement.kind {
                    StatementKind::Assign(_, value) => {
                        crate::mono::for_each_operand(value, &mut moved);
                    }
                    StatementKind::StorageLive(local) => declared.push(*local),
                    _ => {}
                }
            }
            match data.terminator.as_ref().map(|terminator| &terminator.kind) {
                Some(TerminatorKind::Call { func, args, .. }) => {
                    moved(func);
                    args.iter().for_each(&mut moved);
                }
                Some(TerminatorKind::InlineAsm { operands, .. }) => {
                    (operands.iter().filter_map(AsmOperand::value)).for_each(&mut moved);
                }
                _ => {}
            }
        }
        for local in declared {
            parts.add(&Place::local(local));
        }
        parts.bits = parts.parts.len();
        for &(block, index) in self.c.facts.assigns.keys() {
            let StatementKind::Assign(place, _) =
                &self.c.body.blocks[block.index()].stmts[index].kind
            else {
                continue;
            };
            let immutable = self.variable(place.local).is_some_and(|v| !v.mutable);
            let own = !self.c.outside.contains(&place.local);
            let bit = &mut parts.assigned[place.local.index()];
            if place.is_local() && immutable && own && bit.is_none() {
                *bit = Some(parts.bits);
                parts.bits += 1;
            }
        }
        parts
    }

    /// The union that a place is a field of.
    fn union_with(&self, place: &Place) -> Option<Place> {
        let (_, before) = place.projection.split_last()?;
        let count = before.len();
        let is_union = matches!(*self.part_ty(place, count).kind(),
            TyKind::Adt(def, _) if self.tcx.adt_def(def).is_union());
        is_union.then(|| Place {
            local: place.local,
            projection: before.to_vec(),
        })
    }

    /// Whether moving out of a place leaves its variable without a part of its value.
    fn is_own(&self, place: &Place) -> bool {
        let mut ty = self.c.body.local_ty(place.local);
        for element in &place.projection {
            let own = match (element, *ty.kind()) {
                (PlaceElem::Deref, TyKind::Adt(def, _)) => self.tcx.adt_def(def).is_box,
                (PlaceElem::Deref, _) => false,
                (PlaceElem::Field(..), TyKind::Adt(def, _)) => !self.tcx.adt_def(def).is_union(),
                (_, TyKind::Error) => false,
                (element, _) => step(element).is_some(),
            };
            if !own {
                return false;
            }
            ty = crate::mono::projection_ty(self.tcx, ty, element);
        }
        true
    }

    // ---------------------------------------------------------------------------------------
    // Events

    fn events(&self, parts: &Parts, block: usize) -> Vec<(usize, Event)> {
        let mut out = Vec::new();
        let data = &self.c.body.blocks[block];
        let statements = self.flow[block].as_ref().unwrap().statements;
        for (index, statement) in data.stmts[..statements].iter().enumerate() {
            let mut add = |event| out.push((index, event));
            match &statement.kind {
                StatementKind::Assign(place, value) => {
                    self.value_events(parts, At { block, index }, value, &mut add);
                    let again = parts.assigned[place.local.index()].is_some()
                        && self.is_assignment(At { block, index });
                    self.write_events(parts, place, again, &mut add);
                }
                StatementKind::StorageLive(local) => {
                    if let Some(part) = parts.roots[local.index()] {
                        add(Event::Declare { part });
                    }
                    if let Some(bit) = parts.assigned[local.index()] {
                        add(Event::Forget { bit });
                    }
                }
                StatementKind::StorageDead(local) => {
                    if let Some(bit) = parts.assigned[local.index()] {
                        add(Event::Forget { bit });
                    }
                }
                StatementKind::SetDiscriminant(..) | StatementKind::Nop => {}
            }
        }
        let Some(terminator) = data
            .terminator
            .as_ref()
            .filter(|_| statements == data.stmts.len())
        else {
            return out;
        };
        let mut add = |event| out.push((statements, event));
        match &terminator.kind {
            TerminatorKind::SwitchInt { discr, .. } => operand_events(parts, discr, &mut add),
            TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } => {
                for operand in std::iter::once(func).chain(args) {
                    operand_events(parts, operand, &mut add);
                }
                self.write_events(parts, destination, false, &mut add);
            }
            TerminatorKind::Assert { cond, msg, .. } => {
                for operand in std::iter::once(cond).chain(msg.operands()) {
                    operand_events(parts, operand, &mut add);
                }
            }
            TerminatorKind::InlineAsm { operands, .. } => {
                for value in operands.iter().filter_map(AsmOperand::value) {
                    operand_events(parts, value, &mut add);
                }
                for place in operands.iter().filter_map(AsmOperand::place) {
                    self.write_events(parts, place, false, &mut add);
                }
            }
            _ => {}
        }
        out
    }

    fn value_events(&self, parts: &Parts, at: At, value: &Rvalue, add: &mut dyn FnMut(Event)) {
        let order = (self.c.facts.orders).get(&(BasicBlock(at.block as u32), at.index));
        if let (Some(order), Rvalue::Aggregate(_, operands)) = (order, value) {
            for operand in order.iter().filter_map(|&i| operands.get(i)) {
                operand_events(parts, operand, add);
            }
            return;
        }
        crate::mono::for_each_operand(value, &mut |operand| operand_events(parts, operand, add));
        match value {
            Rvalue::Ref(_, place) | Rvalue::RawPtr(_, place) => {
                read_events(parts, place, Read::Borrow, add);
            }
            Rvalue::CopyForDeref(place) => read_events(parts, place, Read::Copy, add),
            Rvalue::Len(place) | Rvalue::Discriminant(place) => {
                read_events(parts, place, Read::Inspect, add);
            }
            _ => {}
        }
    }

    fn write_events(&self, parts: &Parts, place: &Place, again: bool, add: &mut dyn FnMut(Event)) {
        index_events(parts, place, add);
        if place.is_local()
            && let Some(bit) = parts.assigned[place.local.index()]
        {
            let local = place.local;
            add(Event::Assign { bit, local, again });
        }
        let Some((part, whole)) = parts.find(place) else {
            return;
        };
        if !whole {
            let inside = &place.projection[parts.parts[part].place.projection.len()..];
            let through = inside.contains(&PlaceElem::Deref);
            add(match through {
                true => Event::Read {
                    part,
                    whole,
                    how: Read::Copy,
                },
                false => Event::WriteInside { part },
            });
            return;
        }
        if let Some(part) = parts.parts[part].parent {
            add(Event::WriteInside { part });
        }
        add(Event::Write { part });
    }

    // ---------------------------------------------------------------------------------------
    // The dataflow

    fn solve(&self, parts: &Parts, events: &Events) -> Vec<Option<State>> {
        let words = parts.bits.div_ceil(64);
        let mut states: Vec<Option<State>> = vec![None; events.len()];
        states[self.c.entry.index()] = Some(vec![0; words]);
        let mut position = vec![0; events.len()];
        for (i, &block) in self.order.iter().enumerate() {
            position[block] = i;
        }
        let mut changed = true;
        let mut dirty = vec![false; events.len()];
        dirty[self.c.entry.index()] = true;
        while changed {
            changed = false;
            for &block in &self.order {
                if !std::mem::take(&mut dirty[block]) {
                    continue;
                }
                let Some(mut state) = states[block].clone() else {
                    continue;
                };
                for &(_, event) in &events[block] {
                    parts.apply(&mut state, event);
                }
                for next in &self.flow[block].as_ref().unwrap().next {
                    let next = next.index();
                    let grown = match &mut states[next] {
                        Some(old) => {
                            let mut grown = false;
                            for (old, new) in old.iter_mut().zip(&state) {
                                grown |= *new & !*old != 0;
                                *old |= new;
                            }
                            grown
                        }
                        none => {
                            *none = Some(state.clone());
                            true
                        }
                    };
                    if grown {
                        dirty[next] = true;
                        // Only a block at or before this one needs another round.
                        changed |= position[next] <= position[block];
                    }
                }
            }
        }
        states
    }

    // ---------------------------------------------------------------------------------------
    // Errors

    fn report(&mut self, parts: &Parts, events: &Events, mut states: Vec<Option<State>>) {
        // One error for each value that is gone, and for each variable without one.
        let mut reported: FxHashSet<Vec<(usize, usize)>> = FxHashSet::default();
        let mut undeclared: FxHashSet<Local> = FxHashSet::default();
        for block in self.order.clone() {
            let Some(mut state) = states[block].take() else {
                continue;
            };
            for (i, &(index, event)) in events[block].iter().enumerate() {
                let at = At { block, index };
                let (part, whole) = match event {
                    Event::Read { part, whole, .. } => (part, whole),
                    Event::Move { part } => (part, true),
                    Event::WriteInside { part } => (part, false),
                    Event::Assign {
                        bit,
                        local,
                        again: true,
                    } if get(&state, bit) || self.is_argument(local) => {
                        let diag = self.assigned_twice(at, local);
                        self.diags.push(diag);
                        parts.apply(&mut state, event);
                        continue;
                    }
                    _ => {
                        parts.apply(&mut state, event);
                        continue;
                    }
                };
                if let Some(missing) = parts.missing(&state, part, whole)
                    && !self.reads_only_tag(parts, event, missing)
                {
                    let sites = self.find_sites(parts, events, (block, i), missing);
                    let local = parts.parts[part].place.local;
                    if !sites.moves.is_empty() {
                        let mut key: Vec<_> =
                            sites.moves.iter().map(|at| (at.block, at.index)).collect();
                        key.sort_unstable();
                        if reported.insert(key) {
                            let diag = self.used_after_move(parts, at, event, missing, &sites);
                            self.diags.extend(diag);
                        }
                    } else if sites.declared && undeclared.insert(local) {
                        let diag = self.used_without_value(parts, events, at, event, local);
                        self.wrong.push(at);
                        self.diags.extend(diag);
                    }
                }
                parts.apply(&mut state, event);
            }
        }
    }

    fn is_argument(&self, local: Local) -> bool {
        (1..=self.c.body.arg_count).contains(&local.index()) && !self.c.is_coroutine
    }

    /// Whether an event looks at the variant of a value that is gone in part, while a value
    /// of its type can only be of the one: there's nothing to look at then.
    fn reads_only_tag(&self, parts: &Parts, event: Event, missing: usize) -> bool {
        let Event::Read {
            part,
            how: Read::Inspect,
            ..
        } = event
        else {
            return false;
        };
        if missing == part {
            return false;
        }
        let ty = self.place_ty(&parts.parts[part].place);
        let TyKind::Adt(def, args) = *ty.kind() else {
            return true;
        };
        let adt = self.tcx.adt_def(def);
        let possible = adt.variants.iter().filter(|variant| {
            !(variant.fields.iter()).any(|field| {
                matches!(
                    crate::normalize_in(self.tcx, self.hir.owner, field.ty.subst(args)).kind(),
                    TyKind::Never
                ) || self.has_no_variants(field.ty.subst(args))
            })
        });
        possible.count() < 2
    }

    fn has_no_variants(&self, ty: Ty) -> bool {
        matches!(*ty.kind(), TyKind::Adt(def, _)
            if self.tcx.adt_def(def).is_enum() && self.tcx.adt_def(def).variants.is_empty())
    }

    /// Where the value of a part went that is gone at the event `from`.
    fn find_sites(
        &self,
        parts: &Parts,
        events: &Events,
        from: (usize, usize),
        missing: usize,
    ) -> Sites {
        let mut before: Vec<Vec<usize>> = vec![Vec::new(); events.len()];
        for &block in &self.order {
            for next in &self.flow[block].as_ref().unwrap().next {
                before[next.index()].push(block);
            }
        }
        let mut sites = Sites::default();
        let mut seen = vec![false; events.len()];
        let mut stack = vec![(from.0, from.1)];
        while let Some((block, end)) = stack.pop() {
            let last = events[block][..end].iter().rev().find(|(_, event)| {
                matches!(*event,
                    Event::Move { part } | Event::Declare { part } | Event::Write { part }
                        if parts.contains(part, missing))
            });
            match last {
                Some(&(index, Event::Move { .. })) => {
                    let at = At { block, index };
                    if !sites.moves.contains(&at) {
                        sites.moves.push(at);
                    }
                }
                Some((_, Event::Declare { .. })) => sites.declared = true,
                Some(_) => {}
                None => {
                    for &previous in &before[block] {
                        if !std::mem::replace(&mut seen[previous], true) {
                            stack.push((previous, events[previous].len()));
                        }
                    }
                }
            }
        }
        sites.moves.sort_by_key(|at| self.span_at(*at).lo);
        sites
    }

    fn used_after_move(
        &self,
        parts: &Parts,
        at: At,
        event: Event,
        missing: usize,
        sites: &Sites,
    ) -> Option<Diag> {
        let gone = &parts.parts[missing].place;
        let ty = self.place_ty(gone);
        if !self.moves(ty) {
            return None;
        }
        let (part, verb, noun) = match event {
            Event::Read {
                part,
                how: Read::Borrow,
                ..
            } => (part, "borrow", "borrowed"),
            Event::WriteInside { part } => (part, "assign to part", "assigned"),
            Event::Read { part, .. } | Event::Move { part } => (part, "use", "used"),
            _ => return None,
        };
        let used = &parts.parts[part].place;
        let name = self.describe(used)?;
        let partially = if missing != part { "partially " } else { "" };
        let mut diag = Diag::error(format!("{verb} of {partially}moved value: `{name}`"));
        diag = diag.code("E0382");
        let span = match event {
            Event::Read {
                how: Read::Borrow, ..
            } => self.span_at(at),
            Event::WriteInside { .. } => self.assignment_span(at),
            _ => self.operand_span(at, used.local),
        };
        let partial = if missing != part { "partial " } else { "" };
        let again = sites.moves.contains(&at);
        let twice = again.then(|| self.named_twice(at, used.local)).flatten();
        if let Some((first, second)) = twice {
            diag = diag
                .span(second, format!("value {noun} here after {partial}move"))
                .label(first, format!("value {partially}moved here"));
        } else if again {
            diag = diag.span(
                span,
                format!("value {partially}moved here, in previous iteration of loop"),
            );
        } else {
            diag = diag.span(span, format!("value {noun} here after {partial}move"));
        }
        for &site in sites.moves.iter().filter(|&&site| site != at) {
            let moved = self.operand_span(site, gone.local);
            let into = match self.statement(site).map(|statement| &statement.kind) {
                Some(StatementKind::Assign(
                    _,
                    Rvalue::Aggregate(AggregateKind::Closure(..) | AggregateKind::Coroutine(..), _),
                )) => "moved into closure",
                _ => "moved",
            };
            diag = diag.label(moved, format!("value {partially}{into} here"));
        }
        let gone_name = self.describe(gone)?;
        let reason = format!(
            "move occurs because `{gone_name}` has type `{}`, which does not implement the `Copy` trait",
            super::describe::brief(ty)
        );
        if missing == part && gone.is_local() {
            return Some(diag.label(self.variable(gone.local)?.span, reason));
        }
        Some(diag.note(reason))
    }

    /// Where the first two of the places are that name `local` for what happens at `at`.
    fn named_twice(&self, at: At, local: Local) -> Option<(Span, Span)> {
        let whole = self.span_at(at);
        let mut named: Vec<Span> = (self.c.facts.operands.iter())
            .filter(|(block, of, span)| {
                let inside = whole.lo <= span.lo && span.hi <= whole.hi;
                block.index() == at.block && *of == local && inside
            })
            .map(|&(_, _, span)| span)
            .collect();
        named.sort_by_key(|span| span.lo);
        named.dedup();
        match named[..] {
            [first, second, ..] => Some((first, second)),
            _ => None,
        }
    }

    fn used_without_value(
        &self,
        parts: &Parts,
        events: &Events,
        at: At,
        event: Event,
        local: Local,
    ) -> Option<Diag> {
        let variable = self.variable(local)?;
        let name = variable.name.name.as_str().to_string();
        let root = parts.roots[local.index()]?;
        let written = events
            .iter()
            .flatten()
            .any(|(_, event)| *event == Event::Write { part: root });
        let (verb, state) = match event {
            Event::WriteInside { .. } => ("partially assigned", "isn't fully initialized"),
            _ if written => ("used", "is possibly-uninitialized"),
            _ => ("used", "isn't initialized"),
        };
        let span = match event {
            Event::Read {
                how: Read::Borrow, ..
            } => self.span_at(at),
            Event::WriteInside { .. } => self.assignment_span(at),
            _ => self.operand_span(at, local),
        };
        let message = format!("{verb} binding `{name}` {state}");
        Some(
            Diag::error(message)
                .code("E0381")
                .span(span, format!("`{name}` {verb} here but it {state}"))
                .label(
                    variable.span,
                    "binding declared here but left uninitialized",
                ),
        )
    }

    fn assigned_twice(&self, at: At, local: Local) -> Diag {
        let span = self.assignment_span(at);
        let variable = self.variable(local);
        let name = variable.map_or("", |variable| variable.name.name.as_str());
        if self.is_argument(local) {
            return Diag::error(format!("cannot assign to immutable argument `{name}`"))
                .code("E0384")
                .span(span, "cannot assign to immutable argument");
        }
        let message = format!("cannot assign twice to immutable variable `{name}`");
        let mut diag = Diag::error(message)
            .code("E0384")
            .span(span, "cannot assign twice to immutable variable");
        if let Some(variable) = variable {
            diag = diag.label(variable.span, format!("first assignment to `{name}`"));
        }
        diag
    }
}

#[derive(Default)]
struct Sites {
    moves: Vec<At>,
    /// Whether the variable may never have had a value.
    declared: bool,
}

fn operand_events(parts: &Parts, operand: &Operand, add: &mut dyn FnMut(Event)) {
    match operand {
        Operand::Copy(place) => read_events(parts, place, Read::Copy, add),
        Operand::Move(place) => {
            index_events(parts, place, add);
            match parts.find(place) {
                Some((part, true)) => add(Event::Move { part }),
                Some((part, false)) => add(Event::Read {
                    part,
                    whole: false,
                    how: Read::Copy,
                }),
                None => {}
            }
        }
        Operand::Constant(_) => {}
    }
}

fn read_events(parts: &Parts, place: &Place, how: Read, add: &mut dyn FnMut(Event)) {
    index_events(parts, place, add);
    if let Some((part, whole)) = parts.find(place) {
        add(Event::Read { part, whole, how });
    }
}

/// The variables a place is indexed with are read.
fn index_events(parts: &Parts, place: &Place, add: &mut dyn FnMut(Event)) {
    for element in &place.projection {
        if let PlaceElem::Index(local) = element
            && let Some(part) = parts.roots[local.index()]
        {
            add(Event::Read {
                part,
                whole: true,
                how: Read::Copy,
            });
        }
    }
}
