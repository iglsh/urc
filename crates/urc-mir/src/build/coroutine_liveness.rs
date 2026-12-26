//! Keep poll temporaries on its stack. Only suspended values, borrowed storage,
//! and values still owned at a suspension/completion need future-frame slots.
use crate::mir::*;
use std::collections::VecDeque;
use urc_ty::TyCtxt;

#[derive(Clone, PartialEq, Eq)]
struct Bits(Vec<u64>);
impl Bits {
    fn new(n: usize) -> Self {
        Self(vec![0; n.div_ceil(64)])
    }
    fn insert(&mut self, local: Local) {
        self.0[local.index() / 64] |= 1 << (local.index() % 64);
    }
    fn remove(&mut self, local: Local) {
        self.0[local.index() / 64] &= !(1 << (local.index() % 64));
    }
    fn contains(&self, local: Local) -> bool {
        self.0[local.index() / 64] & (1 << (local.index() % 64)) != 0
    }
    fn union(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            let old = *a;
            *a |= b;
            changed |= old != *a;
        }
        changed
    }
    fn iter(&self) -> impl Iterator<Item = usize> {
        self.0.iter().enumerate().flat_map(|(word, &bits)| {
            (0..64)
                .filter(move |bit| bits & (1 << bit) != 0)
                .map(move |bit| word * 64 + bit)
        })
    }
    fn subtract(&mut self, other: &Self) {
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            *a &= !b;
        }
    }

    fn union_intersection(&mut self, left: &Self, right: &Self) {
        for ((out, left), right) in self.0.iter_mut().zip(&left.0).zip(&right.0) {
            *out |= left & right;
        }
    }
}
struct Effects {
    uses: Bits,
    defs: Bits,
    initialized_here: Bits,
    kill: Bits,
    scoped_here: Bits,
    scoped_from_entry: Bits,
}
impl Effects {
    fn new(n: usize) -> Self {
        Self {
            uses: Bits::new(n),
            defs: Bits::new(n),
            initialized_here: Bits::new(n),
            kill: Bits::new(n),
            scoped_here: Bits::new(n),
            scoped_from_entry: Bits::new(n),
        }
    }
    fn read(&mut self, p: &Place) {
        if !self.defs.contains(p.local) {
            self.uses.insert(p.local);
        }
        for elem in &p.projection {
            if let PlaceElem::Index(i) = elem
                && !self.defs.contains(*i)
            {
                self.uses.insert(*i);
            }
        }
    }
    fn consume(&mut self, p: &Place) {
        if p.is_local() {
            self.initialized_here.remove(p.local);
            self.kill.insert(p.local);
            self.defs.insert(p.local);
        }
    }
    fn operand(&mut self, op: &Operand) {
        match op {
            Operand::Copy(p) => self.read(p),
            Operand::Move(p) => {
                self.read(p);
                self.consume(p);
            }
            _ => {}
        }
    }
    fn write(&mut self, p: &Place) {
        if p.is_local() {
            self.initialized_here.insert(p.local);
            self.kill.remove(p.local);
            self.defs.insert(p.local);
        } else {
            self.read(p);
        }
    }
}

/// What a block does to storage, in order.
#[derive(Clone, Copy)]
enum Storage {
    Used(Local),
    /// There is a pointer to it from here on.
    Borrowed(Local),
    Moved(Local),
    Dead(Local),
}

fn storage(block: &BasicBlockData) -> Vec<Storage> {
    let mut out = Vec::new();
    // What a statement writes to can't be where its operands are: those are done with after it.
    type See<'a> = &'a mut dyn FnMut(&mut Place, bool);
    let step = |out: &mut Vec<Storage>, visit: &mut dyn FnMut(See<'_>)| {
        let mut moved = Vec::new();
        visit(&mut |place, moves| {
            out.push(Storage::Used(place.local));
            for element in &place.projection {
                if let PlaceElem::Index(index) = element {
                    out.push(Storage::Used(*index));
                }
            }
            if moves && place.is_local() {
                moved.push(Storage::Moved(place.local));
            }
        });
        out.append(&mut moved);
    };
    for statement in &block.stmts {
        let mut statement = statement.clone();
        step(&mut out, &mut |mut see| {
            super::coroutine::visit_statement(&mut statement, &mut see)
        });
        match &statement.kind {
            StatementKind::StorageDead(local) => out.push(Storage::Dead(*local)),
            StatementKind::Assign(_, Rvalue::Ref(_, place) | Rvalue::RawPtr(_, place))
                if in_local(place) =>
            {
                out.push(Storage::Borrowed(place.local));
            }
            _ => {}
        }
    }
    if let Some(mut terminator) = block.terminator.clone() {
        step(&mut out, &mut |mut see| {
            super::coroutine::visit_terminator(&mut terminator, &mut see)
        });
    }
    out
}

/// What a local points to isn't in the local.
fn in_local(place: &Place) -> bool {
    !place.projection.contains(&PlaceElem::Deref)
}

/// What the locals that keep values over a suspension have in `storage`: a move takes it away
/// unless there may be pointers to it.
fn step(event: Storage, stored: &mut Bits, borrowed: &Bits) {
    match event {
        Storage::Used(local) => stored.insert(local),
        Storage::Moved(local) if borrowed.contains(local) => {}
        Storage::Moved(local) | Storage::Dead(local) => stored.remove(local),
        Storage::Borrowed(_) => {}
    }
}

/// The locals whose values are kept while the coroutine is suspended, for what auto traits
/// it has. As in rustc, a pointer to a local counts from where it's made: what was borrowed
/// and then moved is still kept.
fn kept_locals(
    reachable: &[bool],
    successors: &[Vec<BasicBlock>],
    storage: &[Vec<Storage>],
    live: &[Bits],
    pending: &[(BasicBlock, BasicBlock)],
    n: usize,
) -> Bits {
    let count = reachable.len();
    let mut entry = vec![(Bits::new(n), Bits::new(n)); count];
    let mut queue: VecDeque<_> = (0..count).filter(|&bb| reachable[bb]).collect();
    let mut queued = reachable.to_vec();
    let end_of = |bb: usize, entry: &(Bits, Bits)| {
        let (mut stored, mut borrowed) = entry.clone();
        for &event in &storage[bb] {
            step(event, &mut stored, &borrowed);
            match event {
                Storage::Borrowed(local) => borrowed.insert(local),
                Storage::Dead(local) => borrowed.remove(local),
                _ => {}
            }
        }
        (stored, borrowed)
    };
    while let Some(bb) = queue.pop_front() {
        queued[bb] = false;
        let (stored, borrowed) = end_of(bb, &entry[bb]);
        for next in &successors[bb] {
            let next = next.index();
            let changed = entry[next].0.union(&stored) | entry[next].1.union(&borrowed);
            if changed && !queued[next] {
                queue.push_back(next);
                queued[next] = true;
            }
        }
    }
    let mut kept = Bits::new(n);
    for (suspend, resume) in pending {
        if reachable[suspend.index()] {
            let (stored, borrowed) = end_of(suspend.index(), &entry[suspend.index()]);
            kept.union_intersection(&stored, &borrowed);
            kept.union_intersection(&stored, &live[resume.index()]);
        }
    }
    kept
}

/// The locals that need a place in the frame, and for each of them, those that can't be in the
/// same place. With `only_kept`, just those whose values are kept while suspended.
pub fn saved_locals(
    tcx: &TyCtxt<'_>,
    body: &Body,
    pending: &[(BasicBlock, BasicBlock)],
    polled: &[Local],
    generator: bool,
    only_kept: bool,
) -> (Vec<Local>, Vec<Vec<bool>>) {
    let n = body.locals.len();
    let count = body.blocks.len();
    let drop = crate::layout::LayoutCx::for_frame_drop_analysis(tcx);
    let mut borrowed = Bits::new(n);
    let effects: Vec<_> = body
        .blocks
        .iter()
        .map(|bb| {
            let mut e = Effects::new(n);
            for statement in &bb.stmts {
                match &statement.kind {
                    StatementKind::Assign(dest, rv) => {
                        crate::mono::for_each_operand(rv, &mut |op| e.operand(op));
                        match rv {
                            Rvalue::Ref(_, p) | Rvalue::RawPtr(_, p) => {
                                e.read(p);
                                if in_local(p) {
                                    borrowed.insert(p.local);
                                }
                            }
                            Rvalue::Len(p) | Rvalue::Discriminant(p) | Rvalue::CopyForDeref(p) => {
                                e.read(p)
                            }
                            _ => {}
                        }
                        e.write(dest);
                    }
                    StatementKind::SetDiscriminant(p, _) => e.read(p),
                    StatementKind::StorageDead(local) => {
                        if e.initialized_here.contains(*local) {
                            e.scoped_here.insert(*local);
                        } else if !e.defs.contains(*local) {
                            e.scoped_from_entry.insert(*local);
                        }
                        // The end of a scope drops what is still there.
                        if only_kept && drop.needs_drop(body.locals[local.index()].ty) {
                            e.read(&Place::local(*local));
                        }
                        e.consume(&Place::local(*local));
                    }
                    _ => {}
                }
            }
            if let Some(term) = &bb.terminator {
                match &term.kind {
                    TerminatorKind::Return => e.read(&Place::ret()),
                    TerminatorKind::Call {
                        func,
                        args,
                        destination,
                        ..
                    } => {
                        e.operand(func);
                        for arg in args {
                            e.operand(arg);
                        }
                        e.write(destination);
                    }
                    TerminatorKind::Drop { place, .. } => {
                        e.read(place);
                        e.consume(place);
                    }
                    TerminatorKind::SwitchInt { discr, .. } => e.operand(discr),
                    TerminatorKind::Assert { cond, msg, .. } => {
                        e.operand(cond);
                        if let AssertKind::BoundsCheck { len, index } = msg {
                            e.operand(len);
                            e.operand(index);
                        }
                    }
                    TerminatorKind::InlineAsm { operands, .. } => {
                        for operand in operands {
                            if let Some(value) = operand.value() {
                                e.operand(value);
                            }
                        }
                        for operand in operands {
                            if let Some(place) = operand.place() {
                                e.write(place);
                            }
                        }
                    }
                    _ => {}
                }
            }
            e
        })
        .collect();
    let mut successors: Vec<Vec<BasicBlock>> = body
        .blocks
        .iter()
        .map(|bb| {
            bb.terminator
                .as_ref()
                .map_or_else(Vec::new, |t| t.kind.successors())
        })
        .collect();
    for (suspend, resume) in pending {
        successors[suspend.index()] = vec![*resume];
    }
    let mut predecessors = vec![Vec::new(); count];
    for (from, successors) in successors.iter().enumerate() {
        for to in successors {
            predecessors[to.index()].push(from);
        }
    }

    // Forward may-initialization retains cancellation/completion cleanup,
    // while excluding owned temporaries already moved into another value.
    let mut initialized = vec![Bits::new(n); count];
    let mut reachable = vec![false; count];
    let mut queue = VecDeque::from([1usize]); // bb0 is reserved for state dispatch.
    reachable[1] = true;
    initialized[1].insert(Local(1));
    initialized[1].insert(Local(2));
    let mut owned_at_boundary = Bits::new(n);
    let mut scoped = Bits::new(n);
    while let Some(bb) = queue.pop_front() {
        scoped.union(&effects[bb].scoped_here);
        scoped.union_intersection(&effects[bb].scoped_from_entry, &initialized[bb]);
        let mut out = initialized[bb].clone();
        out.subtract(&effects[bb].kill);
        out.union(&effects[bb].initialized_here);
        if pending.iter().any(|(p, _)| p.index() == bb)
            || matches!(
                body.blocks[bb].terminator.as_ref().map(|t| &t.kind),
                Some(TerminatorKind::Return)
            )
        {
            owned_at_boundary.union(&out);
        }
        for next in &successors[bb] {
            let first = !reachable[next.index()];
            reachable[next.index()] = true;
            if initialized[next.index()].union(&out) || first {
                queue.push_back(next.index());
            }
        }
    }

    // Backward liveness includes the virtual suspend -> resume edges.
    let mut live = vec![Bits::new(n); count];
    let mut queue: VecDeque<_> = (0..count).rev().filter(|bb| reachable[*bb]).collect();
    let mut queued = reachable.clone();
    while let Some(bb) = queue.pop_front() {
        queued[bb] = false;
        let mut input = Bits::new(n);
        for next in &successors[bb] {
            input.union(&live[next.index()]);
        }
        input.subtract(&effects[bb].defs);
        input.union(&effects[bb].uses);
        if live[bb] != input {
            live[bb] = input;
            for prev in &predecessors[bb] {
                if reachable[*prev] && !queued[*prev] {
                    queue.push_back(*prev);
                    queued[*prev] = true;
                }
            }
        }
    }
    // Forward, which locals have storage.
    let storage: Vec<_> = body.blocks.iter().map(storage).collect();
    let numbered = |locals: &Bits| -> Vec<_> {
        let locals = locals.iter().filter(|i| !matches!(i, 1 | 2));
        locals.map(|i| Local(i as u32)).collect()
    };
    if only_kept {
        let kept = kept_locals(&reachable, &successors, &storage, &live, pending, n);
        return (numbered(&kept), Vec::new());
    }
    let mut stored = vec![Bits::new(n); count];
    let end_of = |bb: usize, stored: &Bits| {
        let mut out = stored.clone();
        for &event in &storage[bb] {
            step(event, &mut out, &borrowed);
        }
        out
    };
    let mut queue: VecDeque<_> = (0..count).filter(|bb| reachable[*bb]).collect();
    let mut queued = reachable.clone();
    while let Some(bb) = queue.pop_front() {
        queued[bb] = false;
        let out = end_of(bb, &stored[bb]);
        for next in &successors[bb] {
            let next = next.index();
            if stored[next].union(&out) && !queued[next] {
                queue.push_back(next);
                queued[next] = true;
            }
        }
    }
    let mut saved = Bits::new(n);
    // The result only stays on the stack.
    if generator {
        saved.insert(Local(0));
    }
    for (suspend, resume) in pending {
        if reachable[suspend.index()] {
            saved.union(&live[resume.index()]);
            // Pointers to it may be used after.
            let kept = end_of(suspend.index(), &stored[suspend.index()]);
            saved.union_intersection(&borrowed, &kept);
        }
    }
    for (i, local) in body.locals.iter().enumerate().skip(3) {
        let index = Local(i as u32);
        if (owned_at_boundary.contains(index) || scoped.contains(index))
            && !polled.contains(&index)
            && drop.needs_drop(local.ty)
        {
            saved.insert(index);
        }
    }
    let locals = numbered(&saved);
    // Those that have storage at the same time.
    let mut position = vec![None; n];
    for (i, local) in locals.iter().enumerate() {
        position[local.index()] = Some(i);
    }
    let mut conflicts = vec![vec![false; locals.len()]; locals.len()];
    let mut conflict = |local: usize, others: &Bits| {
        let Some(local) = position[local] else { return };
        for other in others.iter().filter_map(|other| position[other]) {
            conflicts[local][other] = true;
            conflicts[other][local] = true;
        }
    };
    for bb in (0..count).filter(|bb| reachable[*bb]) {
        let mut now = stored[bb].clone();
        for local in stored[bb].iter() {
            conflict(local, &now);
        }
        for &event in &storage[bb] {
            let new = matches!(event, Storage::Used(local) if !now.contains(local));
            step(event, &mut now, &borrowed);
            if let Storage::Used(local) = event
                && new
            {
                conflict(local.index(), &now);
            }
        }
    }
    (locals, conflicts)
}
