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

pub fn saved_locals(
    tcx: &TyCtxt<'_>,
    body: &Body,
    pending: &[(BasicBlock, BasicBlock)],
) -> Vec<Local> {
    let n = body.locals.len();
    let count = body.blocks.len();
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
                                borrowed.insert(p.local);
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
    let mut saved = borrowed;
    saved.insert(Local(0));
    for (suspend, resume) in pending {
        if reachable[suspend.index()] {
            saved.union(&live[resume.index()]);
        }
    }
    let drop = crate::layout::LayoutCx::for_frame_drop_analysis(tcx);
    for (i, local) in body.locals.iter().enumerate().skip(3) {
        let index = Local(i as u32);
        if (owned_at_boundary.contains(index) || scoped.contains(index))
            && drop.needs_drop(local.ty)
        {
            saved.insert(index);
        }
    }
    (0..n)
        .filter(|i| *i == 0 || (*i >= 3 && saved.contains(Local(*i as u32))))
        .map(|i| Local(i as u32))
        .collect()
}
