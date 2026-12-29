//! Simplification of a body with concrete types and explicit drops, mostly to clean up after
//! inlining: values and references are followed to where they come from, small aggregates are
//! taken apart, constants are folded and what is left without a use goes away.
//!
//! Everything rests on locals whose address nothing takes. Only the statements that name them
//! change those.

use crate::memory::{forward, merge_loads};
use crate::{prune_blocks, thread_jumps};
use urc_mir::mir::*;
use urc_mir::visit::{self, PlaceUse};
use urc_span::FxHashMap;
use urc_ty::consteval::{int_bits, sext};
use urc_ty::{Ty, TyCtxt, TyKind};

pub struct Context<'a, 'h> {
    pub tcx: &'a TyCtxt<'h>,
    pub pointer_width: u32,
    /// The size of a type.
    pub size: &'a dyn Fn(Ty) -> Option<u64>,
    /// The statement that a call can be replaced by, now that more of its operands are known.
    /// `Some(None)` if it does nothing.
    pub replace_call: &'a dyn Fn(&TerminatorKind) -> Option<Option<StatementKind>>,
    /// Whether a call does nothing besides computing its result from its arguments.
    pub only_computes: &'a dyn Fn(&TerminatorKind) -> bool,
}

/// Bodies beyond this size keep their shape: the passes are quick, but not free.
const MAX_BLOCKS: usize = 6000;

pub fn simplify(body: &mut Body, cx: &Context<'_, '_>, release: bool) {
    let rounds = if release { 24 } else { 4 };
    // Locals keep their place in the frame all the time.
    for block in &mut body.blocks {
        block.stmts.retain(|statement| {
            !matches!(
                statement.kind,
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop
            )
        });
    }
    if body.blocks.len() <= MAX_BLOCKS {
        for _ in 0..rounds {
            clean_blocks(body);
            let mut changed = propagate(body, cx, release);
            changed |= fold_blocks(body, cx, release);
            changed |= split_aggregates(body, cx);
            changed |= remove_unused(body);
            changed |= write_directly(body);
            changed |= release && (forward(body, cx) | merge_loads(body, cx));
            if !changed {
                break;
            }
        }
    }
    clean_blocks(body);
    remove_unused(body);
    order_blocks(body);
    renumber_locals(body);
}

// -----------------------------------------------------------------------------------------------
// Blocks

/// Drops unreachable blocks and joins those that always follow each other.
pub(crate) fn clean_blocks(body: &mut Body) {
    thread_jumps(body, &mut Default::default());
    prune_blocks(body);
    let mut incoming = vec![0u32; body.blocks.len()];
    incoming[0] = 1;
    for block in &body.blocks {
        for next in successors(block) {
            incoming[next.index()] += 1;
        }
    }
    let mut joined = false;
    for at in 0..body.blocks.len() {
        while let Some(Terminator {
            kind: TerminatorKind::Goto(next),
            ..
        }) = body.blocks[at].terminator
        {
            if next.index() == at || incoming[next.index()] != 1 {
                break;
            }
            let block = &mut body.blocks[next.index()];
            let stmts = std::mem::take(&mut block.stmts);
            let terminator = block.terminator.take();
            let scope = block.scope;
            let block = &mut body.blocks[at];
            if block.stmts.is_empty() {
                block.stmts = stmts;
            } else {
                block.stmts.extend(stmts);
            }
            block.terminator = terminator;
            // Statements don't panic: only the terminator's matters.
            block.scope = scope;
            joined = true;
        }
    }
    if joined {
        prune_blocks(body);
    }
}

pub(crate) fn successors(block: &BasicBlockData) -> Vec<BasicBlock> {
    let Some(terminator) = &block.terminator else {
        return Vec::new();
    };
    let mut out = terminator.kind.successors();
    if let Unwind::Cleanup(entry) = block.scope.unwind
        && terminator.kind.may_unwind()
    {
        out.push(entry);
    }
    out
}

/// Puts blocks after the ones that lead to them, and what only runs in a panic last.
fn order_blocks(body: &mut Body) {
    let count = body.blocks.len();
    let cold = |block: &BasicBlockData| {
        block.scope.unwind == Unwind::Terminate
            || matches!(
                block.terminator.as_ref().map(|terminator| &terminator.kind),
                Some(
                    TerminatorKind::Call { target: None, .. }
                        | TerminatorKind::Unreachable
                        | TerminatorKind::Resume
                        | TerminatorKind::Terminate
                )
            )
    };
    let mut order = Vec::with_capacity(count);
    let mut place = vec![u32::MAX; count];
    let mut work = vec![BasicBlock::START];
    let mut later = Vec::new();
    let mut take = |work: &mut Vec<BasicBlock>, later: &mut Vec<BasicBlock>, all: bool| {
        while let Some(at) = work.pop() {
            if place[at.index()] != u32::MAX {
                continue;
            }
            let block = &body.blocks[at.index()];
            if !all && at != BasicBlock::START && cold(block) {
                later.push(at);
                continue;
            }
            place[at.index()] = order.len() as u32;
            order.push(at);
            // The first successor comes next.
            let mut next = successors(block);
            if let Some(Terminator {
                kind: TerminatorKind::SwitchInt { .. },
                ..
            }) = &block.terminator
            {
                // Its jumps go to the targets, and control falls through to the last one.
                next.reverse();
            }
            work.extend(next.into_iter().rev());
        }
    };
    take(&mut work, &mut later, false);
    later.reverse();
    let mut rest = Vec::new();
    take(&mut later, &mut rest, true);
    let mut old: Vec<_> = std::mem::take(&mut body.blocks)
        .into_iter()
        .map(Some)
        .collect();
    for at in order {
        let mut block = old[at.index()].take().unwrap();
        if let Unwind::Cleanup(entry) = &mut block.scope.unwind {
            *entry = BasicBlock(place[entry.index()]);
        }
        if let Some(terminator) = &mut block.terminator {
            visit::edges_mut(&mut terminator.kind, &mut |target| {
                *target = BasicBlock(place[target.index()]);
            });
        }
        body.blocks.push(block);
    }
}

fn renumber_locals(body: &mut Body) {
    let mut used = vec![false; body.locals.len()];
    used[..=body.arg_count].fill(true);
    for_each_place(body, &mut |_, _, place, _| {
        used[place.local.index()] = true;
        for element in &place.projection {
            if let PlaceElem::Index(local) = element {
                used[local.index()] = true;
            }
        }
    });
    if used.iter().all(|&used| used) {
        return;
    }
    let mut names = Vec::with_capacity(used.len());
    let mut next = 0;
    for &used in &used {
        names.push(Local(next));
        next += u32::from(used);
    }
    let mut index = 0;
    body.locals.retain(|_| {
        index += 1;
        used[index - 1]
    });
    let mut rename = |place: &mut Place, _| {
        place.local = names[place.local.index()];
        for element in &mut place.projection {
            if let PlaceElem::Index(local) = element {
                *local = names[local.index()];
            }
        }
    };
    for block in &mut body.blocks {
        for statement in &mut block.stmts {
            match &mut statement.kind {
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) => {
                    statement.kind = StatementKind::Nop;
                }
                _ => visit::statement_places_mut(statement, &mut rename),
            }
        }
        if let Some(terminator) = &mut block.terminator {
            visit::terminator_places_mut(&mut terminator.kind, &mut rename);
        }
    }
}

// -----------------------------------------------------------------------------------------------
// What is known about locals

/// A point in a block: 0 comes before its statements, `i + 1` is statement `i`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Point {
    block: u32,
    at: u32,
}

fn for_each_place(body: &Body, f: &mut dyn FnMut(u32, u32, &Place, PlaceUse)) {
    for (index, block) in body.blocks.iter().enumerate() {
        for (i, statement) in block.stmts.iter().enumerate() {
            visit::statement_places(statement, &mut |place, usage| {
                f(index as u32, i as u32 + 1, place, usage)
            });
        }
        if let Some(terminator) = &block.terminator {
            let at = block.stmts.len() as u32 + 1;
            visit::terminator_places(&terminator.kind, &mut |place, usage| {
                f(index as u32, at, place, usage)
            });
        }
    }
}

pub(crate) fn through_pointer(place: &Place) -> bool {
    place.projection.contains(&PlaceElem::Deref)
}

struct Dominators {
    /// Entry and exit of each block in a walk of the dominator tree.
    range: Vec<(u32, u32)>,
}

impl Dominators {
    fn new(body: &Body) -> Dominators {
        let count = body.blocks.len();
        let next: Vec<Vec<BasicBlock>> = body.blocks.iter().map(successors).collect();
        // Postorder.
        let mut order = Vec::with_capacity(count);
        let mut number = vec![u32::MAX; count];
        let mut seen = vec![false; count];
        let mut path = vec![(0usize, 0usize)];
        seen[0] = true;
        while let Some((block, child)) = path.last_mut() {
            if let Some(target) = next[*block].get(*child) {
                *child += 1;
                if !std::mem::replace(&mut seen[target.index()], true) {
                    path.push((target.index(), 0));
                }
            } else {
                number[*block] = order.len() as u32;
                order.push(*block);
                path.pop();
            }
        }
        let mut before = vec![Vec::new(); count];
        for (block, next) in next.iter().enumerate() {
            if seen[block] {
                for target in next {
                    before[target.index()].push(block);
                }
            }
        }
        const NONE: usize = usize::MAX;
        let mut parent = vec![NONE; count];
        parent[0] = 0;
        let mut changed = true;
        while changed {
            changed = false;
            for &block in order.iter().rev().skip(1) {
                let mut new = NONE;
                for &from in &before[block] {
                    if parent[from] == NONE {
                        continue;
                    }
                    if new == NONE {
                        new = from;
                        continue;
                    }
                    let mut other = from;
                    while new != other {
                        while number[new] < number[other] {
                            new = parent[new];
                        }
                        while number[other] < number[new] {
                            other = parent[other];
                        }
                    }
                }
                if parent[block] != new {
                    parent[block] = new;
                    changed = true;
                }
            }
        }
        let mut children = vec![Vec::new(); count];
        for &block in &order {
            if block != 0 {
                children[parent[block]].push(block);
            }
        }
        // Nothing dominates a block that can't be reached.
        let mut range = vec![(u32::MAX, 0); count];
        let mut clock = 0;
        let mut path = vec![(0usize, 0usize)];
        range[0].0 = 0;
        while let Some((block, child)) = path.last_mut() {
            clock += 1;
            if let Some(&target) = children[*block].get(*child) {
                *child += 1;
                range[target].0 = clock;
                path.push((target, 0));
            } else {
                range[*block].1 = clock;
                path.pop();
            }
        }
        Dominators { range }
    }

    /// Whether `a` always comes before `b`. A point doesn't dominate itself.
    fn before(&self, a: Point, b: Point) -> bool {
        if a.block == b.block {
            return a.at < b.at;
        }
        let (outer, inner) = (self.range[a.block as usize], self.range[b.block as usize]);
        outer.0 < inner.0 && inner.1 < outer.1
    }
}

#[derive(Clone, Default)]
struct Info {
    addressed: bool,
    /// Where it is written, all of it or a part.
    writes: Vec<Point>,
    /// Whether the one write is of all of it.
    whole: bool,
    /// Whether it has a single write that comes before all uses.
    single: bool,
}

fn locals_info(body: &Body, dominators: &Dominators) -> Vec<Info> {
    let mut info = vec![Info::default(); body.locals.len()];
    for arg in body.args() {
        info[arg.index()].writes.push(Point { block: 0, at: 0 });
        info[arg.index()].whole = true;
    }
    for_each_place(body, &mut |block, at, place, usage| {
        if through_pointer(place) {
            return;
        }
        let info = &mut info[place.local.index()];
        match usage {
            PlaceUse::Address => info.addressed = true,
            PlaceUse::Write | PlaceUse::WriteTag => {
                info.whole = place.is_local() && usage == PlaceUse::Write;
                info.writes.push(Point { block, at });
            }
            PlaceUse::Read | PlaceUse::Inspect => {}
        }
    });
    for info in &mut info {
        info.single = !info.addressed && info.whole && info.writes.len() == 1;
    }
    for_each_place(body, &mut |block, at, place, usage| {
        let point = Point { block, at };
        let mut read = |local: Local| {
            let info = &mut info[local.index()];
            if info.single && !dominators.before(info.writes[0], point) {
                info.single = false;
            }
        };
        let written = matches!(usage, PlaceUse::Write | PlaceUse::WriteTag);
        if !written || through_pointer(place) {
            read(place.local);
        }
        for element in &place.projection {
            if let PlaceElem::Index(local) = element {
                read(*local);
            }
        }
    });
    info
}

// -----------------------------------------------------------------------------------------------
// Propagation

/// What a local that is written once has all the time.
enum Value {
    /// The same as another local.
    Local(Local),
    Constant(Constant),
    /// The address of a place, and the local that has it too if the place is what it points to.
    Address(Place, Option<Local>),
    /// The address of an array, as that of a slice.
    Slice(Local, u64),
    /// A variant of an ADT, or a tuple or closure, and the operands that are still known.
    Aggregate(Option<u32>, AggregateKind, Vec<Option<Operand>>),
    /// A pointer from an address and its metadata, if they are still known.
    Wide(Option<Operand>, Option<Operand>),
    /// Another local, as a different type.
    Cast(Local),
    /// The order of two values.
    Order(Operand, Operand),
}

/// What makes two computations the same.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Computation {
    kind: Kind,
    ty: Ty,
    operands: [Input; 2],
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Kind {
    Use,
    Cast(CastKind),
    Binary(BinOp),
    Checked(BinOp),
    Unary(UnOp),
    Len,
    Address,
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Input {
    None,
    Scalar(Ty, u128),
    Place(Place),
}

impl Computation {
    /// For what gives the same result every time as long as its inputs are the same.
    fn new(ty: Ty, value: &Rvalue) -> Option<Computation> {
        let simple = is_discrete(ty)
            || ty.is_float()
            || matches!(ty.kind(), TyKind::Ref(..) | TyKind::RawPtr(..));
        let input = |operand: &Operand| match operand {
            Operand::Copy(place) | Operand::Move(place) => Some(Input::Place(place.clone())),
            Operand::Constant(constant) => match constant.kind {
                ConstValue::Scalar(value) => Some(Input::Scalar(constant.ty, value)),
                _ => None,
            },
        };
        let (kind, a, b) = match value {
            Rvalue::Use(a @ (Operand::Copy(_) | Operand::Move(_))) if simple => {
                (Kind::Use, input(a)?, Input::None)
            }
            Rvalue::Cast(kind, a, _) => (Kind::Cast(*kind), input(a)?, Input::None),
            Rvalue::BinaryOp(BinOp::Gt, a, b) => (Kind::Binary(BinOp::Lt), input(b)?, input(a)?),
            Rvalue::BinaryOp(BinOp::Ge, a, b) => (Kind::Binary(BinOp::Le), input(b)?, input(a)?),
            Rvalue::BinaryOp(op, a, b) => (Kind::Binary(*op), input(a)?, input(b)?),
            Rvalue::CheckedBinaryOp(op, a, b) => (Kind::Checked(*op), input(a)?, input(b)?),
            Rvalue::UnaryOp(op, a) => (Kind::Unary(*op), input(a)?, Input::None),
            Rvalue::Len(place) => (Kind::Len, Input::Place(place.clone()), Input::None),
            Rvalue::Ref(_, place) | Rvalue::RawPtr(_, place) => {
                (Kind::Address, Input::Place(place.clone()), Input::None)
            }
            _ => return None,
        };
        let operands = [a, b];
        Some(Computation { kind, ty, operands })
    }

    /// The locals it reads, and whether it reads memory.
    fn reads(&self) -> (Vec<Local>, bool) {
        let mut locals = Vec::new();
        let mut memory = false;
        for input in &self.operands {
            let Input::Place(place) = input else { continue };
            locals.push(place.local);
            for (i, element) in place.projection.iter().enumerate() {
                match element {
                    PlaceElem::Index(local) => locals.push(*local),
                    // Neither an address nor a length is behind the last pointer.
                    PlaceElem::Deref => {
                        memory |= !matches!(self.kind, Kind::Address | Kind::Len) || i > 0
                    }
                    _ => {}
                }
            }
        }
        (locals, memory)
    }
}

/// The computations that come before others.
#[derive(Default)]
struct Computed {
    of: FxHashMap<Computation, Vec<(Point, Local)>>,
    /// The only block that leads to a block, if there is one.
    before: Vec<Option<u32>>,
}

impl Computed {
    fn new(body: &Body) -> Computed {
        let mut count = vec![0u32; body.blocks.len()];
        let mut before = vec![None; body.blocks.len()];
        count[0] = 1;
        for (index, block) in body.blocks.iter().enumerate() {
            for next in successors(block) {
                count[next.index()] += 1;
                before[next.index()] = Some(index as u32);
            }
        }
        for (before, count) in before.iter_mut().zip(count) {
            if count != 1 {
                *before = None;
            }
        }
        let of = FxHashMap::default();
        Computed { of, before }
    }

    /// An earlier local with the same value.
    fn find(
        &self,
        body: &Body,
        facts: &Facts<'_>,
        computation: &Computation,
        at: Point,
    ) -> Option<Local> {
        let earlier = self.of.get(computation)?;
        let (locals, memory) = computation.reads();
        let addressed = |local: &Local| facts.info[local.index()].addressed;
        if locals.iter().any(addressed) {
            return None;
        }
        let same = |&&(from, _): &&(Point, Local)| {
            facts.dominators.before(from, at)
                && (!memory && locals.iter().all(|&local| facts.stable(local, from))
                    || self.undisturbed(body, facts, &locals, memory, from, at))
        };
        earlier.iter().rev().take(4).find(same).map(|found| found.1)
    }

    /// Whether nothing on the way changes these locals, or memory.
    fn undisturbed(
        &self,
        body: &Body,
        facts: &Facts<'_>,
        locals: &[Local],
        memory: bool,
        from: Point,
        to: Point,
    ) -> bool {
        let mut block = to.block;
        let mut end = to.at as usize;
        for _ in 0..16 {
            let data = &body.blocks[block as usize];
            let last = block == from.block && (from.at as usize) < end;
            let start = if last { from.at as usize } else { 0 };
            // Statement `i` is at point `i + 1`: these are those after `start` and before `end`.
            let between = &data.stmts[start.min(data.stmts.len())..(end - 1).min(data.stmts.len())];
            if between.len() > 200 {
                return false;
            }
            for statement in between {
                let (StatementKind::Assign(place, _) | StatementKind::SetDiscriminant(place, _)) =
                    &statement.kind
                else {
                    continue;
                };
                if through_pointer(place) {
                    if memory {
                        return false;
                    }
                } else if locals.contains(&place.local)
                    || memory && facts.info[place.local.index()].addressed
                {
                    return false;
                }
            }
            if last {
                return true;
            }
            let Some(before) = self.before[block as usize] else {
                return false;
            };
            let data = &body.blocks[before as usize];
            let Some(terminator) = &data.terminator else {
                return false;
            };
            match &terminator.kind {
                TerminatorKind::Goto(_)
                | TerminatorKind::SwitchInt { .. }
                | TerminatorKind::Assert { .. } => {}
                TerminatorKind::Call { destination, .. }
                    if !memory
                        && (through_pointer(destination)
                            || !locals.contains(&destination.local)) => {}
                _ => return false,
            }
            block = before;
            end = data.stmts.len() + 1;
        }
        false
    }
}

/// What a branch says about the local it depends on, from a block on.
fn conditions(
    cx: &Context<'_, '_>,
    body: &Body,
    computed: &Computed,
) -> FxHashMap<Local, Vec<(u32, u128)>> {
    let mut out: FxHashMap<Local, Vec<(u32, u128)>> = FxHashMap::default();
    for (index, before) in computed.before.iter().enumerate() {
        let Some(before) = *before else { continue };
        let Some(terminator) = &body.blocks[before as usize].terminator else {
            continue;
        };
        let at = BasicBlock(index as u32);
        let (operand, value) = match &terminator.kind {
            TerminatorKind::SwitchInt {
                discr,
                targets,
                otherwise,
            } => {
                let found = targets.iter().find(|(_, target)| *target == at);
                let value = match (found, targets.as_slice()) {
                    (Some((value, _)), _) => *value,
                    (None, [(value, _)])
                        if *otherwise == at
                            && *value <= 1
                            && discr.place().is_some_and(|place| {
                                place.is_local() && body.local_ty(place.local) == Ty::BOOL
                            }) =>
                    {
                        1 - *value
                    }
                    _ => continue,
                };
                (discr, value)
            }
            TerminatorKind::Assert {
                cond,
                expected,
                target,
                ..
            } if *target == at => (cond, *expected as u128),
            _ => continue,
        };
        if let Some(place) = operand.place()
            && place.is_local()
            && is_discrete(body.local_ty(place.local))
        {
            let bits = int_bits(body.local_ty(place.local), cx.pointer_width);
            let known = (index as u32, value & mask(bits));
            out.entry(place.local).or_default().push(known);
        }
    }
    out
}

struct Facts<'a> {
    info: &'a [Info],
    dominators: &'a Dominators,
}

impl Facts<'_> {
    /// Whether a local has the same value at `from` and wherever `from` always comes before.
    ///
    /// Every way from the program's start to a write that isn't always after `from` can avoid
    /// `from`. If a use could be reached from there without passing `from`, then `from` wouldn't
    /// always come before that use.
    fn stable(&self, local: Local, from: Point) -> bool {
        let info = &self.info[local.index()];
        !info.addressed
            && info.writes.len() <= 32
            && !info
                .writes
                .iter()
                .any(|&write| write == from || self.dominators.before(from, write))
    }

    /// Whether a place stays where it is.
    fn stable_place(&self, place: &Place, from: Point) -> bool {
        place
            .projection
            .iter()
            .enumerate()
            .all(|(i, element)| match element {
                PlaceElem::Deref => {
                    let prefix = &place.projection[..i];
                    !prefix.contains(&PlaceElem::Deref) && self.stable(place.local, from)
                }
                PlaceElem::Index(local) => self.stable(*local, from),
                _ => true,
            })
    }
}

fn propagate(body: &mut Body, cx: &Context<'_, '_>, release: bool) -> bool {
    let dominators = Dominators::new(body);
    let info = locals_info(body, &dominators);
    let facts = Facts {
        info: &info,
        dominators: &dominators,
    };
    let mut computed = Computed::default();
    if release {
        computed = Computed::new(body);
        for (index, block) in body.blocks.iter().enumerate() {
            for (i, statement) in block.stmts.iter().enumerate() {
                if let StatementKind::Assign(to, value) = &statement.kind
                    && to.is_local()
                    && info[to.local.index()].single
                    && let Some(computation) = Computation::new(body.local_ty(to.local), value)
                {
                    let point = Point {
                        block: index as u32,
                        at: i as u32 + 1,
                    };
                    let earlier = computed.of.entry(computation).or_default();
                    earlier.push((point, to.local));
                }
            }
        }
        computed.of.retain(|_, found| found.len() > 1);
    }
    let conditions = conditions(cx, body, &computed);
    let mut values: Vec<Option<Value>> = Vec::with_capacity(body.locals.len());
    for (index, info) in info.iter().enumerate() {
        let value = (info.single && index > body.arg_count)
            .then(|| info.writes[0])
            .and_then(|point| {
                let block = &body.blocks[point.block as usize];
                let statement = block.stmts.get((point.at as usize).checked_sub(1)?)?;
                let StatementKind::Assign(_, value) = &statement.kind else {
                    return None;
                };
                let local = Local(index as u32);
                let known = known_value(body, cx, &facts, local, value, point);
                if computed.of.is_empty()
                    || matches!(known, Some(Value::Local(_) | Value::Constant(_)))
                {
                    return known;
                }
                let same = Computation::new(body.local_ty(local), value)
                    .and_then(|computation| computed.find(body, &facts, &computation, point));
                same.map(Value::Local).or(known)
            });
        values.push(value);
    }
    let mut changed = false;
    let mut rewriter = Rewriter {
        cx,
        values: &values,
        changed: &mut changed,
    };
    let mut blocks = std::mem::take(&mut body.blocks);
    for (index, block) in blocks.iter_mut().enumerate() {
        if let Some(
            TerminatorKind::SwitchInt { discr: operand, .. }
            | TerminatorKind::Assert { cond: operand, .. },
        ) = block.terminator.as_mut().map(|block| &mut block.kind)
            && let Some(place) = operand.place()
            && place.is_local()
            && let Some(known) = conditions.get(&place.local)
            && info[place.local.index()].single
        {
            let here = Point {
                block: index as u32,
                at: 1,
            };
            let holds = |&&(block, _): &&(u32, u128)| {
                block == here.block || dominators.before(Point { block, at: 0 }, here)
            };
            if let Some(&(_, value)) = known.iter().find(holds) {
                *operand = scalar(body.local_ty(place.local), value);
                *rewriter.changed = true;
            }
        }
        for statement in &mut block.stmts {
            match &mut statement.kind {
                StatementKind::Assign(place, value) => {
                    rewriter.rvalue(body, value);
                    rewriter.place(place, false);
                }
                StatementKind::SetDiscriminant(place, _) => rewriter.place(place, false),
                _ => {}
            }
        }
        if let Some(terminator) = &mut block.terminator {
            visit::terminator_operands_mut(&mut terminator.kind, &mut |operand| {
                rewriter.operand(operand);
            });
            match &mut terminator.kind {
                TerminatorKind::Call { destination, .. } => rewriter.place(destination, false),
                TerminatorKind::Drop { place, .. } => rewriter.place(place, false),
                TerminatorKind::InlineAsm { operands, .. } => {
                    for operand in operands {
                        if let AsmOperand::Out { place, .. } | AsmOperand::InOut { place, .. } =
                            operand
                            && let Some(place) = place
                        {
                            rewriter.place(place, false);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    body.blocks = blocks;
    changed |= release && check_ranges(body, cx, &info);
    changed |= compare_directly(body, &values);
    changed
}

/// Decides comparisons with a constant that the other value can't reach, like that of a byte
/// with the length of a table of 256.
fn check_ranges(body: &mut Body, cx: &Context<'_, '_>, info: &[Info]) -> bool {
    let limit = |ty: Ty| match ty.kind() {
        TyKind::Bool => Some(1),
        TyKind::Uint(_) => Some(mask(int_bits(ty, cx.pointer_width))),
        _ => None,
    };
    let definition = |local: Local| {
        let info = &info.get(local.index()).filter(|info| info.single)?;
        let write = info.writes[0];
        let block = &body.blocks[write.block as usize];
        match &block.stmts.get((write.at as usize).checked_sub(1)?)?.kind {
            StatementKind::Assign(to, value) if to.is_local() && to.local == local => Some(value),
            _ => None,
        }
    };
    let whole = |operand: &Operand| {
        let place = operand.place().filter(|place| place.is_local())?;
        Some(place.local)
    };
    // The largest value, looking through a few casts.
    let largest = |mut local: Local| {
        let mut most = limit(body.local_ty(local))?;
        for _ in 0..4 {
            match definition(local) {
                Some(Rvalue::BinaryOp(BinOp::BitAnd, a, b)) => {
                    let known = known_scalar(a).or_else(|| known_scalar(b));
                    return Some(known.map_or(most, |(_, value)| most.min(value)));
                }
                Some(Rvalue::BinaryOp(BinOp::Rem, _, by)) => {
                    let by = known_scalar(by).filter(|(_, by)| *by != 0);
                    return Some(by.map_or(most, |(_, by)| most.min(by - 1)));
                }
                Some(Rvalue::Cast(CastKind::IntToInt, from, _)) => {
                    let Some(from) = whole(from) else { break };
                    let Some(limit) = limit(body.local_ty(from)) else {
                        break;
                    };
                    // One that cuts something off says nothing about the rest.
                    if limit > most {
                        break;
                    }
                    most = limit;
                    local = from;
                }
                _ => break,
            }
        }
        Some(most)
    };
    let mut found = Vec::new();
    for (index, block) in body.blocks.iter().enumerate() {
        for (at, statement) in block.stmts.iter().enumerate() {
            let StatementKind::Assign(_, Rvalue::BinaryOp(op, a, b)) = &statement.kind else {
                continue;
            };
            let (Some(local), Some((_, with))) = (whole(a), known_scalar(b)) else {
                continue;
            };
            if !matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) || with == 0 {
                continue;
            }
            let Some(most) = largest(local) else { continue };
            let holds = match op {
                BinOp::Lt if most < with => true,
                BinOp::Le if most <= with => true,
                BinOp::Ge if most < with => false,
                BinOp::Gt if most <= with => false,
                _ => continue,
            };
            found.push((index, at, holds));
        }
    }
    for &(index, at, holds) in &found {
        if let StatementKind::Assign(_, value) = &mut body.blocks[index].stmts[at].kind {
            *value = Rvalue::Use(scalar(Ty::BOOL, holds as u128));
        }
    }
    !found.is_empty()
}

/// What a comparison of the order of two values with a number says about the values.
fn order_test(op: BinOp, number: i8) -> Option<BinOp> {
    let holds = |order: i8| match op {
        BinOp::Eq => Some(order == number),
        BinOp::Ne => Some(order != number),
        BinOp::Lt => Some(order < number),
        BinOp::Le => Some(order <= number),
        BinOp::Gt => Some(order > number),
        BinOp::Ge => Some(order >= number),
        _ => None,
    };
    match (holds(-1)?, holds(0)?, holds(1)?) {
        (true, false, false) => Some(BinOp::Lt),
        (true, true, false) => Some(BinOp::Le),
        (false, true, false) => Some(BinOp::Eq),
        (true, false, true) => Some(BinOp::Ne),
        (false, true, true) => Some(BinOp::Ge),
        (false, false, true) => Some(BinOp::Gt),
        _ => None,
    }
}

/// Has branches on the order of two values that go two ways depend on one comparison.
fn compare_directly(body: &mut Body, values: &[Option<Value>]) -> bool {
    let mut changed = false;
    for index in 0..body.blocks.len() {
        let Some(Terminator {
            kind:
                TerminatorKind::SwitchInt {
                    discr: Operand::Copy(place) | Operand::Move(place),
                    targets,
                    otherwise,
                },
            span,
        }) = &body.blocks[index].terminator
        else {
            continue;
        };
        let (Some(Some(Value::Order(first, second))), [(number, target)]) =
            (values.get(place.local.index()), targets.as_slice())
        else {
            continue;
        };
        if !place.is_local() {
            continue;
        }
        let Some(op) = order_test(BinOp::Eq, *number as u8 as i8) else {
            continue;
        };
        let value = Rvalue::BinaryOp(op, first.clone(), second.clone());
        let (target, otherwise, span) = (*target, *otherwise, *span);
        let holds = Local(body.locals.len() as u32);
        body.locals.push(LocalDecl {
            ty: Ty::BOOL,
            mutable: false,
            name: None,
            span,
        });
        let block = &mut body.blocks[index];
        let kind = StatementKind::Assign(Place::local(holds), value);
        block.stmts.push(Statement { kind, span });
        let kind = TerminatorKind::SwitchInt {
            discr: Operand::Copy(Place::local(holds)),
            targets: vec![(0, otherwise)],
            otherwise: target,
        };
        block.terminator = Some(Terminator { kind, span });
        changed = true;
    }
    changed
}

pub(crate) fn is_pointer(ty: Ty) -> bool {
    matches!(ty.kind(), TyKind::Ref(..) | TyKind::RawPtr(..))
}

/// Whether values of the types are the same bits with the same meaning.
pub(crate) fn same_value(a: Ty, b: Ty) -> bool {
    let pointee = |ty: Ty| match *ty.kind() {
        TyKind::Ref(inner, _) | TyKind::RawPtr(inner, _) => Some(inner),
        _ => None,
    };
    a == b || pointee(a).is_some_and(|inner| pointee(b) == Some(inner))
}

fn is_plain(constant: &Constant) -> bool {
    matches!(
        constant.kind,
        ConstValue::Scalar(_)
            | ConstValue::ZeroSized
            | ConstValue::StaticRef(_)
            | ConstValue::Bytes(_)
    )
}

fn known_value(
    body: &Body,
    cx: &Context<'_, '_>,
    facts: &Facts<'_>,
    local: Local,
    value: &Rvalue,
    point: Point,
) -> Option<Value> {
    let ty = body.local_ty(local);
    let known = |operand: &Operand| match operand {
        Operand::Constant(constant) => is_plain(constant),
        Operand::Copy(place) | Operand::Move(place) => {
            place.is_local() && facts.stable(place.local, point)
        }
    };
    match value {
        // The discriminants of `Ordering` are what it is made of.
        Rvalue::Discriminant(place)
        | Rvalue::Cast(CastKind::IntToInt, Operand::Copy(place) | Operand::Move(place), Ty::I8)
            if place.is_local() && matches!(body.local_ty(place.local).kind(), TyKind::Adt(..)) =>
        {
            let info = &facts.info[place.local.index()];
            let write = info.single.then(|| info.writes[0])?;
            let block = &body.blocks[write.block as usize];
            let statement = block.stmts.get((write.at as usize).checked_sub(1)?)?;
            match &statement.kind {
                StatementKind::Assign(_, value @ Rvalue::BinaryOp(BinOp::Cmp, ..)) => {
                    known_value(body, cx, facts, place.local, value, write)
                }
                _ => None,
            }
        }
        Rvalue::Use(Operand::Constant(constant)) => {
            (is_plain(constant) && constant.ty == ty).then(|| Value::Constant((**constant).clone()))
        }
        Rvalue::Use(Operand::Copy(place) | Operand::Move(place)) | Rvalue::CopyForDeref(place) => {
            (place.is_local()
                && place.local != local
                && facts.stable(place.local, point)
                && same_value(body.local_ty(place.local), ty))
            .then_some(Value::Local(place.local))
        }
        Rvalue::Ref(_, place) | Rvalue::RawPtr(_, place) => {
            facts.stable_place(place, point).then(|| {
                let pointer = (place.projection == [PlaceElem::Deref]
                    && same_value(body.local_ty(place.local), ty))
                .then_some(place.local);
                Value::Address(place.clone(), pointer)
            })
        }
        Rvalue::Cast(CastKind::Unsize, Operand::Copy(from) | Operand::Move(from), _) => {
            let pointee = |ty: Ty| match *ty.kind() {
                TyKind::Ref(inner, _) | TyKind::RawPtr(inner, _) => Some(inner),
                _ => None,
            };
            if !from.is_local() || !facts.stable(from.local, point) {
                return None;
            }
            let array = pointee(body.local_ty(from.local))?;
            match (*array.kind(), *pointee(ty)?.kind()) {
                (TyKind::Array(_, count), TyKind::Slice(_)) => {
                    Some(Value::Slice(from.local, count.try_to_usize()?))
                }
                _ => None,
            }
        }
        Rvalue::Cast(CastKind::PtrToPtr | CastKind::Transmute, from, _)
            if from.place().is_some_and(|from| {
                from.is_local() && from.local != local && facts.stable(from.local, point)
            }) =>
        {
            let from = from.place()?.local;
            Some(if same_value(body.local_ty(from), ty) {
                Value::Local(from)
            } else {
                Value::Cast(from)
            })
        }
        Rvalue::BinaryOp(BinOp::Cmp, a, b) => {
            (known(a) && known(b)).then(|| Value::Order(a.clone(), b.clone()))
        }
        Rvalue::Aggregate(AggregateKind::RawPtr(..), operands) => {
            let part = |i: usize| operands.get(i).filter(|part| known(part)).cloned();
            Some(Value::Wide(part(0), part(1)))
        }
        Rvalue::Aggregate(kind, operands) => {
            let variant = match kind {
                AggregateKind::Tuple | AggregateKind::Closure(..) => None,
                AggregateKind::Adt(def, variant, _, None) => {
                    let adt = cx.tcx.adt_def(*def);
                    if adt.is_union() || adt.repr.simd {
                        return None;
                    }
                    adt.is_enum().then_some(*variant)
                }
                _ => return None,
            };
            let operands = operands.iter().map(|operand| match operand {
                Operand::Constant(constant) => is_plain(constant).then(|| operand.clone()),
                Operand::Copy(place) | Operand::Move(place) => (place.is_local()
                    && facts.stable(place.local, point))
                .then(|| Operand::Copy(place.clone())),
            });
            Some(Value::Aggregate(variant, kind.clone(), operands.collect()))
        }
        _ => None,
    }
}

struct Rewriter<'a, 'c, 't, 'h> {
    cx: &'c Context<'t, 'h>,
    values: &'a [Option<Value>],
    changed: &'a mut bool,
}

impl Rewriter<'_, '_, '_, '_> {
    /// Follows a place to where its parts come from. What the value of a local is only helps
    /// if the place is `read`, or goes on from there through a pointer.
    fn place(&mut self, place: &mut Place, read: bool) {
        // Values only refer to earlier ones, but there is no need to depend on that.
        for _ in 0..64 {
            let Some(value) = &self.values[place.local.index()] else {
                break;
            };
            let projection = &place.projection;
            let (from, skip) = match value {
                Value::Local(local) if read || through_pointer(place) => (Place::local(*local), 0),
                Value::Address(target, _) if projection.first() == Some(&PlaceElem::Deref) => {
                    (target.clone(), 1)
                }
                Value::Slice(array, _)
                    if matches!(
                        projection.as_slice(),
                        [
                            PlaceElem::Deref,
                            PlaceElem::Index(_)
                                | PlaceElem::ConstantIndex {
                                    from_end: false,
                                    ..
                                },
                            ..
                        ]
                    ) =>
                {
                    (Place::local(*array), 0)
                }
                Value::Aggregate(variant, _, operands) if read || through_pointer(place) => {
                    let (field, skip) = match (variant, projection.as_slice()) {
                        (None, [PlaceElem::Field(field, _), ..]) => (*field, 1),
                        (
                            Some(variant),
                            [
                                PlaceElem::Downcast(downcast),
                                PlaceElem::Field(field, _),
                                ..,
                            ],
                        ) if variant == downcast => (*field, 2),
                        _ => break,
                    };
                    match operands.get(field as usize) {
                        Some(Some(Operand::Copy(from))) => (from.clone(), skip),
                        _ => break,
                    }
                }
                _ => break,
            };
            let mut new = from;
            new.projection.extend_from_slice(&projection[skip..]);
            *place = new;
            *self.changed = true;
        }
        for i in 0..place.projection.len() {
            let PlaceElem::Index(local) = &mut place.projection[i] else {
                continue;
            };
            while let Some(Value::Local(from)) = &self.values[local.index()] {
                *local = *from;
                *self.changed = true;
            }
            if let Some(Value::Constant(Constant {
                kind: ConstValue::Scalar(index),
                ..
            })) = &self.values[local.index()]
                && *index < u32::MAX as u128
            {
                place.projection[i] = PlaceElem::ConstantIndex {
                    offset: *index as u64,
                    min_length: *index as u64 + 1,
                    from_end: false,
                };
                *self.changed = true;
            }
        }
    }

    fn operand(&mut self, operand: &mut Operand) {
        let (Operand::Copy(place) | Operand::Move(place)) = operand else {
            return;
        };
        self.place(place, true);
        let constant = match (
            &self.values[place.local.index()],
            place.projection.as_slice(),
        ) {
            (Some(Value::Constant(constant)), []) => Some(constant),
            // Borrowing what a pointer points to gives the pointer.
            (Some(Value::Address(_, Some(pointer))), []) => {
                *place = Place::local(*pointer);
                *self.changed = true;
                return self.operand(operand);
            }
            (Some(Value::Aggregate(None, _, operands)), [PlaceElem::Field(field, _)]) => {
                known_constant(operands, *field)
            }
            (
                Some(Value::Aggregate(Some(variant), _, operands)),
                [PlaceElem::Downcast(downcast), PlaceElem::Field(field, _)],
            ) if variant == downcast => known_constant(operands, *field),
            _ => None,
        };
        if let Some(constant) = constant {
            *operand = Operand::Constant(Box::new(constant.clone()));
            *self.changed = true;
        }
    }

    fn size(&self, ty: Ty) -> Option<u64> {
        (self.cx.size)(ty)
    }

    /// The aggregate that a local is a copy of.
    fn whole(&self, local: Local) -> Option<Rvalue> {
        let Some(Value::Aggregate(_, kind, operands)) = &self.values[local.index()] else {
            return None;
        };
        let operands = operands.iter().cloned().collect::<Option<Vec<_>>>()?;
        (operands.len() <= MAX_FIELDS).then(|| Rvalue::Aggregate(kind.clone(), operands))
    }

    /// Does two casts, or what comes before a cast, in one step.
    fn cast(&self, body: &Body, kind: CastKind, operand: &Operand, to: Ty) -> Option<Rvalue> {
        let place = operand.place().filter(|place| place.is_local())?;
        let ty = body.local_ty(place.local);
        let (size, new_size) = (self.size(ty)?, self.size(to)?);
        match &self.values[place.local.index()] {
            Some(Value::Cast(from)) => {
                let from_ty = body.local_ty(*from);
                let from_size = self.size(from_ty)?;
                let from = Operand::Copy(Place::local(*from));
                if from_size == size && size == new_size {
                    return Some(if from_ty == to {
                        Rvalue::Use(from)
                    } else if is_pointer(from_ty) && is_pointer(to) {
                        Rvalue::Cast(CastKind::PtrToPtr, from, to)
                    } else {
                        Rvalue::Cast(CastKind::Transmute, from, to)
                    });
                }
                // One of them drops the metadata.
                (is_pointer(from_ty) && is_pointer(to) && new_size == 8)
                    .then(|| Rvalue::Cast(CastKind::PtrToPtr, from, to))
            }
            Some(Value::Slice(array, _))
                if kind == CastKind::PtrToPtr && size == 16 && new_size == 8 =>
            {
                let from = Operand::Copy(Place::local(*array));
                Some(Rvalue::Cast(CastKind::PtrToPtr, from, to))
            }
            Some(Value::Wide(Some(address), _))
                if kind == CastKind::PtrToPtr && size == 16 && new_size == 8 =>
            {
                Some(Rvalue::Cast(CastKind::PtrToPtr, address.clone(), to))
            }
            Some(Value::Aggregate(None, _, operands)) if kind == CastKind::Transmute => {
                let [Some(only)] = operands.as_slice() else {
                    return None;
                };
                let from = only.place()?;
                let from_ty = body.local_ty(from.local);
                (self.size(from_ty)? == new_size).then(|| {
                    if from_ty == to {
                        Rvalue::Use(only.clone())
                    } else {
                        Rvalue::Cast(CastKind::Transmute, only.clone(), to)
                    }
                })
            }
            _ => None,
        }
    }

    fn rvalue(&mut self, body: &Body, value: &mut Rvalue) {
        if let Rvalue::CopyForDeref(place) = value {
            *value = Rvalue::Use(Operand::Copy(place.clone()));
        }
        visit::rvalue_operands_mut(value, &mut |operand| self.operand(operand));
        if let Rvalue::Ref(_, place) | Rvalue::RawPtr(_, place) = value {
            self.place(place, false);
        }
        if let Rvalue::Len(place) | Rvalue::Discriminant(place) = value {
            self.place(place, true);
        }
        let new = match value {
            Rvalue::Use(Operand::Copy(place) | Operand::Move(place)) if place.is_local() => {
                self.whole(place.local)
            }
            Rvalue::Cast(kind @ (CastKind::PtrToPtr | CastKind::Transmute), operand, to) => self
                .cast(body, *kind, operand, *to)
                .or_else(|| fold(self.cx, body, value)),
            Rvalue::BinaryOp(op, Operand::Copy(place) | Operand::Move(place), b)
                if place.is_local()
                    && matches!(self.values[place.local.index()], Some(Value::Order(..)))
                    && matches!(known_scalar(b), Some((Ty::I8, _))) =>
            {
                let (Some(Value::Order(first, second)), Some((_, value))) =
                    (&self.values[place.local.index()], known_scalar(b))
                else {
                    return;
                };
                order_test(*op, value as u8 as i8)
                    .map(|op| Rvalue::BinaryOp(op, first.clone(), second.clone()))
            }
            Rvalue::Discriminant(place) if place.is_local() => {
                let Some(Value::Aggregate(Some(variant), ..)) = &self.values[place.local.index()]
                else {
                    return;
                };
                discriminant(self.cx, body.local_ty(place.local), *variant)
            }
            Rvalue::Len(place) => match (
                &self.values[place.local.index()],
                place.projection.as_slice(),
            ) {
                (Some(Value::Slice(_, count)), [PlaceElem::Deref]) => {
                    Some(Rvalue::Use(scalar(Ty::USIZE, *count as u128)))
                }
                (Some(Value::Wide(_, Some(count))), [PlaceElem::Deref]) => {
                    Some(Rvalue::Use(count.clone()))
                }
                _ => match *urc_mir::mono::place_ty(self.cx.tcx, body, place).kind() {
                    TyKind::Array(_, count) => count
                        .try_to_usize()
                        .map(|count| Rvalue::Use(scalar(Ty::USIZE, count as u128))),
                    _ => None,
                },
            },
            Rvalue::UnaryOp(UnOp::PtrMetadata, Operand::Copy(place) | Operand::Move(place))
                if place.is_local() =>
            {
                match &self.values[place.local.index()] {
                    Some(Value::Slice(_, count)) => {
                        Some(Rvalue::Use(scalar(Ty::USIZE, *count as u128)))
                    }
                    Some(Value::Wide(_, Some(metadata))) => Some(Rvalue::Use(metadata.clone())),
                    // Another type of pointer with the same metadata.
                    Some(Value::Cast(from))
                        if is_pointer(body.local_ty(*from))
                            && self.size(body.local_ty(*from)) == Some(16) =>
                    {
                        let from = Operand::Copy(Place::local(*from));
                        Some(Rvalue::UnaryOp(UnOp::PtrMetadata, from))
                    }
                    Some(Value::Address(target, _))
                        if matches!(
                            urc_mir::mono::place_ty(self.cx.tcx, body, target).kind(),
                            TyKind::Slice(_) | TyKind::Str
                        ) =>
                    {
                        Some(Rvalue::Len(target.clone()))
                    }
                    _ => None,
                }
            }
            _ => fold(self.cx, body, value),
        };
        if let Some(new) = new {
            *value = new;
            *self.changed = true;
        }
    }
}

fn known_constant(operands: &[Option<Operand>], field: u32) -> Option<&Constant> {
    match operands.get(field as usize)?.as_ref()? {
        Operand::Constant(constant) => Some(constant),
        _ => None,
    }
}

fn scalar(ty: Ty, value: u128) -> Operand {
    Operand::constant(ty, ConstValue::Scalar(value))
}

/// The discriminant of a variant, as the type that `Rvalue::Discriminant` has.
fn discriminant(cx: &Context<'_, '_>, ty: Ty, variant: u32) -> Option<Rvalue> {
    let (ty, value) = variant_discriminant(cx, ty, variant)?;
    Some(Rvalue::Use(scalar(ty, value)))
}

fn variant_discriminant(cx: &Context<'_, '_>, ty: Ty, variant: u32) -> Option<(Ty, u128)> {
    let TyKind::Adt(def, _) = *ty.kind() else {
        return None;
    };
    let adt = cx.tcx.adt_def(def);
    let ty = urc_mir::discriminant_ty(&adt);
    let value = *urc_mir::discriminants(cx.tcx, &adt).get(variant as usize)?;
    Some((ty, value as u128 & mask(int_bits(ty, cx.pointer_width))))
}

// -----------------------------------------------------------------------------------------------
// Constants

fn mask(bits: u32) -> u128 {
    if bits >= 128 {
        u128::MAX
    } else {
        (1 << bits) - 1
    }
}

fn is_discrete(ty: Ty) -> bool {
    matches!(
        ty.kind(),
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_)
    )
}

fn known_scalar(operand: &Operand) -> Option<(Ty, u128)> {
    match operand {
        Operand::Constant(constant) => match constant.kind {
            ConstValue::Scalar(value) if is_discrete(constant.ty) => Some((constant.ty, value)),
            _ => None,
        },
        _ => None,
    }
}

/// The value of an operation on constants.
fn fold(cx: &Context<'_, '_>, body: &Body, value: &Rvalue) -> Option<Rvalue> {
    match value {
        Rvalue::BinaryOp(BinOp::Offset, pointer, count) => {
            (known_scalar(count)?.1 == 0).then(|| Rvalue::Use(pointer.clone()))
        }
        // Constants go second.
        Rvalue::BinaryOp(op, a, b)
            if known_scalar(a).is_some() && matches!(b, Operand::Copy(_) | Operand::Move(_)) =>
        {
            let op = match op {
                BinOp::Lt => BinOp::Gt,
                BinOp::Le => BinOp::Ge,
                BinOp::Gt => BinOp::Lt,
                BinOp::Ge => BinOp::Le,
                BinOp::Eq | BinOp::Ne => *op,
                BinOp::Add | BinOp::Mul | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => *op,
                _ => return None,
            };
            Some(Rvalue::BinaryOp(op, b.clone(), a.clone()))
        }
        Rvalue::BinaryOp(op, value @ (Operand::Copy(_) | Operand::Move(_)), b)
            if known_scalar(b).is_some() =>
        {
            let (ty, b) = known_scalar(b)?;
            let same = match op {
                BinOp::Add | BinOp::Sub | BinOp::BitOr | BinOp::BitXor => b == 0,
                BinOp::Shl | BinOp::Shr => b == 0,
                BinOp::Mul | BinOp::Div => b == 1,
                BinOp::BitAnd => {
                    ty.is_integral() && {
                        let all = mask(int_bits(ty, cx.pointer_width));
                        b & all == all
                    }
                }
                _ => false,
            };
            same.then(|| Rvalue::Use(value.clone()))
        }
        Rvalue::BinaryOp(op, a, b) => {
            let ((ty, a), (other, b)) = (known_scalar(a)?, known_scalar(b)?);
            let (ty, value, _) = fold_binary(cx, *op, ty, a, other, b)?;
            Some(Rvalue::Use(scalar(ty, value)))
        }
        Rvalue::CheckedBinaryOp(op, a, b) => {
            let ((ty, a), (other, b)) = (known_scalar(a)?, known_scalar(b)?);
            let (ty, value, overflow) = fold_binary(cx, *op, ty, a, other, b)?;
            let parts = vec![scalar(ty, value), scalar(Ty::BOOL, overflow as u128)];
            Some(Rvalue::Aggregate(AggregateKind::Tuple, parts))
        }
        Rvalue::UnaryOp(UnOp::PtrMetadata, Operand::Constant(constant)) => {
            let ConstValue::Bytes(bytes) = &constant.kind else {
                return None;
            };
            (is_pointer(constant.ty) && (cx.size)(constant.ty) == Some(16))
                .then(|| Rvalue::Use(scalar(Ty::USIZE, bytes.len() as u128)))
        }
        Rvalue::UnaryOp(op, a) => {
            let (ty, value) = known_scalar(a)?;
            let bits = int_bits(ty, cx.pointer_width);
            let value = match op {
                UnOp::Not => !value,
                UnOp::Neg => value.wrapping_neg(),
                UnOp::PtrMetadata => return None,
            };
            Some(Rvalue::Use(scalar(ty, value & mask(bits))))
        }
        Rvalue::Cast(CastKind::IntToInt, a, to) if is_discrete(*to) => {
            let (from, value) = known_scalar(a)?;
            let value = if from.is_signed() {
                sext(value, from, cx.pointer_width) as u128
            } else {
                value & mask(int_bits(from, cx.pointer_width))
            };
            let value = value & mask(int_bits(*to, cx.pointer_width));
            Some(Rvalue::Use(scalar(*to, value)))
        }
        Rvalue::Cast(CastKind::PtrToPtr | CastKind::Transmute | CastKind::IntToInt, a, to) => {
            let place = a.place()?;
            let from = urc_mir::mono::place_ty(cx.tcx, body, place);
            (from == *to).then(|| Rvalue::Use(a.clone()))
        }
        _ => None,
    }
}

fn fold_binary(
    cx: &Context<'_, '_>,
    op: BinOp,
    ty: Ty,
    a: u128,
    other: Ty,
    b: u128,
) -> Option<(Ty, u128, bool)> {
    let bits = int_bits(ty, cx.pointer_width);
    let (a, b) = (a & mask(bits), b & mask(int_bits(other, cx.pointer_width)));
    let signed = |value| sext(value, ty, cx.pointer_width);
    let order = if ty.is_signed() {
        signed(a).cmp(&signed(b))
    } else {
        a.cmp(&b)
    };
    if op.is_comparison() {
        let result = match op {
            BinOp::Eq => order.is_eq(),
            BinOp::Ne => order.is_ne(),
            BinOp::Lt => order.is_lt(),
            BinOp::Le => order.is_le(),
            BinOp::Gt => order.is_gt(),
            _ => order.is_ge(),
        };
        return Some((Ty::BOOL, result as u128, false));
    }
    let (value, overflow) = match op {
        BinOp::BitAnd => (a & b, false),
        BinOp::BitOr => (a | b, false),
        BinOp::BitXor => (a ^ b, false),
        BinOp::Add | BinOp::Sub | BinOp::Mul if ty.is_signed() => {
            let (a, b) = (signed(a), signed(b));
            let (value, overflow) = match op {
                BinOp::Add => a.overflowing_add(b),
                BinOp::Sub => a.overflowing_sub(b),
                _ => a.overflowing_mul(b),
            };
            let cut = value as u128 & mask(bits);
            (cut, overflow || signed(cut) != value)
        }
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            let (value, overflow) = match op {
                BinOp::Add => a.overflowing_add(b),
                BinOp::Sub => a.overflowing_sub(b),
                _ => a.overflowing_mul(b),
            };
            let cut = value & mask(bits);
            (cut, overflow || cut != value)
        }
        BinOp::Shl | BinOp::Shr if bits > 1 => {
            let count = (b as u32) & (bits - 1);
            let value = match op {
                BinOp::Shl => a << count,
                _ if ty.is_signed() => (signed(a) >> count) as u128,
                _ => a >> count,
            };
            (value & mask(bits), b >= bits as u128 || other.is_signed())
        }
        BinOp::Div | BinOp::Rem if b != 0 && !ty.is_signed() => {
            (if op == BinOp::Div { a / b } else { a % b }, false)
        }
        _ => return None,
    };
    // A negative count overflows too: leave that to the program.
    if matches!(op, BinOp::Shl | BinOp::Shr) && other.is_signed() {
        return None;
    }
    Some((ty, value, overflow))
}

/// Decides branches on constants, also on those only known on the way from one block.
fn fold_blocks(body: &mut Body, cx: &Context<'_, '_>, release: bool) -> bool {
    let mut addressed = vec![false; body.locals.len()];
    for_each_place(body, &mut |_, _, place, usage| {
        if usage == PlaceUse::Address && !through_pointer(place) {
            addressed[place.local.index()] = true;
        }
    });
    let mut changed = false;
    for index in 0..body.blocks.len() {
        let mut block = std::mem::replace(
            &mut body.blocks[index],
            BasicBlockData {
                scope: Scope::default(),
                stmts: Vec::new(),
                terminator: None,
            },
        );
        let mut known = Known::default();
        for statement in &mut block.stmts {
            changed |= known.statement(cx, body, statement, &addressed);
        }
        if let Some(terminator) = &mut block.terminator {
            visit::terminator_operands_mut(&mut terminator.kind, &mut |operand| {
                changed |= known.replace(operand);
            });
            visit::terminator_places_mut(&mut terminator.kind, &mut |place, usage| {
                changed |= known.follow(place, usage);
            });
            if release {
                changed |= avoid_unreachable(body, &mut terminator.kind);
            }
            // Nothing follows a call that doesn't return.
            if let TerminatorKind::Call {
                destination,
                target: target @ Some(_),
                ..
            } = &mut terminator.kind
                && destination.is_local()
                && body.local_ty(destination.local) == Ty::NEVER
            {
                *target = None;
                changed = true;
            }
            if let TerminatorKind::Call {
                target: Some(target),
                ..
            } = terminator.kind
                && let Some(statement) = (cx.replace_call)(&terminator.kind)
            {
                block.stmts.extend(statement.map(|kind| Statement {
                    kind,
                    span: terminator.span,
                }));
                terminator.kind = TerminatorKind::Goto(target);
                changed = true;
            }
            if let Some(target) = decided(cx, &terminator.kind) {
                terminator.kind = TerminatorKind::Goto(target);
                changed = true;
            }
        }
        // Where the next block's decision is already known, go right to what follows it.
        for _ in 0..8 {
            let Some(Terminator {
                kind: TerminatorKind::Goto(next),
                ..
            }) = block.terminator
            else {
                break;
            };
            let follow = &body.blocks[next.index()];
            if next.index() == index || follow.stmts.len() > 3 {
                break;
            }
            let Some(terminator) = &follow.terminator else {
                break;
            };
            if !matches!(
                terminator.kind,
                TerminatorKind::SwitchInt { .. } | TerminatorKind::Assert { .. }
            ) {
                break;
            }
            let mut ahead = known.clone();
            let mut stmts = follow.stmts.clone();
            for statement in &mut stmts {
                ahead.statement(cx, body, statement, &addressed);
            }
            let mut kind = terminator.kind.clone();
            visit::terminator_operands_mut(&mut kind, &mut |operand| {
                ahead.replace(operand);
            });
            let Some(target) = decided(cx, &kind) else {
                break;
            };
            block.stmts.extend(stmts);
            block.terminator = Some(Terminator {
                kind: TerminatorKind::Goto(target),
                span: terminator.span,
            });
            known = ahead;
            changed = true;
        }
        // A decision on what this block has just found out needs no block of its own.
        if release
            && let Some(Terminator {
                kind: TerminatorKind::Goto(next),
                ..
            }) = block.terminator
            && next.index() != index
            && let follow = &body.blocks[next.index()]
            && follow.stmts.is_empty()
            && let Some(terminator) = &follow.terminator
            && let TerminatorKind::SwitchInt {
                discr: Operand::Copy(place) | Operand::Move(place),
                ..
            } = &terminator.kind
            && place.is_local()
            && matches!(
                block.stmts.last().map(|statement| &statement.kind),
                Some(StatementKind::Assign(to, _)) if to == place
            )
        {
            block.terminator = Some(terminator.clone());
            changed = true;
        }
        body.blocks[index] = block;
    }
    changed
}

/// Forgets about the ways of a branch that the program promises not to take.
fn avoid_unreachable(body: &Body, terminator: &mut TerminatorKind) -> bool {
    let TerminatorKind::SwitchInt {
        targets, otherwise, ..
    } = terminator
    else {
        return false;
    };
    let never = |target: &BasicBlock| {
        let block = &body.blocks[target.index()];
        block.stmts.is_empty()
            && matches!(
                block.terminator.as_ref().map(|terminator| &terminator.kind),
                Some(TerminatorKind::Unreachable)
            )
    };
    if !never(otherwise) {
        let before = targets.len();
        targets.retain(|(_, target)| !never(target));
        return targets.len() != before;
    }
    match targets.pop() {
        Some((_, target)) => {
            *otherwise = target;
            true
        }
        None => false,
    }
}

/// Where a terminator goes if it depends on a constant.
fn decided(cx: &Context<'_, '_>, terminator: &TerminatorKind) -> Option<BasicBlock> {
    match terminator {
        TerminatorKind::SwitchInt {
            discr,
            targets,
            otherwise,
        } => {
            if targets.iter().all(|(_, target)| target == otherwise) {
                return Some(*otherwise);
            }
            let (ty, value) = known_scalar(discr)?;
            let mask = mask(int_bits(ty, cx.pointer_width));
            let mut targets = targets.iter();
            let found = targets.find(|(target, _)| *target & mask == value & mask);
            Some(found.map_or(*otherwise, |(_, target)| *target))
        }
        TerminatorKind::Assert {
            cond,
            expected,
            target,
            ..
        } => ((known_scalar(cond)?.1 != 0) == *expected).then_some(*target),
        _ => None,
    }
}

/// The constants that locals have at some point of a block, or the locals they are the same as.
#[derive(Clone, Default)]
struct Known {
    values: Vec<(Local, Operand)>,
}

const MAX_KNOWN: usize = 32;

impl Known {
    fn forget(&mut self, local: Local) {
        self.values.retain(|(known, value)| {
            *known != local && value.place().is_none_or(|place| place.local != local)
        });
    }

    fn find(&self, local: Local) -> Option<&Operand> {
        let mut values = self.values.iter();
        values
            .find(|(known, _)| *known == local)
            .map(|(_, value)| value)
    }

    fn replace(&self, operand: &mut Operand) -> bool {
        if let Operand::Copy(place) | Operand::Move(place) = operand
            && place.is_local()
            && let Some(value @ Operand::Constant(_)) = self.find(place.local)
        {
            *operand = value.clone();
            return true;
        }
        false
    }

    /// Uses what a local is a copy of in its place.
    fn follow(&self, place: &mut Place, usage: PlaceUse) -> bool {
        let mut changed = false;
        if (usage == PlaceUse::Read || through_pointer(place))
            && let Some(Operand::Copy(from)) = self.find(place.local)
        {
            place.local = from.local;
            changed = true;
        }
        for element in &mut place.projection {
            if let PlaceElem::Index(local) = element
                && let Some(Operand::Copy(from)) = self.find(*local)
            {
                *local = from.local;
                changed = true;
            }
        }
        changed
    }

    /// Fills in what is known, and learns from the statement.
    fn statement(
        &mut self,
        cx: &Context<'_, '_>,
        body: &Body,
        statement: &mut Statement,
        addressed: &[bool],
    ) -> bool {
        let mut changed = false;
        if !self.values.is_empty() {
            visit::statement_places_mut(statement, &mut |place, usage| {
                changed |= self.follow(place, usage);
            });
        }
        match &mut statement.kind {
            StatementKind::Assign(place, value) => {
                visit::rvalue_operands_mut(value, &mut |operand| changed |= self.replace(operand));
                if let Some(new) = fold(cx, body, value) {
                    *value = new;
                    changed = true;
                }
                if through_pointer(place) {
                    return changed;
                }
                self.forget(place.local);
                if !place.is_local()
                    || addressed[place.local.index()]
                    || self.values.len() >= MAX_KNOWN
                {
                    return changed;
                }
                let ty = body.local_ty(place.local);
                match value {
                    Rvalue::Use(operand @ Operand::Constant(_)) => {
                        if known_scalar(operand).is_some_and(|(known, _)| known == ty) {
                            self.values.push((place.local, operand.clone()));
                        }
                    }
                    Rvalue::Use(Operand::Copy(from) | Operand::Move(from)) => {
                        let small = is_discrete(ty) || ty.is_float() || is_pointer(ty);
                        if small
                            && from.is_local()
                            && from.local != place.local
                            && !addressed[from.local.index()]
                            && same_value(body.local_ty(from.local), ty)
                        {
                            let from = Operand::Copy(from.clone());
                            self.values.push((place.local, from));
                        }
                    }
                    _ => {}
                }
            }
            StatementKind::SetDiscriminant(place, _) => self.forget(place.local),
            StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                self.forget(*local)
            }
            StatementKind::Nop => {}
        }
        changed
    }
}

/// Has values go right to the local that they are copied to next.
fn write_directly(body: &mut Body) -> bool {
    let count = body.locals.len();
    let mut addressed = vec![false; count];
    let (mut reads, mut writes) = (vec![0u32; count], vec![0u32; count]);
    writes[..=body.arg_count].fill(2);
    for_each_place(body, &mut |_, _, place, usage| {
        let index = place.local.index();
        let written = matches!(usage, PlaceUse::Write | PlaceUse::WriteTag);
        if through_pointer(place) || !written {
            reads[index] += 1;
        } else {
            writes[index] += 1;
        }
        addressed[index] |= usage == PlaceUse::Address && !through_pointer(place);
        for element in &place.projection {
            if let PlaceElem::Index(local) = element {
                reads[local.index()] += 1;
            }
        }
    });
    let mut changed = false;
    for block in &mut body.blocks {
        for at in 1..block.stmts.len() {
            let (before, rest) = block.stmts.split_at_mut(at);
            let StatementKind::Assign(to, Rvalue::Use(Operand::Copy(from) | Operand::Move(from))) =
                &rest[0].kind
            else {
                continue;
            };
            let (to, from) = (to.local, from.local);
            let StatementKind::Assign(whole, Rvalue::Use(operand)) = &rest[0].kind else {
                continue;
            };
            if !whole.is_local()
                || !operand.place().is_some_and(Place::is_local)
                || to == from
                || (reads[from.index()], writes[from.index()]) != (1, 1)
                || addressed[from.index()]
                || addressed[to.index()]
                || body.locals[to.index()].ty != body.locals[from.index()].ty
            {
                continue;
            }
            for statement in before.iter_mut().rev().take(32) {
                if let StatementKind::Assign(place, value) = &mut statement.kind
                    && place.is_local()
                    && place.local == from
                {
                    let mut same = false;
                    visit::rvalue_places(value, &mut |place, _| same |= place.mentions(to));
                    // These can write a part before they have read everything.
                    if !same || matches!(value, Rvalue::Use(_) | Rvalue::BinaryOp(..)) {
                        place.local = to;
                        rest[0].kind = StatementKind::Nop;
                        changed = true;
                    }
                    break;
                }
                let mut used = false;
                visit::statement_places(statement, &mut |place, _| used |= place.mentions(to));
                if used {
                    break;
                }
            }
        }
    }
    changed
}

// -----------------------------------------------------------------------------------------------
// Aggregates

/// How a local is taken apart.
enum Split {
    /// Into its fields, which start at this local.
    Fields(Vec<Ty>, Local),
    /// Into the discriminant and the fields of its variants that something uses.
    Variants(Ty, Local, Vec<((u32, u32), Local)>),
}

const MAX_FIELDS: usize = 8;

/// The fields of a value that is no more than those.
fn fields(cx: &Context<'_, '_>, ty: Ty) -> Option<Vec<Ty>> {
    let fields = match *ty.kind() {
        TyKind::Tuple(types) => types.as_slice().to_vec(),
        TyKind::Closure(_, args) => urc_ty::traits::closure_upvars_from_args(args)?,
        TyKind::Adt(def, args) => {
            let adt = cx.tcx.adt_def(def);
            if !adt.is_struct() || adt.is_box || adt.repr.simd {
                return None;
            }
            let fields = &adt.non_enum_variant().fields;
            if fields.len() > MAX_FIELDS {
                return None;
            }
            fields
                .iter()
                .map(|field| urc_mir::normalize_erasing(cx.tcx, field.ty.subst(args)))
                .collect()
        }
        _ => return None,
    };
    (!fields.is_empty() && fields.len() <= MAX_FIELDS).then_some(fields)
}

/// Replaces locals that are only used by their fields with a local for each.
fn split_aggregates(body: &mut Body, cx: &Context<'_, '_>) -> bool {
    #[derive(Clone, Default)]
    struct Uses {
        /// Something needs all of it in one place.
        whole: bool,
        fields: Vec<(u32, u32, Ty)>,
        /// Uses of single fields.
        single: u32,
        copies: u32,
        inspected: bool,
        /// How many operands make one.
        operands: Option<usize>,
    }
    let count = body.locals.len();
    let mut uses = vec![Uses::default(); count];
    uses[..=body.arg_count]
        .iter_mut()
        .for_each(|uses| uses.whole = true);
    let note = |uses: &mut Vec<Uses>, place: &Place, usage: PlaceUse| {
        let uses = &mut uses[place.local.index()];
        match place.projection.as_slice() {
            [PlaceElem::Field(..), ..] if usage == PlaceUse::Address && !through_pointer(place) => {
                uses.whole = true
            }
            [PlaceElem::Field(..), ..] => uses.single += 1,
            [PlaceElem::Downcast(_), ..]
                if usage == PlaceUse::Address && !through_pointer(place) =>
            {
                uses.whole = true
            }
            [
                PlaceElem::Downcast(variant),
                PlaceElem::Field(field, ty),
                ..,
            ] => {
                uses.single += 1;
                if !uses
                    .fields
                    .iter()
                    .any(|(v, f, _)| (v, f) == (variant, field))
                {
                    uses.fields.push((*variant, *field, *ty));
                }
            }
            _ => uses.whole = true,
        }
    };
    for block in &body.blocks {
        for statement in &block.stmts {
            match &statement.kind {
                StatementKind::Assign(to, value) => {
                    match value {
                        Rvalue::Use(Operand::Copy(from) | Operand::Move(from)) => {
                            // Its parts would change while they are still needed.
                            uses[to.local.index()].whole |= from.mentions(to.local);
                            for place in [from, to] {
                                if place.is_local() {
                                    uses[place.local.index()].copies += 1;
                                } else {
                                    let usage = if std::ptr::eq(place, to) {
                                        PlaceUse::Write
                                    } else {
                                        PlaceUse::Read
                                    };
                                    note(&mut uses, place, usage);
                                }
                            }
                            continue;
                        }
                        Rvalue::Discriminant(place) if place.is_local() => {
                            uses[place.local.index()].inspected = true;
                        }
                        Rvalue::Aggregate(kind, operands) => {
                            visit::rvalue_places(value, &mut |place, usage| {
                                note(&mut uses, place, usage)
                            });
                            let plain = match kind {
                                AggregateKind::Tuple | AggregateKind::Closure(..) => true,
                                AggregateKind::Adt(.., active) => active.is_none(),
                                _ => false,
                            };
                            let own = operands.iter().filter_map(Operand::place);
                            if to.is_local()
                                && plain
                                && !{ own }.any(|place| place.mentions(to.local))
                            {
                                let uses = &mut uses[to.local.index()];
                                let count = *uses.operands.get_or_insert(operands.len());
                                uses.whole |= matches!(kind, AggregateKind::Adt(def, ..)
                                    if cx.tcx.adt_def(*def).is_struct())
                                    && count != operands.len();
                                continue;
                            }
                        }
                        _ => visit::rvalue_places(value, &mut |place, usage| {
                            note(&mut uses, place, usage)
                        }),
                    }
                    note(&mut uses, to, PlaceUse::Write);
                }
                _ => visit::statement_places(statement, &mut |place, usage| {
                    note(&mut uses, place, usage)
                }),
            }
        }
        if let Some(terminator) = &block.terminator {
            visit::terminator_places(&terminator.kind, &mut |place, usage| {
                note(&mut uses, place, usage)
            });
        }
    }
    let mut splits: Vec<Option<Split>> = Vec::with_capacity(count);
    let mut any = false;
    for (index, uses) in uses.iter().enumerate() {
        let decl = &body.locals[index];
        let (ty, span) = (decl.ty, decl.span);
        let first = body.locals.len() as u32;
        let split = if uses.whole || (uses.single == 0 && !uses.inspected) {
            None
        } else if let TyKind::Adt(def, _) = *ty.kind()
            && cx.tcx.adt_def(def).is_enum()
        {
            (uses.copies == 0 && uses.fields.len() <= 2 * MAX_FIELDS).then(|| {
                let discriminant = urc_mir::discriminant_ty(&cx.tcx.adt_def(def));
                let names = (first + 1..).map(Local);
                let fields = uses.fields.iter().zip(names);
                let fields = fields
                    .map(|((variant, field, _), local)| ((*variant, *field), local))
                    .collect();
                Split::Variants(discriminant, Local(first), fields)
            })
        } else if uses.fields.is_empty() && !uses.inspected && uses.single > 0 {
            fields(cx, ty)
                .filter(|fields| uses.operands.is_none_or(|count| count == fields.len()))
                .map(|fields| Split::Fields(fields, Local(first)))
        } else {
            None
        };
        let types: Vec<Ty> = match &split {
            Some(Split::Fields(fields, _)) => fields.clone(),
            Some(Split::Variants(discriminant, ..)) => {
                let fields = uses.fields.iter().map(|(_, _, ty)| *ty);
                std::iter::once(*discriminant).chain(fields).collect()
            }
            None => Vec::new(),
        };
        any |= split.is_some();
        body.locals.extend(types.into_iter().map(|ty| LocalDecl {
            ty,
            mutable: true,
            name: None,
            span,
        }));
        splits.push(split);
    }
    if !any {
        return false;
    }
    let of = |local: Local| splits.get(local.index()).and_then(Option::as_ref);
    let mut rename = |place: &mut Place, _: PlaceUse| {
        let new = match (of(place.local), place.projection.as_slice()) {
            (Some(Split::Fields(_, first)), [PlaceElem::Field(field, _), ..]) => {
                Some((Local(first.0 + field), 1))
            }
            (
                Some(Split::Variants(_, _, fields)),
                [PlaceElem::Downcast(variant), PlaceElem::Field(field, _), ..],
            ) => {
                let mut fields = fields.iter();
                fields
                    .find(|(name, _)| *name == (*variant, *field))
                    .map(|(_, local)| (*local, 2))
            }
            _ => None,
        };
        if let Some((local, skip)) = new {
            place.local = local;
            place.projection.drain(..skip);
        }
    };
    let mut blocks = std::mem::take(&mut body.blocks);
    for block in &mut blocks {
        let split = |place: &Place| place.is_local() && of(place.local).is_some();
        let affected = block.stmts.iter().any(|statement| match &statement.kind {
            StatementKind::Assign(to, value) => {
                split(to)
                    || matches!(value, Rvalue::Use(operand) if operand.place().is_some_and(split))
                    || matches!(value, Rvalue::Discriminant(place) if split(place))
            }
            _ => false,
        });
        if affected {
            let mut out = Vec::with_capacity(block.stmts.len() + 8);
            for statement in std::mem::take(&mut block.stmts) {
                expand(cx, body, statement, &of, &mut out);
            }
            block.stmts = out;
        }
        for statement in &mut block.stmts {
            visit::statement_places_mut(statement, &mut rename);
        }
        if let Some(terminator) = &mut block.terminator {
            visit::terminator_places_mut(&mut terminator.kind, &mut rename);
        }
    }
    body.blocks = blocks;
    true
}

/// Has a statement on all of a local that is taken apart work on its parts.
fn expand<'s>(
    cx: &Context<'_, '_>,
    body: &Body,
    statement: Statement,
    of: &dyn Fn(Local) -> Option<&'s Split>,
    out: &mut Vec<Statement>,
) {
    let split = |place: &Place| place.is_local().then(|| of(place.local)).flatten();
    let span = statement.span;
    let mut push = |place: Place, value: Rvalue| {
        let kind = StatementKind::Assign(place, value);
        out.push(Statement { kind, span });
    };
    let StatementKind::Assign(to, value) = &statement.kind else {
        return out.push(statement);
    };
    match (split(to), value) {
        (Some(Split::Fields(_, first)), Rvalue::Aggregate(_, operands)) => {
            for (i, operand) in operands.iter().enumerate() {
                push(
                    Place::local(Local(first.0 + i as u32)),
                    Rvalue::Use(operand.clone()),
                );
            }
        }
        (Some(Split::Fields(types, _)), Rvalue::Use(Operand::Copy(from) | Operand::Move(from))) => {
            for (i, &ty) in types.iter().enumerate() {
                let part = Operand::Copy(from.field(i as u32, ty));
                push(to.field(i as u32, ty), Rvalue::Use(part));
            }
        }
        (
            Some(Split::Variants(ty, discriminant, fields)),
            Rvalue::Aggregate(AggregateKind::Adt(def, variant, args, _), operands),
        ) => {
            for (i, operand) in operands.iter().enumerate() {
                let mut fields = fields.iter();
                if let Some((_, local)) = fields.find(|(name, _)| *name == (*variant, i as u32)) {
                    push(Place::local(*local), Rvalue::Use(operand.clone()));
                }
            }
            let value = variant_discriminant(cx, Ty::adt(*def, *args), *variant);
            let value = value.map_or(0, |(_, value)| value);
            push(Place::local(*discriminant), Rvalue::Use(scalar(*ty, value)));
        }
        (None, Rvalue::Use(Operand::Copy(from) | Operand::Move(from))) => {
            let Some(Split::Fields(types, _)) = split(from) else {
                return out.push(statement);
            };
            for (i, &ty) in types.iter().enumerate() {
                let part = Operand::Copy(from.field(i as u32, ty));
                push(to.field(i as u32, ty), Rvalue::Use(part));
            }
        }
        (None, Rvalue::Discriminant(from)) => {
            let Some(Split::Variants(ty, discriminant, _)) = split(from) else {
                return out.push(statement);
            };
            let value = Operand::Copy(Place::local(*discriminant));
            let wanted = urc_mir::mono::place_ty(cx.tcx, body, to);
            let value = if wanted == *ty {
                Rvalue::Use(value)
            } else {
                Rvalue::Cast(CastKind::IntToInt, value, wanted)
            };
            push(to.clone(), value);
        }
        _ => out.push(statement),
    }
}

// -----------------------------------------------------------------------------------------------
// Leftovers

/// Removes writes to locals that nothing reads.
fn remove_unused(body: &mut Body) -> bool {
    let mut reads = vec![0u32; body.locals.len()];
    reads[0] = 1;
    let mut read = |place: &Place, usage: PlaceUse, by: i32| {
        let written = matches!(usage, PlaceUse::Write | PlaceUse::WriteTag);
        let mut add = |local: Local| {
            let count = &mut reads[local.index()];
            *count = count.wrapping_add_signed(by);
        };
        if !written || through_pointer(place) {
            add(place.local);
        }
        for element in &place.projection {
            if let PlaceElem::Index(local) = element {
                add(*local);
            }
        }
        // Whether what is written here has a reader.
        reads[place.local.index()]
    };
    for_each_place(body, &mut |_, _, place, usage| {
        read(place, usage, 1);
    });
    let mut changed = false;
    loop {
        let mut again = false;
        for block in body.blocks.iter_mut().rev() {
            for statement in block.stmts.iter_mut().rev() {
                let place = match &statement.kind {
                    StatementKind::Assign(place, _) | StatementKind::SetDiscriminant(place, _) => {
                        place
                    }
                    _ => continue,
                };
                if through_pointer(place) || read(place, PlaceUse::Write, 0) != 0 {
                    continue;
                }
                visit::statement_places(statement, &mut |place, usage| {
                    read(place, usage, -1);
                });
                if let StatementKind::Assign(_, value) = &mut statement.kind {
                    visit::rvalue_operands_mut(value, &mut |operand| {
                        if let Operand::Constant(constant) = operand
                            && matches!(
                                constant.kind,
                                ConstValue::Item(..) | ConstValue::Unevaluated(_)
                            )
                        {
                            body.required.push((**constant).clone());
                        }
                    });
                }
                statement.kind = StatementKind::Nop;
                again = true;
            }
        }
        changed |= again;
        if !again {
            break;
        }
    }
    if changed {
        for block in &mut body.blocks {
            let nothing = |statement: &Statement| matches!(statement.kind, StatementKind::Nop);
            block.stmts.retain(|statement| !nothing(statement));
        }
    }
    changed
}
