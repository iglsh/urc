//! Which locals live in registers instead of the frame.
//!
//! Candidates are scalars and pairs of them whose address nothing takes. Each has ranges, the
//! parts of the code where its value matters. The ones used most,
//! by loop depth, choose first. Values that have to outlive a call get registers that calls
//! preserve; a landing pad finds those as they were, too.

use crate::machine::{Reg, Xmm};
use std::sync::Arc;
use urc_mir::layout::{Abi, Layout, Primitive};
use urc_mir::mir::*;
use urc_mir::visit::{self, PlaceUse};
use urc_ty::Ty;

/// Preserved by calls, in the order compact unwind info has them.
pub(crate) const SAVED: [Reg; 10] = [
    Reg::S0,
    Reg::S1,
    Reg::S2,
    Reg::S3,
    Reg::S4,
    Reg::S5,
    Reg::S6,
    Reg::S7,
    Reg::S8,
    Reg::S9,
];
/// Lost in calls, and not used by the emitter.
const SCRATCH: [Reg; 5] = [Reg::R13, Reg::R14, Reg::R15, Reg::T0, Reg::T1];
const FIRST_SAVED_FLOAT: u8 = 8;
const SAVED_FLOATS: usize = 8;
/// Floats that calls lose, and the emitter doesn't use.
const FIRST_SCRATCH_FLOAT: u8 = 16;
const SCRATCH_FLOATS: usize = 12;

/// A register with (a part of) a value: extended to all of the register by its signedness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Part {
    pub reg: Reg,
    pub offset: i32,
    pub size: u64,
    pub signed: bool,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Home {
    One(Part),
    Two(Part, Part),
    /// Whether it is an `f64`.
    Float(Xmm, bool),
    /// A vector, and its 8 or 16 bytes.
    Vector(Xmm, u64),
}

#[derive(Default)]
pub(crate) struct Homes {
    pub of: Vec<Option<Home>>,
    /// How many pairs of [`SAVED`], and of the floats, are in use.
    pub saved: usize,
    pub saved_floats: usize,
}

#[derive(Clone, Copy)]
enum Shape {
    Ints([Option<(i32, u64, bool)>; 2]),
    Float(bool),
    Vector(u64),
}

impl Shape {
    fn is_float(self) -> bool {
        matches!(self, Shape::Float(_) | Shape::Vector(_))
    }
}

/// How a value fits in registers.
fn shape(ty: Ty, layout: &Layout) -> Option<Shape> {
    let int = |prim: &Primitive, offset: u64, signed: bool| {
        let size = prim.size(8);
        (!prim.is_float() && matches!(size, 1 | 2 | 4 | 8)).then_some((offset as i32, size, signed))
    };
    match &layout.abi {
        Abi::Scalar(scalar) if layout.size == scalar.prim.size(8) => {
            if scalar.prim.is_float() {
                return matches!(layout.size, 4 | 8).then_some(Shape::Float(layout.size == 8));
            }
            Some(Shape::Ints([
                Some(int(&scalar.prim, 0, ty.is_signed())?),
                None,
            ]))
        }
        Abi::ScalarPair(a, b) => Some(Shape::Ints([
            Some(int(&a.prim, 0, false)?),
            Some(int(&b.prim, layout.pair_b_offset(8), false)?),
        ])),
        _ => None,
    }
}

struct Interval {
    local: u32,
    shape: Shape,
    /// Where its value matters: these don't overlap.
    ranges: std::ops::Range<usize>,
    /// How many positions that are.
    length: u32,
    weight: u32,
    /// Whether a call happens in between.
    crosses: bool,
}

/// Bits for each local of each block.
struct Sets {
    words: usize,
    bits: Vec<u64>,
}

impl Sets {
    fn new(blocks: usize, locals: usize) -> Sets {
        let words = locals.div_ceil(64);
        let bits = vec![0; blocks * words];
        Sets { words, bits }
    }

    fn row(&self, block: usize) -> &[u64] {
        &self.bits[block * self.words..][..self.words]
    }

    fn row_mut(&mut self, block: usize) -> &mut [u64] {
        &mut self.bits[block * self.words..][..self.words]
    }
}

fn has(row: &[u64], local: usize) -> bool {
    row[local / 64] >> (local % 64) & 1 != 0
}

fn each(row: &[u64], mut f: impl FnMut(usize)) {
    for (i, &word) in row.iter().enumerate() {
        let mut word = word;
        while word != 0 {
            f(i * 64 + word.trailing_zeros() as usize);
            word &= word - 1;
        }
    }
}

/// Whether a statement can turn into a call.
fn hidden_call(statement: &Statement, tys: &[Ty], layouts: &[Arc<Layout>]) -> bool {
    let StatementKind::Assign(_, value) = &statement.kind else {
        return false;
    };
    let wide = |operand: &Operand| {
        let ty = match operand {
            Operand::Constant(constant) => constant.ty,
            Operand::Copy(place) | Operand::Move(place) => match place.projection.last() {
                None => {
                    let local = place.local.index();
                    return layouts[local].size > 8 || tys[local].is_float();
                }
                Some(PlaceElem::Field(_, ty)) => *ty,
                Some(_) => return true,
            },
        };
        ty.is_float() || matches!(ty, Ty::I128 | Ty::U128)
    };
    // The address of a thread-local comes from a function.
    let address = |operand: &Operand| {
        matches!(operand, Operand::Constant(constant)
            if !matches!(constant.kind, ConstValue::Scalar(_) | ConstValue::ZeroSized))
    };
    match value {
        Rvalue::BinaryOp(op, a, b) | Rvalue::CheckedBinaryOp(op, a, b) => {
            matches!(op, BinOp::Div | BinOp::Rem | BinOp::Mul) && wide(a)
                || address(a)
                || address(b)
        }
        Rvalue::BytesEq(..) => true,
        Rvalue::Cast(CastKind::FloatToInt, a, to) => {
            matches!(*to, Ty::I128 | Ty::U128) || address(a)
        }
        Rvalue::Cast(CastKind::IntToFloat, a, _) => wide(a),
        Rvalue::Use(a) | Rvalue::Repeat(a, _) | Rvalue::Cast(_, a, _) | Rvalue::UnaryOp(_, a) => {
            address(a)
        }
        Rvalue::Aggregate(_, operands) => operands.iter().any(address),
        _ => false,
    }
}

/// Sorts ranges by the local they're of, one of `count`, and by where they start.
fn sort(ranges: &mut Vec<(u32, u32, u32)>, count: usize) {
    let mut starts = vec![0u32; count + 1];
    for range in &*ranges {
        starts[range.0 as usize + 1] += 1;
    }
    for local in 0..count {
        starts[local + 1] += starts[local];
    }
    let mut next = starts.clone();
    let mut sorted = vec![(0, 0, 0); ranges.len()];
    for &range in &*ranges {
        let place = &mut next[range.0 as usize];
        sorted[*place as usize] = range;
        *place += 1;
    }
    for of in starts.windows(2) {
        // They come nearly in order.
        sorted[of[0] as usize..of[1] as usize].sort_unstable();
    }
    *ranges = sorted;
}

/// `plain` tells which calls are only a few instructions and leave all these registers alone.
pub(crate) fn assign(
    body: &Body,
    tys: &[Ty],
    layouts: &[Arc<Layout>],
    plain: &dyn Fn(&TerminatorKind) -> bool,
    vector: &dyn Fn(Ty) -> Option<u64>,
) -> Homes {
    let count = body.locals.len();
    let mut homes = Homes {
        of: vec![None; count],
        ..Homes::default()
    };
    let asm = |block: &BasicBlockData| {
        let terminator = block.terminator.as_ref().map(|terminator| &terminator.kind);
        matches!(terminator, Some(TerminatorKind::InlineAsm { .. }))
    };
    // Assembly can ask for any register.
    if body.blocks.iter().any(asm) || count > 20_000 {
        return homes;
    }
    let mut shapes: Vec<Option<Shape>> = tys
        .iter()
        .zip(layouts)
        .map(|(&ty, layout)| {
            let vector = || match (&layout.abi, layout.size) {
                (Abi::Aggregate { .. }, 8 | 16) => vector(ty).map(Shape::Vector),
                _ => None,
            };
            shape(ty, layout).or_else(vector)
        })
        .collect();
    let blocks = body.blocks.len();
    // Positions: two for each statement, its reads and its writes, and one before each block.
    // Without that, a call that comes first would not be within what arrives there.
    let mut starts = Vec::with_capacity(blocks + 1);
    let mut position = 2u32;
    for block in &body.blocks {
        starts.push(position + 1);
        position += 2 * (block.stmts.len() as u32 + 1) + 1;
    }
    starts.push(position + 1);
    let mut depth = vec![0u32; blocks];
    for (from, block) in body.blocks.iter().enumerate() {
        for target in block
            .terminator
            .iter()
            .flat_map(|terminator| terminator.kind.successors())
        {
            if target.index() <= from && from - target.index() < 1000 {
                depth[target.index()..=from]
                    .iter_mut()
                    .for_each(|depth| *depth = (*depth + 1).min(4));
            }
        }
    }
    let mut facts = Facts {
        used: Sets::new(blocks, count),
        defined: Sets::new(blocks, count),
        events: Vec::new(),
        weight: vec![0; count],
        addressed: vec![false; count],
    };
    let mut first_event = Vec::with_capacity(blocks + 1);
    let mut calls = Vec::new();
    let mut related: Vec<(Piece, Piece)> = Vec::new();
    for (index, block) in body.blocks.iter().enumerate() {
        first_event.push(facts.events.len());
        let factor = if block.scope.unwind == Unwind::Terminate {
            0
        } else {
            10u32.pow(depth[index])
        };
        for (i, statement) in block.stmts.iter().enumerate() {
            let at = starts[index] + 2 * i as u32;
            // These read everything before they write, so a register can change hands.
            let last = match &statement.kind {
                StatementKind::Assign(place, value) => {
                    copies(place, value, &mut |to, from| related.push((to, from)));
                    !matches!(value, Rvalue::Repeat(..) | Rvalue::BytesEq(..))
                }
                _ => false,
            };
            let calls_library = hidden_call(statement, tys, layouts);
            visit::statement_places(statement, &mut |place, usage| {
                // `*p = a / b`: where the result goes is worked out after the call.
                let written = matches!(usage, PlaceUse::Write | PlaceUse::WriteTag);
                let read = at + u32::from(calls_library && written);
                facts.place(index, factor, place, usage, read, at + u32::from(last))
            });
            if calls_library {
                calls.push(at);
            }
        }
        let at = starts[index] + 2 * block.stmts.len() as u32;
        if let Some(terminator) = &block.terminator {
            let plain =
                matches!(terminator.kind, TerminatorKind::Call { .. }) && plain(&terminator.kind);
            // A call that panics has not written its result: cleanup sees the old value.
            let panics = matches!(block.scope.unwind, Unwind::Cleanup(_)) && !plain;
            visit::terminator_places(&terminator.kind, &mut |place, usage| {
                if panics && usage == PlaceUse::Write && place.is_local() {
                    facts.mention(factor, place.local.index(), at, Event::Use);
                } else {
                    // Where the result goes is worked out after the call.
                    // Instructions in place of a call can write one part of it before they
                    // have read everything.
                    let read = at + u32::from(plain || usage == PlaceUse::Write);
                    facts.place(index, factor, place, usage, read, at + 1);
                }
            });
            match &terminator.kind {
                TerminatorKind::Return => {
                    facts.place(index, factor, &Place::ret(), PlaceUse::Read, at, at)
                }
                TerminatorKind::Call { .. } | TerminatorKind::Drop { .. } if !plain => {
                    calls.push(at)
                }
                _ => {}
            }
        }
    }
    first_event.push(facts.events.len());
    // They arrive in a register: without one of their own that's a store, and a load for each use.
    for arg in body.args() {
        let weight = &mut facts.weight[arg.index()];
        *weight += u32::from(*weight != 0 && *weight < u32::MAX);
    }
    let Facts {
        used,
        defined,
        events,
        weight,
        addressed,
    } = facts;
    for (shape, addressed) in shapes.iter_mut().zip(&addressed) {
        if *addressed {
            *shape = None;
        }
    }
    // What is live at the start of each block. Blocks mostly come after those that lead to
    // them, so going backwards takes few rounds.
    let next: Vec<Vec<usize>> = body.blocks.iter().map(successors).collect();
    let mut live = Sets::new(blocks, count);
    let mut row = vec![0u64; live.words];
    let mut changed = true;
    while changed {
        changed = false;
        for block in (0..blocks).rev() {
            row.fill(0);
            for &target in &next[block] {
                row.iter_mut()
                    .zip(live.row(target))
                    .for_each(|(out, bits)| *out |= bits);
            }
            let (defined, used) = (defined.row(block), used.row(block));
            for (i, out) in row.iter_mut().enumerate() {
                *out = *out & !defined[i] | used[i];
            }
            if live.row(block) != row {
                live.row_mut(block).copy_from_slice(&row);
                changed = true;
            }
        }
    }
    // The others stay in the frame whatever is found out about them.
    let wanted = |local: usize| shapes[local].is_some() && weight[local] >= 2;
    let mut mask = vec![0u64; live.words];
    for local in (0..count).filter(|&local| wanted(local)) {
        mask[local / 64] |= 1 << (local % 64);
    }
    let mut crosses = vec![false; count];
    // Each block from its end: a write is where a value starts to matter.
    let mut found: Vec<(u32, u32, u32)> = Vec::new();
    let mut open = vec![0u32; count];
    for (index, block) in body.blocks.iter().enumerate() {
        let (start, end) = (starts[index] - 1, starts[index + 1] - 2);
        row.fill(0);
        for &target in &next[index] {
            row.iter_mut()
                .zip(live.row(target))
                .for_each(|(out, bits)| *out |= bits);
        }
        row.iter_mut()
            .zip(&mask)
            .for_each(|(out, mask)| *out &= mask);
        each(&row, |local| open[local] = end);
        let own = &events[first_event[index]..first_event[index + 1]];
        let own = || {
            own.iter()
                .filter(|&&(local, ..)| wanted(local as usize))
                .copied()
        };
        for (local, at, event) in own().rev() {
            let end = &mut open[local as usize];
            // Places are not visited in the order they are read and written in.
            *end = (*end).max(at);
            if event == Event::Write {
                found.push((local, at, *end));
                *end = 0;
            }
        }
        for (local, ..) in own() {
            let end = std::mem::take(&mut open[local as usize]);
            if end != 0 {
                found.push((local, start, end));
            }
        }
        each(&row, |local| {
            let end = std::mem::take(&mut open[local]);
            if end != 0 {
                found.push((local as u32, start, end));
            }
        });
        // A panic arrives with the registers that calls preserve.
        if let Unwind::Cleanup(entry) = block.scope.unwind
            && next[index].contains(&entry.index())
        {
            each(live.row(entry.index()), |local| crosses[local] = true);
        }
    }
    // Arguments arrive before the first block.
    for arg in body.args().filter(|arg| wanted(arg.index())) {
        let read = has(live.row(0), arg.index());
        found.push((arg.0, 0, if read { starts[0] } else { 0 }));
    }
    sort(&mut found, count);
    // Joined where they touch.
    let mut ranges: Vec<(u32, u32)> = Vec::with_capacity(found.len());
    let mut intervals: Vec<Interval> = Vec::new();
    for of in found.chunk_by(|a, b| a.0 == b.0) {
        let local = of[0].0 as usize;
        let Some(shape) = shapes[local] else { continue };
        let first = ranges.len();
        let mut length = 0;
        let mut crosses = crosses[local];
        for &(_, start, end) in of {
            match ranges[first..].last_mut() {
                Some(last) if start <= last.1 + 1 => last.1 = last.1.max(end),
                _ => ranges.push((start, end)),
            }
        }
        for &(start, end) in &ranges[first..] {
            length += end - start + 1;
            let call = calls.partition_point(|&call| call <= start);
            crosses |= calls.get(call).is_some_and(|&call| call < end);
        }
        intervals.push(Interval {
            local: local as u32,
            shape,
            ranges: first..ranges.len(),
            length,
            weight: weight[local],
            crosses,
        });
    }
    // The most used first, and of those the shorter ones.
    intervals.sort_by_key(|interval| {
        let weight = std::cmp::Reverse(interval.weight);
        (weight, interval.length, interval.local)
    });
    // Copies cost nothing between values in the same register.
    let mut partners: Vec<Vec<(usize, Piece)>> = vec![Vec::new(); count];
    let part = |piece: &Piece| match (shapes[piece.0], piece.1) {
        (Some(Shape::Float(_) | Shape::Vector(_)), None | Some(0))
        | (Some(Shape::Ints(_)), None) => Some(0),
        (Some(Shape::Ints(parts)), Some(field)) => {
            let offset = layouts[piece.0].field_offset(field) as i32;
            let mut parts = parts.iter().flatten();
            parts.position(|part| part.0 == offset)
        }
        _ => None,
    };
    for (to, from) in &related {
        if let (Some(a), Some(b)) = (part(to), part(from)) {
            partners[to.0].push((a, (from.0, Some(b))));
            partners[from.0].push((b, (to.0, Some(a))));
            if to.1.is_none() && from.1.is_none() {
                partners[to.0].push((1, (from.0, Some(1))));
                partners[from.0].push((1, (to.0, Some(1))));
            }
        }
    }
    let mut chosen: Vec<[Option<usize>; 2]> = vec![[None; 2]; count];
    let mut ints = Pool::new(SCRATCH.len(), SAVED.len());
    let mut floats = Pool::new(SCRATCH_FLOATS, SAVED_FLOATS);
    let int = |index: usize| match index.checked_sub(SCRATCH.len()) {
        Some(saved) => SAVED[saved],
        None => SCRATCH[index],
    };
    for interval in &intervals {
        let local = interval.local as usize;
        let float = interval.shape.is_float();
        let wanted = |part: usize| {
            let same = partners[local].iter().filter(move |found| found.0 == part);
            same.filter(|(_, (other, _))| shapes[*other].is_some_and(Shape::is_float) == float)
                .filter_map(|&(_, (other, piece))| chosen[other][piece?])
                .collect::<Vec<_>>()
        };
        let wanted = [wanted(0), wanted(1)];
        let mut mine = [None; 2];
        let home = match interval.shape {
            // Calls only preserve the lower half of the registers they do.
            Shape::Vector(16) if interval.crosses => None,
            Shape::Float(_) | Shape::Vector(_) => floats
                .take(interval, &ranges[interval.ranges.clone()], &wanted[..1])
                .map(|index| {
                    let index = index[0];
                    mine[0] = Some(index);
                    let number = match index.checked_sub(SCRATCH_FLOATS) {
                        Some(saved) => FIRST_SAVED_FLOAT + saved as u8,
                        None => FIRST_SCRATCH_FLOAT + index as u8,
                    };
                    match interval.shape {
                        Shape::Vector(bytes) => Home::Vector(Xmm(number), bytes),
                        shape => Home::Float(Xmm(number), matches!(shape, Shape::Float(true))),
                    }
                }),
            Shape::Ints(parts) => {
                let part = |part: (i32, u64, bool), index: usize| Part {
                    reg: int(index),
                    offset: part.0,
                    size: part.1,
                    signed: part.2,
                };
                match parts {
                    [Some(a), Some(b)] => ints
                        .take(interval, &ranges[interval.ranges.clone()], &wanted)
                        .inspect(|index| mine = [Some(index[0]), Some(index[1])])
                        .map(|index| Home::Two(part(a, index[0]), part(b, index[1]))),
                    [Some(a), None] => ints
                        .take(interval, &ranges[interval.ranges.clone()], &wanted[..1])
                        .inspect(|index| mine[0] = Some(index[0]))
                        .map(|index| Home::One(part(a, index[0]))),
                    _ => None,
                }
            }
        };
        homes.of[local] = home;
        chosen[local] = mine;
    }
    homes.saved = ints.saved_pairs();
    homes.saved_floats = floats.saved_pairs();
    homes
}

/// A local, or one of its fields.
type Piece = (usize, Option<usize>);

/// The copies that an assignment consists of.
fn copies(to: &Place, value: &Rvalue, found: &mut impl FnMut(Piece, Piece)) {
    let piece = |place: &Place| match place.projection.as_slice() {
        [] => Some((place.local.index(), None)),
        [PlaceElem::Field(field, _)] => Some((place.local.index(), Some(*field as usize))),
        _ => None,
    };
    let Some(to) = piece(to) else { return };
    match value {
        Rvalue::Use(from) | Rvalue::Cast(_, from, _) => {
            if let Some(from) = from.place().and_then(piece) {
                found(to, from);
            }
        }
        // A counter is best updated in place.
        Rvalue::BinaryOp(_, from, _) => {
            if let Some(from) = from.place().and_then(piece) {
                found(to, from);
            }
        }
        Rvalue::Select(operands) => {
            for operand in &operands[1..] {
                if let Some(from) = operand.place().and_then(piece) {
                    found(to, from);
                }
            }
        }
        Rvalue::Aggregate(_, operands) if to.1.is_none() => {
            for (i, operand) in operands.iter().enumerate() {
                if let Some(from) = operand.place().and_then(piece) {
                    found((to.0, Some(i)), from);
                }
            }
        }
        _ => {}
    }
}

fn successors(block: &BasicBlockData) -> Vec<usize> {
    let Some(terminator) = &block.terminator else {
        return Vec::new();
    };
    let targets = terminator.kind.successors();
    let mut out: Vec<usize> = targets.iter().map(|target| target.index()).collect();
    if let Unwind::Cleanup(entry) = block.scope.unwind
        && terminator.kind.may_unwind()
    {
        out.push(entry.index());
    }
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Event {
    Use,
    /// All of it is written.
    Write,
}

/// What a walk over the body finds out about its locals.
struct Facts {
    /// Those a block reads before it writes them, and those it writes first.
    used: Sets,
    defined: Sets,
    /// Local, position.
    events: Vec<(u32, u32, Event)>,
    weight: Vec<u32>,
    addressed: Vec<bool>,
}

impl Facts {
    fn place(
        &mut self,
        block: usize,
        factor: u32,
        place: &Place,
        usage: PlaceUse,
        read: u32,
        write: u32,
    ) {
        for element in &place.projection {
            if let PlaceElem::Index(local) = element {
                self.touch(block, factor, local.index(), read, false);
            }
        }
        let local = place.local.index();
        if place.projection.contains(&PlaceElem::Deref) {
            return self.touch(block, factor, local, read, false);
        }
        match usage {
            PlaceUse::Address => self.addressed[local] = true,
            PlaceUse::Write if place.is_local() => self.touch(block, factor, local, write, true),
            PlaceUse::Write | PlaceUse::WriteTag => {
                // The rest of it stays as it was.
                self.touch(block, factor, local, read, false);
                self.touch(block, factor, local, write, false);
            }
            PlaceUse::Read | PlaceUse::Inspect => self.touch(block, factor, local, read, false),
        }
    }

    fn mention(&mut self, factor: u32, local: usize, at: u32, event: Event) {
        self.events.push((local as u32, at, event));
        self.weight[local] = self.weight[local].saturating_add(factor);
    }

    fn touch(&mut self, block: usize, factor: u32, local: usize, at: u32, define: bool) {
        self.mention(
            factor,
            local,
            at,
            if define { Event::Write } else { Event::Use },
        );
        let bit = 1 << (local % 64);
        if define {
            self.defined.row_mut(block)[local / 64] |= bit;
        } else if !has(self.defined.row(block), local) {
            self.used.row_mut(block)[local / 64] |= bit;
        }
    }
}

/// The registers of one kind, with those that calls don't preserve first.
struct Pool {
    scratch: usize,
    /// Sorted, and none overlap.
    taken: Vec<Vec<(u32, u32)>>,
}

impl Pool {
    fn new(scratch: usize, saved: usize) -> Pool {
        let taken = vec![Vec::new(); scratch + saved];
        Pool { scratch, taken }
    }

    /// Registers for the parts of a value: preferably one of those `wanted` for each.
    fn take(
        &mut self,
        interval: &Interval,
        ranges: &[(u32, u32)],
        wanted: &[Vec<usize>],
    ) -> Option<Vec<usize>> {
        let first = if interval.crosses { self.scratch } else { 0 };
        let usable = |index: usize| {
            // Saving another register has to pay off.
            let taken = &self.taken[index];
            let new = index >= self.scratch && taken.is_empty();
            let free = |&(start, end): &(u32, u32)| {
                let next = taken.partition_point(|other| other.1 < start);
                taken.get(next).is_none_or(|other| other.0 > end)
            };
            index >= first && !(new && interval.weight < 3) && ranges.iter().all(free)
        };
        let mut found: Vec<Option<usize>> = vec![None; wanted.len()];
        for (part, wanted) in wanted.iter().enumerate() {
            let mut wanted = wanted.iter().copied();
            found[part] = wanted.find(|&index| !found.contains(&Some(index)) && usable(index));
        }
        let mut free = first..self.taken.len();
        for part in 0..found.len() {
            if found[part].is_none() {
                let index = free.find(|&index| !found.contains(&Some(index)) && usable(index))?;
                found[part] = Some(index);
            }
        }
        let found: Vec<usize> = found.into_iter().flatten().collect();
        for &index in &found {
            let taken = &mut self.taken[index];
            // One range usually goes to the end, or close to it.
            if let [range] = ranges {
                let at = taken.partition_point(|other| other.0 < range.0);
                taken.insert(at, *range);
            } else {
                taken.extend_from_slice(ranges);
                taken.sort_unstable();
            }
        }
        Some(found)
    }

    fn saved_pairs(&self) -> usize {
        let used = self.taken[self.scratch..]
            .iter()
            .rposition(|taken| !taken.is_empty());
        used.map_or(0, |last| last / 2 + 1)
    }
}
