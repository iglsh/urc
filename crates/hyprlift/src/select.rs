//! Short branches that only choose between values, without the branch.
//!
//! What a processor can't predict costs far more than computing both. Like loops, these are
//! for bodies that are about to become code.

use crate::simplify::clean_blocks;
use urc_mir::mir::*;
use urc_mir::visit;
use urc_ty::{Ty, TyKind};

/// How many statements a side can have, how many of them can compute something, and how many
/// locals can depend on the condition.
const MAX_STATEMENTS: usize = 3;
const MAX_COMPUTED: usize = 2;
const MAX_CHOICES: usize = 2;

/// The body with selects in place of branches, if it has any for that. `size` is that of a type.
pub fn select_values(old: &Body, size: &dyn Fn(Ty) -> Option<u64>) -> Option<Body> {
    let mut new: Option<Body> = None;
    // The later ones first: they may leave a block that an earlier one can use.
    for index in (0..old.blocks.len()).rev() {
        let body = new.as_ref().unwrap_or(old);
        let Some(end) = &body.blocks[index].terminator else {
            continue;
        };
        let TerminatorKind::SwitchInt {
            discr: Operand::Copy(condition) | Operand::Move(condition),
            targets,
            otherwise,
        } = &end.kind
        else {
            continue;
        };
        if !condition.is_local() || body.local_ty(condition.local) != Ty::BOOL {
            continue;
        }
        let (yes, no) = match targets.as_slice() {
            [(0, target)] => (*otherwise, *target),
            [(1, target)] => (*target, *otherwise),
            _ => continue,
        };
        let condition = condition.local;
        let span = end.span;
        let at = |target: BasicBlock| {
            (target.index() != index)
                .then(|| side(&body.blocks[target.index()]))
                .flatten()
        };
        // Both meet in one place, or one of them is there already.
        let (yes_stmts, no_stmts, next) = match (at(yes), at(no)) {
            (Some((a, x)), Some((b, y))) if x == y => (a, b, x),
            (Some((a, x)), _) if x == no => (a, &[][..], x),
            (_, Some((b, y))) if y == yes => (&[][..], b, y),
            _ => continue,
        };
        if next.index() == index {
            continue;
        }
        let mut choice = Choice {
            types: body.locals.iter().map(|local| local.ty).collect(),
            new: Vec::new(),
            stmts: Vec::new(),
        };
        let yes = choice.side(yes_stmts);
        let no = choice.side(no_stmts);
        let mut targets: Vec<Local> = Vec::new();
        for &(local, _) in yes.iter().chain(&no) {
            if !targets.contains(&local) {
                targets.push(local);
            }
        }
        let fits = |&local: &Local| can_select(choice.types[local.index()], size);
        if targets.len() > MAX_CHOICES || !targets.iter().all(fits) {
            continue;
        }
        choice.finish(condition, &targets, &yes, &no);
        let Choice {
            new: names, stmts, ..
        } = choice;
        let body = new.get_or_insert_with(|| old.clone());
        for of in names {
            let decl = body.locals[of.index()].clone();
            body.locals.push(LocalDecl { name: None, ..decl });
        }
        let block = &mut body.blocks[index];
        block
            .stmts
            .extend(stmts.into_iter().map(|(place, value)| Statement {
                kind: StatementKind::Assign(Place::local(place), value),
                span,
            }));
        block.terminator = Some(Terminator {
            kind: TerminatorKind::Goto(next),
            span,
        });
    }
    if let Some(body) = &mut new {
        clean_blocks(body);
    }
    new
}

/// One side of a branch, and where it goes on.
fn side(block: &BasicBlockData) -> Option<(&[Statement], BasicBlock)> {
    let TerminatorKind::Goto(next) = block.terminator.as_ref()?.kind else {
        return None;
    };
    if block.stmts.is_empty() || block.stmts.len() > MAX_STATEMENTS {
        return None;
    }
    let mut computed = 0;
    for statement in &block.stmts {
        let StatementKind::Assign(place, value) = &statement.kind else {
            return None;
        };
        let simple = match value {
            Rvalue::Use(a) => is_simple(a),
            Rvalue::BinaryOp(op, a, b) => {
                computed += 1;
                is_quick(*op) && is_simple(a) && is_simple(b)
            }
            Rvalue::Cast(CastKind::IntToInt | CastKind::PtrToPtr, a, _) => {
                computed += 1;
                is_simple(a)
            }
            _ => false,
        };
        if !simple || !place.is_local() {
            return None;
        }
    }
    (computed <= MAX_COMPUTED).then_some((&block.stmts, next))
}

/// Without a trap, and in about a cycle.
fn is_quick(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add | BinOp::Sub | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Offset
    )
}

/// Nothing that reads memory: only one side knows that it can.
fn is_simple(operand: &Operand) -> bool {
    match operand {
        Operand::Constant(constant) => matches!(constant.kind, ConstValue::Scalar(_)),
        Operand::Copy(place) | Operand::Move(place) => place.is_local(),
    }
}

fn can_select(ty: Ty, size: &dyn Fn(Ty) -> Option<u64>) -> bool {
    match ty.kind() {
        TyKind::Bool | TyKind::Char => true,
        TyKind::Int(_) | TyKind::Uint(_) | TyKind::Ref(..) | TyKind::RawPtr(..) => {
            size(ty).is_some_and(|size| size <= 8)
        }
        _ => matches!(ty, Ty::F32 | Ty::F64),
    }
}

struct Choice {
    /// Of all locals, the new ones too.
    types: Vec<Ty>,
    /// For each new local the one it is like.
    new: Vec<Local>,
    stmts: Vec<(Local, Rvalue)>,
}

/// The locals that a side writes, with their values in the end.
type Values = Vec<(Local, Operand)>;

impl Choice {
    fn like(&mut self, local: Local) -> Local {
        let new = Local(self.types.len() as u32);
        self.types.push(self.types[local.index()]);
        self.new.push(local);
        new
    }

    /// Computes what a side does, into new locals.
    fn side(&mut self, stmts: &[Statement]) -> Values {
        let mut values: Values = Vec::new();
        for statement in stmts {
            let StatementKind::Assign(place, value) = &statement.kind else {
                unreachable!("only assignments have been let through")
            };
            let mut value = value.clone();
            visit::rvalue_operands_mut(&mut value, &mut |operand| {
                if let Some(place) = operand.place()
                    && let Some((_, now)) = values.iter().find(|value| value.0 == place.local)
                {
                    *operand = now.clone();
                }
            });
            let value = match value {
                Rvalue::Use(operand) => operand,
                value => {
                    let new = self.like(place.local);
                    self.stmts.push((new, value));
                    Operand::Copy(Place::local(new))
                }
            };
            values.retain(|value| value.0 != place.local);
            values.push((place.local, value));
        }
        values
    }

    fn finish(&mut self, mut condition: Local, targets: &[Local], yes: &Values, no: &Values) {
        let value = |values: &Values, local: Local| {
            let found = values.iter().find(|value| value.0 == local);
            found.map_or(Operand::Copy(Place::local(local)), |value| value.1.clone())
        };
        let mut chosen: Vec<_> = targets
            .iter()
            .map(|&local| (local, value(yes, local), value(no, local)))
            .collect();
        // Selects come one after another: what an earlier one writes, a later one can't read.
        for i in 0..chosen.len() {
            let written = chosen[i].0;
            let later = i + 1..chosen.len();
            let reads =
                |operand: &Operand| operand.place().is_some_and(|place| place.local == written);
            let needed = later
                .clone()
                .any(|j| reads(&chosen[j].1) || reads(&chosen[j].2));
            if !needed && !(condition == written && !later.is_empty()) {
                continue;
            }
            let old = self.like(written);
            let copy = Operand::Copy(Place::local(old));
            self.stmts
                .push((old, Rvalue::Use(Operand::Copy(Place::local(written)))));
            if condition == written {
                condition = old;
            }
            for (_, a, b) in &mut chosen[later] {
                for operand in [a, b] {
                    if operand.place().is_some_and(|place| place.local == written) {
                        *operand = copy.clone();
                    }
                }
            }
        }
        for (local, a, b) in chosen {
            let condition = Operand::Copy(Place::local(condition));
            let value = Rvalue::Select(Box::new([condition, a, b]));
            self.stmts.push((local, value));
        }
    }
}
