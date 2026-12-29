//! Walks over the places, operands and types of a body.

use crate::mir::*;
use urc_ty::{Args, Const, Ty};

/// What happens to a place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlaceUse {
    /// Its value is read.
    Read,
    /// Its discriminant or length is read.
    Inspect,
    Write,
    /// Part of its value, the tag, is written.
    WriteTag,
    /// Something gets its address.
    Address,
}

macro_rules! walks {
    ($rvalue:ident, $statement:ident, $terminator:ident, $operand:ident, $operands:ident, $($mut:tt)?) => {
        fn $operand(operand: & $($mut)? Operand, f: &mut dyn FnMut(& $($mut)? Place, PlaceUse)) {
            match operand {
                Operand::Copy(place) | Operand::Move(place) => f(place, PlaceUse::Read),
                Operand::Constant(_) => {}
            }
        }

        pub fn $rvalue(value: & $($mut)? Rvalue, f: &mut dyn FnMut(& $($mut)? Place, PlaceUse)) {
            match value {
                Rvalue::Use(a) | Rvalue::Repeat(a, _) | Rvalue::Cast(_, a, _) | Rvalue::UnaryOp(_, a) => {
                    $operand(a, f)
                }
                Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) | Rvalue::BytesEq(a, b) => {
                    $operand(a, f);
                    $operand(b, f);
                }
                Rvalue::Select(operands) => {
                    for operand in & $($mut)? **operands {
                        $operand(operand, f);
                    }
                }
                Rvalue::Ref(_, place) | Rvalue::RawPtr(_, place) => f(place, PlaceUse::Address),
                Rvalue::Len(place) | Rvalue::Discriminant(place) => f(place, PlaceUse::Inspect),
                Rvalue::CopyForDeref(place) => f(place, PlaceUse::Read),
                Rvalue::Aggregate(_, operands) => {
                    for operand in operands {
                        $operand(operand, f);
                    }
                }
                Rvalue::SizeOf(_) | Rvalue::AlignOf(_) | Rvalue::OffsetOf(..) => {}
            }
        }

        /// The places of a statement: what is read first, then what is written.
        pub fn $statement(
            statement: & $($mut)? Statement,
            f: &mut dyn FnMut(& $($mut)? Place, PlaceUse),
        ) {
            match & $($mut)? statement.kind {
                StatementKind::Assign(place, value) => {
                    $rvalue(value, f);
                    f(place, PlaceUse::Write);
                }
                StatementKind::SetDiscriminant(place, _) => f(place, PlaceUse::WriteTag),
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {}
            }
        }

        pub fn $terminator(
            terminator: & $($mut)? TerminatorKind,
            f: &mut dyn FnMut(& $($mut)? Place, PlaceUse),
        ) {
            match terminator {
                TerminatorKind::SwitchInt { discr, .. } => $operand(discr, f),
                TerminatorKind::Call { func, args, destination, .. } => {
                    $operand(func, f);
                    for arg in args {
                        $operand(arg, f);
                    }
                    f(destination, PlaceUse::Write);
                }
                TerminatorKind::Drop { place, .. } => f(place, PlaceUse::Address),
                TerminatorKind::Assert { cond, msg, .. } => {
                    $operand(cond, f);
                    for operand in msg.$operands() {
                        $operand(operand, f);
                    }
                }
                TerminatorKind::InlineAsm { operands, .. } => {
                    for operand in operands {
                        match operand {
                            AsmOperand::In { value, .. } | AsmOperand::Const(value) | AsmOperand::Sym(value) => {
                                $operand(value, f)
                            }
                            AsmOperand::Out { place, .. } => {
                                if let Some(place) = place {
                                    f(place, PlaceUse::Address);
                                }
                            }
                            AsmOperand::InOut { value, place, .. } => {
                                $operand(value, f);
                                if let Some(place) = place {
                                    f(place, PlaceUse::Address);
                                }
                            }
                            AsmOperand::Label(_) => {}
                        }
                    }
                }
                TerminatorKind::Goto(_)
                | TerminatorKind::Return
                | TerminatorKind::Unreachable
                | TerminatorKind::Resume
                | TerminatorKind::Terminate => {}
            }
        }
    };
}

walks!(
    rvalue_places,
    statement_places,
    terminator_places,
    operand_place,
    operands,
);
walks!(
    rvalue_places_mut,
    statement_places_mut,
    terminator_places_mut,
    operand_place_mut,
    operands_mut,
    mut
);

pub fn rvalue_operands_mut(value: &mut Rvalue, f: &mut dyn FnMut(&mut Operand)) {
    match value {
        Rvalue::Use(a) | Rvalue::Repeat(a, _) | Rvalue::Cast(_, a, _) | Rvalue::UnaryOp(_, a) => {
            f(a)
        }
        Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) | Rvalue::BytesEq(a, b) => {
            f(a);
            f(b);
        }
        Rvalue::Select(operands) => operands.iter_mut().for_each(f),
        Rvalue::Aggregate(_, operands) => operands.iter_mut().for_each(f),
        _ => {}
    }
}

pub fn terminator_operands_mut(terminator: &mut TerminatorKind, f: &mut dyn FnMut(&mut Operand)) {
    match terminator {
        TerminatorKind::SwitchInt { discr, .. } => f(discr),
        TerminatorKind::Call { func, args, .. } => {
            f(func);
            args.iter_mut().for_each(f);
        }
        TerminatorKind::Assert { cond, msg, .. } => {
            f(cond);
            msg.operands_mut().for_each(f);
        }
        TerminatorKind::InlineAsm { operands, .. } => {
            for operand in operands {
                match operand {
                    AsmOperand::In { value, .. }
                    | AsmOperand::InOut { value, .. }
                    | AsmOperand::Const(value)
                    | AsmOperand::Sym(value) => f(value),
                    AsmOperand::Out { .. } | AsmOperand::Label(_) => {}
                }
            }
        }
        _ => {}
    }
}

pub fn edges_mut(terminator: &mut TerminatorKind, f: &mut dyn FnMut(&mut BasicBlock)) {
    match terminator {
        TerminatorKind::Goto(target)
        | TerminatorKind::Drop { target, .. }
        | TerminatorKind::Assert { target, .. } => f(target),
        TerminatorKind::SwitchInt {
            targets, otherwise, ..
        } => {
            targets.iter_mut().for_each(|(_, target)| f(target));
            f(otherwise);
        }
        TerminatorKind::Call { target, .. } => target.iter_mut().for_each(f),
        TerminatorKind::InlineAsm {
            destination,
            labels,
            ..
        } => destination.iter_mut().chain(labels).for_each(f),
        TerminatorKind::Return
        | TerminatorKind::Unreachable
        | TerminatorKind::Resume
        | TerminatorKind::Terminate => {}
    }
}

/// What a body says in terms of its generic parameters.
pub struct Generic<'a> {
    pub ty: &'a mut dyn FnMut(&mut Ty),
    pub args: &'a mut dyn FnMut(&mut Args),
    pub konst: &'a mut dyn FnMut(&mut Const),
    /// The arguments of the body itself.
    pub own: Args,
}

impl Generic<'_> {
    pub fn body(&mut self, body: &mut Body) {
        for local in &mut body.locals {
            (self.ty)(&mut local.ty);
        }
        for block in &mut body.blocks {
            for statement in &mut block.stmts {
                if let StatementKind::Assign(_, value) = &mut statement.kind {
                    self.rvalue(value);
                }
                statement_places_mut(statement, &mut |place, _| self.place(place));
            }
            if let Some(terminator) = &mut block.terminator {
                terminator_operands_mut(&mut terminator.kind, &mut |operand| {
                    self.constant(operand)
                });
                terminator_places_mut(&mut terminator.kind, &mut |place, _| self.place(place));
            }
        }
    }

    fn place(&mut self, place: &mut Place) {
        for element in &mut place.projection {
            if let PlaceElem::Field(_, ty) = element {
                (self.ty)(ty);
            }
        }
    }

    fn constant(&mut self, operand: &mut Operand) {
        let Operand::Constant(constant) = operand else {
            return;
        };
        (self.ty)(&mut constant.ty);
        match &mut constant.kind {
            ConstValue::Unevaluated(value) => (self.konst)(value),
            ConstValue::Item(_, args) | ConstValue::FieldDefault(_, args) => (self.args)(args),
            ConstValue::Expr(_, _, args) => {
                args.get_or_insert(self.own);
            }
            ConstValue::Scalar(_)
            | ConstValue::ZeroSized
            | ConstValue::Bytes(_)
            | ConstValue::StaticRef(_) => {}
        }
    }

    fn rvalue(&mut self, value: &mut Rvalue) {
        rvalue_operands_mut(value, &mut |operand| self.constant(operand));
        match value {
            Rvalue::Repeat(_, count) => (self.konst)(count),
            Rvalue::Cast(_, _, ty) | Rvalue::SizeOf(ty) | Rvalue::AlignOf(ty) => (self.ty)(ty),
            Rvalue::OffsetOf(ty, steps) => {
                (self.ty)(ty);
                steps.iter_mut().for_each(|(_, _, ty)| (self.ty)(ty));
            }
            Rvalue::Aggregate(kind, _) => match kind {
                AggregateKind::Array(ty) | AggregateKind::RawPtr(ty, _) => (self.ty)(ty),
                AggregateKind::Adt(_, _, args, _)
                | AggregateKind::Closure(_, args)
                | AggregateKind::Coroutine(_, args) => (self.args)(args),
                AggregateKind::Tuple => {}
            },
            _ => {}
        }
    }
}
