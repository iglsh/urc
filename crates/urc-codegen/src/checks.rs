//! The checks for undefined behaviour that rustc puts into crates with debug assertions: raw
//! pointers that are used have to be aligned and not null, and an enum made by `transmute`
//! has to be one of its variants. What fails them can't be caught.

use crate::CodegenCx;
use urc_hir::Mutability;
use urc_mir::layout::{Abi, Primitive, TagEncoding, Variants};
use urc_mir::mir::*;
use urc_mir::mono::place_ty;
use urc_mir::visit::{self, PlaceUse};
use urc_span::Span;
use urc_ty::{Ty, TyKind};

/// A use of what a raw pointer points to.
struct Access {
    pointer: Place,
    /// What has to be aligned: for a borrow of a field, the field.
    aligned: Ty,
    /// A reference may not even be to nothing at address null.
    borrow: bool,
    size: u64,
}

/// Rewrites a body, block by block. What follows a check goes to a new block.
struct Checks<'a> {
    body: &'a mut Body,
    block: usize,
    span: Span,
}

impl Checks<'_> {
    fn assign(&mut self, ty: Ty, value: Rvalue) -> Operand {
        self.body.locals.push(LocalDecl {
            ty,
            mutable: true,
            name: None,
            span: self.span,
        });
        let place = Place::local(Local(self.body.locals.len() as u32 - 1));
        self.push(StatementKind::Assign(place.clone(), value));
        Operand::Copy(place)
    }

    fn push(&mut self, kind: StatementKind) {
        let span = self.span;
        self.body.blocks[self.block]
            .stmts
            .push(Statement { kind, span });
    }

    fn new_block(&mut self) -> BasicBlock {
        let scope = self.body.blocks[self.block].scope;
        self.body.blocks.push(BasicBlockData {
            stmts: Vec::new(),
            terminator: None,
            scope,
        });
        BasicBlock(self.body.blocks.len() as u32 - 1)
    }

    fn terminate(&mut self, block: usize, kind: TerminatorKind) {
        let span = self.span;
        self.body.blocks[block].terminator = Some(Terminator { kind, span });
    }

    fn assert(&mut self, cond: Operand, msg: AssertKind) {
        let target = self.new_block();
        let kind = TerminatorKind::Assert {
            cond,
            expected: true,
            msg,
            target,
        };
        self.terminate(self.block, kind);
        self.block = target.index();
    }
}

fn number(ty: Ty, value: u128) -> Operand {
    Operand::constant(ty, ConstValue::Scalar(value))
}

impl CodegenCx<'_, '_> {
    pub(crate) fn add_ub_checks(&self, body: &mut Body) {
        for block in 0..body.blocks.len() {
            let needs_none = |body: &Body| {
                let block = &body.blocks[block];
                let mut statements = block.stmts.iter();
                statements.all(|s| self.accesses(body, s).is_empty() && self.new_enum(s).is_none())
                    && self.argument_accesses(body, block).is_empty()
            };
            if needs_none(body) {
                continue;
            }
            let statements = std::mem::take(&mut body.blocks[block].stmts);
            let terminator = body.blocks[block].terminator.take();
            let mut checks = Checks {
                body,
                block,
                span: Span::DUMMY,
            };
            for statement in statements {
                checks.span = statement.span;
                for access in self.accesses(checks.body, &statement) {
                    self.check_access(&mut checks, access);
                }
                if let Some((source, ty)) = self.new_enum(&statement) {
                    self.check_enum(&mut checks, source, ty);
                }
                checks.push(statement.kind);
            }
            if let Some(terminator) = terminator {
                checks.span = terminator.span;
                let last = BasicBlockData {
                    stmts: Vec::new(),
                    terminator: Some(terminator),
                    scope: checks.body.blocks[checks.block].scope,
                };
                for access in self.argument_accesses(checks.body, &last) {
                    self.check_access(&mut checks, access);
                }
                let at = checks.block;
                checks.body.blocks[at].terminator = last.terminator;
            }
        }
    }

    fn accesses(&self, body: &Body, statement: &Statement) -> Vec<Access> {
        let mut found = Vec::new();
        visit::statement_places(statement, &mut |place, usage| {
            let raw = matches!(statement.kind, StatementKind::Assign(_, Rvalue::RawPtr(..)));
            self.place_accesses(body, place, usage, raw, &mut found);
        });
        found
    }

    /// The accesses for the arguments of a block's call.
    fn argument_accesses(&self, body: &Body, block: &BasicBlockData) -> Vec<Access> {
        let mut found = Vec::new();
        if let Some(Terminator {
            kind: TerminatorKind::Call { args, .. },
            ..
        }) = &block.terminator
        {
            for place in args.iter().filter_map(Operand::place) {
                self.place_accesses(body, place, PlaceUse::Read, false, &mut found);
            }
        }
        found
    }

    fn place_accesses(
        &self,
        body: &Body,
        place: &Place,
        usage: PlaceUse,
        raw: bool,
        found: &mut Vec<Access>,
    ) {
        let last = (place.projection.iter()).rposition(|e| matches!(e, PlaceElem::Deref));
        let Some(last) = last else { return };
        let mut ty = body.local_ty(place.local);
        for (i, element) in place.projection.iter().enumerate() {
            let pointee = urc_mir::mono::projection_ty(self.tcx, ty, element);
            let from = std::mem::replace(&mut ty, pointee);
            if !matches!(element, PlaceElem::Deref) || !matches!(from.kind(), TyKind::RawPtr(..)) {
                continue;
            }
            // On the way to another pointer, what's there is read.
            let borrow = i == last && usage == PlaceUse::Address;
            let counts = i != last
                || match usage {
                    PlaceUse::Read | PlaceUse::Write => true,
                    PlaceUse::Address => !raw,
                    PlaceUse::Inspect | PlaceUse::WriteTag => false,
                };
            if !counts {
                continue;
            }
            let aligned = if borrow {
                place_ty(self.tcx, body, place)
            } else {
                pointee
            };
            let size = match self.lcx.layout_of(pointee) {
                Ok(layout) if !layout.is_unsized() => layout.size,
                _ => u64::MAX,
            };
            found.push(Access {
                pointer: Place {
                    local: place.local,
                    projection: place.projection[..i].to_vec(),
                },
                aligned,
                borrow,
                size,
            });
        }
    }

    fn check_access(&self, checks: &mut Checks<'_>, access: Access) {
        let Access {
            pointer,
            aligned,
            borrow,
            size,
        } = access;
        let align = match self.lcx.layout_of(aligned) {
            Ok(layout) if !layout.is_unsized() => layout.align,
            _ => 1,
        };
        let null = size != u64::MAX && (borrow || size != 0);
        if align == 1 && !null {
            return;
        }
        let thin = Ty::ptr(Ty::UNIT, Mutability::Not);
        let thin = checks.assign(
            thin,
            Rvalue::Cast(CastKind::PtrToPtr, Operand::Copy(pointer), thin),
        );
        let address = checks.assign(
            Ty::USIZE,
            Rvalue::Cast(CastKind::PtrToAddr, thin, Ty::USIZE),
        );
        let zero = || number(Ty::USIZE, 0);
        if align != 1 {
            let mask = number(Ty::USIZE, align as u128 - 1);
            let low = Rvalue::BinaryOp(BinOp::BitAnd, address.clone(), mask);
            let low = checks.assign(Ty::USIZE, low);
            let fine = checks.assign(Ty::BOOL, Rvalue::BinaryOp(BinOp::Eq, low, zero()));
            checks.assert(
                fine,
                AssertKind::MisalignedPointerDereference {
                    required: number(Ty::USIZE, align as u128),
                    found: address.clone(),
                },
            );
        }
        if null {
            let fine = checks.assign(Ty::BOOL, Rvalue::BinaryOp(BinOp::Ne, address, zero()));
            checks.assert(
                fine,
                if borrow {
                    AssertKind::NullReferenceConstructed
                } else {
                    AssertKind::NullPointerDereference
                },
            );
        }
    }

    /// What a statement transmutes to an enum, and to which.
    fn new_enum<'s>(&self, statement: &'s Statement) -> Option<(&'s Operand, Ty)> {
        let StatementKind::Assign(_, Rvalue::Cast(CastKind::Transmute, source, ty)) =
            &statement.kind
        else {
            return None;
        };
        let TyKind::Adt(def, _) = *ty.kind() else {
            return None;
        };
        self.tcx.adt_def(def).is_enum().then_some((source, *ty))
    }

    fn check_enum(&self, checks: &mut Checks<'_>, source: &Operand, ty: Ty) {
        let source_ty = match source {
            Operand::Constant(constant) => constant.ty,
            Operand::Copy(place) | Operand::Move(place) => place_ty(self.tcx, checks.body, place),
        };
        let (Ok(layout), Ok(from)) = (self.lcx.layout_of(ty), self.lcx.layout_of(source_ty)) else {
            return;
        };
        if matches!(layout.abi, Abi::Uninhabited) {
            if !matches!(from.abi, Abi::Uninhabited) {
                checks.assert(
                    number(Ty::BOOL, 0),
                    AssertKind::InvalidEnumConstruction(number(Ty::U128, 0)),
                );
            }
            return;
        }
        let Variants::Multiple {
            tag,
            encoding,
            tag_offset,
            ..
        } = &layout.variants
        else {
            return;
        };
        let size = tag.prim.size(self.lcx.ptr);
        let tag_ty = match (tag.prim, size) {
            (Primitive::Int(..) | Primitive::Pointer, 1) => Ty::U8,
            (Primitive::Int(..) | Primitive::Pointer, 2) => Ty::U16,
            (Primitive::Int(..) | Primitive::Pointer, 4) => Ty::U32,
            (Primitive::Int(..) | Primitive::Pointer, 8) => Ty::U64,
            (Primitive::Int(..), 16) => Ty::U128,
            _ => return,
        };
        // The tag, read from a copy of the source.
        let copy = match source {
            Operand::Constant(_) => source.clone(),
            Operand::Copy(place) | Operand::Move(place) => Operand::Copy(place.clone()),
        };
        let Operand::Copy(copy) = checks.assign(source_ty, Rvalue::Use(copy)) else {
            return;
        };
        let pointer = |ty| Ty::ptr(ty, Mutability::Not);
        let start = checks.assign(pointer(source_ty), Rvalue::RawPtr(Mutability::Not, copy));
        let bytes = Rvalue::Cast(CastKind::PtrToPtr, start, pointer(Ty::U8));
        let bytes = checks.assign(pointer(Ty::U8), bytes);
        let offset = number(Ty::USIZE, *tag_offset as u128);
        let at = Rvalue::BinaryOp(BinOp::Offset, bytes, offset);
        let at = checks.assign(pointer(Ty::U8), at);
        let at = Rvalue::Cast(CastKind::PtrToPtr, at, pointer(tag_ty));
        let Operand::Copy(at) = checks.assign(pointer(tag_ty), at) else {
            return;
        };
        let raw = checks.assign(tag_ty, Rvalue::Use(Operand::Copy(at.deref())));
        let wide = Rvalue::Cast(CastKind::IntToInt, raw.clone(), Ty::U128);
        let wide = checks.assign(Ty::U128, wide);
        let msg = AssertKind::InvalidEnumConstruction(wide.clone());
        match encoding {
            TagEncoding::Direct => {
                let TyKind::Adt(def, _) = *ty.kind() else {
                    return;
                };
                let mask = u128::MAX >> (128 - size * 8);
                let valid = self.lcx.discriminants(&self.tcx.adt_def(def));
                let next = checks.new_block();
                let invalid = checks.new_block();
                let kind = TerminatorKind::SwitchInt {
                    discr: raw,
                    targets: valid.iter().map(|&d| (d as u128 & mask, next)).collect(),
                    otherwise: invalid,
                };
                checks.terminate(checks.block, kind);
                let kind = TerminatorKind::Assert {
                    cond: number(Ty::BOOL, 0),
                    expected: true,
                    msg,
                    target: next,
                };
                checks.terminate(invalid.index(), kind);
                checks.block = next.index();
            }
            TagEncoding::Niche { .. } => {
                let above = Rvalue::BinaryOp(BinOp::Sub, wide, number(Ty::U128, tag.start));
                let above = checks.assign(Ty::U128, above);
                let most = number(Ty::U128, tag.end.wrapping_sub(tag.start));
                let fine = checks.assign(Ty::BOOL, Rvalue::BinaryOp(BinOp::Le, above, most));
                checks.assert(fine, msg);
            }
        }
    }
}
