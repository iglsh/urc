//! What a single access gets wrong, whatever happened before it: moving out of a place that
//! doesn't give its value away, and writing to one that isn't mutable.

use super::describe::{brief, pointer};
use super::{At, Checker};
use crate::mir::*;
use urc_hir::Mutability;
use urc_span::{Diag, Span};
use urc_ty::{Ty, TyKind};

/// Why nothing can be moved out of a place. With how many projections lead to the culprit.
enum Kept {
    /// It's behind a reference or raw pointer.
    Behind(usize),
    /// It's part of a type with a destructor.
    Drop(Ty),
    /// It's an element of an array or slice.
    Element(Ty),
}

/// Why a place can't be written to.
enum Fixed {
    /// Its variable isn't declared `mut`.
    Variable,
    /// It's behind a `&` or `*const` pointer, which the first so many projections lead to.
    Behind(usize),
}

impl Checker<'_, '_> {
    pub(super) fn check_accesses(&mut self) {
        let mut diags = Vec::new();
        for &block in &self.order {
            let flow = self.flow[block].as_ref().unwrap();
            let data = &self.c.body.blocks[block];
            for (index, statement) in data.stmts[..flow.statements].iter().enumerate() {
                let StatementKind::Assign(target, value) = &statement.kind else {
                    continue;
                };
                let at = At { block, index };
                if let Rvalue::Ref(Mutability::Mut, place)
                | Rvalue::RawPtr(Mutability::Mut, place) = value
                {
                    let capture = self.is_capture(at);
                    diags.extend(self.check_borrowed(place, statement.span, capture));
                }
                if self.is_assignment(at) && !self.wrong.contains(&at) {
                    let span = self.assignment_span(at);
                    diags.extend(self.check_assigned(target, span));
                }
                crate::mono::for_each_operand(value, &mut |operand| {
                    diags.extend(self.check_moved_out(at, operand));
                });
            }
            let Some(terminator) = &data.terminator else {
                continue;
            };
            let at = At {
                block,
                index: data.stmts.len(),
            };
            if flow.statements < at.index {
                continue;
            }
            if let TerminatorKind::Call { func, args, .. } = &terminator.kind {
                for operand in std::iter::once(func).chain(args) {
                    diags.extend(self.check_moved_out(at, operand));
                }
            }
        }
        self.diags.extend(diags);
    }

    fn check_moved_out(&self, at: At, operand: &Operand) -> Option<Diag> {
        let Operand::Move(place) = operand else {
            return None;
        };
        if place.is_local() || self.is_frame(place.local) {
            return None;
        }
        let kept = self.keeps(place)?;
        let ty = self.place_ty(place);
        if !self.moves(ty) {
            return None;
        }
        let span = self.operand_span(at, place.local);
        // A pattern takes a part of a variant: what's reported is what it matched.
        let variant = (place.projection.iter()).position(|e| matches!(e, PlaceElem::Downcast(_)));
        let diag = |code, message: String| Diag::error(message).code(code);
        let copy = |name: &str| {
            format!(
                "move occurs because {name} has type `{}`, which does not implement the `Copy` trait",
                brief(ty)
            )
        };
        Some(match kept {
            Kept::Drop(of) => diag(
                "E0509",
                format!(
                    "cannot move out of type `{}`, which implements the `Drop` trait",
                    brief(of)
                ),
            )
            .span(span, "cannot move out of here"),
            Kept::Element(of) => {
                let kind = match of.kind() {
                    TyKind::Slice(_) => "slice",
                    _ => "array",
                };
                diag(
                    "E0508",
                    format!("cannot move out of type `{}`, a non-copy {kind}", brief(of)),
                )
                .span(span, "cannot move out of here")
            }
            Kept::Behind(count) => {
                let from = pointer(self.part_ty(place, count));
                let count = variant.unwrap_or(place.projection.len());
                let variant = variant.and_then(|i| self.variant_name(place, i));
                let suffix = variant.map_or(String::new(), |v| format!(" as enum variant `{v}`"));
                let mut named = self.describe_part(place, count);
                if !suffix.is_empty() {
                    named = named.map(|name| name.trim_start_matches('*').to_string());
                }
                let message = match (&named, self.maker(place.local)) {
                    (Some(name), _) => format!("`{name}`{suffix} which is behind {from}"),
                    (None, Some((method, of))) if method.starts_with("index") => {
                        format!("index of `{}`", brief(of))
                    }
                    (None, Some((method, of))) if method.starts_with("deref") => {
                        match self.shared_pointer(of) {
                            Some(name) => format!("an `{name}`"),
                            None => format!("dereference of `{}`", brief(of)),
                        }
                    }
                    _ => match self.static_name(place.local) {
                        Some(name) => format!("static item `{name}`{suffix}"),
                        None => from.to_string(),
                    },
                };
                let name = named.map_or("value".to_string(), |name| format!("`{name}`"));
                let label = match suffix.is_empty() {
                    true => copy(&name),
                    false => "data moved here".to_string(),
                };
                diag("E0507", format!("cannot move out of {message}")).span(span, label)
            }
        })
    }

    /// `&mut place`. A closure that captures a variable mutably may do so for what the
    /// variable points to: what it does with it is checked in its own body.
    fn check_borrowed(&self, place: &Place, span: Span, capture: bool) -> Option<Diag> {
        let fixed = self.fixed(place, capture)?;
        let name = self.describe(place);
        let (what, label) = match fixed {
            Fixed::Variable => {
                let root = self.describe(&Place::local(place.local))?;
                let what = match name {
                    Some(name) if name != root => {
                        format!("`{name}` as mutable, as `{root}` is not declared as mutable")
                    }
                    _ => format!("`{root}` as mutable, as it is not declared as mutable"),
                };
                (what, "cannot borrow as mutable".to_string())
            }
            Fixed::Behind(count) => {
                let pointer = self.pointer_kind(place, count);
                let from = self.describe_part(place, count);
                match (name, self.maker(place.local), self.static_name(place.local)) {
                    (Some(name), ..) => {
                        let label = match from {
                            Some(from) if self.is_plain(place, count) => format!(
                                "`{from}` is a {pointer}, so it cannot be borrowed as mutable"
                            ),
                            _ => "cannot borrow as mutable".to_string(),
                        };
                        let what = format!("`{name}` as mutable, as it is behind a {pointer}");
                        (what, label)
                    }
                    (None, _, Some(name)) => (
                        format!("immutable static item `{name}` as mutable"),
                        "cannot borrow as mutable".to_string(),
                    ),
                    (None, Some((method, of)), _) => (
                        format!("data in {} as mutable", self.container(&method, of)?),
                        "cannot borrow as mutable".to_string(),
                    ),
                    (None, None, None) => (
                        format!("data in a {pointer} as mutable"),
                        "cannot borrow as mutable".to_string(),
                    ),
                }
            }
        };
        Some(
            Diag::error(format!("cannot borrow {what}"))
                .code("E0596")
                .span(span, label),
        )
    }

    /// `place = value`, and `place += value` on numbers.
    fn check_assigned(&self, place: &Place, span: Span) -> Option<Diag> {
        // A variable of its own can be assigned to once (`check_moves`).
        if place.is_local() && !self.c.outside.contains(&place.local) {
            return None;
        }
        let mut label = "cannot assign".to_string();
        let what = match self.fixed(place, false)? {
            Fixed::Variable => {
                let root = self.describe(&Place::local(place.local))?;
                match self.describe(place) {
                    Some(name) if name != root => {
                        format!("`{name}`, as `{root}` is not declared as mutable")
                    }
                    _ => format!("`{root}`, as it is not declared as mutable"),
                }
            }
            Fixed::Behind(count) => {
                let pointer = self.pointer_kind(place, count);
                let name = self.describe(place);
                match (name, self.maker(place.local), self.static_name(place.local)) {
                    (Some(name), ..) => {
                        if self.is_plain(place, count) {
                            let from = self.describe_part(place, count)?;
                            label = format!("`{from}` is a {pointer}, so it cannot be written to");
                        }
                        format!("`{name}`, which is behind a {pointer}")
                    }
                    (None, _, Some(name)) => format!("immutable static item `{name}`"),
                    (None, Some((method, of)), _) => {
                        format!("data in {}", self.container(&method, of)?)
                    }
                    (None, None, None) => format!("data in a {pointer}"),
                }
            }
        };
        Some(
            Diag::error(format!("cannot assign to {what}"))
                .code("E0594")
                .span(span, label),
        )
    }

    /// What an overloaded dereference or index went through.
    fn container(&self, method: &str, of: Ty) -> Option<String> {
        if method.starts_with("index") {
            return Some(format!("an index of `{}`", brief(of)));
        }
        if !method.starts_with("deref") {
            return Some("a `&` reference".to_string());
        }
        Some(match self.shared_pointer(of) {
            Some(name) => format!("an `{name}`"),
            None => format!("dereference of `{}`", brief(of)),
        })
    }

    /// Whether a pointer is a variable itself.
    fn is_plain(&self, place: &Place, count: usize) -> bool {
        count == 0 && self.variable(place.local).is_some()
    }

    fn pointer_kind(&self, place: &Place, count: usize) -> &'static str {
        match self.part_ty(place, count).kind() {
            TyKind::RawPtr(..) => "`*const` pointer",
            _ => "`&` reference",
        }
    }

    /// Why a place can't be written to. `unique`: it's enough that nothing else can reach
    /// it, as for a closure's capture.
    fn fixed(&self, place: &Place, unique: bool) -> Option<Fixed> {
        let mut unique = unique;
        for count in (0..place.projection.len()).rev() {
            if place.projection[count] != PlaceElem::Deref {
                continue;
            }
            match *self.part_ty(place, count).kind() {
                TyKind::Ref(_, Mutability::Not) | TyKind::RawPtr(_, Mutability::Not) => {
                    return Some(Fixed::Behind(count));
                }
                TyKind::RawPtr(_, Mutability::Mut) => return None,
                // What a `&mut` points to can be written through any variable that has it.
                TyKind::Ref(_, Mutability::Mut) => unique = true,
                TyKind::Adt(def, _) if self.tcx.adt_def(def).is_box => {}
                _ => return None,
            }
        }
        let immutable = self.variable(place.local).is_some_and(|v| !v.mutable);
        (immutable && !unique).then_some(Fixed::Variable)
    }

    fn variant_name(&self, place: &Place, at: usize) -> Option<String> {
        let PlaceElem::Downcast(index) = place.projection[at] else {
            return None;
        };
        let TyKind::Adt(def, _) = *self.part_ty(place, at).kind() else {
            return None;
        };
        let variant = self.tcx.adt_def(def).variants.get(index as usize)?.def;
        Some(self.tcx.hir.name(variant).as_str().to_string())
    }

    fn shared_pointer(&self, ty: Ty) -> Option<&'static str> {
        let TyKind::Adt(def, _) = *ty.kind() else {
            return None;
        };
        match self.tcx.def_path(def).as_str() {
            "alloc::rc::Rc" => Some("Rc"),
            "alloc::sync::Arc" => Some("Arc"),
            _ => None,
        }
    }

    /// What keeps the value of a place from moving out of it.
    fn keeps(&self, place: &Place) -> Option<Kept> {
        let mut ty = self.c.body.local_ty(place.local);
        for (i, element) in place.projection.iter().enumerate() {
            match (element, *ty.kind()) {
                (_, TyKind::Error) => return None,
                (PlaceElem::Deref, TyKind::Ref(to, _) | TyKind::RawPtr(to, _)) => {
                    let elements = to.builtin_index().is_some() && place.projection.len() > i + 1;
                    return Some(match elements {
                        true => Kept::Element(to),
                        false => Kept::Behind(i),
                    });
                }
                (PlaceElem::Field(..), TyKind::Adt(def, _)) => {
                    if !self.tcx.adt_def(def).is_box && self.tcx.has_drop_impl(def) {
                        return Some(Kept::Drop(ty));
                    }
                }
                (PlaceElem::Index(_), TyKind::Array(..) | TyKind::Slice(_))
                | (
                    PlaceElem::ConstantIndex { .. } | PlaceElem::Subslice { .. },
                    TyKind::Slice(_),
                ) => return Some(Kept::Element(ty)),
                _ => {}
            }
            ty = crate::mono::projection_ty(self.tcx, ty, element);
        }
        None
    }
}
