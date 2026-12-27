//! What messages call places.

use super::Checker;
use crate::mir::*;
use urc_hir::Mutability;
use urc_ty::{Ty, TyKind};

impl Checker<'_, '_> {
    /// A place in the program's words: `x.field`, `*x`, `x[..]`. `None` for one in a value
    /// without a name.
    pub(super) fn describe(&self, place: &Place) -> Option<String> {
        self.describe_part(place, place.projection.len())
    }

    /// The place the first `count` projections lead to.
    pub(super) fn describe_part(&self, place: &Place, count: usize) -> Option<String> {
        let mut text = self.variable(place.local)?.name.name.as_str().to_string();
        let mut ty = self.c.body.local_ty(place.local);
        let mut variant = 0;
        // Dereferences that a field access after them leaves out.
        let mut derefs = 0;
        for element in &place.projection[..count] {
            match element {
                PlaceElem::Deref => derefs += 1,
                PlaceElem::Downcast(index) => variant = *index as usize,
                PlaceElem::Field(index, _) => {
                    derefs = 0;
                    text = format!("{text}.{}", self.field_name(ty, variant, *index));
                    variant = 0;
                }
                PlaceElem::Index(local) => {
                    derefs = 0;
                    let index = self.variable(*local).map(|variable| variable.name.name);
                    text = match index {
                        Some(index) => format!("{text}[{}]", index.as_str()),
                        None => format!("{text}[_]"),
                    };
                }
                PlaceElem::ConstantIndex { .. } | PlaceElem::Subslice { .. } => {
                    derefs = 0;
                    text.push_str("[..]");
                }
            }
            ty = crate::mono::projection_ty(self.tcx, ty, element);
        }
        text.insert_str(0, &"*".repeat(derefs));
        Some(text)
    }

    fn field_name(&self, ty: Ty, variant: usize, index: u32) -> String {
        if let TyKind::Adt(def, _) = *ty.kind()
            && let Some(variant) = self.tcx.adt_def(def).variants.get(variant)
            && let Some(field) = variant.fields.get(index as usize)
        {
            return field.name.as_str().to_string();
        }
        index.to_string()
    }

    /// What a temporary was made by: the function called, and the type it was for.
    pub(super) fn maker(&self, local: Local) -> Option<(String, Ty)> {
        self.c.body.blocks.iter().find_map(|block| {
            let TerminatorKind::Call {
                func: Operand::Constant(func),
                destination,
                ..
            } = &block.terminator.as_ref()?.kind
            else {
                return None;
            };
            let TyKind::FnDef(def, args) = *func.ty.kind() else {
                return None;
            };
            let made = destination.is_local() && destination.local == local;
            let of = made.then(|| args.as_slice().first()?.as_ty()).flatten()?;
            Some((self.tcx.hir.name(def).as_str().to_string(), of))
        })
    }

    /// The static a temporary holds the address of.
    pub(super) fn static_name(&self, local: Local) -> Option<String> {
        let statements = self.c.body.blocks.iter().flat_map(|block| &block.stmts);
        statements
            .filter_map(|statement| match &statement.kind {
                StatementKind::Assign(place, Rvalue::Use(Operand::Constant(value)))
                    if place.is_local() && place.local == local =>
                {
                    match value.kind {
                        ConstValue::StaticRef(def) => {
                            Some(self.tcx.hir.name(def).as_str().to_string())
                        }
                        _ => None,
                    }
                }
                _ => None,
            })
            .next()
    }
}

/// What a pointer type is called: `a shared reference`.
pub(super) fn pointer(ty: Ty) -> &'static str {
    match ty.kind() {
        TyKind::Ref(_, Mutability::Not) => "a shared reference",
        TyKind::Ref(_, Mutability::Mut) => "a mutable reference",
        _ => "a raw pointer",
    }
}

/// A type without the paths of what it names, and without the global allocator.
pub(super) fn brief(ty: Ty) -> String {
    let full = ty.to_string().replace(", alloc::alloc::Global", "");
    let mut out = String::with_capacity(full.len());
    let mut word = 0;
    let mut rest = full.as_str();
    while let Some(c) = rest.chars().next() {
        rest = &rest[c.len_utf8()..];
        if c == ':' && rest.starts_with(':') && word < out.len() {
            out.truncate(word);
            rest = &rest[1..];
            continue;
        }
        out.push(c);
        if !(c.is_alphanumeric() || c == '_') {
            word = out.len();
        }
    }
    out
}
