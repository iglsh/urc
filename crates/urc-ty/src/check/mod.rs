//! Checks that only refuse programs: nothing after them needs to know their results.
//!
//! They run for the crates being compiled, and not for published packages, which passed them
//! before (see [`TyCtxt::validate`]). In doubt a program is accepted.

pub(crate) mod coherence;
mod consts;
pub(crate) mod entry;
mod impls;
pub mod patterns;
mod types;
pub(crate) mod wf;

use crate::TyCtxt;
use crate::infer::InferCtxt;
use crate::traits::{Eval, NoClosures, ParamEnv, Solver};
use crate::ty::*;
use std::sync::Arc;
use urc_hir::{BodyId, BodyKind, DefId, DefKind, ItemKind};
use urc_span::Span;

impl TyCtxt<'_> {
    /// What can be wrong with a body whose types are right.
    pub(crate) fn validate_body(&self, id: BodyId) {
        if self.validate {
            patterns::check_body(self, id, &self.typeck(id));
            wf::check_body(self, id);
            consts::check_body(self, id, &self.typeck(id));
        }
    }

    /// Whether these checks are for something of this crate.
    pub(crate) fn is_validated(&self, def: DefId) -> bool {
        self.validate && (self.validate_std || self.hir.is_checked(def))
    }

    /// What can be wrong with items, apart from their bodies.
    pub(crate) fn validate_items(&self) {
        use rayon::prelude::*;
        if !self.validate {
            return;
        }
        (self.first_item..self.hir.items.len())
            .into_par_iter()
            .with_min_len(64)
            .for_each(|index| {
                let def = DefId(index as u32);
                if let Some(item) = self.hir.get_item(def)
                    && self.is_validated(def)
                {
                    self.validate_item(item);
                }
            });
        coherence::check_inherent_overlap(self, &self.hir.impls[self.first_impl..]);
    }

    /// The type a constant without a name has where it is: that of the enum's discriminants,
    /// of a const parameter or `usize`.
    pub(crate) fn anon_const_type(&self, id: BodyId) -> Option<Ty> {
        if let Some(&ty) = self.const_types.lock().unwrap().get(&id) {
            return Some(ty);
        }
        let item = self.hir.get_item(self.hir.body(id).owner)?;
        let ItemKind::Enum { variants, .. } = &item.kind else {
            return None;
        };
        let repr = item.attrs.repr.int;
        (variants.iter().any(|variant| variant.discr == Some(id)))
            .then(|| repr.map_or(Ty::ISIZE, crate::lower_ty::prim_ty))
    }

    /// The type of one of the [`Self::validated_constants`].
    pub fn constant_type(&self, id: BodyId) -> Ty {
        let body = self.hir.body(id);
        match body.kind {
            BodyKind::AnonConst => self.anon_const_type(id).unwrap_or(Ty::ERROR),
            _ => self.type_of(body.owner),
        }
    }

    /// The constants without parameters that have to have a value.
    pub fn validated_constants(&self) -> impl Iterator<Item = BodyId> + '_ {
        (self.first_body..self.hir.bodies.len()).filter_map(|index| {
            let id = BodyId(index as u32);
            let body = self.hir.body(id);
            if !self.is_validated(body.owner) || !self.identity_args(body.owner).is_empty() {
                return None;
            }
            match body.kind {
                // One of an impl or trait is only computed where it's used.
                BodyKind::Const if self.hir.def_kind(body.owner) != DefKind::Const => return None,
                BodyKind::Const | BodyKind::Static | BodyKind::AnonConst => {}
                BodyKind::Fn | BodyKind::FieldDefault { .. } => return None,
            }
            if body.kind == BodyKind::AnonConst && self.anon_const_type(id).is_none() {
                return None;
            }
            let ty = self.constant_type(id);
            let results = self.typeck(id);
            let is_known = !results.tainted_by_errors && !ty.has_errors() && !ty.has_params();
            is_known.then_some(id)
        })
    }

    fn validate_item(&self, item: &urc_hir::Item) {
        if let ItemKind::Impl(header) = &item.kind {
            if coherence::check(self, item.def, header) {
                impls::check(self, item.def, header);
            }
        }
        types::check(self, item);
        wf::check(self, item);
    }
}

/// The bounds in scope of an item.
struct Env<'a, 'h> {
    tcx: &'a TyCtxt<'h>,
    env: Arc<ParamEnv>,
}

impl<'a, 'h> Env<'a, 'h> {
    fn of(tcx: &'a TyCtxt<'h>, def: DefId) -> Self {
        let env = ParamEnv::for_item(tcx, def);
        Env { tcx, env }
    }

    fn normalize(&self, ty: Ty) -> Ty {
        normalize(self.tcx, &self.env, ty)
    }
}

/// A type with its projections replaced by what they are, as far as that's known.
fn normalize(tcx: &TyCtxt<'_>, env: &ParamEnv, ty: Ty) -> Ty {
    if !ty.can_normalize() {
        return ty;
    }
    let infcx = InferCtxt::new(tcx);
    let solver = Solver::new(tcx, &infcx, env, &NoClosures);
    let mut pending = Vec::new();
    let normal = solver.normalize(ty, &mut pending);
    solver.solve_now(pending);
    let normal = infcx.resolve_vars(normal);
    if normal.has_infer() { ty } else { normal }
}

fn eval(tcx: &TyCtxt<'_>, env: &ParamEnv, goal: Predicate) -> Eval {
    let infcx = InferCtxt::new(tcx);
    Solver::new(tcx, &infcx, env, &NoClosures).evaluate(goal)
}

/// Whether two normalized types are different for sure, whatever their parameters are.
fn unequal(a: Ty, b: Ty) -> bool {
    Differ { rigid: true }.types(a, b)
}

/// Whether arguments are different for sure, whatever each side's parameters stand for.
fn may_differ(a: Args, b: Args) -> bool {
    Differ { rigid: false }.args(a, b)
}

struct Differ {
    /// Whether a parameter is only equal to itself, instead of to anything.
    rigid: bool,
}

impl Differ {
    fn args(&self, a: Args, b: Args) -> bool {
        (a.as_slice().iter().zip(b.as_slice())).any(|(a, b)| match (*a, *b) {
            (GenericArg::Ty(a), GenericArg::Ty(b)) => self.types(a, b),
            (GenericArg::Const(a), GenericArg::Const(b)) => self.consts(a, b),
            _ => false,
        })
    }

    fn lists(&self, a: TyList, b: TyList) -> bool {
        let (a, b) = (a.as_slice(), b.as_slice());
        a.len() != b.len() || a.iter().zip(b).any(|(&a, &b)| self.types(a, b))
    }

    fn types(&self, a: Ty, b: Ty) -> bool {
        if a == b {
            return false;
        }
        match (*a.kind(), *b.kind()) {
            (TyKind::Alias(..) | TyKind::Error | TyKind::Infer(_) | TyKind::Pat(..), _)
            | (_, TyKind::Alias(..) | TyKind::Error | TyKind::Infer(_) | TyKind::Pat(..)) => false,
            (TyKind::Param(..), _) | (_, TyKind::Param(..)) if !self.rigid => false,
            (TyKind::Adt(a, x), TyKind::Adt(b, y)) => a != b || self.args(x, y),
            (TyKind::Param(a, _), TyKind::Param(b, _)) => a != b,
            (TyKind::Array(a, n), TyKind::Array(b, m)) => self.types(a, b) || self.consts(n, m),
            (TyKind::Slice(a), TyKind::Slice(b)) => self.types(a, b),
            (TyKind::RawPtr(a, m), TyKind::RawPtr(b, n))
            | (TyKind::Ref(a, m), TyKind::Ref(b, n)) => m != n || self.types(a, b),
            (TyKind::Tuple(a), TyKind::Tuple(b)) => self.lists(a, b),
            (TyKind::FnPtr(a), TyKind::FnPtr(b)) => {
                a.abi != b.abi
                    || a.unsafe_ != b.unsafe_
                    || a.c_variadic != b.c_variadic
                    || self.lists(a.inputs_and_output, b.inputs_and_output)
            }
            (TyKind::Dynamic(a), TyKind::Dynamic(b)) => match (a.principal(), b.principal()) {
                (Some((a, x)), Some((b, y))) => a != b || self.args(x, y),
                (a, b) => a.is_some() != b.is_some(),
            },
            (TyKind::Closure(..) | TyKind::Coroutine(..) | TyKind::FnDef(..), _)
            | (_, TyKind::Closure(..) | TyKind::Coroutine(..) | TyKind::FnDef(..)) => false,
            // Equal simple types have the same number.
            _ => true,
        }
    }

    fn consts(&self, a: Const, b: Const) -> bool {
        match (a.kind(), b.kind()) {
            (ConstKind::Value(a), ConstKind::Value(b)) => a != b,
            (ConstKind::Param(a, _), ConstKind::Param(b, _)) => self.rigid && a != b,
            (ConstKind::Param(..), ConstKind::Value(_))
            | (ConstKind::Value(_), ConstKind::Param(..)) => self.rigid,
            _ => false,
        }
    }
}

/// `impl Trait for Type` or `struct Name<T>`, without what's in it.
fn header_span(tcx: &TyCtxt<'_>, def: DefId) -> Span {
    let Some(item) = tcx.hir.get_item(def) else {
        return tcx.hir.span(def);
    };
    let end = match &item.kind {
        ItemKind::Fn(f) => return f.sig_span,
        ItemKind::Impl(header) => header.self_ty.span,
        ItemKind::Struct { generics, .. }
        | ItemKind::Union { generics, .. }
        | ItemKind::Enum { generics, .. }
        | ItemKind::Trait(urc_hir::TraitItem { generics, .. }) => {
            if generics.span.is_dummy() || generics.span.hi < item.name_span.hi {
                item.name_span
            } else {
                generics.span
            }
        }
        _ => return item.span,
    };
    if end.is_dummy() || end.ctxt != item.span.ctxt || end.hi < item.span.lo {
        return item.span;
    }
    Span {
        hi: end.hi,
        ..item.span
    }
}

/// The path of a definition as messages write it: only its name if nothing else has it,
/// otherwise without the name of the crate itself.
fn def_name(tcx: &TyCtxt<'_>, def: DefId) -> String {
    trimmed(tcx, &tcx.def_path(def))
}

/// A type as messages write it.
pub(crate) fn type_name(tcx: &TyCtxt<'_>, ty: Ty) -> String {
    let name = trimmed(tcx, &ty.to_string());
    // The defaults that nobody writes.
    name.replace(", Global>", ">")
        .replace(", RandomState>", ">")
}

/// `T: Trait<U>`.
fn pred_name(tcx: &TyCtxt<'_>, predicate: Predicate) -> String {
    let Predicate::Trait(tr) = predicate else {
        return String::new();
    };
    let rest: Vec<String> = (tr.args.as_slice().iter().skip(1))
        .map(|arg| match *arg {
            GenericArg::Ty(ty) => type_name(tcx, ty),
            GenericArg::Const(value) => crate::print::const_to_string(value),
        })
        .collect();
    let args = if rest.is_empty() {
        String::new()
    } else {
        format!("<{}>", rest.join(", "))
    };
    let self_ty = type_name(tcx, tr.self_ty());
    format!("{self_ty}: {}{args}", def_name(tcx, tr.def))
}

/// Shortens the paths in a message.
fn trimmed(tcx: &TyCtxt<'_>, text: &str) -> String {
    let mut out = String::new();
    let is_path = |c: char| c == ':' || c == '_' || c.is_alphanumeric();
    let mut rest = text;
    while let Some(start) = rest.find(is_path) {
        out.push_str(&rest[..start]);
        rest = &rest[start..];
        let end = rest.find(|c| !is_path(c)).unwrap_or(rest.len());
        // `x: T` has a colon of its own.
        let path = rest[..end].trim_end_matches(':');
        out.push_str(&trimmed_path(tcx, path));
        out.push_str(&rest[path.len()..end]);
        rest = &rest[end..];
    }
    out + rest
}

fn trimmed_path(tcx: &TyCtxt<'_>, path: &str) -> String {
    let parts: Vec<&str> = path.split("::").collect();
    if parts.len() < 2 {
        return path.to_owned();
    }
    // The type or trait in the path, whose name can be enough.
    let is_type = |kind: DefKind| {
        matches!(
            kind,
            DefKind::Struct
                | DefKind::Enum
                | DefKind::Union
                | DefKind::Trait
                | DefKind::TyAlias
                | DefKind::ForeignTy
        )
    };
    for (index, part) in parts.iter().enumerate().skip(1) {
        let name = urc_span::Symbol::intern(part);
        let named = (tcx.hir.def_names.iter().zip(&tcx.hir.def_kinds))
            .filter(|&(&other, &kind)| other == name && is_type(kind))
            .take(2)
            .count();
        if named == 1 {
            return parts[index..].join("::");
        }
    }
    let local = parts[0] == tcx.hir.crate_name.as_str();
    match parts[0] {
        _ if local => parts[1..].join("::"),
        "core" | "alloc" => format!("std::{}", parts[1..].join("::")),
        _ => path.to_owned(),
    }
}
