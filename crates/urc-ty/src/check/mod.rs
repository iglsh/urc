//! Checks that only refuse programs: nothing after them needs to know their results.
//!
//! They run for the crates being compiled, and not for published packages, which passed them
//! before (see [`TyCtxt::validate`]). In doubt a program is accepted.

mod patterns;

use crate::TyCtxt;
use crate::infer::InferCtxt;
use crate::traits::{NoClosures, ParamEnv, Solver};
use crate::ty::*;
use urc_hir::{BodyId, DefId};

impl TyCtxt<'_> {
    /// What can be wrong with a body whose types are right.
    pub(crate) fn validate_body(&self, id: BodyId) {
        if self.validate {
            patterns::check_body(self, id, &self.typeck(id));
        }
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

/// The path of a definition as messages write it: without the name of the crate itself.
fn def_name(tcx: &TyCtxt<'_>, def: DefId) -> String {
    let path = tcx.def_path(def);
    if tcx.hir.is_local(def)
        && let Some(rest) = path.strip_prefix(tcx.hir.crate_name.as_str())
        && let Some(rest) = rest.strip_prefix("::")
    {
        return rest.to_owned();
    }
    public_name(path)
}

/// What a path of the standard library's is called in programs.
fn public_name(path: String) -> String {
    for hidden in ["core::", "alloc::"] {
        if let Some(rest) = path.strip_prefix(hidden) {
            return format!("std::{rest}");
        }
    }
    path
}

/// A type as messages write it.
fn type_name(tcx: &TyCtxt<'_>, ty: Ty) -> String {
    let prefix = format!("{}::", tcx.hir.crate_name);
    ty.to_string().replace(&prefix, "")
}
