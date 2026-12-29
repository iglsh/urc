//! Runs the rules on the HIR.

use crate::cx::{BodyCx, Cx};
use crate::diag::Report;
use crate::lint::levels::Levels;
use crate::{Inputs, rules};
use rayon::prelude::*;
use urc_hir::*;

/// Whether a `derive` wrote it.
fn is_derived(hir: &Crate, mut def: DefId) -> bool {
    loop {
        if hir
            .get_item(def)
            .is_some_and(|item| item.attrs.automatically_derived)
        {
            return true;
        }
        match hir.parent(def) {
            Some(parent) => def = parent,
            None => return false,
        }
    }
}

pub fn run(inputs: &Inputs<'_>, levels: &Levels) -> Vec<Report> {
    let hir = inputs.tcx.hir;
    let is_own = |def: DefId| hir.def_krates[def.0 as usize] == inputs.krate.0;
    let bodies: Vec<BodyId> = (hir.bodies.iter().enumerate())
        .filter(|(_, body)| is_own(body.owner) && !is_derived(hir, body.owner))
        .map(|(index, _)| BodyId(index as u32))
        .collect();
    let defs: Vec<DefId> = (hir.items.iter().enumerate())
        .filter_map(|(index, item)| item.as_ref().map(|_| DefId(index as u32)))
        .filter(|&def| is_own(def) && !is_derived(hir, def))
        .collect();
    let mut reports: Vec<Report> = bodies
        .par_iter()
        .flat_map_iter(|&id| body(inputs, levels, id))
        .collect();
    let of_items = defs.par_iter().flat_map_iter(|&def| {
        let cx = Cx::new(inputs, levels, def);
        if let Some(item) = hir.get_item(def) {
            rules::late_item(&cx, item);
        }
        cx.reports.into_inner()
    });
    reports.par_extend(of_items);
    let cx = Cx::new(inputs, levels, inputs.root);
    rules::late_crate(&cx);
    reports.extend(cx.reports.into_inner());
    reports
}

fn body(inputs: &Inputs<'_>, levels: &Levels, id: BodyId) -> Vec<Report> {
    let cx = Cx::new(inputs, levels, inputs.tcx.hir.body(id).owner);
    let cx = BodyCx::new(cx, id);
    if cx.types.tainted_by_errors {
        return Vec::new();
    }
    rules::late_body(&cx);
    for index in 0..cx.body.exprs.len() {
        let e = ExprId(index as u32);
        if !cx.is_made_up(e) && !levels.is_mixed(cx.span(e)) {
            rules::late_expr(&cx, e);
        }
    }
    for index in 0..cx.body.pats.len() {
        rules::late_pat(&cx, PatId(index as u32));
    }
    cx.cx.reports.into_inner()
}
