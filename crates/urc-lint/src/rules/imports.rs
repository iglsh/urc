//! Imports and macros that nothing uses.

use crate::cx::Cx;
use crate::diag::{Applicability, Finding};
use crate::lint::levels::Levels;
use crate::lint::*;
use crate::tree::SpanExt;
use rayon::prelude::*;
use urc_hir::*;
use urc_resolve::ItemNode;
use urc_span::{FxHashMap, FxHashSet, Span};
use urc_syntax::ast::{self, ItemKind as Written, UseTree, UseTreeKind};

pub fn check(cx: &Cx<'_>) {
    if cx.wants(UNUSED_IMPORTS) {
        unused(cx);
    }
    if cx.wants(UNUSED_MACROS) {
        macros(cx);
    }
}

/// The traits whose items the code of each module names by the item alone (`x.method()`, `T::new()`).
fn traits(cx: &Cx<'_>) -> FxHashMap<DefId, FxHashSet<DefId>> {
    let (r, tcx, krate) = (cx.inputs.resolver, cx.inputs.tcx, cx.inputs.krate);
    let hir = tcx.hir;
    let found: Vec<(DefId, FxHashSet<DefId>)> = (hir.bodies.par_iter().enumerate())
        .filter(|(_, body)| hir.def_krates[body.owner.0 as usize] == krate.0)
        .map(|(index, body)| {
            let types = tcx.typeck(BodyId(index as u32));
            let of_trait = |callee: &urc_ty::typeck::Callee| {
                let container = hir.parent(callee.def)?;
                match hir.get_item(container).map(|item| &item.kind) {
                    Some(ItemKind::Trait(_)) => Some(container),
                    Some(ItemKind::Impl(i)) => i.of_trait.as_ref()?.path.res.def_id(),
                    _ => None,
                }
            };
            (
                r.parent_module(body.owner),
                types.type_dependent.values().filter_map(of_trait).collect(),
            )
        })
        .collect();
    let mut traits: FxHashMap<DefId, FxHashSet<DefId>> = FxHashMap::default();
    for (module, of_body) in found {
        traits.entry(module).or_default().extend(of_body);
    }
    traits
}

fn unused(cx: &Cx<'_>) {
    let r = cx.inputs.resolver;
    // Code with errors may use anything.
    let traits = traits(cx);
    let unused = r.unused_imports(&|module, def| {
        traits
            .get(&module)
            .is_some_and(|traits| traits.contains(&def))
    });
    let spans: FxHashSet<(DefId, u32, u32)> = unused
        .iter()
        .map(|import| (import.module, import.span.lo, import.span.hi))
        .collect();
    if spans.is_empty() {
        return;
    }
    for (module, item) in &r.uses {
        let Written::Use(tree) = &item.kind else {
            continue;
        };
        if r.def(*module).krate != cx.inputs.krate {
            continue;
        }
        let is_unused = |tree: &UseTree| spans.contains(&(*module, tree.span.lo, tree.span.hi));
        let mut leaves = Vec::new();
        collect(tree, &is_unused, &mut leaves);
        let Some(first) = leaves
            .iter()
            .map(|leaf| leaf.span)
            .min_by_key(|span| span.lo)
        else {
            continue;
        };
        let mut names: Vec<String> = leaves
            .iter()
            .map(|leaf| format!("`{}`", name(leaf)))
            .collect();
        names.sort();
        let message = match names.as_slice() {
            [name] => format!("unused import: {name}"),
            [a, b] => format!("unused imports: {a} and {b}"),
            [rest @ .., last] => format!("unused imports: {}, and {last}", rest.join(", ")),
            [] => continue,
        };
        let mut finding = Finding::new(UNUSED_IMPORTS, first, message);
        for leaf in leaves.iter().filter(|leaf| leaf.span != first) {
            finding = finding.also(leaf.span, "");
        }
        if !item.span.from_expansion() {
            let mut edits = Vec::new();
            let help = if remove(cx, tree, &is_unused, &mut edits) {
                edits = vec![(whole_line(cx, item.span), String::new())];
                "remove the whole `use` item"
            } else if leaves.len() == 1 {
                "remove the unused import"
            } else {
                "remove the unused imports"
            };
            finding = finding.suggest_all(help, edits, Applicability::Exact);
        }
        let set = (cx.levels.of_node(item.span))
            .or_else(|| set_of(cx, *module))
            .unwrap_or(Levels::ROOT);
        cx.emit_at(set, finding);
    }
}

pub fn set_of(cx: &Cx<'_>, module: DefId) -> Option<levels::SetId> {
    std::iter::successors(Some(module), |&def| cx.hir.parent(def))
        .find_map(|def| cx.levels.of_def(def))
}

fn collect<'t>(
    tree: &'t UseTree,
    is_unused: &dyn Fn(&UseTree) -> bool,
    leaves: &mut Vec<&'t UseTree>,
) {
    match &tree.kind {
        UseTreeKind::Nested { items, .. } => items
            .iter()
            .for_each(|(tree, _)| collect(tree, is_unused, leaves)),
        _ if is_unused(tree) => leaves.push(tree),
        _ => {}
    }
}

/// How rustc writes an import.
fn name(tree: &UseTree) -> String {
    let segments = tree
        .prefix
        .segments
        .iter()
        .map(|segment| segment.ident.as_str());
    let mut path: Vec<&str> = segments.filter(|name| *name != "{{root}}").collect();
    match &tree.kind {
        UseTreeKind::Glob => {
            path.push("*");
            path.join("::")
        }
        UseTreeKind::Simple(Some(rename)) => format!("{} as {}", path.join("::"), rename.as_str()),
        _ => path.join("::"),
    }
}

/// Finds what to remove from a tree. Returns whether that's all of it.
fn remove(
    cx: &Cx<'_>,
    tree: &UseTree,
    is_unused: &dyn Fn(&UseTree) -> bool,
    edits: &mut Vec<(Span, String)>,
) -> bool {
    let UseTreeKind::Nested { items, .. } = &tree.kind else {
        return is_unused(tree);
    };
    let mut inside = Vec::new();
    let gone: Vec<bool> = items
        .iter()
        .map(|(tree, _)| remove(cx, tree, is_unused, &mut inside))
        .collect();
    if gone.iter().all(|&gone| gone) {
        return !items.is_empty();
    }
    edits.extend(inside);
    let span = |index: usize| items[index].0.span;
    let last_kept = gone.iter().rposition(|&gone| !gone).unwrap_or_default();
    for index in 0..items.len() {
        if !gone[index] {
            continue;
        }
        // With the comma after it, or those at the end with the one before.
        let removed = match index < last_kept {
            true => span(index).with_hi(span(index + 1).lo),
            false => span(index - 1)
                .with_lo(span(index - 1).hi)
                .with_hi(span(index).hi),
        };
        edits.push((removed, String::new()));
    }
    false
}

/// An item with the line end after it, if there's nothing else on its lines.
fn whole_line(cx: &Cx<'_>, span: Span) -> Span {
    let after = cx.snippet(span.with_lo(span.hi).with_hi(span.hi + 1));
    if after == "\n" {
        span.with_hi(span.hi + 1)
    } else {
        span
    }
}

fn macros(cx: &Cx<'_>) {
    let r = cx.inputs.resolver;
    for (index, node) in r.nodes.iter().enumerate().skip(r.base.defs) {
        let def = DefId(index as u32);
        let ItemNode::Item(item) = node else { continue };
        let Written::MacroDef(ast::MacroDef { macro_rules, .. }) = &item.kind else {
            continue;
        };
        let is_public = match macro_rules {
            true => crate::attrs::has(&item.attrs, "macro_export"),
            false => r.def(def).vis == Vis::Public,
        };
        if r.def(def).krate != cx.inputs.krate
            || is_public
            || r.is_macro_used(def)
            || item.ident.as_str().starts_with('_')
        {
            continue;
        }
        if is_in_attribute(cx, item.ident.as_str()) {
            continue;
        }
        let set = cx
            .levels
            .of_node(item.span)
            .or_else(|| set_of(cx, def))
            .unwrap_or(Levels::ROOT);
        let message = format!("unused macro definition: `{}`", item.ident.as_str());
        cx.emit_at(set, Finding::new(UNUSED_MACROS, item.ident.span, message));
    }
}

/// Whether an attribute mentions a macro, as in `#[doc = concat!(name!(), "…")]`: those aren't expanded.
fn is_in_attribute(cx: &Cx<'_>, name: &str) -> bool {
    let r = cx.inputs.resolver;
    (r.base.defs..r.nodes.len()).any(|index| {
        cx.inputs
            .attributes_of(DefId(index as u32))
            .iter()
            .any(|attribute| {
                let span = attribute.span;
                cx.snippet(span).contains(&format!("{name}!"))
            })
    })
}
