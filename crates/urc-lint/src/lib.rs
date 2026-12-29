//! The linter of URC: rustc's and clippy's lints on URC's own syntax tree, HIR and types.
//!
//! It runs after a crate has been checked, only when asked to. `early` goes over the expanded
//! syntax tree, finds out where which levels hold, and runs the rules about how code is
//! written; `late` runs those that need names and types, on all bodies in parallel.

mod attrs;
pub mod conf;
mod consts;
mod cx;
pub mod diag;
mod early;
mod format;
mod late;
pub mod lint;
mod markdown;
mod names;
mod rules;
mod same;
mod tree;

use conf::Conf;
use diag::{Finding, Report};
use lint::Level;
use lint::levels::{Levels, Msrv};
use std::path::PathBuf;
use std::sync::OnceLock;
use urc_resolve::{BindingKind, CrateNum, DefId, DefKind, Res, Resolver, Vis};
use urc_span::hygiene::ExpnKind;
use urc_span::{FxHashMap, FxHashSet, Span, Symbol, SyntaxContext, source_map};
use urc_syntax::ast::Attribute;
use urc_ty::TyCtxt;

/// What the command line says about lints.
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// `-W name` and the like, in order.
    pub flags: Vec<(Level, String)>,
    pub cap: Option<Level>,
    /// Where to look for `clippy.toml`, and in the directories above.
    pub directory: PathBuf,
    /// The package's `rust-version`.
    pub rust_version: Option<String>,
    pub is_test: bool,
}

/// What the rules work on.
pub struct Inputs<'a> {
    pub resolver: &'a Resolver<'a>,
    pub tcx: &'a TyCtxt<'a>,
    pub krate: CrateNum,
    pub root: DefId,
    pub conf: Conf,
    /// The crate's own.
    pub attributes: &'a [Attribute],
    /// The blocks with items, by the definition they are in the body of.
    pub blocks: FxHashMap<DefId, Vec<DefId>>,
    pub std_names: names::StdNames,
    pub std_traits: FxHashMap<Symbol, DefId>,
    pub is_test: bool,
    exported: OnceLock<FxHashSet<DefId>>,
}

impl<'a> Inputs<'a> {
    /// What other crates can name.
    pub fn exported(&self) -> &FxHashSet<DefId> {
        self.exported.get_or_init(|| exported(self))
    }

    /// Whether the text of a statement starts with an attribute.
    pub fn attributes_in(&self, span: Span) -> bool {
        source_map()
            .snippet(span)
            .is_some_and(|text| text.starts_with('#'))
    }

    pub fn is_no_std(&self) -> bool {
        attrs::has(self.attributes, "no_std")
    }

    /// The attributes that an item is written with.
    pub fn attributes_of(&self, def: DefId) -> &'a [Attribute] {
        use urc_resolve::ItemNode;
        match &self.resolver.nodes[def.0 as usize] {
            ItemNode::None | ItemNode::DeriveInput(_) => &[],
            ItemNode::Item(item) => &item.attrs,
            ItemNode::Assoc(item) => &item.attrs,
            ItemNode::Foreign(item) => &item.attrs,
        }
    }
}

fn exported(inputs: &Inputs<'_>) -> FxHashSet<DefId> {
    let r = inputs.resolver;
    let mut found = FxHashSet::default();
    let mut left = vec![inputs.root];
    while let Some(def) = left.pop() {
        if r.def(def).krate != inputs.krate || !found.insert(def) {
            continue;
        }
        match r.def_kind(def) {
            DefKind::Mod => {
                let Some(module) = r.modules.get(&def) else {
                    continue;
                };
                for binding in module.resolutions.values() {
                    if binding.vis == Vis::Public
                        && binding.kind != BindingKind::Implicit
                        && let Res::Def(_, target) = binding.res
                    {
                        left.push(target);
                    }
                }
            }
            DefKind::Enum | DefKind::Trait => left.extend(r.children(def)),
            DefKind::Struct | DefKind::Union => {
                left.extend(
                    r.children(def)
                        .iter()
                        .filter(|child| r.def(**child).vis == Vis::Public),
                );
            }
            _ => {}
        }
    }
    // `pub use … as _;` has no name.
    left.extend(r.nameless_exports());
    while let Some(def) = left.pop() {
        if r.def(def).krate == inputs.krate
            && found.insert(def)
            && matches!(r.def_kind(def), DefKind::Enum | DefKind::Trait)
        {
            left.extend(r.children(def));
        }
    }
    // The items of impls of what's exported.
    for (index, def) in r.defs.iter().enumerate().skip(r.base.defs) {
        let id = DefId(index as u32);
        if def.krate != inputs.krate || !matches!(def.kind, DefKind::Impl { .. }) {
            continue;
        }
        let of = match inputs.tcx.type_of(id).kind() {
            urc_ty::TyKind::Adt(adt, _) => Some(*adt),
            _ => None,
        };
        if of.is_some_and(|adt| !found.contains(&adt)) {
            continue;
        }
        found.insert(id);
        let of_trait = matches!(def.kind, DefKind::Impl { of_trait: true });
        let is_visible = |child: &&DefId| of_trait || r.def(**child).vis == Vis::Public;
        found.extend(r.children(id).iter().filter(is_visible));
    }
    found
}

/// Whether the code there is the crate's own: written in it, or by one of its macros.
pub(crate) fn is_reportable(inputs: &Inputs<'_>, span: Span) -> bool {
    if span.is_dummy() {
        return false;
    }
    if span.ctxt != SyntaxContext::ROOT {
        let expn = span.ctxt.outer_expn().data();
        if expn.kind == ExpnKind::Macro && expn.def_crate != inputs.krate.0 {
            return false;
        }
    }
    source_map()
        .file_of(span.lo)
        .is_some_and(|file| file.path.is_some())
}

/// Finds what there is to say about a crate, in the order of its source.
pub fn run<'a>(
    resolver: &'a Resolver<'a>,
    tcx: &'a TyCtxt<'a>,
    krate: CrateNum,
    options: &Options,
) -> Result<Vec<Report>, String> {
    let conf = Conf::load(&options.directory)?;
    let msrv = (conf.msrv.as_deref())
        .or(options.rust_version.as_deref())
        .and_then(Msrv::parse);
    let std_names = names::StdNames::new(tcx.hir, krate.0);
    let inputs = Inputs {
        resolver,
        tcx,
        krate,
        root: resolver.crate_roots[krate.0 as usize],
        conf,
        attributes: match krate {
            CrateNum::LOCAL => &resolver.crate_attrs,
            _ => &[],
        },
        blocks: early::blocks(resolver, krate),
        std_traits: std_names.traits(tcx.hir),
        std_names,
        is_test: options.is_test,
        exported: OnceLock::new(),
    };
    let levels = Levels::new(&options.flags, options.cap, msrv);
    let mut early = early::EarlyCx::new(&inputs, levels);
    early.check_crate();
    let (levels, mut reports) = (early.levels, early.reports);
    reports.extend(late::run(&inputs, &levels));
    for (span, set, reason) in levels.unmet() {
        let id = lint::UNFULFILLED_LINT_EXPECTATIONS;
        if let Some(level) = levels.report(set, id) {
            let mut finding = Finding::new(id, span, "this lint expectation is unfulfilled");
            if let Some(reason) = reason {
                finding = finding.note(reason.as_str());
            }
            reports.push(Report { finding, level });
        }
    }
    reports.sort_by_key(Report::position);
    // A macro's body is looked at once per use, but it's one place in the source.
    let mut seen = FxHashSet::default();
    reports.retain(|report| seen.insert((report.position(), report.finding.message.clone())));
    let mut explained = FxHashSet::default();
    for report in &mut reports {
        if explained.insert(report.finding.lint) {
            report.explain_level();
        }
    }
    Ok(reports)
}
