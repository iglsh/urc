//! Which level a lint has where: flags, then the attributes around the code, innermost last.

use super::{Group, Level, LintId, Named, find};
use std::sync::atomic::{AtomicBool, Ordering};
use urc_hir::DefId;
use urc_span::{FxHashMap, FxHashSet, Span, Symbol};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SetId(u32);

/// What gave a lint its level.
#[derive(Clone, Debug)]
pub enum Source {
    Default,
    /// `-W name`, with the name as it was written.
    Flag(String, Level),
    /// An attribute, with the name in it and its `reason`.
    Attribute(Span, String, Option<Symbol>),
}

#[derive(Clone, Debug)]
struct Spec {
    level: Level,
    source: Source,
    expectation: Option<usize>,
}

#[derive(Default)]
struct Set {
    parent: Option<SetId>,
    specs: FxHashMap<LintId, Spec>,
    warnings: Option<Spec>,
    msrv: Option<Msrv>,
}

/// `#[expect(…)]`, with the lints of one of its names.
struct Expectation {
    span: Span,
    lints: Vec<LintId>,
    /// The lints around it, which say what happens if it isn't met.
    set: SetId,
    reason: Option<Symbol>,
    met: AtomicBool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub struct Msrv(pub u32, pub u32);

impl Msrv {
    pub fn parse(text: &str) -> Option<Msrv> {
        let mut parts = text.trim().split(['.', '-']);
        let major = parts.next()?.parse().ok()?;
        let minor = parts.next().map_or(Some(0), |minor| minor.parse().ok())?;
        Some(Msrv(major, minor))
    }
}

/// The level of a lint at some place, and why.
pub struct Resolved {
    pub level: Level,
    pub source: Source,
}

type Node = (u32, u32, u32);

pub struct Levels {
    sets: Vec<Set>,
    /// The sets of the nodes in bodies that aren't their item's.
    nodes: FxHashMap<Node, SetId>,
    defs: FxHashMap<DefId, SetId>,
    /// The expressions that a macro put together from parts written elsewhere (`$a + $b`): their
    /// spans look like source.
    mixed: FxHashSet<Node>,
    /// The expressions with attributes.
    attributed: FxHashSet<Node>,
    /// The definitions that are only there when testing.
    tests: FxHashSet<DefId>,
    expectations: Vec<Expectation>,
    /// The lints that no flag or attribute turns on anywhere, by index.
    silent: Vec<bool>,
    cap: Option<Level>,
}

fn node(span: Span) -> Node {
    (span.lo, span.hi, span.ctxt.0)
}

impl Levels {
    pub const ROOT: SetId = SetId(0);

    pub fn new(flags: &[(Level, String)], cap: Option<Level>, msrv: Option<Msrv>) -> Levels {
        let mut levels = Levels {
            sets: vec![Set {
                msrv,
                ..Set::default()
            }],
            nodes: FxHashMap::default(),
            defs: FxHashMap::default(),
            tests: FxHashSet::default(),
            mixed: FxHashSet::default(),
            attributed: FxHashSet::default(),
            expectations: Vec::new(),
            silent: LintId::all()
                .map(|id| id.lint().group.default_level() == Level::Allow)
                .collect(),
            cap,
        };
        for (level, name) in flags {
            let source = Source::Flag(name.clone(), *level);
            levels.set(Self::ROOT, *level, name, source, None);
        }
        levels
    }

    /// A set for what's inside `parent` with attributes of its own.
    pub fn child(&mut self, parent: SetId) -> SetId {
        self.sets.push(Set {
            parent: Some(parent),
            ..Set::default()
        });
        SetId(self.sets.len() as u32 - 1)
    }

    pub fn set_msrv(&mut self, set: SetId, msrv: Msrv) {
        self.sets[set.0 as usize].msrv = Some(msrv);
    }

    /// Gives the lints that `name` means a level. Returns whether anything has that name.
    pub fn set(
        &mut self,
        set: SetId,
        level: Level,
        name: &str,
        source: Source,
        reason: Option<Symbol>,
    ) -> bool {
        let lints = match find(name) {
            Named::Lints(lints) | Named::Group(lints) => lints,
            Named::Warnings => {
                self.sets[set.0 as usize].warnings = Some(Spec {
                    level,
                    source,
                    expectation: None,
                });
                return true;
            }
            Named::Removed => return true,
            Named::Unknown => return false,
        };
        let expectation = match (level, &source) {
            (Level::Expect, Source::Attribute(span, ..)) => {
                self.expectations.push(Expectation {
                    span: *span,
                    lints: lints.clone(),
                    set: self.sets[set.0 as usize].parent.unwrap_or(Self::ROOT),
                    reason,
                    met: AtomicBool::new(false),
                });
                Some(self.expectations.len() - 1)
            }
            _ => None,
        };
        for id in lints {
            if level > Level::Expect {
                self.silent[id.0 as usize] = false;
            }
            if let Some(Level::Forbid | Level::ForceWarn) =
                self.spec(set, id).map(|spec| spec.level)
                && level != Level::Forbid
            {
                continue;
            }
            let spec = Spec {
                level,
                source: source.clone(),
                expectation,
            };
            self.sets[set.0 as usize].specs.insert(id, spec);
        }
        true
    }

    pub fn record_node(&mut self, span: Span, set: SetId) {
        self.nodes.insert(node(span), set);
    }

    pub fn record_def(&mut self, def: DefId, set: SetId) {
        self.defs.insert(def, set);
    }

    pub fn record_mixed(&mut self, span: Span) {
        self.mixed.insert(node(span));
    }

    pub fn is_mixed(&self, span: Span) -> bool {
        self.mixed.contains(&node(span))
    }

    pub fn record_attributes(&mut self, span: Span) {
        self.attributed.insert(node(span));
    }

    pub fn has_attributes(&self, span: Span) -> bool {
        self.attributed.contains(&node(span))
    }

    pub fn record_test(&mut self, def: DefId) {
        self.tests.insert(def);
    }

    pub fn is_test(&self, def: DefId) -> bool {
        self.tests.contains(&def)
    }

    pub fn of_node(&self, span: Span) -> Option<SetId> {
        self.nodes.get(&node(span)).copied()
    }

    pub fn nodes(&self) -> impl Iterator<Item = (Span, SetId)> {
        self.nodes
            .iter()
            .map(|(&(lo, hi, _), &set)| (Span::new(lo, hi), set))
    }

    pub fn has_nodes(&self) -> bool {
        !self.nodes.is_empty()
    }

    pub fn of_def(&self, def: DefId) -> Option<SetId> {
        self.defs.get(&def).copied()
    }

    /// Whether no place in the crate can have a finding of this lint shown.
    pub fn is_silent(&self, id: LintId) -> bool {
        self.silent[id.0 as usize]
    }

    fn around(&self, set: SetId) -> impl Iterator<Item = &Set> {
        std::iter::successors(Some(&self.sets[set.0 as usize]), |set| {
            set.parent.map(|parent| &self.sets[parent.0 as usize])
        })
    }

    fn spec(&self, set: SetId, id: LintId) -> Option<&Spec> {
        self.around(set).find_map(|set| set.specs.get(&id))
    }

    pub fn msrv(&self, set: SetId) -> Option<Msrv> {
        self.around(set).find_map(|set| set.msrv)
    }

    fn resolve_spec(&self, set: SetId, id: LintId) -> Spec {
        let mut spec = self.spec(set, id).cloned().unwrap_or(Spec {
            level: id.lint().group.default_level(),
            source: Source::Default,
            expectation: None,
        });
        if spec.level == Level::Warn
            && let Some(warnings) = self.around(set).find_map(|set| set.warnings.as_ref())
        {
            spec = warnings.clone();
        }
        if let Some(cap) = self.cap
            && spec.level > cap
            && spec.level != Level::ForceWarn
        {
            spec.level = cap;
        }
        spec
    }

    /// The level at which a finding is reported there; `None` if it isn't, which an
    /// expectation takes note of.
    pub fn report(&self, set: SetId, id: LintId) -> Option<Resolved> {
        let spec = self.resolve_spec(set, id);
        match spec.level {
            Level::Allow => None,
            Level::Expect => {
                if let Some(index) = spec.expectation {
                    self.expectations[index].met.store(true, Ordering::Relaxed);
                }
                None
            }
            level => Some(Resolved {
                level,
                source: spec.source,
            }),
        }
    }

    /// Whether a finding there would make a difference.
    pub fn is_on(&self, set: SetId, id: LintId) -> bool {
        self.resolve_spec(set, id).level != Level::Allow
    }

    pub fn level(&self, set: SetId, id: LintId) -> Level {
        self.resolve_spec(set, id).level
    }

    /// The `#[expect]`s that nothing met, as far as the rules here can tell.
    pub fn unmet(&self) -> impl Iterator<Item = (Span, SetId, Option<Symbol>)> {
        self.expectations.iter().filter_map(|expectation| {
            let is_met = expectation.met.load(Ordering::Relaxed);
            let is_known = (expectation.lints.iter()).all(|id| super::EXACT.contains(id));
            (!is_met && is_known).then_some((expectation.span, expectation.set, expectation.reason))
        })
    }
}

/// Whether a group of clippy's turns the lint on by default.
pub fn is_default(id: LintId) -> bool {
    matches!(id.lint().group, Group::RustcWarn | Group::RustcDeny) || id.lint().group.is_default()
}
