//! What lints there are: their names, groups and default levels, those of rustc and clippy.

pub mod levels;
#[rustfmt::skip]
mod table;

use std::sync::OnceLock;
use urc_span::FxHashMap;

pub use table::*;

/// The lints with rules that find all that rustc's and clippy's do, so that an unmet `#[expect]`
/// of one of them can be told.
pub const EXACT: &[LintId] = &[];

/// An index into [`ALL`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct LintId(pub u16);

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum Group {
    Correctness,
    Suspicious,
    Style,
    Complexity,
    Perf,
    Pedantic,
    Nursery,
    Restriction,
    Cargo,
    /// rustc's own, by their default level.
    RustcAllow,
    RustcWarn,
    RustcDeny,
}

impl Group {
    pub const CLIPPY: [Group; 9] = [
        Group::Correctness,
        Group::Suspicious,
        Group::Style,
        Group::Complexity,
        Group::Perf,
        Group::Pedantic,
        Group::Nursery,
        Group::Restriction,
        Group::Cargo,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Group::Correctness => "correctness",
            Group::Suspicious => "suspicious",
            Group::Style => "style",
            Group::Complexity => "complexity",
            Group::Perf => "perf",
            Group::Pedantic => "pedantic",
            Group::Nursery => "nursery",
            Group::Restriction => "restriction",
            Group::Cargo => "cargo",
            Group::RustcAllow | Group::RustcWarn | Group::RustcDeny => "rustc",
        }
    }

    pub fn is_clippy(self) -> bool {
        self < Group::RustcAllow
    }

    /// Whether it's in `clippy::all`.
    pub fn is_default(self) -> bool {
        self < Group::Pedantic
    }

    pub fn default_level(self) -> Level {
        match self {
            Group::Correctness | Group::RustcDeny => Level::Deny,
            Group::Suspicious
            | Group::Style
            | Group::Complexity
            | Group::Perf
            | Group::RustcWarn => Level::Warn,
            _ => Level::Allow,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum Level {
    Allow,
    Expect,
    Warn,
    ForceWarn,
    Deny,
    Forbid,
}

impl Level {
    pub fn parse(name: &str) -> Option<Level> {
        Some(match name {
            "allow" => Level::Allow,
            "expect" => Level::Expect,
            "warn" => Level::Warn,
            "force-warn" => Level::ForceWarn,
            "deny" => Level::Deny,
            "forbid" => Level::Forbid,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            Level::Allow => "allow",
            Level::Expect => "expect",
            Level::Warn => "warn",
            Level::ForceWarn => "force-warn",
            Level::Deny => "deny",
            Level::Forbid => "forbid",
        }
    }

    pub fn flag(self) -> &'static str {
        match self {
            Level::Allow | Level::Expect => "-A",
            Level::Warn => "-W",
            Level::ForceWarn => "--force-warn",
            Level::Deny => "-D",
            Level::Forbid => "-F",
        }
    }
}

pub struct Lint {
    /// Without `clippy::`.
    pub name: &'static str,
    pub group: Group,
    /// Whether there's a rule for it here.
    pub supported: bool,
}

macro_rules! lints {
    ($($id:ident $group:ident $supported:ident $name:ident,)*) => {
        #[allow(non_camel_case_types, clippy::upper_case_acronyms)]
        #[repr(u16)]
        enum Index { $($id),* }
        $(pub const $id: super::LintId = super::LintId(Index::$id as u16);)*
        pub static ALL: &[super::Lint] = &[
            $(super::Lint { name: stringify!($name), group: $group, supported: $supported },)*
        ];
    };
}
use lints;

impl LintId {
    pub fn lint(self) -> &'static Lint {
        &ALL[self.0 as usize]
    }

    /// The name as attributes write it.
    pub fn full_name(self) -> String {
        let lint = self.lint();
        match lint.group.is_clippy() {
            true => format!("clippy::{}", lint.name),
            false => lint.name.to_owned(),
        }
    }

    pub fn all() -> impl Iterator<Item = LintId> {
        (0..ALL.len() as u16).map(LintId)
    }
}

/// The lints that a name means: itself, or a group's.
pub enum Named {
    Lints(Vec<LintId>),
    Group(Vec<LintId>),
    /// `warnings`: whatever warns.
    Warnings,
    /// It was a lint, or is one that isn't known here.
    Removed,
    Unknown,
}

/// Looks up a name as it's written in attributes and flags (`clippy::x`, `unused-mut`).
pub fn find(name: &str) -> Named {
    static NAMES: OnceLock<FxHashMap<String, LintId>> = OnceLock::new();
    let names = NAMES.get_or_init(|| LintId::all().map(|id| (id.full_name(), id)).collect());
    let name = name.replace('-', "_").replace("clippy_", "clippy::");
    let name = match names.contains_key(&name) || !name.starts_with("clippy::clippy::") {
        true => name,
        false => name["clippy::".len()..].to_owned(),
    };
    if let Some(&id) = names.get(&name) {
        return Named::Lints(vec![id]);
    }
    if let Some((_, new)) = RENAMED.iter().find(|(old, _)| *old == name) {
        return find(new);
    }
    if REMOVED.contains(&name.as_str()) {
        return Named::Removed;
    }
    let of_groups = |has: &dyn Fn(Group) -> bool| {
        Named::Group(LintId::all().filter(|id| has(id.lint().group)).collect())
    };
    match name.strip_prefix("clippy::") {
        Some("all") => of_groups(&Group::is_default),
        Some(group) => match Group::CLIPPY.iter().find(|g| g.name() == group) {
            Some(&group) => of_groups(&|g| g == group),
            None => Named::Unknown,
        },
        None if name == "warnings" => Named::Warnings,
        None => match RUSTC_GROUPS.iter().find(|(group, _)| *group == name) {
            Some((_, members)) => {
                Named::Group(members.iter().filter_map(|m| names.get(*m).copied()).collect())
            }
            None => Named::Unknown,
        },
    }
}

/// What `--explain` prints about a lint with a rule here.
pub fn explain(name: &str) -> Option<&'static str> {
    let name = name.replace('-', "_");
    static TEXT: &str = include_str!("explanations.txt");
    let find = |wanted: &str| {
        TEXT.split('\x1e').find_map(|entry| {
            let (title, text) = entry.split_once('\n')?;
            (title == wanted).then_some(text)
        })
    };
    find(&name).or_else(|| find(&format!("clippy::{name}")))
}
