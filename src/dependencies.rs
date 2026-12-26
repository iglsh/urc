//! What makes an image of a crate's dependencies (see [`crate::image`]): which crates are in it,
//! which functions of them, and which files they come from.
//!
//! Only published packages go into images. What's being worked on changes too often.
use crate::instances;
use std::collections::BTreeSet;
use std::fmt::Write;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};
use urc_mir::mono::{Instance, MirKey, MonoCtxt};
use urc_resolve::Resolver;
use urc_span::session::{ExternEntry, Options};
use urc_span::{FxHashSet, Span, source_map};
use urc_ty::{Args, TyCtxt};

/// The published packages that a crate depends on, directly or through others of its workspace.
pub(crate) fn published(opts: &Options) -> Vec<ExternEntry> {
    if (opts.externs.iter()).any(|entry| matches!(entry.name.as_str(), "core" | "alloc" | "std")) {
        return Vec::new();
    }
    let mut seen = FxHashSet::default();
    let mut found = Vec::new();
    let mut work: Vec<_> = opts
        .externs
        .iter()
        .filter_map(|entry| Some((entry.name.clone(), entry.path.clone()?)))
        .collect();
    while let Some((name, path)) = work.pop() {
        let Some(path) = locate(&path, opts) else {
            continue;
        };
        if !seen.insert(path.clone()) {
            continue;
        }
        let interface = std::fs::read_to_string(path.with_extension("rmeta")).ok();
        let source = match &interface {
            Some(interface) => (interface.lines())
                .find_map(|line| line.strip_prefix("source="))
                .map(PathBuf::from),
            None => urc_resolve::proc_macro_source(&path),
        };
        if source.is_some_and(|source| is_immutable(&source)) {
            let path = Some(path);
            found.push(ExternEntry { name, path });
        } else if let Some(interface) = interface {
            let dependencies = (interface.lines())
                .filter_map(|line| line.strip_prefix("extern=")?.split_once('='));
            work.extend(dependencies.map(|(name, path)| (name.to_owned(), path.into())));
        }
    }
    found.sort_by(|a, b| a.path.cmp(&b.path));
    found
}

/// Where a crate's file is: its interface can have been moved with it, and Igel gives each
/// compiler copies.
fn locate(path: &Path, opts: &Options) -> Option<PathBuf> {
    let exists = |path: &Path| path.exists() || path.with_extension("rmeta").exists();
    let directories = opts.search_paths.iter().map(|(_, directory)| directory);
    let name = path.file_name()?;
    let path = directories
        .map(|directory| directory.join(name))
        .chain([path.to_owned()])
        .find(|path| exists(path))?;
    std::path::absolute(path).ok()
}

/// Where a function is written: numbers of definitions depend on the crate being compiled.
type Position = (PathBuf, u32);

fn position(span: Span) -> Option<Position> {
    let file = source_map().file_of(span.lo)?;
    Some((file.path.clone()?, span.lo - file.start))
}

/// The functions of packages that were compiled for a crate.
pub(crate) struct Uses {
    first: usize,
    found: BTreeSet<Position>,
    instances: String,
}

impl Uses {
    /// `first`: the first definition that isn't in an image already.
    pub fn after(first: usize) -> Uses {
        Uses {
            first,
            found: BTreeSet::new(),
            instances: String::new(),
        }
    }

    /// `compiled`: the instances that machine code was made for.
    pub fn add(&mut self, mcx: &MonoCtxt<'_, '_>, compiled: Vec<Instance>) {
        let hir = mcx.tcx.hir;
        for key in mcx.bodies() {
            let MirKey::Body(body) = key else { continue };
            let owner = hir.body(body).owner;
            if owner.0 as usize >= self.first
                && let Some(item) = hir.get_item(owner)
            {
                let position = position(item.span);
                (self.found).extend(position.filter(|(path, _)| is_immutable(path)));
            }
        }
        let mut writer = instances::Writer::new(mcx.tcx);
        compiled
            .into_iter()
            .for_each(|instance| writer.add(instance));
        self.instances.push_str(&writer.finish());
    }

    pub fn is_empty(&self) -> bool {
        self.found.is_empty()
    }

    /// One to a line.
    pub fn text(&self) -> String {
        let mut out = String::new();
        for (path, offset) in &self.found {
            let _ = writeln!(out, "{offset}\t{}", path.display());
        }
        out.push_str(&self.instances);
        out
    }
}

/// Compiles as far as that's possible without the crate that uses them.
pub(crate) fn prepare(mcx: &MonoCtxt<'_, '_>, tcx: &TyCtxt<'_>, uses: &str) -> Vec<Instance> {
    let mut roots = instances::Reader::read(tcx, uses);
    let uses: FxHashSet<Position> = uses
        .lines()
        .filter_map(|line| line.split_once('\t'))
        .filter_map(|(offset, path)| Some((path.into(), offset.parse().ok()?)))
        .collect();
    for item in tcx.hir.items.iter().flatten() {
        let urc_hir::ItemKind::Fn(function) = &item.kind else {
            continue;
        };
        let Some(body) = function.body else { continue };
        if function.foreign
            || item.attrs.rustc_intrinsic
            || item.attrs.naked
            || !position(item.span).is_some_and(|position| uses.contains(&position))
        {
            continue;
        }
        if tcx.all_params(item.def).is_empty() && tcx.predicates_of(item.def).is_empty() {
            roots.push(Instance::item(item.def, Args::EMPTY));
        } else {
            mcx.mir(MirKey::Body(body));
        }
    }
    let mut seen = FxHashSet::default();
    roots.retain(|&root| seen.insert(root));
    roots
}

/// What the dependencies consist of, to tell when that has changed. `None` if it did since
/// `start`: they can have been read before or after.
pub(crate) fn inputs(resolver: &Resolver<'_>, start: SystemTime) -> Option<String> {
    let mut out = String::new();
    let (files, variables) = resolver.dependency_inputs();
    for path in files {
        if is_immutable(&path) {
            continue;
        }
        if std::fs::metadata(&path).ok()?.modified().ok()? >= start {
            return None;
        }
        let _ = writeln!(out, "file\t{}\t{}", stamp(&path)?, path.display());
    }
    for name in variables {
        let value = std::env::var(&name).unwrap_or_default();
        let _ = writeln!(out, "env\t{}\t{name}", value.escape_default());
    }
    Some(out)
}

/// Whether everything [`inputs`] noted is still like that.
pub(crate) fn unchanged(inputs: &str) -> bool {
    inputs.lines().all(|line| {
        let mut parts = line.splitn(3, '\t');
        let (Some(kind), Some(noted), Some(name)) = (parts.next(), parts.next(), parts.next())
        else {
            return false;
        };
        match kind {
            "file" => stamp(Path::new(name)).is_some_and(|stamp| stamp == noted),
            _ => {
                let value = std::env::var(name).unwrap_or_default();
                value.escape_default().to_string() == noted
            }
        }
    })
}

/// Published packages and toolchains are never edited in place.
pub(crate) fn is_immutable(path: &Path) -> bool {
    let text = path.to_string_lossy();
    [
        "/registry/src/",
        "/git/checkouts/",
        "/lib/rustlib/src/rust/",
    ]
    .iter()
    .any(|part| text.contains(part))
}

fn stamp(path: &Path) -> Option<String> {
    // Interfaces are small, and get written again without a change.
    if path
        .extension()
        .is_some_and(|extension| extension == "rmeta")
    {
        let mut hasher = std::hash::DefaultHasher::new();
        std::fs::read(path).ok()?.hash(&mut hasher);
        return Some(format!("{:016x}", hasher.finish()));
    }
    let file = std::fs::metadata(path).ok()?;
    let modified = file.modified().ok()?.duration_since(UNIX_EPOCH).ok()?;
    Some(format!("{}-{}", modified.as_nanos(), file.len()))
}
