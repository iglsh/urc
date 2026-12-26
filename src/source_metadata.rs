//! Source interfaces can be consumed while their producer is still being checked.
//! Publication is scheduling information, never a successful compilation result.
use std::path::{Path, PathBuf};
use urc_span::session::{CrateType, EmitKind, Session};

pub(crate) fn enabled(session: &Session) -> bool {
    std::env::var("URC_PIPELINED_INTERFACE").is_ok_and(|value| value == "1")
        && session.opts.json_artifacts
        && !session.opts.crate_types.is_empty()
        && session
            .opts
            .crate_types
            .iter()
            .all(|ty| matches!(ty, CrateType::Lib | CrateType::Rlib))
        && session
            .opts
            .emit
            .iter()
            .any(|(kind, _)| *kind == EmitKind::Metadata)
        && !session
            .opts
            .emit
            .iter()
            .any(|(kind, _)| *kind == EmitKind::Obj)
}

pub(crate) fn path(session: &Session, name: &str) -> PathBuf {
    if let Some((_, Some(path))) = session
        .opts
        .emit
        .iter()
        .rev()
        .find(|(kind, _)| *kind == EmitKind::Metadata)
    {
        return path.clone();
    }
    if let [(EmitKind::Metadata, None)] = session.opts.emit.as_slice()
        && let Some(path) = &session.opts.output
    {
        return path.clone();
    }
    // Users of the library look for it there.
    if let Some(library) = link_path(session).or(session.opts.output.clone())
        && library != Path::new("-")
    {
        return library.with_extension("rmeta");
    }
    session
        .opts
        .out_dir
        .as_deref()
        .unwrap_or(Path::new("."))
        .join(format!("lib{name}{}.rmeta", session.opts.extra_filename))
}

/// The path of `--emit=link=PATH`.
pub(crate) fn link_path(session: &Session) -> Option<PathBuf> {
    let mut link = session.opts.emit.iter().rev();
    link.find(|(kind, _)| *kind == EmitKind::Link)?.1.clone()
}

fn absolute(path: &Path) -> PathBuf {
    // The spelling must be identical before/after a dependency finishes writing
    // its archive. Canonicalization of a not-yet-existing .rlib is not stable.
    std::path::absolute(path).unwrap_or_else(|_| path.to_owned())
}

/// Whether URC wrote the file. rustc's metadata can be large.
pub(crate) fn is_interface(path: &Path) -> bool {
    let mut start = [0; 8];
    std::fs::File::open(path)
        .and_then(|mut file| std::io::Read::read_exact(&mut file, &mut start))
        .is_ok_and(|()| &start == b"URC_META")
}

/// Writes the interface of a crate, which is how to read its source.
///
/// `reads` are the environment variables the crate's own source uses.
pub(crate) fn write(
    session: &Session,
    name: &str,
    input: &Path,
    reads: &[String],
) -> std::io::Result<PathBuf> {
    let path = path(session, name);
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)?;
    }
    // These producer inputs must not be inherited from a downstream crate
    // when its compiler re-reads our source to instantiate generic code.
    let directory = std::env::current_dir()?;
    // The build script's variables, from a build tool that publishes before expansion.
    let script = std::env::var("URC_SCRIPT_ENV").unwrap_or_default();
    let mut environment: Vec<_> = std::env::vars_os()
        .filter_map(|(key, value)| {
            let key = key.into_string().ok()?;
            if !key.starts_with("CARGO_")
                && !matches!(key.as_str(), "OUT_DIR" | "HOST" | "TARGET" | "STD_ENV_ARCH")
                && !reads.contains(&key)
                && !script.split(',').any(|name| name == key)
            {
                return None;
            }
            Some((key, value.into_string().ok()?))
        })
        .collect();
    environment.sort();
    let content = if session.opts.crate_types.contains(&CrateType::ProcMacro) {
        // The library is what others use.
        "URC_PROC_MACRO\n".into()
    } else {
        let missing: Vec<_> = reads
            .iter()
            .filter(|name| std::env::var_os(name).is_none())
            .collect();
        interface(session, name, input, &directory, &environment, &missing)?
    };
    // As in rustc, `-` is the standard output.
    if path == Path::new("-") {
        std::io::Write::write_all(&mut std::io::stdout(), content.as_ref())?;
        return Ok(path);
    }
    let temporary = path.with_extension(format!("rmeta.tmp.{}", std::process::id()));
    std::fs::write(&temporary, content)?;
    if let Err(error) = std::fs::rename(&temporary, &path) {
        let _ = std::fs::remove_file(temporary);
        return Err(error);
    }
    Ok(path)
}

/// What a compiler has to know to read the crate's source as its producer does.
pub(crate) fn interface(
    session: &Session,
    name: &str,
    input: &Path,
    directory: &Path,
    environment: &[(String, String)],
    missing: &[&String],
) -> std::io::Result<String> {
    let mut content = format!(
        "URC_META\ncrate-name={name}\nsource={}\nedition={}\n",
        absolute(input).display(),
        session.opts.edition.as_str()
    );
    for (key, value) in [
        ("directory", serde_json::to_string(&directory)),
        ("input", serde_json::to_string(input)),
        ("environment", serde_json::to_string(&environment)),
        ("missing", serde_json::to_string(&missing)),
    ] {
        content.push_str(&format!(
            "{key}={}\n",
            value.map_err(std::io::Error::other)?
        ));
    }
    // Symbol IDs depend on interning order, including other batch producers.
    // Serialize semantic cfg names, never the hash-table iteration order.
    let mut cfgs: Vec<_> = session
        .cfg
        .iter()
        .map(|(name, value)| (name.as_str(), value.map(|value| value.as_str())))
        .collect();
    cfgs.sort_unstable();
    for (name, value) in cfgs {
        if let Some(value) = value {
            content.push_str(&format!("cfg={name}=\"{value}\"\n"));
        } else {
            content.push_str(&format!("cfg={name}\n"));
        }
    }
    for dependency in &session.opts.externs {
        if let Some(path) = &dependency.path {
            content.push_str(&format!(
                "extern={}={}\n",
                dependency.name,
                absolute(path).display()
            ));
        }
    }
    for (kind, name) in &session.opts.link_libs {
        content.push_str(&format!("native-lib={kind}={name}\n"));
    }
    for (kind, path) in &session.opts.search_paths {
        if matches!(kind.as_str(), "native" | "all" | "framework") {
            content.push_str(&format!(
                "native-search={kind}={}\n",
                absolute(path).display()
            ));
        }
    }
    Ok(content)
}

pub(crate) struct Published {
    files: Vec<PathBuf>,
    validated: bool,
}

/// rustc-compatible dependency information. Early interfaces deliberately do
/// not claim a read set: only expansion knows the selected modules/includes.
fn dep_info_path(session: &Session, name: &str) -> PathBuf {
    let opts = &session.opts;
    let mut requests = opts.emit.iter().rev();
    let explicit = requests.find(|(kind, _)| *kind == EmitKind::DepInfo);
    match (explicit, &opts.output) {
        (Some((_, Some(path))), _) => path.clone(),
        (_, Some(output)) if opts.emit.len() == 1 => output.clone(),
        (_, Some(output)) => output.with_extension("d"),
        _ => {
            let directory = opts.out_dir.as_deref().unwrap_or(Path::new("."));
            directory.join(format!("{name}{}.d", opts.extra_filename))
        }
    }
}

pub(crate) fn write_dep_info(
    session: &Session,
    name: &str,
    reads: &[PathBuf],
    env: &[String],
) -> std::io::Result<()> {
    use std::fmt::Write;
    let out = session.opts.out_dir.as_deref().unwrap_or(Path::new("."));
    let file = dep_info_path(session, name);
    if let Some(directory) = file.parent() {
        std::fs::create_dir_all(directory)?;
    }
    let mut content = String::new();
    let output = session
        .opts
        .output
        .clone()
        .unwrap_or_else(|| out.join(format!("{name}{}", session.opts.extra_filename)));
    write!(content, "{}:", output.to_string_lossy().replace(' ', "\\ ")).unwrap();
    for path in reads {
        write!(content, " {}", path.to_string_lossy().replace(' ', "\\ ")).unwrap();
    }
    content.push('\n');
    for path in reads {
        let escaped = path.to_string_lossy().replace(' ', "\\ ");
        writeln!(content, "{escaped}:").unwrap();
    }
    for name in env {
        write!(content, "# env-dep:{name}").unwrap();
        if let Ok(value) = std::env::var(name) {
            write!(
                content,
                "={}",
                value.replace('\n', "\\n").replace('\r', "\\r")
            )
            .unwrap();
        }
        content.push('\n');
    }
    if file == Path::new("-") {
        return std::io::Write::write_all(&mut std::io::stdout(), content.as_bytes());
    }
    std::fs::write(&file, content)?;
    if session.opts.json_artifacts {
        super::emit_json_artifact(&file, "dep-info");
    }
    Ok(())
}

impl Published {
    pub fn publish(
        session: &Session,
        name: &str,
        input: &Path,
        reads: &[String],
    ) -> std::io::Result<Self> {
        let mut published = Self {
            files: Vec::new(),
            validated: false,
        };
        let out = session.opts.out_dir.as_deref().unwrap_or(Path::new("."));
        std::fs::create_dir_all(out)?;
        // Expansion has already emitted a complete read set. It is still a
        // provisional artifact and must disappear with a failed interface.
        let dependency_file = dep_info_path(session, name);
        if session
            .opts
            .emit
            .iter()
            .any(|(kind, _)| *kind == EmitKind::DepInfo)
            && dependency_file.is_file()
        {
            published.files.push(dependency_file);
        }
        let interface = write(session, name, input, reads)?;
        super::emit_json_artifact(&interface, "metadata");
        published.files.push(interface.clone());
        if session
            .opts
            .emit
            .iter()
            .any(|(kind, _)| *kind == EmitKind::Link)
            && session
                .opts
                .crate_types
                .iter()
                .any(|kind| matches!(kind, CrateType::Lib | CrateType::Rlib))
        {
            let archive = link_path(session)
                .or(session.opts.output.clone())
                .filter(|_| session.opts.crate_types.len() == 1)
                .unwrap_or_else(|| {
                    out.join(format!("lib{name}{}.rlib", session.opts.extra_filename))
                });
            published.files.push(archive.clone());
            let bytes = std::fs::read(&interface)?;
            super::write_ar_archive(&archive, &[("lib.rmeta", &bytes)])?;
            super::emit_json_artifact(&archive, "link");
        }
        Ok(published)
    }

    pub fn validate(&mut self) {
        self.validated = true;
    }
}

impl Drop for Published {
    fn drop(&mut self) {
        if !self.validated {
            for path in &self.files {
                let _ = std::fs::remove_file(path);
            }
        }
    }
}
