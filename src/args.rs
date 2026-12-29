//! rustc's command line, as urc understands it.
//!
//! Igel (and Cargo) drive rustc with these flags; urc accepts the same, so it can stand in
//! for rustc without the build system knowing. Flags that only affect what rustc does
//! internally (most `-Z`, many `-C`) are accepted and ignored.

use std::path::PathBuf;
use urc_span::Edition;
use urc_span::session::{CrateType, EmitKind, ErrorFormat, ExternEntry, Options, PanicStrategy};
use urc_span::target::Target;

pub enum Command {
    Compile(Box<Options>, DevFlags),
    Version {
        verbose: bool,
    },
    Print(Vec<String>, Box<Options>),
    Help,
    /// Where to read about an error code.
    Explain(String),
}

/// urc's own flags, for looking at its stages.
#[derive(Default, Clone)]
pub struct DevFlags {
    /// `--urc-dump=defs`: print definitions and module scopes after resolution.
    pub dump: Vec<String>,
    /// Publish a source interface for a subsequent workspace checking pass.
    pub interface_only: bool,
    /// `--urc-lint`: report what the linter finds, by the levels that `-W` and the like give.
    pub lint: Option<urc_lint::Options>,
}

fn split_kv(s: &str) -> (&str, Option<&str>) {
    match s.split_once('=') {
        Some((k, v)) => (k, Some(v)),
        None => (s, None),
    }
}

/// Puts the arguments that `@path` files hold, one a line, in the place of those. With
/// `-Zshell-argfiles`, `@shell:path` is split as a shell does.
fn expand_argument_files(args: Vec<String>) -> Result<Vec<String>, String> {
    if !args.iter().any(|arg| arg.starts_with('@')) {
        return Ok(args);
    }
    let mut out: Vec<String> = Vec::with_capacity(args.len());
    for arg in args {
        let Some(path) = arg.strip_prefix('@') else {
            out.push(arg);
            continue;
        };
        let shell = out.iter().any(|arg| arg == "-Zshell-argfiles")
            || out.windows(2).any(|pair| pair == ["-Z", "shell-argfiles"]);
        let shell_path = path.strip_prefix("shell:").filter(|_| shell);
        let path = shell_path.unwrap_or(path);
        let content = std::fs::read_to_string(path)
            .map_err(|error| format!("failed to load argument file: {path}: {error}"))?;
        if shell_path.is_some() {
            out.extend(shell_words(&content).ok_or_else(|| {
                format!("failed to load argument file: invalid shell-style arguments in {path}")
            })?);
        } else {
            out.extend(content.lines().map(str::to_string));
        }
    }
    Ok(out)
}

/// The words of a shell command line; `None` if a quote or an escape isn't finished.
fn shell_words(text: &str) -> Option<Vec<String>> {
    let mut words = Vec::new();
    let mut word: Option<String> = None;
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            ' ' | '\t' | '\n' => words.extend(word.take()),
            '#' if word.is_none() => {
                chars.by_ref().find(|c| *c == '\n');
            }
            '\'' => {
                let word = word.get_or_insert_default();
                loop {
                    match chars.next()? {
                        '\'' => break,
                        c => word.push(c),
                    }
                }
            }
            '"' => {
                let word = word.get_or_insert_default();
                loop {
                    match chars.next()? {
                        '"' => break,
                        '\\' => match chars.next()? {
                            '\n' => {}
                            c @ ('$' | '`' | '"' | '\\') => word.push(c),
                            c => word.extend(['\\', c]),
                        },
                        c => word.push(c),
                    }
                }
            }
            '\\' => match chars.next()? {
                '\n' => {}
                c => word.get_or_insert_default().push(c),
            },
            c => word.get_or_insert_default().push(c),
        }
    }
    words.extend(word);
    Some(words)
}

/// The numbers of threads that `--jobs` and its kin allow. Only the frontend's matters here,
/// the others are checked.
#[derive(Default)]
struct Jobs {
    all: Option<String>,
    frontend: Option<String>,
    backend: Option<String>,
    linker: Option<String>,
    threads: Option<String>,
}

impl Jobs {
    /// The number of frontend threads, if the command line says one.
    fn check(&self, unstable: bool) -> Result<Option<usize>, String> {
        let available = || std::thread::available_parallelism().map_or(1, |n| n.get().min(255));
        let parse = |value: &Option<String>, option: &str| -> Result<Option<usize>, String> {
            let Some(value) = value else { return Ok(None) };
            let name = option.trim_start_matches('-');
            if !unstable && option.starts_with("--") {
                return Err(format!(
                    "the `-Z unstable-options` flag must also be passed to enable the flag `{name}`"
                ));
            }
            if value == "sync" {
                if !unstable {
                    return Err(format!("`{option}=sync` requires `-Z unstable-options`"));
                }
                return Ok(Some(1));
            }
            match value.parse::<u8>() {
                Ok(0) => Ok(Some(available())),
                Ok(n) => Ok(Some(n.into())),
                Err(_) => Err(format!(
                    "`{option}`: expected a number from 0 to 255 or `sync`"
                )),
            }
        };
        let all = parse(&self.all, "--jobs")?;
        let frontend = parse(&self.frontend, "--jobs-frontend")?;
        let threads = parse(&self.threads, "-Zthreads")?;
        let backend = parse(&self.backend, "--jobs-backend")?;
        let linker = parse(&self.linker, "--jobs-linker")?;
        for (value, option) in [
            (frontend, "--jobs-frontend"),
            (threads, "-Zthreads"),
            (backend, "--jobs-backend"),
            (linker, "--jobs-linker"),
        ] {
            if let (Some(value), Some(all)) = (value, all)
                && value > all
            {
                return Err(format!("`{option}` cannot be larger than `--jobs`"));
            }
        }
        if frontend.is_some() && threads.is_some() {
            return Err("cannot use both `--jobs-frontend` and `-Zthreads`".to_string());
        }
        Ok(frontend.or(threads))
    }
}

pub fn parse(args: Vec<String>) -> Result<Command, String> {
    let args = expand_argument_files(args)?;
    let mut jobs = Jobs::default();
    let mut unstable = false;
    let mut o = Options::default();
    let mut given: Vec<String> = Vec::new();
    let mut dev = DevFlags::default();
    let mut lint = false;
    let mut lint_flags = Vec::new();
    let mut prints = Vec::new();
    let mut version = false;
    let mut verbose = false;
    let mut i = 0;
    // `--flag value` or `--flag=value`.
    let take = |i: &mut usize, flag: &str, args: &[String]| -> Result<String, String> {
        let a = &args[*i];
        if let Some(v) = a.strip_prefix(flag).and_then(|r| r.strip_prefix('=')) {
            return Ok(v.to_string());
        }
        // Short flags written joined: `-Copt-level=0`, `-Lnative=…`.
        if flag.len() == 2 && a.len() > 2 && a.starts_with(flag) {
            return Ok(a[2..].to_string());
        }
        *i += 1;
        args.get(*i)
            .cloned()
            .ok_or_else(|| format!("argument for `{flag}` missing"))
    };
    let matches = |a: &str, flag: &str| {
        a == flag
            || a.starts_with(&format!("{flag}="))
            || (flag.len() == 2 && a.starts_with(flag) && a.len() > 2)
    };
    while i < args.len() {
        let a = args[i].clone();
        match a.as_str() {
            "-h" | "--help" => return Ok(Command::Help),
            "-V" | "--version" => version = true,
            "-v" | "--verbose" => {
                verbose = true;
                o.verbose = true;
            }
            "-vV" | "-Vv" => {
                version = true;
                verbose = true;
            }
            "-O" => o.opt_level = "2".to_string(),
            "-g" => o.debuginfo = 2,
            "--test" => o.test = true,
            _ if matches(&a, "--crate-name") => {
                o.crate_name = Some(take(&mut i, "--crate-name", &args)?)
            }
            _ if matches(&a, "--crate-type") => {
                for t in take(&mut i, "--crate-type", &args)?.split(',') {
                    o.crate_types.push(
                        CrateType::parse(t).ok_or_else(|| format!("unknown crate type: `{t}`"))?,
                    );
                }
            }
            _ if matches(&a, "--edition") => {
                let e = take(&mut i, "--edition", &args)?;
                o.edition = Edition::parse(&e).ok_or_else(|| format!("argument for `--edition` must be one of: 2015|2018|2021|2024. (instead was `{e}`)"))?;
            }
            _ if matches(&a, "--emit") => {
                for part in take(&mut i, "--emit", &args)?.split(',') {
                    let (k, path) = split_kv(part);
                    let kind = EmitKind::parse(k)
                        .ok_or_else(|| format!("unknown emission type: `{k}`"))?;
                    o.emit.push((kind, path.map(PathBuf::from)));
                }
            }
            _ if matches(&a, "--out-dir") => {
                o.out_dir = Some(PathBuf::from(take(&mut i, "--out-dir", &args)?))
            }
            _ if matches(&a, "-o") => o.output = Some(PathBuf::from(take(&mut i, "-o", &args)?)),
            _ if matches(&a, "--cfg") => {
                let spec = take(&mut i, "--cfg", &args)?;
                let (name, value) = split_kv(&spec);
                o.cfgs.push((
                    name.strip_prefix("r#").unwrap_or(name).to_string(),
                    value.map(|v| v.trim_matches('"').to_string()),
                ));
            }
            _ if matches(&a, "--check-cfg") => {
                let _ = take(&mut i, "--check-cfg", &args)?;
            }
            _ if matches(&a, "-L") => {
                let spec = take(&mut i, "-L", &args)?;
                let (kind, path) = match spec.split_once('=') {
                    Some((k, p))
                        if ["dependency", "crate", "native", "framework", "all"].contains(&k) =>
                    {
                        (k.to_string(), p.to_string())
                    }
                    _ => ("all".to_string(), spec.clone()),
                };
                o.search_paths.push((kind, PathBuf::from(path)));
            }
            _ if matches(&a, "-l") => {
                let spec = take(&mut i, "-l", &args)?;
                let (kind, name) = match spec.split_once('=') {
                    Some((k, n)) => (k.to_string(), n.to_string()),
                    None => ("dylib".to_string(), spec.clone()),
                };
                o.link_libs.push((kind, name));
            }
            _ if matches(&a, "--extern") => {
                let spec = take(&mut i, "--extern", &args)?;
                // `--extern [opts:]name[=path]`
                let spec = spec
                    .rsplit_once(':')
                    .filter(|(opts, _)| !opts.contains('/') && !opts.contains('='))
                    .map_or(spec.as_str(), |(_, s)| s)
                    .to_string();
                let (name, path) = split_kv(&spec);
                o.externs.push(ExternEntry {
                    name: name.to_string(),
                    path: path.map(PathBuf::from),
                });
            }
            _ if matches(&a, "--target") => {
                let t = take(&mut i, "--target", &args)?;
                o.target = Target::from_triple(&t)
                    .ok_or_else(|| format!("unknown target triple `{t}`"))?;
            }
            _ if matches(&a, "--error-format") => {
                o.error_format = match take(&mut i, "--error-format", &args)?.as_str() {
                    "json" => ErrorFormat::Json,
                    "short" => ErrorFormat::Short,
                    _ => ErrorFormat::Human,
                };
            }
            _ if matches(&a, "--json") => {
                let v = take(&mut i, "--json", &args)?;
                o.json_artifacts = v.split(',').any(|p| p == "artifacts");
            }
            _ if matches(&a, "--color") => {
                o.color = match take(&mut i, "--color", &args)?.as_str() {
                    "always" => true,
                    "never" => false,
                    _ => std::io::IsTerminal::is_terminal(&std::io::stderr()),
                };
            }
            _ if matches(&a, "--cap-lints") => {
                o.cap_lints = Some(take(&mut i, "--cap-lints", &args)?)
            }
            _ if matches(&a, "--sysroot") => {
                o.sysroot = Some(PathBuf::from(take(&mut i, "--sysroot", &args)?))
            }
            _ if matches(&a, "--print") => prints.push(take(&mut i, "--print", &args)?),
            _ if matches(&a, "--explain") => {
                let code = take(&mut i, "--explain", &args)?;
                let digits = code.trim_start_matches(['E', 'e']);
                if digits.len() > 4 || digits.parse::<u16>().is_err() {
                    return Err(format!("{code} is not a valid error code"));
                }
                return Ok(Command::Explain(format!("E{digits:0>4}")));
            }
            _ if matches(&a, "--remap-path-prefix") || matches(&a, "--diagnostic-width") => {
                let flag = a.split('=').next().unwrap().to_string();
                let _ = take(&mut i, &flag, &args)?;
            }
            _ if matches(&a, "-A")
                || matches(&a, "-W")
                || matches(&a, "-D")
                || matches(&a, "-F")
                || ["--allow", "--warn", "--deny", "--forbid", "--force-warn"]
                    .iter()
                    .any(|flag| matches(&a, flag)) =>
            {
                let flag = if a.starts_with("--") {
                    a.split('=').next().unwrap().to_string()
                } else {
                    a[..2].to_string()
                };
                let names = take(&mut i, &flag, &args)?;
                lint_flags.push((flag, names));
            }
            _ if matches(&a, "-C") || matches(&a, "--codegen") => {
                let flag = if a.starts_with("--codegen") {
                    "--codegen"
                } else {
                    "-C"
                };
                let spec = take(&mut i, flag, &args)?;
                let (k, v) = split_kv(&spec);
                let v = v.unwrap_or("");
                // rustc takes `debug_assertions` for `debug-assertions`, too.
                let k = k.replace('_', "-");
                given.push(k.clone());
                match k.as_str() {
                    "opt-level" => {
                        if !matches!(v, "0" | "1" | "2" | "3" | "s" | "z") {
                            return Err(format!(
                                "invalid opt-level `{v}`; expected 0, 1, 2, 3, s or z"
                            ));
                        }
                        o.opt_level = v.to_string();
                    }
                    "debuginfo" => {
                        o.debuginfo = match v {
                            "0" | "none" | "" => 0,
                            "1" | "limited" | "line-tables-only" | "line-directives-only" => 1,
                            _ => 2,
                        }
                    }
                    "codegen-units" => o.codegen_units = v.parse().ok(),
                    "linker" => o.linker = Some(PathBuf::from(v)),
                    "linker-flavor" => o.linker_flavor = Some(v.to_string()),
                    "link-arg" => o.link_args.push(v.to_string()),
                    "link-args" => o.link_args.extend(v.split_whitespace().map(str::to_string)),
                    "panic" => {
                        o.panic = if v == "abort" {
                            PanicStrategy::Abort
                        } else {
                            PanicStrategy::Unwind
                        }
                    }
                    "debug-assertions" => {
                        o.debug_assertions = matches!(v, "" | "y" | "yes" | "on" | "true")
                    }
                    "overflow-checks" => {
                        o.overflow_checks = matches!(v, "" | "y" | "yes" | "on" | "true")
                    }
                    "metadata" => o.metadata.push(v.to_string()),
                    "extra-filename" => o.extra_filename = v.to_string(),
                    _ => o.ignored.push(format!("-C {spec}")),
                }
            }
            _ if matches(&a, "-Z") => {
                let spec = take(&mut i, "-Z", &args)?;
                if let Some(n) = spec.strip_prefix("threads=") {
                    jobs.threads = Some(n.to_string());
                } else {
                    unstable |= matches!(spec.as_str(), "unstable-options" | "unstable_options");
                    o.ignored.push(format!("-Z {spec}"));
                }
            }
            _ if matches(&a, "-j") || a.starts_with("--jobs") => {
                let flag = a.split('=').next().unwrap();
                let (slot, name) = match flag {
                    "--jobs-frontend" => (&mut jobs.frontend, "jobs-frontend"),
                    "--jobs-backend" => (&mut jobs.backend, "jobs-backend"),
                    "--jobs-linker" => (&mut jobs.linker, "jobs-linker"),
                    "--jobs" => (&mut jobs.all, "jobs"),
                    _ if a.starts_with("-j") => (&mut jobs.all, "jobs"),
                    _ => return Err(format!("unknown flag: `{a}`")),
                };
                if slot.is_some() {
                    return Err(format!("Option '{name}' given more than once"));
                }
                let flag = if a.starts_with("--") { flag } else { "-j" };
                *slot = Some(take(&mut i, flag, &args)?);
            }
            "--urc-time" => o.time_passes = true,
            // What follows `=` is for whoever caches the outcome.
            _ if a == "--urc-lint" || a.starts_with("--urc-lint=") => lint = true,
            "--urc-interface-only" => dev.interface_only = true,
            _ if a.starts_with("--urc-dump=") => dev
                .dump
                .extend(a["--urc-dump=".len()..].split(',').map(str::to_string)),
            _ if a.starts_with('-') && a != "-" => return Err(format!("unknown flag: `{a}`")),
            _ => {
                if o.input.is_some() {
                    return Err(format!(
                        "multiple input filenames provided (first two filenames are `{}` and `{a}`)",
                        o.input.as_ref().unwrap().display()
                    ));
                }
                o.input = Some(PathBuf::from(a));
            }
        }
        i += 1;
    }
    if let Some(threads) = jobs.check(unstable)? {
        o.threads = threads;
        o.threads_given = true;
    }
    // rustc's defaults: debug builds keep debug assertions and overflow checks.
    if o.opt_level != "0" && !given.iter().any(|k| k == "debug-assertions") {
        o.debug_assertions = false;
    }
    if !given.iter().any(|k| k == "overflow-checks") {
        o.overflow_checks = o.debug_assertions;
    }
    if lint {
        o.lint = true;
        dev.lint = Some(crate::lint::options(&o, lint_flags));
    }
    if version {
        return Ok(Command::Version { verbose });
    }
    if !prints.is_empty() {
        return Ok(Command::Print(prints, Box::new(o)));
    }
    if o.emit.is_empty() {
        o.emit.push((EmitKind::Link, None));
    }
    Ok(Command::Compile(Box::new(o), dev))
}
