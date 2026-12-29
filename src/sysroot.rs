//! The standard library, from the toolchain's `rust-src` component. A sysroot for urc holds
//! source interfaces: what each of std's crates is compiled with. Writing them takes no
//! checking and no network (the component brings std's dependencies along), so it happens the
//! first time a toolchain is used, into a cache directory.
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use urc_span::session::{ExternEntry, Options, Session};

/// Bump when the recipe below changes.
const VERSION: u32 = 8;

struct Crate {
    name: &'static str,
    /// In `library`, or else a vendored package's name.
    vendored: bool,
    features: &'static [&'static str],
    /// What it calls a crate, and that crate's name.
    dependencies: &'static [(&'static str, &'static str)],
}

/// Declares functions of Windows, for std on Windows only.
const WINDOWS_LINK: &str = "windows_link";

const CRATES: &[Crate] = &[
    Crate {
        name: "core",
        vendored: false,
        features: &[],
        dependencies: &[],
    },
    Crate {
        name: "alloc",
        vendored: false,
        features: &[],
        dependencies: &[("core", "core")],
    },
    Crate {
        name: "cfg-if",
        vendored: true,
        features: &["rustc-dep-of-std"],
        dependencies: &[("core", "core")],
    },
    Crate {
        name: "hashbrown",
        vendored: true,
        features: &[
            "rustc-dep-of-std",
            "rustc-internal-api",
            "nightly",
            "core",
            "alloc",
        ],
        dependencies: &[("core", "core"), ("alloc", "alloc")],
    },
    Crate {
        name: "libc",
        vendored: true,
        features: &["rustc-dep-of-std"],
        dependencies: &[("rustc_std_workspace_core", "core")],
    },
    Crate {
        name: "rustc-demangle",
        vendored: true,
        features: &["rustc-dep-of-std"],
        dependencies: &[("core", "core")],
    },
    Crate {
        name: "std_detect",
        vendored: false,
        features: &[],
        dependencies: &[("core", "core"), ("alloc", "alloc"), ("libc", "libc")],
    },
    Crate {
        name: "unwind",
        vendored: false,
        features: &[],
        dependencies: &[("core", "core"), ("libc", "libc")],
    },
    Crate {
        name: "panic_abort",
        vendored: false,
        features: &[],
        dependencies: &[("core", "core")],
    },
    Crate {
        name: "panic_unwind",
        vendored: false,
        features: &[],
        dependencies: &[
            ("core", "core"),
            ("alloc", "alloc"),
            ("libc", "libc"),
            ("unwind", "unwind"),
        ],
    },
    Crate {
        name: WINDOWS_LINK,
        vendored: false,
        features: &[],
        dependencies: &[],
    },
    Crate {
        name: "std",
        vendored: false,
        features: &["backtrace"],
        dependencies: &[
            ("core", "core"),
            ("alloc", "alloc"),
            ("cfg_if", "cfg_if"),
            ("hashbrown", "hashbrown"),
            ("libc", "libc"),
            ("rustc_demangle", "rustc_demangle"),
            ("std_detect", "std_detect"),
            ("unwind", "unwind"),
            (WINDOWS_LINK, WINDOWS_LINK),
            ("panic_abort", "panic_abort"),
            ("panic_unwind", "panic_unwind"),
        ],
    },
    Crate {
        name: "getopts",
        vendored: true,
        features: &["rustc-dep-of-std"],
        dependencies: &[("core", "core"), ("std", "std")],
    },
    Crate {
        name: "test",
        vendored: false,
        features: &[],
        dependencies: &[
            ("core", "core"),
            ("std", "std"),
            ("getopts", "getopts"),
            ("libc", "libc"),
        ],
    },
    Crate {
        name: ESCAPER,
        vendored: true,
        features: &["rustc-dep-of-std"],
        dependencies: &[("core", "core")],
    },
    Crate {
        name: "proc_macro",
        vendored: false,
        features: &["rustc-dep-of-std"],
        dependencies: &[
            ("core", "core"),
            ("std", "std"),
            ("rustc_literal_escaper", "rustc_literal_escaper"),
        ],
    },
];

/// What `proc_macro` reads literals with. Older toolchains don't have it.
const ESCAPER: &str = "rustc-literal-escaper";

fn interfaces(sysroot: &Path, opts: &Options) -> PathBuf {
    sysroot
        .join("lib/rustlib")
        .join(&opts.target.triple)
        .join("lib")
}

/// The sysroot of the `rustc` in the path.
pub(crate) fn active() -> Option<PathBuf> {
    let is_there = |sysroot: &str| Path::new(sysroot).join("lib").is_dir();
    ask("active", &["--print", "sysroot"], is_there).map(PathBuf::from)
}

/// The `rustc` of the toolchain that `--sysroot` names, if it's one.
static GIVEN: OnceLock<PathBuf> = OnceLock::new();

/// Goes by the toolchain `sysroot` is of, not the one in the path.
pub(crate) fn go_by(sysroot: &Path) {
    let rustc = sysroot.join(format!("bin/rustc{}", std::env::consts::EXE_SUFFIX));
    if rustc.is_file() {
        let _ = GIVEN.set(rustc);
    }
}

/// What the `rustc` in the path, or the one that's given, says about its version, whose
/// standard library it is.
pub(crate) fn version() -> Option<String> {
    ask("version", &["-vV"], |text| text.starts_with("rustc "))
}

/// Reports the features that crates enable, which takes a nightly toolchain or
/// `RUSTC_BOOTSTRAP`.
pub(crate) fn check_features(resolver: &urc_resolve::Resolver<'_>) {
    let mut channel = None;
    for &krate in &resolver.checked_crates {
        let root = resolver.crate_roots[krate.0 as usize];
        let features = resolver.crate_features.get(&krate);
        if features.is_none_or(|features| features.is_empty()) {
            continue;
        }
        let allowed = match resolver.environment_of(krate, "RUSTC_BOOTSTRAP").as_deref() {
            Some("1") => true,
            Some("-1") => false,
            names => {
                let name = resolver.def(root).name;
                let named = names.is_some_and(|names| names.split(',').any(|n| n == name.as_str()));
                let channel = *channel.get_or_insert_with(channel_of_version);
                named || channel == "nightly"
            }
        };
        if !allowed {
            let channel = channel.unwrap_or("stable");
            resolver.sess.dcx.emit(
                urc_span::Diag::error(format!(
                    "`#![feature]` may not be used on the {channel} release channel"
                ))
                .code("E0554")
                .span(resolver.def(root).span, ""),
            );
        }
    }
}

pub fn is_nightly() -> bool {
    static NIGHTLY: OnceLock<bool> = OnceLock::new();
    *NIGHTLY.get_or_init(|| channel_of_version() == "nightly")
}

/// The release channel of the toolchain. All goes with the bundled standard library.
fn channel_of_version() -> &'static str {
    let version = version().unwrap_or_default();
    let release = version
        .lines()
        .find_map(|line| line.strip_prefix("release: "));
    match release {
        Some(release) if release.contains("-beta") => "beta",
        Some(release) if !release.contains('-') => "stable",
        _ => "nightly",
    }
}

/// The answer of the `rustc` in the path or the one that's given, if it's `usable`.
fn ask(what: &str, arguments: &[&str], usable: impl Fn(&str) -> bool) -> Option<String> {
    // Asking takes longer than most compilations.
    let known =
        choice().and_then(|key| Some(cache_directory()?.join(format!("{what}-{key:016x}"))));
    if let Some(known) = &known
        && let Ok(answer) = std::fs::read_to_string(known)
        && usable(&answer)
    {
        return Some(answer);
    }
    let output =
        std::process::Command::new(GIVEN.get().map_or(Path::new("rustc"), PathBuf::as_path))
            .args(arguments)
            .output()
            .ok()?;
    if !output.status.success() {
        return None;
    }
    let answer = std::str::from_utf8(&output.stdout).ok()?.trim();
    if answer.is_empty() {
        return None;
    }
    if let Some(known) = known {
        let unfinished = known.with_extension(std::process::id().to_string());
        let _ = std::fs::create_dir_all(known.with_file_name(""))
            .and_then(|()| std::fs::write(&unfinished, answer))
            .and_then(|()| std::fs::rename(&unfinished, &known));
    }
    Some(answer.into())
}

/// Identifies what decides which toolchain `rustc` is: the executable and, as that can be
/// rustup's, all that rustup goes by.
fn choice() -> Option<u64> {
    let modified = |path: &Path| {
        std::fs::metadata(path)
            .and_then(|file| file.modified())
            .ok()
    };
    let mut hasher = std::hash::DefaultHasher::new();
    if let Some(rustc) = GIVEN.get() {
        (rustc, modified(rustc)).hash(&mut hasher);
        return Some(hasher.finish());
    }
    let path = std::env::var_os("PATH")?;
    let rustc = std::env::split_paths(&path)
        .map(|directory| directory.join(format!("rustc{}", std::env::consts::EXE_SUFFIX)))
        .find(|file| file.is_file())?;
    (&rustc, modified(&rustc)).hash(&mut hasher);
    for name in ["RUSTUP_TOOLCHAIN", "RUSTUP_HOME", "CARGO_HOME"] {
        std::env::var_os(name).hash(&mut hasher);
    }
    let rustup = std::env::var_os("RUSTUP_HOME").map(PathBuf::from);
    let rustup = rustup.or_else(|| Some(PathBuf::from(std::env::var_os("HOME")?).join(".rustup")));
    modified(&rustup?.join("settings.toml")).hash(&mut hasher);
    let directory = std::env::current_dir().ok()?;
    directory.hash(&mut hasher);
    for directory in directory.ancestors() {
        for name in ["rust-toolchain", "rust-toolchain.toml"] {
            modified(&directory.join(name)).hash(&mut hasher);
        }
    }
    Some(hasher.finish())
}

/// The sysroot to compile with, given a toolchain's: that one if it holds urc's interfaces,
/// else the one made from it. `None` if its sources aren't complete.
pub(crate) fn prepare(toolchain: &Path, opts: &Options) -> Option<PathBuf> {
    let is_interface =
        |path: &Path| std::fs::read(path).is_ok_and(|content| content.starts_with(b"URC_META"));
    if is_interface(&interfaces(toolchain, opts).join("libstd.rmeta")) {
        return None;
    }
    let library = toolchain.join("lib/rustlib/src/rust/library");
    let modified = std::fs::metadata(library.join("std/src/lib.rs"))
        .and_then(|file| file.modified())
        .ok()?;
    let cache = cache_directory()?;
    let mut hasher = std::hash::DefaultHasher::new();
    (VERSION, &library, modified, &opts.target.triple).hash(&mut hasher);
    opts.target.atomic_widths.hash(&mut hasher);
    let ready = cache.join(format!("std-{:016x}", hasher.finish()));
    if ready.is_dir() {
        return Some(ready);
    }
    // Other processes may be at it too: the first to finish wins.
    let mut directories = Vec::new();
    for krate in CRATES {
        let directory = if krate.vendored {
            vendored(&library.join("vendor"), krate.name)
        } else {
            Some(library.join(krate.name))
        };
        let directory = directory.filter(|directory| {
            krate.name != WINDOWS_LINK || opts.target.os == "windows" && directory.exists()
        });
        if directory.is_none() && ![ESCAPER, WINDOWS_LINK].contains(&krate.name) {
            return None;
        }
        directories.push(directory);
    }
    std::fs::create_dir_all(&cache).ok()?;
    let temporary = cache.join(format!("std.tmp.{}", std::process::id()));
    let written = write(&temporary, &ready, &directories, opts);
    if written.is_err() || std::fs::rename(&temporary, &ready).is_err() {
        let _ = std::fs::remove_dir_all(&temporary);
    }
    ready.is_dir().then_some(ready)
}

pub(crate) fn cache_directory() -> Option<PathBuf> {
    let set = |name| std::env::var_os(name).filter(|value| !value.is_empty());
    if let Some(directory) = set("URC_CACHE_DIR") {
        return Some(PathBuf::from(directory));
    }
    let base = set("XDG_CACHE_HOME").map(PathBuf::from);
    #[cfg(windows)]
    let base = base.or_else(|| set("LOCALAPPDATA").map(PathBuf::from));
    let base = base.or_else(|| Some(PathBuf::from(set("HOME")?).join(".cache")))?;
    Some(base.join("urc"))
}

/// The directory of a package, with or without its version in the name.
fn vendored(vendor: &Path, name: &str) -> Option<PathBuf> {
    let mut found: Vec<_> = std::fs::read_dir(vendor)
        .ok()?
        .flatten()
        .filter(|entry| {
            let file = entry.file_name();
            let rest = file.to_str().and_then(|file| file.strip_prefix(name));
            rest.is_some_and(|rest| {
                let mut chars = rest.chars();
                match chars.next() {
                    None => true,
                    first => first == Some('-') && chars.next().is_some_and(|c| c.is_ascii_digit()),
                }
            })
        })
        .map(|entry| entry.path())
        .collect();
    found.sort();
    found.pop()
}

/// Writes the interfaces into `at`, which will move to `ready`.
fn write(
    at: &Path,
    ready: &Path,
    directories: &[Option<PathBuf>],
    consumer: &Options,
) -> std::io::Result<()> {
    let out = interfaces(at, consumer);
    let finally = interfaces(ready, consumer);
    std::fs::create_dir_all(&out)?;
    for (krate, directory) in CRATES.iter().zip(directories) {
        let Some(directory) = directory else { continue };
        let name = krate.name.replace('-', "_");
        let manifest = std::fs::read_to_string(directory.join("Cargo.toml"))?;
        let value = |key: &str| {
            manifest.lines().find_map(|line| {
                let value = line.strip_prefix(key)?.trim_start().strip_prefix('=')?;
                Some(value.trim().trim_matches('"').to_owned())
            })
        };
        let mut cfgs: Vec<_> = krate
            .features
            .iter()
            .map(|feature| ("feature".to_owned(), Some((*feature).to_owned())))
            .collect();
        if krate.name == "std" {
            cfgs.push(("backtrace_in_libstd".to_owned(), None));
        }
        let session = Session::new(Options {
            edition: value("edition")
                .and_then(|edition| urc_span::Edition::parse(&edition))
                .unwrap_or(urc_span::Edition::E2015),
            cfgs,
            externs: krate
                .dependencies
                .iter()
                .filter(|(_, name)| {
                    let position = CRATES
                        .iter()
                        .position(|c| c.name.replace('-', "_") == *name);
                    position.is_some_and(|position| directories[position].is_some())
                })
                .map(|(alias, name)| ExternEntry {
                    name: (*alias).to_owned(),
                    path: Some(finally.join(format!("lib{name}.rmeta"))),
                })
                .collect(),
            target: consumer.target.clone(),
            // Like the libraries that come with a toolchain.
            debug_assertions: false,
            overflow_checks: false,
            ..Options::default()
        });
        let environment = [
            ("CARGO_MANIFEST_DIR", directory.display().to_string()),
            ("CARGO_PKG_NAME", krate.name.to_owned()),
            (
                "CARGO_PKG_VERSION",
                value("version").unwrap_or_else(|| "0.0.0".to_owned()),
            ),
            ("STD_ENV_ARCH", consumer.target.arch_name.clone()),
        ];
        let content = crate::source_metadata::interface(
            &session,
            &name,
            &directory.join("src/lib.rs"),
            directory,
            &environment.map(|(key, value)| (key.to_owned(), value)),
            &[],
        )?;
        std::fs::write(out.join(format!("lib{name}.rmeta")), content)?;
    }
    // The other libraries of the toolchain are found next to its sources.
    #[cfg(unix)]
    if let Some(core) = &directories[0]
        && let Some(sources) = core.ancestors().nth(2)
    {
        std::os::unix::fs::symlink(sources, at.join("lib/rustlib/src"))?;
    }
    Ok(())
}
