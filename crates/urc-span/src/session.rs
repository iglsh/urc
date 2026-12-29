//! The compiler session: options from the command line, the target, the active `cfg`s, and
//! the diagnostics context. One per compiler invocation, shared by all threads.

use crate::target::Target;
use crate::{DiagCtxt, Edition, FxHashMap, FxHashSet, Symbol};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::SystemTime;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum CrateType {
    Bin,
    Lib,
    Rlib,
    Dylib,
    Cdylib,
    Staticlib,
    ProcMacro,
}

impl CrateType {
    pub fn parse(s: &str) -> Option<CrateType> {
        Some(match s {
            "bin" => CrateType::Bin,
            "lib" => CrateType::Lib,
            "rlib" => CrateType::Rlib,
            "dylib" => CrateType::Dylib,
            "cdylib" => CrateType::Cdylib,
            "staticlib" => CrateType::Staticlib,
            "proc-macro" => CrateType::ProcMacro,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum EmitKind {
    Link,
    Metadata,
    Obj,
    Asm,
    DepInfo,
    LlvmIr,
    LlvmBc,
    Mir,
}

impl EmitKind {
    pub fn parse(s: &str) -> Option<EmitKind> {
        Some(match s {
            "link" => EmitKind::Link,
            "metadata" => EmitKind::Metadata,
            "obj" => EmitKind::Obj,
            "asm" => EmitKind::Asm,
            "dep-info" => EmitKind::DepInfo,
            "llvm-ir" => EmitKind::LlvmIr,
            "llvm-bc" => EmitKind::LlvmBc,
            "mir" => EmitKind::Mir,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ErrorFormat {
    Human,
    Json,
    Short,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PanicStrategy {
    Unwind,
    Abort,
}

#[derive(Clone, Debug)]
pub struct ExternEntry {
    pub name: String,
    /// `None` for `--extern name` without a path (found in the sysroot or search paths).
    pub path: Option<PathBuf>,
}

/// An individual producer's source context inside a workspace checking pass.
/// Explicit environment entries are compile inputs, not the ambient environment.
#[derive(Clone, Debug)]
pub struct SourceContext {
    pub source: PathBuf,
    pub interface: PathBuf,
    pub input: PathBuf,
    pub directory: PathBuf,
    pub environment: Vec<(String, String)>,
    /// Variables it asked for that weren't set.
    pub missing: Vec<String>,
    pub check: bool,
}

/// Everything the command line can say, in rustc's terms.
#[derive(Clone, Debug)]
pub struct Options {
    pub input: Option<PathBuf>,
    pub crate_name: Option<String>,
    pub crate_types: Vec<CrateType>,
    pub edition: Edition,
    /// `--cfg name` and `--cfg name="value"`.
    pub cfgs: Vec<(String, Option<String>)>,
    pub externs: Vec<ExternEntry>,
    /// `-L [kind=]path`
    pub search_paths: Vec<(String, PathBuf)>,
    pub out_dir: Option<PathBuf>,
    pub output: Option<PathBuf>,
    pub emit: Vec<(EmitKind, Option<PathBuf>)>,
    pub opt_level: String,
    pub debuginfo: u32,
    pub debug_assertions: bool,
    pub overflow_checks: bool,
    pub panic: PanicStrategy,
    pub target: Target,
    pub linker: Option<PathBuf>,
    pub linker_flavor: Option<String>,
    pub link_args: Vec<String>,
    pub codegen_units: Option<usize>,
    pub error_format: ErrorFormat,
    pub json_artifacts: bool,
    pub color: bool,
    pub cap_lints: Option<String>,
    pub sysroot: Option<PathBuf>,
    pub extra_filename: String,
    pub metadata: Vec<String>,
    /// `-l [kind=]name`
    pub link_libs: Vec<(String, String)>,
    pub test: bool,
    pub verbose: bool,
    /// `-Z` / `-C` options urc doesn't use, kept for reporting.
    pub ignored: Vec<String>,
    pub threads: usize,
    /// Whether the command line says how many.
    pub threads_given: bool,
    /// Lints run: keep what only they need of the source.
    pub lint: bool,
    /// `--urc-time`: print how long each stage took.
    pub time_passes: bool,
    pub batch_check: bool,
    /// Shared native builds retain dependency bodies for demanded codegen.
    pub batch_native: bool,
    pub source_contexts: Vec<SourceContext>,
    pub batch_artifacts: Vec<PathBuf>,
    /// Optional workspace observer. Completion is provisional until all jobs succeed.
    pub progress: Option<fn(&Path, &str, bool)>,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            input: None,
            crate_name: None,
            crate_types: Vec::new(),
            edition: Edition::E2015,
            cfgs: Vec::new(),
            externs: Vec::new(),
            search_paths: Vec::new(),
            out_dir: None,
            output: None,
            emit: Vec::new(),
            opt_level: "0".to_string(),
            debuginfo: 0,
            debug_assertions: true,
            overflow_checks: true,
            panic: PanicStrategy::Unwind,
            target: Target::host(),
            linker: None,
            linker_flavor: None,
            link_args: Vec::new(),
            codegen_units: None,
            error_format: ErrorFormat::Human,
            json_artifacts: false,
            color: false,
            cap_lints: None,
            sysroot: None,
            extra_filename: String::new(),
            metadata: Vec::new(),
            link_libs: Vec::new(),
            test: false,
            verbose: false,
            ignored: Vec::new(),
            threads: 0,
            threads_given: false,
            lint: false,
            time_passes: false,
            batch_check: false,
            batch_native: false,
            source_contexts: Vec::new(),
            batch_artifacts: Vec::new(),
            progress: None,
        }
    }
}

/// What was in directories when [`list_directories`] looked.
static LISTED: OnceLock<FxHashMap<PathBuf, Arc<[PathBuf]>>> = OnceLock::new();

/// Lists the directories with dependencies for good. A compilation that has to go the same way
/// twice can't have other compilers put files there meanwhile.
pub fn list_directories(opts: &Options) {
    let paths = opts.search_paths.iter().map(|(_, path)| path);
    let _ = LISTED.set(paths.map(|path| (path.clone(), list(path))).collect());
}

fn list(path: &Path) -> Arc<[PathBuf]> {
    let entries = std::fs::read_dir(path).into_iter().flatten().flatten();
    entries.map(|entry| entry.path()).collect()
}

impl Options {
    /// Whether to look for mistakes that later stages don't need to know about. Published
    /// packages, which Cargo caps the lints of, have none; `URC_CHECK_ALL=1` checks them too.
    pub fn validates(&self) -> bool {
        self.cap_lints.as_deref() != Some("allow") || std::env::var_os("URC_CHECK_ALL").is_some()
    }

    /// Native binaries and explicit object emission need dependency bodies for
    /// monomorphization. Source-backed libraries and metadata checks do not.
    pub fn needs_dependency_bodies(&self) -> bool {
        if self.batch_native {
            return true;
        }
        let native_binary = self.crate_types.iter().any(|kind| {
            matches!(
                kind,
                CrateType::Bin
                    | CrateType::Cdylib
                    | CrateType::Dylib
                    | CrateType::Staticlib
                    | CrateType::ProcMacro
            )
        });
        self.emit
            .iter()
            .any(|(kind, _)| *kind == EmitKind::Obj || (*kind == EmitKind::Link && native_binary))
    }
}

pub struct Session {
    pub opts: Options,
    pub dcx: DiagCtxt,
    /// Active `cfg`s: names alone (`unix`) and name/value pairs (`target_os = "linux"`).
    pub cfg: FxHashSet<(Symbol, Option<Symbol>)>,
    directory_entries: Mutex<FxHashMap<PathBuf, (Option<SystemTime>, Arc<[PathBuf]>)>>,
}

impl Session {
    pub fn new(opts: Options) -> Session {
        let dcx = DiagCtxt::new(opts.color);
        let cfg = default_cfg(&opts);
        Session {
            opts,
            dcx,
            cfg,
            directory_entries: Mutex::new(FxHashMap::default()),
        }
    }

    pub fn edition(&self) -> Edition {
        self.opts.edition
    }

    pub fn target(&self) -> &Target {
        &self.opts.target
    }

    pub fn cfg_set(&self, name: Symbol, value: Option<Symbol>) -> bool {
        self.cfg.contains(&(name, value))
    }

    /// Name discovery repeatedly inspects the same dependency directories.
    /// Retain their entries while unchanged, but notice artifacts published by
    /// other compiler processes during a pipelined build.
    pub fn directory_entries(&self, path: &Path) -> Arc<[PathBuf]> {
        if let Some(entries) = LISTED.get().and_then(|listed| listed.get(path)) {
            return entries.clone();
        }
        let modified = std::fs::metadata(path).and_then(|m| m.modified()).ok();
        let mut cache = self.directory_entries.lock().unwrap();
        if let Some((previous, entries)) = cache.get(path) {
            if modified.is_some() && *previous == modified {
                return entries.clone();
            }
        }
        let entries = list(path);
        if modified.is_some() {
            cache.insert(path.to_owned(), (modified, entries.clone()));
        }
        entries
    }
}

/// The `cfg`s rustc sets for a target and options, plus `--cfg`s.
fn default_cfg(opts: &Options) -> FxHashSet<(Symbol, Option<Symbol>)> {
    let mut set = FxHashSet::default();
    let mut add = |name: &str, value: Option<&str>| {
        set.insert((Symbol::intern(name), value.map(Symbol::intern)));
    };
    let t = &opts.target;
    add("target_arch", Some(&t.arch_name));
    add("target_os", Some(&t.os));
    add("target_env", Some(&t.env));
    add("target_vendor", Some(&t.vendor));
    add("target_abi", Some(&t.abi));
    add(
        "target_endian",
        Some(if t.endian == crate::target::Endian::Little {
            "little"
        } else {
            "big"
        }),
    );
    add("target_pointer_width", Some(&t.pointer_width.to_string()));
    for family in &t.families {
        add("target_family", Some(family));
        add(family, None);
    }
    for f in &t.features {
        add("target_feature", Some(f));
    }
    for w in &t.atomic_widths {
        add("target_has_atomic", Some(w));
        add("target_has_atomic_load_store", Some(w));
        add("target_has_atomic_primitive_alignment", Some(w));
    }
    if !t.atomic_widths.is_empty() {
        add("target_has_atomic", None);
        add("target_has_atomic_load_store", None);
    }
    if matches!(t.os.as_str(), "macos" | "linux") {
        add("target_thread_local", None);
    }
    add(
        "target_object_format",
        Some(if t.os == "macos" || t.os == "ios" {
            "mach-o"
        } else if t.os == "windows" {
            "coff"
        } else {
            "elf"
        }),
    );
    // Where `f16`/`f128` arithmetic works without surprises (as rustc decides per target).
    match t.arch_name.as_str() {
        "x86_64" => {
            add("target_has_reliable_f16", None);
            add("target_has_reliable_f16_math", None);
            add("target_has_reliable_f128", None);
        }
        "aarch64" => {
            add("target_has_reliable_f16", None);
            add("target_has_reliable_f16_math", None);
            add("target_has_reliable_f128", None);
            add("target_has_reliable_f128_math", None);
        }
        _ => {}
    }
    add(
        "panic",
        Some(if opts.panic == PanicStrategy::Unwind {
            "unwind"
        } else {
            "abort"
        }),
    );
    add("relocation_model", Some("pic"));
    add("fmt_debug", Some("full"));
    if opts.debug_assertions {
        add("debug_assertions", None);
        add("ub_checks", None);
    }
    if opts.overflow_checks {
        add("overflow_checks", None);
    }
    if opts.test {
        add("test", None);
    }
    for (name, value) in &opts.cfgs {
        add(name, value.as_deref());
    }
    set
}
