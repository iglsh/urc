//! URC (Ultra Rust Compiler): the native Rust compiler for the Igel build system.

pub mod args;
mod base;
mod batch;
mod crate_attributes;
mod dependencies;
mod image;
mod instances;
pub mod lint;
mod native_link;
mod runtime;
mod source_metadata;
mod stdin;
mod sysroot;
mod target_features;

use args::{Command, DevFlags};
use base::Kept;
use std::ffi::OsString;
use std::path::Path;
use std::time::Instant;
use urc_span::session::{Options, Session};

pub use urc_span::image::{Allocator, enable as enable_images};

static EMBEDDED_LINKER: std::sync::OnceLock<urc_codegen::link::Embedded> =
    std::sync::OnceLock::new();

/// For an executable that is also a linker: urc calls it, instead of starting the executable,
/// when that's the linker to use.
pub fn embed_linker(linker: urc_codegen::link::Embedded) {
    let _ = EMBEDDED_LINKER.set(linker);
}

pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// Run urc on a full command line (like `rustc`) and return the exit code.
pub fn main_with_args<I, T>(args: I) -> i32
where
    I: IntoIterator<Item = T>,
    T: Into<OsString>,
{
    let mut raw_args: Vec<String> = args
        .into_iter()
        .map(|a| a.into().to_string_lossy().into_owned())
        .collect();
    if !raw_args.is_empty() {
        raw_args.remove(0);
    }
    if let Some(code) = image::run(&raw_args) {
        return code;
    }
    if let Some(position) = raw_args
        .iter()
        .position(|arg| matches!(arg.as_str(), "--urc-check-batch" | "--urc-build-batch"))
    {
        if raw_args.len() != position + 2
            || position % 2 != 0
            || !raw_args[..position]
                .chunks_exact(2)
                .all(|pair| pair[0] == "--sysroot")
        {
            eprintln!("error: --urc-check-batch requires one manifest path");
            return 1;
        }
        return batch::run(
            std::path::Path::new(&raw_args[position + 1]),
            raw_args[position] == "--urc-build-batch",
        );
    }

    if std::env::var_os("URC_DEBUG_LOG").is_some() {
        eprintln!("URC_DEBUG: {:?}", raw_args);
    }

    match args::parse(raw_args) {
        Ok(Command::Help) => {
            println!("{}", HELP.trim_start());
            0
        }
        Ok(Command::Explain(code)) => {
            println!("https://doc.rust-lang.org/error_codes/{code}.html");
            0
        }
        Ok(Command::Version { verbose }) => {
            print_version(verbose);
            0
        }
        Ok(Command::Print(what, mut opts)) => {
            if let Err(error) = crate_attributes::apply(&mut opts) {
                eprintln!("error: {error}");
                return 1;
            }
            print_info(&what, &opts)
        }
        Ok(Command::Compile(mut opts, dev)) => {
            // Deleted when it's compiled, unless its interface refers to it.
            let _source = match stdin::take(&mut opts) {
                Ok(source) => source,
                Err(error) => {
                    eprintln!("error: couldn't read from stdin: {error}");
                    return 1;
                }
            };
            if let Err(error) = crate_attributes::apply(&mut opts) {
                eprintln!("error: {error}");
                return 1;
            }
            if dev.interface_only {
                return compile(*opts, dev);
            }
            let pool = rayon::ThreadPoolBuilder::new()
                .stack_size(urc_syntax::PARSER_STACK_SIZE)
                .start_handler(urc_syntax::parser_thread_start)
                .num_threads(opts.threads)
                .build()
                .expect("thread pool");
            if !opts.threads_given {
                urc_syntax::workers::find_jobserver();
            }
            let code = pool.install(|| compile(*opts, dev));
            urc_syntax::workers::finish();
            code
        }
        Err(msg) => {
            eprintln!("error: {msg}");
            1
        }
    }
}

/// The version of the toolchain whose standard library is used: build scripts go by it.
fn print_version(verbose: bool) {
    let host = urc_span::target::Target::host().triple;
    let toolchain = sysroot::version().unwrap_or_else(|| {
        format!(
            "rustc 1.85.0\nbinary: rustc\ncommit-hash: unknown\ncommit-date: unknown\nhost: {host}\nrelease: 1.85.0"
        )
    });
    let mut lines = toolchain.lines();
    println!("{} (urc {VERSION})", lines.next().unwrap_or_default());
    if verbose {
        for line in lines.filter(|line| !line.starts_with("LLVM version")) {
            println!("{line}");
        }
    }
}

pub fn print_info(what: &[String], opts: &Options) -> i32 {
    for w in what {
        match w.as_str() {
            "crate-name" => {
                let name = opts.crate_name.clone().or_else(|| {
                    opts.input
                        .as_ref()
                        .and_then(|p| p.file_stem())
                        .map(|s| s.to_string_lossy().replace('-', "_"))
                });
                println!("{}", name.unwrap_or_default());
            }
            "cfg" => {
                let sess = Session::new(opts.clone());
                let mut lines: Vec<String> = sess
                    .cfg
                    .iter()
                    .map(|(n, v)| match v {
                        Some(v) => format!("{n}=\"{v}\""),
                        None => n.to_string(),
                    })
                    .collect();
                lines.sort();
                for l in lines {
                    println!("{l}");
                }
            }
            "target-features" => {
                println!("Features supported by rustc for this target:");
                for (name, description) in target_features::of(&opts.target.arch_name) {
                    println!("    {name:<31} - {description}");
                }
                println!(
                    "\nUse +feature to enable a feature, or -feature to disable it.\n\
                     For example, rustc -C target-cpu=mycpu -C target-feature=+feature1,-feature2"
                );
            }
            "calling-conventions" => {
                println!("{}", CALLING_CONVENTIONS.replace(' ', "\n"));
            }
            "deployment-target" => {
                if !opts.target.triple.contains("-apple-") {
                    eprintln!(
                        "error: only Apple targets currently support deployment version info"
                    );
                    return 1;
                }
                match deployment_target(&opts.target.arch_name) {
                    Ok(version) => println!("MACOSX_DEPLOYMENT_TARGET={version}"),
                    Err(error) => {
                        eprintln!("error: {error}");
                        return 1;
                    }
                }
            }
            "host-tuple" => println!("{}", urc_span::target::Target::host().triple),
            "target-libdir" => {
                let sysroot = opts.sysroot.clone().or_else(sysroot::active);
                let directory = sysroot.unwrap_or_default().join("lib/rustlib");
                println!(
                    "{}",
                    directory.join(&opts.target.triple).join("lib").display()
                );
            }
            "sysroot" => {
                let sysroot = opts.sysroot.clone().or_else(sysroot::active);
                if let Some(root) = sysroot {
                    println!("{}", root.display());
                } else {
                    println!();
                }
            }
            "urc-capabilities" => {
                println!("batch-check-v1\nbatch-native-v1\ncomplete-dep-info-v1");
                // Whether macros of this toolchain's `proc_macro` can run in the compiler.
                let bridge = opts
                    .sysroot
                    .clone()
                    .or_else(sysroot::active)
                    .map(|sysroot| {
                        sysroot.join("lib/rustlib/src/rust/library/proc_macro/src/bridge/mod.rs")
                    });
                if bridge
                    .and_then(|bridge| std::fs::read_to_string(bridge).ok())
                    .is_some_and(|bridge| {
                        urc_resolve::supported_proc_macro_bridge(&bridge).is_some()
                    })
                {
                    println!("proc-macro-v1");
                }
            }
            "urc-library-roots" => {
                if let Some(sysroot) = &opts.sysroot {
                    let interfaces = sysroot
                        .join("lib/rustlib")
                        .join(&opts.target.triple)
                        .join("lib");
                    if let Ok(entries) = std::fs::read_dir(&interfaces) {
                        println!("{}", interfaces.display());
                        for entry in entries.flatten() {
                            if entry
                                .path()
                                .extension()
                                .is_none_or(|extension| extension != "rmeta")
                            {
                                continue;
                            }
                            if source_metadata::is_interface(&entry.path())
                                && let Ok(metadata) = std::fs::read_to_string(entry.path())
                                && let Some(source) = metadata
                                    .lines()
                                    .find_map(|line| line.strip_prefix("source="))
                                && let Some(package) =
                                    Path::new(source).parent().and_then(Path::parent)
                            {
                                // core's out-of-tree modules also use stdarch
                                // and portable-simd within the library tree.
                                let root = if package.file_name().is_some_and(|name| name == "core")
                                {
                                    package.parent().unwrap_or(package)
                                } else {
                                    package
                                };
                                println!("{}", root.display());
                            }
                        }
                    }
                }
                if let Ok(path) = Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("library")
                    .canonicalize()
                {
                    println!("{}", path.display());
                }
            }
            other => {
                eprintln!("error: `--print {other}` isn't supported by urc");
                return 1;
            }
        }
    }
    0
}

/// The names an `extern "…"` can have, on whichever target.
const CALLING_CONVENTIONS: &str = "C C-unwind Rust Swift aapcs aapcs-unwind avr-interrupt \
    avr-non-blocking-interrupt cdecl cdecl-unwind cmse-nonsecure-call cmse-nonsecure-entry \
    custom efiapi fastcall fastcall-unwind gpu-kernel llvm-intrinsic msp430-interrupt \
    ptx-kernel riscv-interrupt-m riscv-interrupt-s rust-call rust-cold rust-invalid \
    rust-preserve-none stdcall stdcall-unwind system system-unwind sysv64 sysv64-unwind tail \
    thiscall thiscall-unwind vectorcall vectorcall-unwind win64 win64-unwind x86-interrupt";

/// The oldest macOS that what is built should run on. Build scripts ask for it to compile C
/// code for the same one.
fn deployment_target(arch: &str) -> Result<String, String> {
    const NAME: &str = "MACOSX_DEPLOYMENT_TARGET";
    let oldest = if arch == "aarch64" { (11, 0) } else { (10, 12) };
    let mut version = oldest;
    if let Ok(asked) = std::env::var(NAME) {
        let mut parts = asked.split('.').map(str::parse::<u32>);
        let mut part = || parts.next().unwrap_or(Ok(0));
        let asked = part().and_then(|major| Ok((major, part()?)));
        let asked = asked.map_err(|error| {
            format!("failed to parse deployment target specified in {NAME}: {error}")
        })?;
        version = asked.max(oldest);
    }
    Ok(format!("{}.{}", version.0, version.1))
}

struct Timer {
    on: bool,
    last: Instant,
}

impl Timer {
    fn stage(&mut self, name: &str) {
        if self.on {
            let now = Instant::now();
            eprintln!(
                "time: {:>8.2}ms  {name}",
                (now - self.last).as_secs_f64() * 1000.0
            );
            self.last = now;
        }
    }
}

pub fn compile(opts: Options, dev: DevFlags) -> i32 {
    compile_jobs(opts, dev, &[], &mut Vec::new())
}

pub(crate) fn compile_jobs(
    mut opts: Options,
    dev: DevFlags,
    jobs: &[batch::NativeJob],
    results: &mut Vec<serde_json::Value>,
) -> i32 {
    let Some(input) = opts.input.clone() else {
        eprintln!("error: no input filename given");
        return 1;
    };
    let crate_name = opts.crate_name.clone().unwrap_or_else(|| {
        input
            .file_stem()
            .map(|s| s.to_string_lossy().replace('-', "_"))
            .unwrap_or_else(|| "main".to_string())
    });
    let mut timer = Timer {
        on: opts.time_passes,
        last: Instant::now(),
    };
    if let Some(sysroot) = &opts.sysroot {
        sysroot::go_by(sysroot);
    } else if !dev.interface_only {
        opts.sysroot = sysroot::active();
    }
    if let Some(toolchain) = &opts.sysroot
        && !dev.interface_only
        && std::env::var_os("URC_BUNDLED_STD").is_none()
        && let Some(sysroot) = sysroot::prepare(toolchain, &opts)
    {
        opts.sysroot = Some(sysroot);
    }
    let base = (!dev.interface_only).then(|| image::load(&opts)).flatten();
    timer.stage("image");
    let has_image = base.is_some();
    let (base, has_dependencies) = base.unzip();
    let has_dependencies = has_dependencies.unwrap_or(false);
    let sess = Session::new(opts);
    if dev.interface_only {
        // This is a preparation phase, not a successful check. Igel must run
        // the workspace checker before committing any resulting artifacts.
        if !input.is_file()
            || !sess.opts.emit.iter().any(|(kind, _)| {
                matches!(
                    kind,
                    urc_span::session::EmitKind::Metadata | urc_span::session::EmitKind::Link
                )
            })
            || sess.opts.emit.iter().any(|(kind, _)| {
                !matches!(
                    kind,
                    urc_span::session::EmitKind::Metadata
                        | urc_span::session::EmitKind::DepInfo
                        | urc_span::session::EmitKind::Link
                )
            })
        {
            eprintln!(
                "error: interface publication requires existing source and metadata/link outputs without object emission"
            );
            return 1;
        }
        return match source_metadata::Published::publish(&sess, &crate_name, &input, &[]) {
            Ok(mut interface) => {
                interface.validate();
                0
            }
            Err(error) => {
                eprintln!("error: cannot publish source interface: {error}");
                1
            }
        };
    }
    // `URC_BASE=1`: as with an image, but made on the spot.
    let base = base.or_else(|| {
        std::env::var_os("URC_BASE")?;
        base::Base::build(&sess.opts, None, |_| true).map(Box::new)
    });
    timer.stage("standard library");
    let (base, compiled) = match base.map(|base| *base) {
        Some(base) => (Some(base.resolver), Some((base.krate, base.compiled))),
        None => (None, None),
    };
    let resolver = urc_resolve::resolve_crate(&sess, &crate_name, &input, base);
    // Not every crate can be compiled on top of it.
    let extends = resolver.base.defs > 0;
    let mut uses = dependencies::Uses::after(resolver.base.defs);
    let compiled = compiled.filter(|_| extends);
    let (base_hir, compiled) = compiled.unzip();
    timer.stage("parse, expand, resolve");
    if dev.dump.iter().any(|d| d == "defs") {
        dump_defs(&resolver);
    }
    sysroot::check_features(&resolver);
    if sess.dcx.has_errors() {
        return abort(&sess);
    }
    let mut own_env: Vec<String> = resolver
        .source_env
        .get(&urc_resolve::CrateNum::LOCAL)
        .into_iter()
        .flatten()
        .cloned()
        .collect();
    own_env.sort();
    if sess.opts.batch_check {
        for (interface, owner) in resolver.source_crates() {
            let owner = urc_resolve::CrateNum(owner);
            if !resolver.checked_crates.contains(&owner) {
                continue;
            }
            let mut reads: Vec<_> = resolver
                .source_files
                .get(&owner)
                .into_iter()
                .flatten()
                .cloned()
                .collect();
            reads.sort();
            let mut env: Vec<_> = resolver
                .source_env
                .get(&owner)
                .into_iter()
                .flatten()
                .cloned()
                .collect();
            env.sort();
            results.push(serde_json::json!({"interface":interface,"reads":reads,"env":env}));
        }
    } else if sess
        .opts
        .emit
        .iter()
        .any(|(kind, _)| *kind == urc_span::session::EmitKind::DepInfo)
    {
        let mut reads: Vec<_> = resolver
            .source_files
            .get(&urc_resolve::CrateNum::LOCAL)
            .into_iter()
            .flatten()
            .cloned()
            .collect();
        reads.sort();
        if let Err(error) = source_metadata::write_dep_info(&sess, &crate_name, &reads, &own_env) {
            eprintln!("error: cannot write dependency information: {error}");
            return 1;
        }
    }
    let mut published = if source_metadata::enabled(&sess) && input.is_file() {
        match source_metadata::Published::publish(&sess, &crate_name, &input, &own_env) {
            Ok(interface) => Some(interface),
            Err(error) => {
                eprintln!("error: could not publish source interface: {error}");
                return 1;
            }
        }
    } else {
        None
    };
    let krate = urc_hir::lower_crate(&resolver, base_hir);
    timer.stage("lower to HIR");
    // Reclaim the expanded AST alongside checking/codegen/linking when an
    // idle worker can do it. A single-worker compilation frees it immediately
    // so it cannot retain both representations until the end of the build.
    let mut linted = None;
    let resolver = if dev.lint.is_some() {
        linted = Some(Kept::new(resolver, extends));
        None
    } else if extends {
        // Little of it is this crate's.
        std::mem::forget(resolver);
        None
    } else if rayon::current_num_threads() == 1 {
        drop(resolver);
        timer.stage("release AST");
        None
    } else {
        Some(resolver)
    };
    let krate = Kept::new(krate, extends);
    let compiled = Kept::new(compiled.unwrap_or_default(), extends);
    let code = rayon::scope(|scope| {
        let timings = sess.opts.time_passes;
        if let Some(resolver) = resolver {
            scope.spawn(move |_| {
                let start = Instant::now();
                drop(resolver);
                if timings {
                    eprintln!(
                        "time: {:>8.2}ms  release AST (overlapped)",
                        start.elapsed().as_secs_f64() * 1000.0
                    );
                }
            });
        }
        if dev.dump.iter().any(|d| d == "hir") {
            dump_hir(&krate);
        }
        if sess.dcx.has_errors() {
            return abort(&sess);
        }
        if sess.opts.batch_check {
            let expected = sess
                .opts
                .source_contexts
                .iter()
                .filter(|context| context.check)
                .count();
            let loaded = krate
                .checked_crates
                .iter()
                .filter(|checked| **checked)
                .count()
                .saturating_sub(1);
            if expected != loaded {
                eprintln!(
                    "error: workspace check loaded {loaded} of {expected} requested source crates"
                );
                return 1;
            }
        }
        let base::Compiled {
            answers,
            mono,
            code,
        } = compiled.into_inner();
        let mut tcx = Kept::new(base::type_context(&sess, &krate, answers), extends);
        if let Some(progress) = sess.opts.progress {
            let mut interfaces = vec![None; krate.checked_crates.len()];
            for (interface, &owner) in &krate.source_crates {
                interfaces[owner as usize] = Some(interface);
            }
            tcx.typeck_all_with_progress(|owner, finished| {
                if let Some(interface) = interfaces[owner as usize] {
                    let native = jobs.iter().any(|job| &job.interface == interface);
                    progress(
                        interface,
                        if finished { "checked" } else { "checking" },
                        finished && !native,
                    );
                }
            });
        } else {
            tcx.typeck_all();
        }
        if tcx.validate
            && jobs.is_empty()
            && !sess.opts.batch_check
            && sess.opts.crate_types == [urc_span::session::CrateType::Bin]
            && !krate.no_main
            // What only shows the source doesn't get to it.
            && !(sess.opts.ignored.iter()).any(|flag| flag.contains("unpretty"))
        {
            let file = urc_span::source_map().file_of(krate.span(krate.root).lo);
            let end = file.map_or(urc_span::Span::DUMMY, |file| {
                urc_span::Span::new(file.end(), file.end())
            });
            urc_ty::check_entry(&tcx, krate.entry, krate.crate_name.as_str(), end);
        }
        timer.stage("type check");
        if tcx.validate && !sess.dcx.has_errors() && urc_codegen::supports_target(sess.target()) {
            urc_codegen::check_constants(&tcx, sess.target());
            timer.stage("check constants");
        }
        if dev.dump.iter().any(|d| d == "types") {
            dump_types(&tcx);
        }
        if sess.dcx.has_errors() {
            return abort(&sess);
        }
        // Whoever published a package had it checked.
        let trusted = sess.opts.cap_lints.as_deref() == Some("allow");
        if !trusted || std::env::var_os("URC_CHECK_ALL").is_some() {
            urc_mir::check::check_bodies(&tcx);
            timer.stage("check moves and borrows");
            if sess.dcx.has_errors() {
                return abort(&sess);
            }
        }
        if let (Some(options), Some(resolver)) = (&dev.lint, &linted) {
            let failed = lint::check(&sess, resolver, &tcx, options);
            timer.stage("lint");
            if failed {
                return 1;
            }
        }
        if sess.opts.batch_check {
            let mut shared = Kept::new((mono, code), extends);
            // The options that what's in there was compiled with. Anything goes with std.
            let key = |opts: &Options| {
                let checks = (opts.overflow_checks, opts.debug_assertions);
                (opts.opt_level != "0", opts.panic, checks)
            };
            let (optimize, panic, checks) = key(&sess.opts);
            let release = has_dependencies.then_some(optimize);
            let mut last = extends.then_some((release, panic, checks));
            for (index, job) in jobs.iter().enumerate() {
                if let Some(progress) = sess.opts.progress {
                    progress(&job.interface, "building", false);
                }
                let Some(&owner) = krate.source_crates.get(&job.interface) else {
                    eprintln!(
                        "error: native workspace source was not loaded: {}",
                        job.interface.display()
                    );
                    return 1;
                };
                let _directory = match batch::Directory::enter(&job.directory) {
                    Ok(guard) => guard,
                    Err(error) => {
                        eprintln!("error: cannot enter source directory: {error}");
                        return 1;
                    }
                };
                tcx.overflow_checks = job.options.overflow_checks;
                let session = Session::new(job.options.clone());
                ARTIFACT_CAPTURE.with(|capture| *capture.borrow_mut() = Some(Vec::new()));
                let input = session.opts.input.as_ref().unwrap();
                let name = session.opts.crate_name.as_deref().unwrap();
                let (release, panic, checks) = key(&job.options);
                let fits = last.is_none_or(|last| {
                    last.0.is_none_or(|last| last == release) && (last.1, last.2) == (panic, checks)
                });
                let mut own = Kept::new(Default::default(), false);
                let caches = if fits { &mut shared } else { &mut own };
                let more = fits
                    && jobs[index + 1..]
                        .iter()
                        .any(|job| key(&job.options) == (release, panic, checks));
                let code = finish_compile(
                    &session,
                    &dev,
                    &tcx,
                    name,
                    input,
                    Some(owner),
                    &job.environment,
                    &mut timer,
                    &mut None,
                    &[],
                    caches,
                    more,
                    &mut uses,
                );
                if fits {
                    let empty = shared.1.is_empty();
                    last = (!empty).then_some((Some(release), panic, checks));
                }
                let artifacts =
                    ARTIFACT_CAPTURE.with(|capture| capture.borrow_mut().take().unwrap());
                if code != 0 {
                    return code;
                }
                if let Some(progress) = sess.opts.progress {
                    progress(&job.interface, "compiled", true);
                }
                let files: Vec<_> = artifacts
                    .into_iter()
                    .map(|input| {
                        let name = input.file_name().unwrap();
                        let output = if job.options.output.as_ref().is_some_and(|p| p == &input) {
                            job.output.clone().unwrap()
                        } else {
                            job.out_dir.join(name)
                        };
                        serde_json::json!({"input":input,"output":output})
                    })
                    .collect();
                results.push(serde_json::json!({"interface":job.interface,"files":files}));
            }
            return 0;
        }
        finish_compile(
            &sess,
            &dev,
            &tcx,
            &crate_name,
            &input,
            None,
            &[],
            &mut timer,
            &mut published,
            &own_env,
            &mut Kept::new((mono, code), extends),
            false,
            &mut uses,
        )
    });
    if code == 0 && !has_image {
        image::make_in_background(&sess.opts);
    }
    // Published packages get compiled once.
    let again = !dependencies::is_immutable(&input);
    let useful = again && (!compiles_code(&sess.opts) || !uses.is_empty());
    if code == 0 && extends && !has_dependencies && useful {
        image::make_of_dependencies(&sess.opts, &uses);
    }
    code
}

/// Whether machine code is asked for.
fn compiles_code(opts: &Options) -> bool {
    use urc_span::session::EmitKind;
    (opts.emit.iter()).any(|(kind, _)| !matches!(kind, EmitKind::Metadata | EmitKind::DepInfo))
}

fn finish_compile(
    sess: &Session,
    dev: &DevFlags,
    tcx: &urc_ty::TyCtxt<'_>,
    crate_name: &str,
    input: &std::path::Path,
    owner: Option<u32>,
    environment: &[(String, String)],
    timer: &mut Timer,
    published: &mut Option<source_metadata::Published>,
    own_env: &[String],
    caches: &mut Kept<(urc_mir::mono::MonoCache, urc_codegen::Cache)>,
    // Whether to leave them for another crate.
    more: bool,
    uses: &mut dependencies::Uses,
) -> i32 {
    let krate = tcx.hir;
    let wants_obj = sess
        .opts
        .emit
        .iter()
        .any(|(k, _)| *k == urc_span::session::EmitKind::Obj);
    let wants_link = sess
        .opts
        .emit
        .iter()
        .any(|(k, _)| *k == urc_span::session::EmitKind::Link);
    let wants_metadata = sess
        .opts
        .emit
        .iter()
        .any(|(k, _)| *k == urc_span::session::EmitKind::Metadata);
    let is_bin = sess.opts.crate_types.iter().any(|t| {
        matches!(
            t,
            urc_span::session::CrateType::Bin
                | urc_span::session::CrateType::Cdylib
                | urc_span::session::CrateType::Dylib
                | urc_span::session::CrateType::ProcMacro
        )
    });
    // Rust consumers of a `dylib` compile what they use from its interface, like that of an
    // `rlib`. The library itself holds what the crate exports to everyone else.
    let rust_shared = sess
        .opts
        .crate_types
        .contains(&urc_span::session::CrateType::Dylib);
    let shared = rust_shared
        || sess.opts.crate_types.iter().any(|kind| {
            matches!(
                kind,
                urc_span::session::CrateType::Cdylib | urc_span::session::CrateType::ProcMacro
            )
        });
    let staticlib = sess
        .opts
        .crate_types
        .contains(&urc_span::session::CrateType::Staticlib);
    let rlib = sess.opts.crate_types.iter().any(|kind| {
        matches!(
            kind,
            urc_span::session::CrateType::Lib | urc_span::session::CrateType::Rlib
        )
    });
    let needs_native = wants_obj || (wants_link && (is_bin || staticlib));

    if needs_native && !urc_codegen::supports_target(sess.target()) {
        sess.dcx.emit(urc_span::Diag::error(format!(
            "native code generation for `{}` is not implemented; supported targets are x86-64 Linux and Apple arm64/x86-64 macOS",
            sess.target().triple,
        )).help("metadata checking is available with --emit=metadata (igl check --compiler urc)"));
        return abort(&sess);
    }

    // Metadata and dependency discovery need parsing and type checking, but no MIR or machine
    // code. Besides avoiding unsupported codegen in unreachable generic bodies, this makes
    // `igl check --compiler urc` and dependency scans substantially cheaper.
    let mut assembly = None;
    let object = if needs_native {
        let (mono, code) = std::mem::take(&mut **caches);
        let extends = !code.is_empty();
        let mcx = urc_mir::mono::MonoCtxt::resume(mono, tcx, sess.opts.overflow_checks);
        let mut mcx = Kept::new(mcx.with_crate(owner), extends);
        mcx.ub_checks = sess.opts.debug_assertions;
        mcx.panic_abort = sess.opts.panic == urc_span::session::PanicStrategy::Abort;
        let roots = urc_mir::mono::roots_for_crate(&tcx, &mcx, owner);
        // Normal builds start emitting roots immediately. Eager collection is
        // only an inspection tool now, never a prerequisite to machine code.
        if dev.dump.iter().any(|d| d == "mir") {
            let (instances, statics) = mcx.collect(roots.clone());
            for inst in &instances {
                println!("// {inst:?}");
                if let Some(body) = mcx.instance_mir(*inst) {
                    println!("{}", urc_mir::print::body_to_string(&body));
                }
            }
            println!("// statics: {statics:?}");
        }
        if tcx.dcx.has_errors() {
            return 1;
        }
        if sess.dcx.has_errors() {
            return abort(&sess);
        }
        let cx = urc_codegen::CodegenCx::resume(code, tcx, &mcx, sess.target())
            .with_opt_level(&sess.opts.opt_level)
            .with_panic_abort(sess.opts.panic == urc_span::session::PanicStrategy::Abort);
        let cx = Kept::new(cx.with_reuse(more), extends);
        let no_main = owner.map_or(tcx.hir.no_main, |id| tcx.hir.crate_no_main[id as usize]);
        let entry = owner.map_or(tcx.hir.entry, |id| tcx.hir.crate_entries[id as usize]);
        let c_main = if !shared && !staticlib && !no_main {
            entry.map(|d| urc_mir::mono::Instance::item(d, urc_ty::Args::EMPTY))
        } else {
            None
        };
        let out = urc_codegen::codegen(&cx, &roots, &[], c_main);
        timer.stage("hyprlift: demand-driven MIR + native emission");
        if sess.opts.time_passes {
            let stats = cx.optimization_statistics();
            eprintln!(
                "hyprlift: {} functions, {} -> {} blocks, {} branches folded, {} edges threaded",
                stats.functions,
                stats.blocks_before,
                stats.blocks_after,
                stats.branches_folded,
                stats.threaded_edges
            );
        }
        for e in &out.errors {
            sess.dcx.emit(urc_span::Diag::error(e.clone()));
        }
        if tcx.dcx.has_errors() {
            return 1;
        }
        if sess.dcx.has_errors() {
            return abort(&sess);
        }
        if let Some(source) = &out.assembly {
            match runtime::assemble(sess.target(), source) {
                Ok(path) => assembly = Some(path),
                Err(error) => {
                    sess.dcx.emit(urc_span::Diag::error(error));
                    return abort(&sess);
                }
            }
            timer.stage("assemble");
        }
        uses.add(&mcx, cx.take_compiled());
        if more && let Some(code) = cx.into_inner().into_cache() {
            **caches = (mcx.into_inner().into_cache(), code);
        }
        Some(out.object)
    } else {
        None
    };

    // Outputs: rustc's naming conventions and emission.
    let out_dir = sess
        .opts
        .out_dir
        .clone()
        .unwrap_or_else(|| std::path::PathBuf::from("."));
    let _ = std::fs::create_dir_all(&out_dir);
    // `--emit=link=PATH` goes before `-o`.
    let link_path = source_metadata::link_path(sess);
    let exe = link_path
        .clone()
        .filter(|_| !rlib)
        .or(sess.opts.output.clone())
        .unwrap_or_else(|| {
            let name = format!("{crate_name}{}", sess.opts.extra_filename);
            out_dir.join(if shared {
                format!(
                    "lib{name}.{}",
                    if sess.target().os == "macos" {
                        "dylib"
                    } else {
                        "so"
                    }
                )
            } else if staticlib {
                format!("lib{name}.a")
            } else {
                name
            })
        });
    let obj_path = if wants_obj && !wants_link {
        exe.clone()
    } else {
        exe.with_extension("urc.o")
    };
    if let Some(ref object) = object
        && let Err(e) = std::fs::write(&obj_path, object)
    {
        eprintln!("error: couldn't write `{}`: {e}", obj_path.display());
        return 1;
    }
    // An object for someone else to link has to hold the assembled code too.
    if wants_obj
        && let Some(assembly) = assembly.take()
        && let Err(error) = runtime::combine(sess.target(), &obj_path, &assembly)
    {
        eprintln!("error: {error}");
        return 1;
    }

    // An early source interface has the exact same bytes as the final one.
    let rmeta_path = source_metadata::path(&sess, &crate_name);
    if (wants_metadata || (wants_link && (rlib || rust_shared || !is_bin)))
        && published.is_none()
        && owner.is_none()
    {
        if let Err(error) = source_metadata::write(&sess, &crate_name, &input, own_env) {
            eprintln!("error: could not write metadata: {error}");
            return 1;
        }
        if sess.opts.json_artifacts {
            emit_json_artifact(&rmeta_path, "metadata");
        }
    }

    if wants_link && is_bin {
        let mut native = native_link::Inputs::collect(&sess.opts);
        let libraries: Vec<_> = if let Some(owner) = owner {
            krate
                .native_libs_by_crate
                .iter()
                .enumerate()
                .filter(|(index, _)| krate.crate_dependencies[owner as usize][*index])
                .flat_map(|(_, libraries)| libraries.iter())
                .collect()
        } else {
            krate.native_libs.iter().collect()
        };
        for library in libraries {
            if !native.libs.contains(library) {
                native.libs.push(library.clone());
            }
        }
        let mut objects = vec![obj_path.clone()];
        objects.extend(assembly.clone());
        match runtime::object(sess.target()) {
            Ok(Some(object)) => objects.push(object),
            Ok(None) => {}
            Err(error) => {
                eprintln!("error: {error}");
                return 1;
            }
        }
        let cache = sysroot::cache_directory();
        let req = urc_codegen::link::LinkRequest {
            environment,
            target: sess.target(),
            objects,
            output: &exe,
            linker: sess.opts.linker.as_deref(),
            flavor: sess.opts.linker_flavor.as_deref(),
            args: &sess.opts.link_args,
            libs: &native.libs,
            search_paths: &native.search_paths,
            pie: true,
            shared,
            cache: cache.as_deref(),
            // It needn't free its memory, which adds up in a batch.
            embedded: EMBEDDED_LINKER.get().copied().filter(|_| owner.is_none()),
        };
        let r = urc_codegen::link::link(&req);
        if !wants_obj && !staticlib {
            let _ = std::fs::remove_file(&obj_path);
        }
        if let Err(e) = r {
            eprintln!("error: {e}");
            return 1;
        }
        if sess.opts.json_artifacts {
            emit_json_artifact(&exe, "link");
        }
        timer.stage("link");
    }
    if wants_link && staticlib {
        // A staticlib is a native archive, not a source-interface rlib. Index
        // its exported machine-code symbols for ordinary C/system linkers.
        let runtime = match runtime::object(sess.target()).and_then(|path| {
            path.map(|p| std::fs::read(p).map_err(|e| e.to_string()))
                .transpose()
        }) {
            Ok(runtime) => runtime,
            Err(error) => {
                eprintln!("error: {error}");
                return 1;
            }
        };
        let archive = if is_bin {
            out_dir.join(format!("lib{crate_name}{}.a", sess.opts.extra_filename))
        } else {
            exe.clone()
        };
        let assembly = match assembly.as_deref().map(std::fs::read).transpose() {
            Ok(assembly) => assembly,
            Err(error) => {
                eprintln!("error: couldn't read the assembled code: {error}");
                return 1;
            }
        };
        let mut members = vec![("code.o", object.as_deref().unwrap())];
        if let Some(assembly) = &assembly {
            members.push(("asm.o", assembly));
        }
        if let Some(runtime) = &runtime {
            members.push(("platform.o", runtime));
        }
        let result = write_ar_archive(&archive, &members).and_then(|()| {
            let output = std::process::Command::new("ar")
                .envs(environment.iter().map(|(key, value)| (key, value)))
                .arg("s")
                .arg(&archive)
                .output()?;
            if output.status.success() {
                Ok(())
            } else {
                Err(std::io::Error::other(
                    String::from_utf8_lossy(&output.stderr).into_owned(),
                ))
            }
        });
        if !wants_obj {
            let _ = std::fs::remove_file(&obj_path);
        }
        if let Err(error) = result {
            let _ = std::fs::remove_file(&archive);
            eprintln!(
                "error: couldn't write native archive `{}`: {error}",
                archive.display()
            );
            return 1;
        }
        if sess.opts.json_artifacts {
            emit_json_artifact(&archive, "link");
        }
        timer.stage("archive");
    }
    // The batch interface phase already staged the rlib for Rust consumers.
    if wants_link && rlib && owner.is_none() {
        let lib_path = link_path
            .or(sess.opts.output.clone())
            .filter(|_| !is_bin && !staticlib)
            .unwrap_or_else(|| {
                out_dir.join(format!("lib{crate_name}{}.rlib", sess.opts.extra_filename))
            });
        // URC monomorphizes dependency bodies into the final executable from source-backed
        // metadata, so library objects are unused. Produce a valid Unix ar archive containing
        // lib.rmeta (and object if emitted) so Cargo-compatible build graphs and archive inspectors
        // recognize the rlib.
        let archive_result = std::fs::read(&rmeta_path)
            .and_then(|bytes| write_ar_archive(&lib_path, &[("lib.rmeta", &bytes)]));
        if let Err(error) = archive_result {
            eprintln!(
                "error: couldn't write archive `{}`: {error}",
                lib_path.display()
            );
            return 1;
        }
        if sess.opts.json_artifacts {
            emit_json_artifact(&lib_path, "link");
        }
    }
    if let Some(interface) = published {
        interface.validate();
    }
    0
}

fn write_ar_archive(out_path: &std::path::Path, members: &[(&str, &[u8])]) -> std::io::Result<()> {
    use std::io::Write;
    let mut file = std::fs::File::create(out_path)?;
    file.write_all(b"!<arch>\n")?;
    for (name, data) in members {
        let mut header = [b' '; 60];
        let name_field = format!("{name}/");
        let name_bytes = name_field.as_bytes();
        let name_len = name_bytes.len().min(16);
        header[..name_len].copy_from_slice(&name_bytes[..name_len]);
        header[16..17].copy_from_slice(b"0");
        header[28..29].copy_from_slice(b"0");
        header[34..35].copy_from_slice(b"0");
        header[40..46].copy_from_slice(b"100644");
        let size_str = data.len().to_string();
        let size_bytes = size_str.as_bytes();
        let size_len = size_bytes.len().min(10);
        header[48..48 + size_len].copy_from_slice(&size_bytes[..size_len]);
        header[58..60].copy_from_slice(b"`\n");

        file.write_all(&header)?;
        file.write_all(data)?;
        if data.len() % 2 == 1 {
            file.write_all(b"\n")?;
        }
    }
    file.flush()?;
    Ok(())
}

thread_local! {
    static ARTIFACT_CAPTURE: std::cell::RefCell<Option<Vec<std::path::PathBuf>>> = const { std::cell::RefCell::new(None) };
}
fn emit_json_artifact(path: &std::path::Path, emit: &str) {
    ARTIFACT_CAPTURE.with(|capture| {
        if let Some(files) = capture.borrow_mut().as_mut() {
            files.push(path.to_owned());
        }
    });
    eprintln!(
        "{{\"$message_type\":\"artifact\",\"artifact\":\"{}\",\"emit\":\"{emit}\"}}",
        path.display()
    );
}

fn dump_types(tcx: &urc_ty::TyCtxt<'_>) {
    for (i, body) in tcx.hir.bodies.iter().enumerate() {
        let r = tcx.typeck(urc_hir::BodyId(i as u32));
        println!("body{i} of {}:", tcx.def_path(body.owner));
        for (j, l) in body.locals.iter().enumerate() {
            println!("  {}: {}", l.name, r.local_tys[j]);
        }
        for (j, t) in r.expr_tys.iter().enumerate() {
            let adj = r
                .adjustments
                .get(&urc_hir::ExprId(j as u32))
                .map(|a| format!(" adj {a:?}"))
                .unwrap_or_default();
            println!("  e{j}: {t}{adj}");
        }
    }
}

fn abort(sess: &Session) -> i32 {
    let n = sess.dcx.error_count();
    eprintln!(
        "error: aborting due to {}",
        if n == 1 {
            "1 previous error".to_string()
        } else {
            format!("{n} previous errors")
        }
    );
    1
}

fn dump_hir(krate: &urc_hir::Crate) {
    for item in krate.items.iter().flatten() {
        println!(
            "{:?} {}: {:#?}",
            item.def,
            krate.def_path(item.def),
            item.kind
        );
    }
    for (i, body) in krate.bodies.iter().enumerate() {
        println!(
            "body{i} of {} ({:?}): value {:?}",
            krate.def_path(body.owner),
            body.kind,
            body.value
        );
        for (j, e) in body.exprs.iter().enumerate() {
            println!("  e{j}: {:?}", e.kind);
        }
        for (j, p) in body.pats.iter().enumerate() {
            println!("  p{j}: {:?}", p.kind);
        }
        for (j, l) in body.locals.iter().enumerate() {
            println!("  l{j}: {} mut={}", l.name, l.mutable);
        }
    }
}

fn dump_defs(r: &urc_resolve::Resolver<'_>) {
    for (i, d) in r.defs.iter().enumerate() {
        let id = urc_resolve::DefId(i as u32);
        println!(
            "{id:?} {:?} {} parent={:?} vis={:?}",
            d.kind,
            r.def_path_str(id),
            d.parent,
            d.vis
        );
        if let Some(m) = r.modules.get(&id) {
            let mut names: Vec<_> = m.resolutions.iter().collect();
            names.sort_by_key(|((n, ns, ctxt), _)| (n.as_str(), *ns, ctxt.0));
            for ((name, ns, _), b) in names {
                println!("    {name} ({ns:?}) => {:?} [{:?}]", b.res, b.kind);
            }
        }
    }
    println!("lang items: {}", r.lang_items.len());
}

pub const HELP: &str = "
Usage: urc [OPTIONS] INPUT

urc takes rustc's options. The ones that change what it does:

    --crate-name NAME      Name of the crate
    --crate-type TYPE      bin, lib, rlib, staticlib, cdylib
    --edition 2015|2018|2021|2024
    --emit KIND[=PATH]     link, obj, metadata, dep-info
    -o FILE                Write the output to FILE
    --out-dir DIR          Write outputs to DIR
    --cfg SPEC             Set a cfg: `name` or `name=\"value\"`
    --extern NAME=PATH     A dependency
    -L [KIND=]PATH         A library search path
    -C opt-level=N, -C linker=PATH, -C link-arg=ARG, -C panic=abort|unwind, ...
    --target TRIPLE
    --error-format human|json

urc's own:
    --urc-time           Print how long each stage takes
    --urc-dump=defs      Print the definitions after name resolution
";
