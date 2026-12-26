//! Compiler images of the standard library (see [`urc_span::image`]): when to use them, and
//! how they come to be.
//!
//! A compilation that finds no image for its options goes without. If it succeeds, it leaves
//! a process behind that makes one for the next.
use crate::base::{self, Base};
use std::ffi::OsString;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, SystemTime};
use urc_span::image;
use urc_span::session::{Options, PanicStrategy};
use urc_span::sync::Root;
use urc_span::target::Target;

/// The argument of the processes that make an image.
const RECORD: &str = "--urc-record-image";

/// How long an image may take. After that, whoever was making it is thought to be gone.
const PATIENCE: Duration = Duration::from_secs(120);
/// Images nobody has used for so long are removed.
const RETENTION: Duration = Duration::from_secs(14 * 24 * 60 * 60);
/// They are large. This many of those used last stay.
const LIMIT: usize = 6;

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    /// Use images, and have missing ones made in the background.
    Auto,
    Off,
    /// Make a missing image first.
    Wait,
}

fn mode() -> Mode {
    match std::env::var("URC_IMAGE").as_deref() {
        Ok("0" | "off") => Mode::Off,
        Ok("wait") => Mode::Wait,
        _ => Mode::Auto,
    }
}

fn roots() -> Vec<&'static dyn Root> {
    let mut roots = urc_span::image_roots().to_vec();
    roots.extend(urc_ty::image_roots());
    roots
}

/// Where images of this executable are, the start of their names, and the whole name of the
/// one for these options.
struct Place {
    directory: PathBuf,
    executable: String,
    name: String,
}

impl Place {
    fn of(opts: &Options) -> Option<Place> {
        // Only what `sysroot::prepare` makes stays as it is.
        let cache = crate::sysroot::cache_directory()?;
        let sysroot = opts.sysroot.as_ref()?;
        if !sysroot.starts_with(&cache) {
            return None;
        }
        if !urc_codegen::supports_target(&opts.target) {
            return None;
        }
        // Those of other kinds of CPUs are too rare for an image.
        if format!("{:?}", opts.target)
            != format!("{:?}", Target::from_triple(&opts.target.triple)?)
        {
            return None;
        }
        let executable = std::env::current_exe().ok()?;
        let hash = |value: &dyn Fn(&mut std::hash::DefaultHasher)| {
            let mut hasher = std::hash::DefaultHasher::new();
            value(&mut hasher);
            format!("{:016x}", hasher.finish())
        };
        let file = std::fs::metadata(&executable).ok()?;
        let modified = file.modified().ok()?;
        let stamp = hash(&|h| (file.len(), modified).hash(h));
        let options = hash(&|h| {
            arguments(opts).hash(h);
        });
        let executable = hash(&|h| executable.hash(h));
        Some(Place {
            directory: cache.join("images"),
            name: format!("{executable}-{stamp}-{options}"),
            executable,
        })
    }

    fn image(&self) -> PathBuf {
        self.directory.join(format!("{}.image", self.name))
    }

    /// Exists while a process makes the image, or after it failed to.
    fn claim(&self) -> PathBuf {
        self.directory.join(format!("{}.claim", self.name))
    }
}

/// What the compiler has to be told to get the same [`base::options`].
fn arguments(opts: &Options) -> Vec<OsString> {
    let opts = base::options(opts);
    let mut out: Vec<OsString> = Vec::new();
    if let Some(sysroot) = &opts.sysroot {
        out.extend(["--sysroot".into(), sysroot.into()]);
    }
    out.extend(["--target".into(), opts.target.triple.clone().into()]);
    let abort = opts.panic == PanicStrategy::Abort;
    for option in [
        format!("debug-assertions={}", opts.debug_assertions),
        format!("overflow-checks={}", opts.overflow_checks),
        format!("panic={}", if abort { "abort" } else { "unwind" }),
    ] {
        out.extend(["-C".into(), option.into()]);
    }
    out
}

/// The standard library from an image, if there is one. Nothing may have used a symbol yet.
pub(crate) fn load(opts: &Options) -> Option<Box<Base>> {
    let mode = mode();
    if mode == Mode::Off {
        return None;
    }
    let place = Place::of(opts)?;
    let image = place.image();
    if mode == Mode::Wait && !image.exists() {
        let _ = claim(&place).and_then(|()| command(&image, opts)?.status());
    }
    // SAFETY: the name says that it's from this executable. `record` makes a `Base` with the
    // same roots.
    let base = unsafe { image::load(&image, &roots()) }?;
    // Its age says when it was last used, to within a day.
    if let Ok(file) = std::fs::File::open(&image)
        && file
            .metadata()
            .and_then(|file| file.modified())
            .is_ok_and(|modified| {
                let age = SystemTime::now().duration_since(modified);
                age.is_ok_and(|age| age > RETENTION / 14)
            })
    {
        let _ = file.set_modified(SystemTime::now());
    }
    Some(base)
}

/// Has an image made for the next compilation with these options, unless there is one.
pub(crate) fn make_in_background(opts: &Options) {
    if mode() != Mode::Auto || !image::is_enabled() {
        return;
    }
    let Some(place) = Place::of(opts) else { return };
    let image = place.image();
    if image.exists() || claim(&place).is_err() {
        return;
    }
    let _ = command(&image, opts).and_then(|mut command| {
        #[cfg(unix)]
        std::os::unix::process::CommandExt::process_group(&mut command, 0);
        command.spawn()
    });
}

fn claim(place: &Place) -> std::io::Result<()> {
    std::fs::create_dir_all(&place.directory)?;
    let claim = place.claim();
    let age = std::fs::metadata(&claim).and_then(|file| file.modified());
    if age.is_ok_and(|time| time.elapsed().is_ok_and(|age| age > PATIENCE)) {
        std::fs::remove_file(&claim)?;
    }
    std::fs::File::create_new(claim).map(drop)
}

/// This executable, as a compiler with other arguments.
fn command(output: &Path, opts: &Options) -> std::io::Result<Command> {
    let mut command = Command::new(std::env::current_exe()?);
    // `igl __urc …`
    if std::env::args_os().nth(1).is_some_and(|arg| arg == "__urc") {
        command.arg("__urc");
    }
    command.arg(RECORD).arg(output).args(arguments(opts));
    command.stdin(Stdio::null()).stdout(Stdio::null());
    if std::env::var_os("URC_DEBUG_IMAGE").is_none() {
        command.stderr(Stdio::null());
    }
    Ok(command)
}

/// Makes an image, if that's what the arguments are for.
pub(crate) fn run(args: &[String]) -> Option<i32> {
    let [what, output, options @ ..] = args else {
        return None;
    };
    if what != RECORD {
        return None;
    }
    image::restart();
    let options = options.iter().cloned().chain(["std.rs".to_owned()]);
    let Ok(crate::args::Command::Compile(opts, _)) = crate::args::parse(options.collect()) else {
        return Some(1);
    };
    if let Err(error) = record(&opts, Path::new(output)) {
        eprintln!("error: no compiler image: {error}");
        return Some(1);
    }
    Some(0)
}

fn record(opts: &Options, output: &Path) -> std::io::Result<()> {
    // The arena is for one thread.
    let pool = rayon::ThreadPoolBuilder::new()
        .stack_size(urc_syntax::PARSER_STACK_SIZE)
        .start_handler(urc_syntax::parser_thread_start)
        .num_threads(1)
        .build()
        .map_err(std::io::Error::other)?;
    let unfinished = output.with_extension(format!("{}.unfinished", std::process::id()));
    let result = pool
        .install(|| image::record(&unfinished, &roots(), || Base::build(opts)))
        .and_then(|()| std::fs::rename(&unfinished, output));
    if result.is_ok() {
        // A claim that stays keeps others from trying what doesn't work, for a while.
        let _ = std::fs::remove_file(output.with_extension("claim"));
    } else {
        let _ = std::fs::remove_file(&unfinished);
    }
    if let Some(place) = Place::of(opts) {
        remove_old(&place);
        if let Some(cache) = crate::sysroot::cache_directory() {
            remove_old_notes(&cache);
        }
    }
    result
}

/// Removes what was noted for directories, toolchains and probes long ago.
fn remove_old_notes(cache: &Path) {
    let old = |entry: &std::fs::DirEntry| {
        let modified = entry.metadata().and_then(|file| file.modified());
        let age = modified.ok().and_then(|time| time.elapsed().ok());
        age.is_some_and(|age| age > RETENTION)
    };
    for (directory, prefixes) in [
        (cache.to_owned(), &["active-", "version-"][..]),
        (cache.join("stdin"), &[""][..]),
    ] {
        for entry in std::fs::read_dir(directory).into_iter().flatten().flatten() {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if prefixes.iter().any(|prefix| name.starts_with(prefix)) && old(&entry) {
                let _ = std::fs::remove_file(entry.path());
            }
        }
    }
}

/// Removes the images of executables that were replaced, and those that are used least.
fn remove_old(place: &Place) {
    let kind = |name: &str| name.rsplit('-').nth(1).map(str::to_owned);
    let stamp = kind(&place.name);
    let mut kept = Vec::new();
    for entry in std::fs::read_dir(&place.directory)
        .into_iter()
        .flatten()
        .flatten()
    {
        let name = entry.file_name().to_string_lossy().into_owned();
        let replaced = name.starts_with(&place.executable) && kind(&name) != stamp;
        let used = entry.metadata().and_then(|file| file.modified());
        let age = used.ok().and_then(|time| time.elapsed().ok());
        let age = age.unwrap_or_default();
        if replaced || age > RETENTION {
            let _ = std::fs::remove_file(entry.path());
        } else if name.ends_with(".image") {
            kept.push((age, entry.path()));
        }
    }
    kept.sort();
    for (_, image) in kept.into_iter().skip(LIMIT) {
        let _ = std::fs::remove_file(image);
    }
}
