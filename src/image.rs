//! Compiler images of the standard library (see [`urc_span::image`]): when to use them, and
//! how they come to be.
//!
//! A compilation that finds no image for its options goes without. If it succeeds, it leaves
//! a process behind that makes one for the next.
//!
//! There are also images that have a crate's dependencies as well, for a crate that is compiled
//! again and again. The first time, what it uses of them is noted. The second time, an image is
//! made of that.
use crate::base::{self, Base};
use crate::dependencies;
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
/// Set for a process that makes an image after that failed once.
#[cfg(unix)]
const AGAIN: &str = "URC_RECORD_AGAIN";

/// How long an image may take. After that, whoever was making it is thought to be gone.
const PATIENCE: Duration = Duration::from_secs(120);
/// Dependencies that no image can be made of are tried again after this.
const RETRY: Duration = Duration::from_secs(60 * 60);
/// Images nobody has used for so long are removed.
const RETENTION: Duration = Duration::from_secs(14 * 24 * 60 * 60);
/// How exactly it's known when an image was last used.
const PRECISION: Duration = Duration::from_secs(60);
/// They are large. This many of those used last stay.
const LIMIT: usize = 6;
/// The same for those with dependencies.
const DEPENDENCIES_LIMIT: usize = 4;
/// And for notes of one kind.
const NOTES_LIMIT: usize = 500;

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    /// Use images, and have missing ones made in the background.
    Auto,
    Off,
    /// Make a missing image first.
    Wait,
    /// Also one of the dependencies.
    WaitForAll,
}

fn mode() -> Mode {
    match std::env::var("URC_IMAGE").as_deref() {
        Ok("0" | "off") => Mode::Off,
        Ok("wait") => Mode::Wait,
        Ok("wait-all") => Mode::WaitForAll,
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
    dependencies: bool,
    arguments: Vec<OsString>,
}

impl Place {
    /// `dependencies`: `None` if the crate has none.
    fn of(opts: &Options, dependencies: bool) -> Option<Place> {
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
        let arguments = match dependencies {
            true => arguments(&base::dependencies(opts)),
            false => arguments(&base::options(opts)),
        };
        if dependencies && !arguments.iter().any(|argument| argument == "--extern") {
            return None;
        }
        let options = hash(&|h| arguments.hash(h));
        let executable = hash(&|h| executable.hash(h));
        Some(Place {
            directory: cache.join("images"),
            name: format!("{executable}-{stamp}-{options}"),
            executable,
            dependencies,
            arguments,
        })
    }

    fn image(&self) -> PathBuf {
        let kind = if self.dependencies {
            ".dependencies"
        } else {
            ""
        };
        self.directory.join(format!("{}{kind}.image", self.name))
    }

    /// What the crate uses of its dependencies, from when it was compiled without an image.
    fn uses(&self) -> PathBuf {
        self.directory.join(format!("{}.uses", self.name))
    }

    /// What the dependencies were when the image was made.
    fn inputs(&self) -> PathBuf {
        self.directory.join(format!("{}.inputs", self.name))
    }

    /// Whether there is an image that is still right.
    fn is_ready(&self) -> bool {
        self.image().exists()
            && (!self.dependencies
                || std::fs::read_to_string(self.inputs())
                    .is_ok_and(|inputs| dependencies::unchanged(&inputs)))
    }

    /// Says that no image can be made.
    fn failure(&self) -> PathBuf {
        self.directory.join(format!("{}.failed", self.name))
    }

    /// Whether a process is making an image for other dependencies.
    fn is_another_made(&self) -> bool {
        let files = std::fs::read_dir(&self.directory).into_iter().flatten();
        files.flatten().any(|file| {
            let path = file.path();
            let recent = || {
                let modified = file.metadata().and_then(|file| file.modified());
                modified.is_ok_and(|time| time.elapsed().is_ok_and(|age| age < PATIENCE))
            };
            path.extension()
                .is_some_and(|extension| extension == "claim")
                && path.with_extension("uses").exists()
                && recent()
                && std::fs::read_to_string(&path)
                    .is_ok_and(|maker| maker.parse().is_ok_and(is_running))
        })
    }

    /// Exists while a process makes the image, whose number is in it, or after it failed to.
    fn claim(&self) -> PathBuf {
        self.directory.join(format!("{}.claim", self.name))
    }
}

/// What the compiler has to be told to get the options that [`base::options`] or
/// [`base::dependencies`] made.
fn arguments(opts: &Options) -> Vec<OsString> {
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
    if !opts.externs.is_empty() {
        // How well isn't part of it: all of them are compiled alike.
        let level = if opts.opt_level == "0" { "0" } else { "3" };
        out.extend(["-C".into(), format!("opt-level={level}").into()]);
        let absolute = |path: &Path| std::path::absolute(path).unwrap_or_else(|_| path.into());
        for entry in &opts.externs {
            let mut argument = OsString::from(&entry.name);
            if let Some(path) = &entry.path {
                argument.push("=");
                argument.push(absolute(path));
            }
            out.extend(["--extern".into(), argument]);
        }
        for (kind, path) in &opts.search_paths {
            let mut argument = OsString::from(if kind.is_empty() { "all" } else { kind });
            argument.push("=");
            argument.push(absolute(path));
            out.extend(["-L".into(), argument]);
        }
    }
    out
}

/// An image, if there is one, and whether it has the crate's dependencies. Nothing may have
/// used a symbol yet.
pub(crate) fn load(opts: &Options) -> Option<(Box<Base>, bool)> {
    let mode = mode();
    if mode == Mode::Off {
        return None;
    }
    if let Some(place) = Place::of(opts, true)
        && let Some(base) = load_from(&place, mode == Mode::WaitForAll)
    {
        return Some((base, true));
    }
    let place = Place::of(opts, false)?;
    let wait = matches!(mode, Mode::Wait | Mode::WaitForAll);
    Some((load_from(&place, wait)?, false))
}

fn load_from(place: &Place, wait: bool) -> Option<Box<Base>> {
    if wait && !place.is_ready() && (!place.dependencies || place.uses().exists()) {
        let _ = claim(place).and_then(|()| command(place)?.status());
    }
    if !place.is_ready() {
        return None;
    }
    let image = place.image();
    // SAFETY: the name says that it's from this executable. `record` makes a `Base` with the
    // same roots.
    let base = unsafe { image::load(&image, &roots()) }?;
    // Its age says when it was last used, to within a minute: the oldest go first.
    if let Ok(file) = std::fs::File::open(&image)
        && file
            .metadata()
            .and_then(|file| file.modified())
            .is_ok_and(|modified| {
                let age = SystemTime::now().duration_since(modified);
                age.is_ok_and(|age| age > PRECISION)
            })
    {
        let _ = file.set_modified(SystemTime::now());
    }
    Some(base)
}

/// Has an image made for the next compilation with these options, unless there is one.
pub(crate) fn make_in_background(opts: &Options) {
    if mode() == Mode::Auto
        && image::is_enabled()
        && let Some(place) = Place::of(opts, false)
        && !place.is_ready()
    {
        spawn(&place);
    }
}

/// For a crate that was compiled without its dependencies in an image: notes what it `uses` of
/// them, or has an image made if that was noted before.
pub(crate) fn make_of_dependencies(opts: &Options, uses: &dependencies::Uses) {
    if mode() == Mode::Off || !image::is_enabled() {
        return;
    }
    let Some(place) = Place::of(opts, true) else {
        return;
    };
    let failure = std::fs::metadata(place.failure()).and_then(|file| file.modified());
    if failure.is_ok_and(|time| time.elapsed().is_ok_and(|age| age < RETRY)) {
        return;
    }
    if !place.uses().exists() {
        let _ = std::fs::create_dir_all(&place.directory);
        let _ = std::fs::write(place.uses(), uses.text());
    } else if mode() == Mode::Auto {
        spawn(&place);
    }
}

fn spawn(place: &Place) {
    // Each takes a core for seconds: a workspace's crates have theirs made one at a time.
    if place.dependencies && place.is_another_made() || claim(place).is_err() {
        return;
    }
    let _ = command(place).and_then(|mut command| {
        #[cfg(unix)]
        std::os::unix::process::CommandExt::process_group(&mut command, 0);
        command.spawn()
    });
}

fn claim(place: &Place) -> std::io::Result<()> {
    std::fs::create_dir_all(&place.directory)?;
    let claim = place.claim();
    let age = std::fs::metadata(&claim).and_then(|file| file.modified());
    let old = age.is_ok_and(|time| time.elapsed().is_ok_and(|age| age > PATIENCE));
    let maker = std::fs::read_to_string(&claim).ok();
    let gone = (maker.and_then(|maker| maker.parse().ok())).is_some_and(|maker| !is_running(maker));
    if old || gone {
        std::fs::remove_file(&claim)?;
    }
    std::fs::File::create_new(claim).map(drop)
}

/// Whether there is a process of this number. It may be another one by now.
fn is_running(process: i32) -> bool {
    #[cfg(unix)]
    {
        // SAFETY: no signal is sent.
        let found = unsafe { libc::kill(process, 0) } == 0;
        found || std::io::Error::last_os_error().raw_os_error() != Some(libc::ESRCH)
    }
    #[cfg(not(unix))]
    {
        let _ = process;
        true
    }
}

/// This executable, as a compiler with other arguments.
fn command(place: &Place) -> std::io::Result<Command> {
    let mut command = Command::new(std::env::current_exe()?);
    // `igl __urc …`
    if std::env::args_os().nth(1).is_some_and(|arg| arg == "__urc") {
        command.arg("__urc");
    }
    command.arg(RECORD).arg(match place.dependencies {
        true => "dependencies",
        false => "library",
    });
    command.args(&place.arguments);
    if !place.dependencies {
        // The compiler's may be gone before the image is made.
        command.current_dir(&place.directory);
    }
    command.stdin(Stdio::null()).stdout(Stdio::null());
    if std::env::var_os("URC_DEBUG_IMAGE").is_none() {
        command.stderr(Stdio::null());
    }
    Ok(command)
}

/// Makes an image, if that's what the arguments are for.
pub(crate) fn run(args: &[String]) -> Option<i32> {
    let [what, kind, options @ ..] = args else {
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
    let place = Place::of(&opts, kind == "dependencies")?;
    let _ = std::fs::write(place.claim(), std::process::id().to_string());
    if let Err(error) = record(&opts, &place) {
        // Something changed meanwhile. The next compiler has it made if this happens again.
        #[cfg(unix)]
        if error.kind() == std::io::ErrorKind::Interrupted
            && std::env::var_os(AGAIN).is_none()
            && let Ok(executable) = std::env::current_exe()
        {
            use std::os::unix::process::CommandExt;
            let arguments = std::env::args_os().skip(1);
            let mut command = Command::new(executable);
            let _ = command.args(arguments).env(AGAIN, "1").exec();
        }
        eprintln!("error: no compiler image: {error}");
        return Some(1);
    }
    Some(0)
}

fn record(opts: &Options, place: &Place) -> std::io::Result<()> {
    // The arena is for one thread.
    let pool = rayon::ThreadPoolBuilder::new()
        .stack_size(urc_syntax::PARSER_STACK_SIZE)
        .start_handler(urc_syntax::parser_thread_start)
        .num_threads(1)
        .build()
        .map_err(std::io::Error::other)?;
    let output = place.image();
    let unfinished = output.with_extension(format!("{}.unfinished", std::process::id()));
    let uses = match place.dependencies {
        true => Some(std::fs::read_to_string(place.uses())?),
        false => None,
    };
    let start = SystemTime::now();
    urc_span::session::list_directories(opts);
    let make = || {
        Base::build(opts, uses.as_deref(), |resolver| {
            if !place.dependencies {
                return true;
            }
            dependencies::inputs(resolver, start)
                .is_some_and(|inputs| std::fs::write(place.inputs(), inputs).is_ok())
        })
    };
    let result = pool
        .install(|| image::record(&unfinished, &roots(), make))
        .and_then(|()| std::fs::rename(&unfinished, &output));
    // A claim that stays keeps others from trying what doesn't work, for a while.
    if let Err(error) = &result {
        let _ = std::fs::write(place.claim(), format!("failed: {error}"));
        let _ = std::fs::remove_file(&unfinished);
        let interrupted = |error: &std::io::Error| error.kind() == std::io::ErrorKind::Interrupted;
        if place.dependencies && !interrupted(error) {
            let _ = std::fs::write(place.failure(), error.to_string());
        }
    } else {
        let _ = std::fs::remove_file(place.claim());
    }
    remove_old(place);
    if let Some(cache) = crate::sysroot::cache_directory() {
        remove_old_notes(&cache);
    }
    result
}

/// Removes what was noted for directories, toolchains and probes long ago, or before many others.
fn remove_old_notes(cache: &Path) {
    for (directory, prefix) in [
        (cache.to_owned(), "active-"),
        (cache.to_owned(), "version-"),
        (cache.join("stdin"), ""),
    ] {
        let mut notes = Vec::new();
        for entry in std::fs::read_dir(directory).into_iter().flatten().flatten() {
            if entry.file_name().to_string_lossy().starts_with(prefix) {
                let modified = entry.metadata().and_then(|file| file.modified());
                let age = modified.ok().and_then(|time| time.elapsed().ok());
                notes.push((age.unwrap_or_default(), entry.path()));
            }
        }
        notes.sort();
        for (index, (age, note)) in notes.into_iter().enumerate() {
            if index >= NOTES_LIMIT || age > RETENTION {
                let _ = std::fs::remove_file(note);
            }
        }
    }
}

/// Removes the images of executables that were replaced, and those that are used least.
fn remove_old(place: &Place) {
    let kind = |name: &str| name.rsplit('-').nth(1).map(str::to_owned);
    let stamp = kind(&place.name);
    let mut kept = [const { Vec::new() }; 2];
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
            let dependencies = name.ends_with(".dependencies.image");
            kept[usize::from(dependencies)].push((age, entry.path()));
        }
    }
    for (mut kept, limit) in kept.into_iter().zip([LIMIT, DEPENDENCIES_LIMIT]) {
        kept.sort();
        for (_, image) in kept.into_iter().skip(limit) {
            let _ = std::fs::remove_file(image);
        }
    }
}
