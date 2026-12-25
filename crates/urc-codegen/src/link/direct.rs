//! Linking without the C compiler in between. All it does for a link is to work out the
//! linker's arguments, which takes longer than linking a small program. They only depend on
//! the arguments it's given and the installed tools: they are asked for once and kept.

use super::Embedded;
use std::ffi::{OsStr, OsString};
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::SystemTime;

/// What clang's driver goes by, besides its arguments.
const ENVIRONMENT: &[&str] = &[
    "PATH",
    "SDKROOT",
    "DEVELOPER_DIR",
    "TOOLCHAINS",
    "MACOSX_DEPLOYMENT_TARGET",
    "LIBRARY_PATH",
    "COMPILER_PATH",
    "CCC_OVERRIDE_OPTIONS",
    "CLANG_CONFIG_FILE_SYSTEM_DIR",
    "CLANG_CONFIG_FILE_USER_DIR",
];

/// The first line of a recipe: that of older versions doesn't match.
const HEADER: &str = "urc link recipe 1";

/// Runs the linker as `driver`, a call of a C compiler, would. `None` if it can't tell how: the
/// driver has to do it then.
pub(super) fn link(
    driver: &Command,
    inputs: &[PathBuf],
    output: &Path,
    cache: &Path,
    embedded: Option<Embedded>,
) -> Option<Result<(), String>> {
    let directory = cache.join("link");
    let places = Places::new(&directory, inputs, output);
    let key = key(driver, &places)?;
    let recipe = directory.join(format!("{key:016x}"));
    let command = match read(&recipe) {
        Some(command) => command,
        None => {
            let command = ask(driver, &places)?;
            write(&recipe, &command)?;
            command
        }
    };
    let (linker, args) = command.split_first()?;
    let args: Vec<OsString> = args.iter().map(|arg| places.fill(arg)).collect();
    if let Some(embedded) = embedded
        && std::env::current_exe().is_ok_and(|executable| executable == Path::new(linker))
    {
        let args = std::iter::once(linker.into()).chain(args).collect();
        return Some(match embedded(args) {
            0 => Ok(()),
            code => Err(format!("the linker failed with code {code}")),
        });
    }
    let mut command = Command::new(linker);
    command.args(args);
    for (name, value) in driver.get_envs() {
        match value {
            Some(value) => command.env(name, value),
            None => command.env_remove(name),
        };
    }
    Some(super::run(command))
}

/// The files of a link, and what stands for them in a recipe.
struct Places<'a> {
    files: Vec<(OsString, &'a Path)>,
    output: (OsString, &'a Path),
}

impl<'a> Places<'a> {
    fn new(directory: &Path, inputs: &'a [PathBuf], output: &'a Path) -> Self {
        let place = |name: String| directory.join(name).into_os_string();
        let files = inputs.iter().enumerate();
        Places {
            files: files
                .map(|(index, file)| (place(format!("input{index}.o")), file.as_path()))
                .collect(),
            output: (place("output".to_owned()), output),
        }
    }

    fn all(&self) -> impl Iterator<Item = &(OsString, &'a Path)> {
        self.files.iter().chain([&self.output])
    }

    /// The argument with what stands for its file.
    fn hide(&self, arg: &OsStr) -> OsString {
        let place = self.all().find(|(_, file)| file.as_os_str() == arg);
        place.map_or_else(|| arg.to_owned(), |(place, _)| place.clone())
    }

    fn fill(&self, arg: &str) -> OsString {
        let place = self.all().find(|(place, _)| place == arg);
        place.map_or_else(|| arg.into(), |(_, file)| file.into())
    }
}

fn key(driver: &Command, places: &Places<'_>) -> Option<u64> {
    let mut hasher = std::hash::DefaultHasher::new();
    let program = Path::new(driver.get_program());
    let found = if program.components().count() > 1 {
        program.to_owned()
    } else {
        let path = std::env::var_os("PATH")?;
        std::env::split_paths(&path)
            .map(|directory| directory.join(program))
            .find(|file| file.is_file())?
    };
    (&found, modified(&found)?).hash(&mut hasher);
    for arg in driver.get_args() {
        places.hide(arg).hash(&mut hasher);
    }
    for &name in ENVIRONMENT {
        let set = driver.get_envs().find(|(set, _)| *set == name);
        let value = match set {
            Some((_, value)) => value.map(OsStr::to_owned),
            None => std::env::var_os(name),
        };
        value.hash(&mut hasher);
    }
    // `xcode-select` picks the tools behind `/usr/bin/cc`.
    std::fs::read_link("/var/db/xcode_select_link")
        .ok()
        .hash(&mut hasher);
    Some(hasher.finish())
}

fn modified(path: &Path) -> Option<SystemTime> {
    std::fs::metadata(path).ok()?.modified().ok()
}

/// Has the driver print what it would run.
fn ask(driver: &Command, places: &Places<'_>) -> Option<Vec<String>> {
    let directory = Path::new(&places.output.0).parent()?;
    std::fs::create_dir_all(directory).ok()?;
    for (place, _) in &places.files {
        // It checks that its inputs exist.
        let new = std::fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(place);
        new.ok()?;
    }
    let mut command = Command::new(driver.get_program());
    command.arg("-###");
    command.args(driver.get_args().map(|arg| places.hide(arg)));
    for (name, value) in driver.get_envs() {
        match value {
            Some(value) => command.env(name, value),
            None => command.env_remove(name),
        };
    }
    let output = command.output().ok()?;
    if !output.status.success() {
        return None;
    }
    let text = String::from_utf8(output.stderr).ok()?;
    // Only the commands are indented and quoted. There has to be one: the linker.
    let mut commands = text.lines().filter(|line| line.starts_with(" \""));
    let (command, others) = (split(commands.next()?)?, commands.next());
    let complete = places
        .all()
        .all(|(place, _)| command.iter().filter(|arg| *place == ***arg).count() == 1);
    (others.is_none() && complete && Path::new(&command[0]).is_absolute()).then_some(command)
}

/// Splits a line of quoted arguments, in which `\` stands before `"`, `\` and `$`.
fn split(line: &str) -> Option<Vec<String>> {
    let mut args = Vec::new();
    let mut chars = line.chars();
    loop {
        match chars.next() {
            None => return Some(args),
            Some(' ') => {}
            Some('"') => {
                let mut arg = String::new();
                loop {
                    match chars.next()? {
                        '"' => break,
                        '\\' => arg.push(chars.next()?),
                        c => arg.push(c),
                    }
                }
                args.push(arg);
            }
            Some(_) => return None,
        }
    }
}

/// A recipe has the header, when the linker was last modified, and the command.
fn read(recipe: &Path) -> Option<Vec<String>> {
    let text = std::fs::read_to_string(recipe).ok()?;
    let mut lines = text.lines();
    let same = lines.next()? == HEADER;
    let stamp = lines.next()?;
    let command: Vec<String> = lines.map(str::to_owned).collect();
    let linker = Path::new(command.first()?);
    (same && stamp == format!("{:?}", modified(linker)?)).then_some(command)
}

fn write(recipe: &Path, command: &[String]) -> Option<()> {
    if command.iter().any(|arg| arg.contains(['\n', '\r'])) {
        return None;
    }
    let stamp = modified(Path::new(command.first()?))?;
    let text = format!("{HEADER}\n{stamp:?}\n{}\n", command.join("\n"));
    let unfinished = recipe.with_extension(std::process::id().to_string());
    std::fs::write(&unfinished, text).ok()?;
    std::fs::rename(&unfinished, recipe).ok()?;
    remove_old(recipe.parent()?);
    Some(())
}

/// Recipes are for the arguments of one program, which may be gone.
fn remove_old(directory: &Path) {
    for entry in std::fs::read_dir(directory).into_iter().flatten().flatten() {
        let age = entry.metadata().and_then(|file| file.modified());
        let age = age.ok().and_then(|time| time.elapsed().ok());
        if age.is_some_and(|age| age.as_secs() > 30 * 24 * 60 * 60) {
            let _ = std::fs::remove_file(entry.path());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::split;

    #[test]
    fn quoted_arguments_are_split() {
        let args = split(r#" "/usr/bin/ld" "-L/with space" "a\"b\\c\$d" """#);
        assert_eq!(
            args.unwrap(),
            ["/usr/bin/ld", "-L/with space", "a\"b\\c$d", ""]
        );
        assert!(split(r#" "open"#).is_none());
        assert!(split(" ld -o").is_none());
    }
}
