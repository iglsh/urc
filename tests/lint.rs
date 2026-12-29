//! The linter, by what it finds in the fixtures of `urc-lint` and in the examples that its
//! rules are explained with.

mod support;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

type Findings = BTreeSet<(usize, String)>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Folder {
        let path = std::env::temp_dir().join(format!("urc-lint-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&path).unwrap();
        Folder(path)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.join(name);
        std::fs::write(&path, text).unwrap();
        path
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

struct Run {
    findings: Findings,
    stderr: String,
    success: bool,
}

/// What `urc --urc-lint` says about a file: lints without `clippy::`, by line.
fn lint(source: &Path, folder: &Folder, flags: &[String]) -> Run {
    let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
    command.arg(source).args([
        "--urc-lint",
        "--error-format=json",
        "--emit=metadata",
        "--crate-name=fixture",
    ]);
    command.arg("--out-dir").arg(&folder.0).args(flags);
    command.env("CLIPPY_CONF_DIR", &folder.0);
    let output = support::output(&mut command, Duration::from_secs(60)).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    let mut findings = Findings::new();
    for line in stderr.lines().filter(|line| line.starts_with('{')) {
        let message: serde_json::Value = serde_json::from_str(line).unwrap();
        let Some(code) = message["code"]["code"].as_str() else {
            continue;
        };
        let spans = message["spans"].as_array().unwrap();
        if let Some(span) = spans.iter().find(|span| span["is_primary"] == true) {
            let line = span["line_start"].as_u64().unwrap() as usize;
            findings.insert((line, code.trim_start_matches("clippy::").to_owned()));
        }
    }
    Run {
        findings,
        stderr,
        success: output.status.success(),
    }
}

fn flags(flags: &[&str]) -> Vec<String> {
    flags.iter().map(|flag| (*flag).to_owned()).collect()
}

fn is_rustc(lint: &str) -> bool {
    urc::lint::LintId::all().any(|id| id.full_name() == lint)
}

/// `code //~ lint other_lint`, with a `v` or `^` for each line that it's before or after.
fn marks(text: &str) -> Findings {
    let mut marks = Findings::new();
    for (index, line) in text.lines().enumerate() {
        let Some((_, mark)) = line.split_once("//~") else {
            continue;
        };
        let (place, lints) = mark.split_once(' ').unwrap();
        let line = match place.starts_with('^') {
            true => index + 1 - place.len(),
            false => index + 1 + place.len(),
        };
        marks.extend(lints.split_whitespace().map(|lint| (line, lint.to_owned())));
    }
    marks
}

/// Every lint that a fixture marks is on in all of it, so lines without a mark say that a rule
/// stays silent there.
#[test]
fn fixtures() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("crates/urc-lint/tests/fixtures");
    let mut wrong = String::new();
    for entry in std::fs::read_dir(fixtures).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_stem().unwrap().to_str().unwrap().to_owned();
        let expected = marks(&std::fs::read_to_string(&path).unwrap());
        let lints: BTreeSet<&String> = expected.iter().map(|(_, lint)| lint).collect();
        let edition = name.strip_prefix("edition_").unwrap_or("2021");
        let mut arguments = flags(&[
            "-Aclippy::all",
            "--cap-lints=warn",
            &format!("--edition={edition}"),
        ]);
        arguments.extend((name == "tests").then(|| "--test".to_owned()));
        for lint in &lints {
            arguments.extend(is_rustc(lint).then(|| format!("-W{lint}")));
            arguments.push(format!("-Wclippy::{lint}"));
        }
        let run = lint(&path, &Folder::new(&name), &arguments);
        assert!(run.success, "{name}: {}", run.stderr);
        let found: Findings = run
            .findings
            .into_iter()
            .filter(|(_, lint)| lints.contains(lint))
            .collect();
        for (line, lint) in expected.difference(&found) {
            wrong += &format!("{name}.rs:{line}: missed {lint}\n");
        }
        for (line, lint) in found.difference(&expected) {
            wrong += &format!("{name}.rs:{line}: false {lint}\n");
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

/// The first two pieces of code after "Example": what's wrong with it, and how it should be.
fn examples(explanation: &str) -> Vec<String> {
    let text = explanation
        .split_once("### Example")
        .map_or("", |(_, text)| text);
    let mut pieces = Vec::new();
    for (index, part) in text.split("```").enumerate() {
        let (language, code) = part.split_once('\n').unwrap_or_default();
        if index % 2 == 0
            || !language.trim_start_matches("rust").is_empty()
            || language == "" && code.is_empty()
        {
            continue;
        }
        let lines = code
            .lines()
            .map(|line| match line.trim_start().strip_prefix('#') {
                Some(hidden) if hidden.is_empty() || hidden.starts_with(' ') => hidden,
                _ => line,
            });
        let code = lines.collect::<Vec<_>>().join("\n");
        pieces.push(if code.contains("fn main") {
            code
        } else {
            format!("fn main() {{\n{code}\n}}")
        });
    }
    pieces.truncate(2);
    pieces
}

/// Of what the lints are explained with, many a piece doesn't compile on its own. `examples.txt`
/// has the lints for which the first one does, and must be found.
#[test]
fn explanations() {
    let list = Path::new(env!("CARGO_MANIFEST_DIR")).join("crates/urc-lint/tests/examples.txt");
    let folder = Folder::new("explanations");
    let supported = urc::lint::LintId::all().filter(|id| id.lint().supported);
    let lints: Vec<String> = supported.map(urc::lint::LintId::full_name).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let (found, wrong) = (
        std::sync::Mutex::new(BTreeSet::new()),
        std::sync::Mutex::new(Vec::new()),
    );
    std::thread::scope(|scope| {
        for _ in 0..2 {
            scope.spawn(|| {
                while let Some(name) =
                    lints.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                {
                    let Some(explanation) = urc::lint::explain(name) else {
                        continue;
                    };
                    let short = name.trim_start_matches("clippy::");
                    for (index, code) in examples(explanation).iter().enumerate() {
                        let source = folder.write(&format!("{short}_{index}.rs"), code);
                        let run = lint(
                            &source,
                            &folder,
                            &flags(&[
                                "-Aclippy::all",
                                "--edition=2021",
                                "--cap-lints=warn",
                                "-W",
                                name,
                            ]),
                        );
                        assert!(!run.stderr.contains("panicked"), "{name}: {}", run.stderr);
                        match (index, run.findings.iter().any(|(_, lint)| lint == short)) {
                            (0, true) => _ = found.lock().unwrap().insert(name.as_str()),
                            (1, true) => wrong.lock().unwrap().push(name.as_str()),
                            _ => {}
                        }
                    }
                }
            });
        }
    });
    let (found, mut wrong) = (found.into_inner().unwrap(), wrong.into_inner().unwrap());
    wrong.sort_unstable();
    // Their second example is about another case, or in the text of another item.
    let expected = [
        "cast_slice_different_sizes",
        "doc_markdown",
        "unnecessary_filter_map",
        "unnecessary_find_map",
    ];
    assert_eq!(wrong, expected.map(|name| format!("clippy::{name}")));
    let found = found
        .into_iter()
        .map(|name| format!("{name}\n"))
        .collect::<String>();
    if std::env::var_os("URC_BLESS").is_some() {
        std::fs::write(&list, &found).unwrap();
    }
    assert_eq!(
        found,
        std::fs::read_to_string(&list).unwrap(),
        "URC_BLESS=1 writes what's found to the list"
    );
}

/// A crate with one line that `clippy::len_zero` and `unused_variables` have something to say about.
fn levels(attributes: &str, arguments: &[&str]) -> (Vec<String>, bool) {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let folder = Folder::new(&format!(
        "levels-{}",
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    let source = folder.write(
        "levels.rs",
        &format!(
            "{attributes}\npub fn f(v: &[u8]) {{ let x = v.len() == 0; }}\nfn main() {{ f(&[]) }}\n"
        ),
    );
    let run = lint(&source, &folder, &flags(arguments));
    (
        run.findings.into_iter().map(|(_, lint)| lint).collect(),
        run.success,
    )
}

#[test]
fn levels_come_from_flags_groups_and_attributes() {
    let both = flags(&["len_zero", "unused_variables"]);
    assert_eq!(levels("", &[]), (both.clone(), true));
    assert_eq!(
        levels("#[allow(clippy::len_zero)]", &[]),
        (flags(&["unused_variables"]), true)
    );
    assert_eq!(
        levels("#[allow(clippy::style, unused)]", &[]),
        (vec![], true)
    );
    assert_eq!(
        levels("#[expect(clippy::len_zero, unused_variables)]", &[]),
        (vec![], true)
    );
    assert_eq!(
        levels("", &["-Aclippy::all"]),
        (flags(&["unused_variables"]), true)
    );
    assert_eq!(
        levels("", &["-Aclippy::all", "-Wclippy::len_zero"]),
        (both.clone(), true)
    );
    assert_eq!(levels("", &["-Dwarnings"]), (both.clone(), false));
    assert_eq!(
        levels("#[warn(clippy::len_zero)]", &["-Dclippy::len_zero"]),
        (both.clone(), true)
    );
    assert_eq!(
        levels("", &["-Dwarnings", "--cap-lints=warn"]),
        (both, true)
    );
    assert_eq!(
        levels("", &["-Dwarnings", "--cap-lints=allow"]),
        (vec![], true)
    );
    assert!(!levels("#[allow(clippy::len_zero)]", &["-Fclippy::len_zero"]).1);
}

#[test]
fn clippy_toml_is_read() {
    let folder = Folder::new("conf");
    let source = folder.write(
        "conf.rs",
        "pub fn f(_: u8, _: u8, _: u8) {}\nfn main() {}\n",
    );
    assert!(lint(&source, &folder, &[]).findings.is_empty());
    folder.write("clippy.toml", "too-many-arguments-threshold = 2\n");
    let found = lint(&source, &folder, &[]).findings;
    assert_eq!(
        found,
        Findings::from([(1, "too_many_arguments".to_owned())])
    );
}

#[test]
fn lints_run_only_when_asked_for() {
    let folder = Folder::new("plain");
    let source = folder.write("plain.rs", "fn main() { let x = [1].len() == 0; }\n");
    let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
    command
        .arg(&source)
        .args(["--emit=metadata", "--out-dir"])
        .arg(&folder.0);
    let output = support::output(&mut command, Duration::from_secs(60)).unwrap();
    assert!(output.status.success());
    assert_eq!(String::from_utf8(output.stderr).unwrap(), "");
}
