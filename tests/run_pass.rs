//! Compiles each program in `tests/run-pass` with urc, runs it, and compares its output
//! with the `.stdout` file next to it (recorded from rustc by `tests/bless.sh`).

use std::path::Path;
use std::process::Command;
use std::time::Duration;
mod support;

#[test]
fn run_pass_debug() {
    run_pass("0");
}

#[test]
fn run_pass_release() {
    run_pass("2");
}

fn run_pass(opt_level: &str) {
    if !cfg!(any(
        all(target_os = "linux", target_arch = "x86_64"),
        all(
            target_os = "macos",
            any(target_arch = "aarch64", target_arch = "x86_64")
        )
    )) {
        eprintln!("skipping run_pass on a host without native code generation");
        return;
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/run-pass");
    let out_dir = std::env::temp_dir().join(format!(
        "urc-run-pass-{}-O{opt_level}",
        std::process::id()
    ));
    std::fs::create_dir_all(&out_dir).unwrap();
    let urc = env!("CARGO_BIN_EXE_urc");
    let mut entries: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "rs"))
        .collect();
    entries.sort();
    let mut failures = Vec::new();
    for src in &entries {
        let name = src.file_stem().unwrap().to_string_lossy().to_string();
        let expected = match std::fs::read_to_string(src.with_extension("stdout")) {
            Ok(e) => e,
            Err(_) => {
                failures.push(format!("{name}: no .stdout (run tests/bless.sh)"));
                continue;
            }
        };
        let exe = out_dir.join(&name);
        let c = support::output(
            Command::new(urc)
                .args(["--edition", "2021", "-C", "overflow-checks=off"])
                .arg(format!("-Copt-level={opt_level}"))
                .arg(src)
                .arg("-o")
                .arg(&exe),
            Duration::from_secs(120),
        )
        .unwrap();
        if !c.status.success() {
            failures.push(format!(
                "{name}: compile failed:\n{}",
                String::from_utf8_lossy(&c.stderr)
            ));
            continue;
        }
        let r = support::output(&mut Command::new(&exe), Duration::from_secs(15)).unwrap();
        let got = String::from_utf8_lossy(&r.stdout);
        let expected_stderr =
            std::fs::read_to_string(src.with_extension("stderr")).unwrap_or_default();
        if !r.status.success() || got != expected || r.stderr != expected_stderr.as_bytes() {
            failures.push(format!(
                "{name}: status {}\n--- expected\n{expected}--- got\n{got}\n{}",
                r.status,
                String::from_utf8_lossy(&r.stderr)
            ));
        }
    }
    let _ = std::fs::remove_dir_all(&out_dir);
    assert!(
        failures.is_empty(),
        "{} of {} failed:\n\n{}",
        failures.len(),
        entries.len(),
        failures.join("\n\n")
    );
}
