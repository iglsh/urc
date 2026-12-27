//! Compiles each program in `tests/run-pass` with urc, runs it, and compares its output
//! with the `.stdout` file next to it (recorded from rustc by `tests/bless.sh`). A first
//! line `// edition: 2018` picks another edition than 2021.

use std::path::Path;
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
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
    let out_dir =
        std::env::temp_dir().join(format!("urc-run-pass-{}-O{opt_level}", std::process::id()));
    std::fs::create_dir_all(&out_dir).unwrap();
    let urc = env!("CARGO_BIN_EXE_urc");
    let mut entries: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "rs"))
        .collect();
    entries.sort();
    // Each program compiles and runs on its own; the compiler is itself parallel,
    // so use half of the cores.
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get().div_ceil(2));
    let next = AtomicUsize::new(0);
    let failures = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                while let Some(src) = entries.get(next.fetch_add(1, Ordering::Relaxed)) {
                    if let Err(failure) = check(urc, src, &out_dir, opt_level) {
                        failures.lock().unwrap().push(failure);
                    }
                }
            });
        }
    });
    let mut failures = failures.into_inner().unwrap();
    failures.sort();
    let _ = std::fs::remove_dir_all(&out_dir);
    assert!(
        failures.is_empty(),
        "{} of {} failed:\n\n{}",
        failures.len(),
        entries.len(),
        failures.join("\n\n")
    );
}

fn check(urc: &str, src: &Path, out_dir: &Path, opt_level: &str) -> Result<(), String> {
    let name = src.file_stem().unwrap().to_string_lossy().to_string();
    let expected = std::fs::read_to_string(src.with_extension("stdout"))
        .map_err(|_| format!("{name}: no .stdout (run tests/bless.sh)"))?;
    let source = std::fs::read_to_string(src).unwrap();
    let first_line = source.lines().next().unwrap_or_default();
    let edition = first_line.strip_prefix("// edition: ").unwrap_or("2021");
    let exe = out_dir.join(&name);
    let c = support::output(
        Command::new(urc)
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--edition", edition, "-C", "overflow-checks=off"])
            .arg(format!("-Copt-level={opt_level}"))
            .arg(src)
            .arg("-o")
            .arg(&exe),
        Duration::from_secs(120),
    )
    .map_err(|error| format!("{name}: {error}"))?;
    if !c.status.success() {
        return Err(format!(
            "{name}: compile failed, {}:\n{}",
            c.status,
            String::from_utf8_lossy(&c.stderr)
        ));
    }
    let r = support::output(&mut Command::new(&exe), Duration::from_secs(15))
        .map_err(|error| format!("{name}: {error}"))?;
    let got = String::from_utf8_lossy(&r.stdout);
    let expected_stderr = std::fs::read_to_string(src.with_extension("stderr")).unwrap_or_default();
    if !r.status.success() || got != expected || r.stderr != expected_stderr.as_bytes() {
        return Err(format!(
            "{name}: status {}\n--- expected\n{expected}--- got\n{got}\n{}",
            r.status,
            String::from_utf8_lossy(&r.stderr)
        ));
    }
    Ok(())
}
