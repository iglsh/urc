//! Compare replacement and reinitialization cleanup with rustc. Initialization
//! through ptr::write/MaybeUninit must remain distinct from ordinary assignment.
//! Coroutine frame writes likewise retain their generated initialization flags.
#![cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(
        target_os = "macos",
        any(target_arch = "aarch64", target_arch = "x86_64")
    )
))]
mod support;
use std::process::Command;
use std::time::Duration;
#[test]
fn replacement_cleanup_and_coroutine_initialization_match_rustc() {
    let directory =
        std::env::temp_dir().join(format!("urc-indirect-cleanup-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    for fixture in ["indirect_assignment_cleanup", "async_state"] {
        let source = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!("tests/run-pass/{fixture}.rs"));
        let expected = std::fs::read(source.with_extension("stdout")).unwrap();
        for (name, compiler) in [("rustc", "rustc"), ("urc", env!("CARGO_BIN_EXE_urc"))] {
            for edition in ["2021", "2024"] {
                for opt in ["0", "2"] {
                    let executable = directory.join(format!("{fixture}-{name}-{edition}-{opt}"));
                    let output = support::output(
                        Command::new(compiler)
                            .env("RUSTC_BOOTSTRAP", "1")
                            .arg(format!("--edition={edition}"))
                            .arg(format!("-Copt-level={opt}"))
                            .arg("-Coverflow-checks=off")
                            .arg(&source)
                            .arg("-o")
                            .arg(&executable),
                        Duration::from_secs(60),
                    )
                    .unwrap();
                    assert!(
                        output.status.success(),
                        "{fixture} {name} {edition} O{opt}: {}",
                        String::from_utf8_lossy(&output.stderr)
                    );
                    let output =
                        support::output(&mut Command::new(&executable), Duration::from_secs(20))
                            .unwrap();
                    assert!(
                        output.status.success(),
                        "{fixture} {name} {edition} O{opt}: {}",
                        String::from_utf8_lossy(&output.stderr)
                    );
                    assert_eq!(output.stdout, expected, "{fixture} {name} {edition} O{opt}");
                    assert!(output.stderr.is_empty());
                }
            }
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}
