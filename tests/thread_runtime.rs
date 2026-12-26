//! Differential executable coverage for the bundled thread runtime. All child
//! processes have deadlines, including waits that would hang on a lost token.
#![cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(
        target_os = "macos",
        any(target_arch = "aarch64", target_arch = "x86_64")
    )
))]
mod support;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

#[test]
fn named_thread_parking_and_builder_options_match_rustc() {
    let directory = std::env::temp_dir().join(format!("urc-thread-runtime-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/run-pass/thread_parking.rs");
    for (name, compiler) in [("rustc", "rustc"), ("urc", env!("CARGO_BIN_EXE_urc"))] {
        for edition in ["2021", "2024"] {
            for opt in ["0", "2"] {
                let executable = directory.join(format!("{name}-{edition}-O{opt}"));
                let output = support::output(
                    Command::new(compiler)
                        .env("RUSTC_BOOTSTRAP", "1")
                        .arg(format!("--edition={edition}"))
                        .arg(format!("-Copt-level={opt}"))
                        .args(["-Cpanic=abort", "-Coverflow-checks=off"])
                        .arg(&source)
                        .arg("-o")
                        .arg(&executable),
                    Duration::from_secs(60),
                )
                .unwrap();
                assert!(
                    output.status.success(),
                    "{name}, edition={edition}, O{opt}: {}",
                    String::from_utf8_lossy(&output.stderr)
                );
                let output =
                    support::output(&mut Command::new(&executable), Duration::from_secs(20))
                        .unwrap();
                assert!(
                    output.status.success(),
                    "{name}, edition={edition}, O{opt}: {}",
                    String::from_utf8_lossy(&output.stderr)
                );
                assert_eq!(output.stdout, b"thread parking ok\n");
                assert!(output.stderr.is_empty());
                let output = support::output(
                    Command::new(&executable).arg("null-name"),
                    Duration::from_secs(10),
                )
                .unwrap();
                assert!(
                    !output.status.success(),
                    "{name} accepted an interior null in a thread name"
                );
                assert!(output.stdout.is_empty());
                assert!(!output.stderr.is_empty());
            }
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}
