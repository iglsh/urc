//! Enum payload ownership must agree with rustc at normal scope exits, returns,
//! failed guards and boxed cleanup, under both supported editions and profiles.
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
fn partial_enum_cleanup_matches_rustc() {
    let directory = std::env::temp_dir().join(format!("urc-enum-cleanup-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let source = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/run-pass/enum_partial_cleanup.rs");
    for (name, compiler) in [("rustc", "rustc"), ("urc", env!("CARGO_BIN_EXE_urc"))] {
        for edition in ["2021", "2024"] {
            for opt in ["0", "2"] {
                let executable = directory.join(format!("{name}-{edition}-{opt}"));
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
                    "{name} {edition} O{opt}: {}",
                    String::from_utf8_lossy(&output.stderr)
                );
                let output =
                    support::output(&mut Command::new(&executable), Duration::from_secs(20))
                        .unwrap();
                assert!(
                    output.status.success(),
                    "{name} {edition} O{opt}: {}",
                    String::from_utf8_lossy(&output.stderr)
                );
                assert_eq!(output.stdout, b"enum partial cleanup ok\n");
                assert!(output.stderr.is_empty());
            }
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}
