//! Native pre-exec behavior must match rustc and preserve spawn failures.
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
fn callbacks_run_in_child_and_report_errors_without_leaking_descriptors() {
    let root = std::env::temp_dir().join(format!("urc-pre-exec-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs/pre_exec.rs");
    for compiler in ["rustc", env!("CARGO_BIN_EXE_urc")] {
        for opt in ["0", "2"] {
            let exe = root.join("pre-exec");
            let compile = support::output(
                Command::new(compiler)
                    .env("RUSTC_BOOTSTRAP", "1")
                    .args(["--edition=2021", &format!("-Copt-level={opt}")])
                    .arg(&source)
                    .arg("-o")
                    .arg(&exe),
                Duration::from_secs(60),
            )
            .unwrap();
            assert!(
                compile.status.success(),
                "{compiler}: {}",
                String::from_utf8_lossy(&compile.stderr)
            );
            let run = support::output(&mut Command::new(&exe), Duration::from_secs(20)).unwrap();
            assert!(
                run.status.success(),
                "{compiler}, O{opt}: {}",
                String::from_utf8_lossy(&run.stderr)
            );
            assert_eq!(run.stdout, b"pre-exec ok\n");
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}
