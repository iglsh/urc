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
fn lazy_initialization_contention_and_cleanup_match_rustc() {
    let directory = std::env::temp_dir().join(format!("urc-lazy-lock-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs/lazy_lock.rs");
    for (name, compiler) in [("rustc", "rustc"), ("urc", env!("CARGO_BIN_EXE_urc"))] {
        for opt in ["0", "2"] {
            let executable = directory.join(format!("{name}-O{opt}"));
            let output = support::output(
                Command::new(compiler)
                    .env("RUSTC_BOOTSTRAP", "1")
                    .args(["--edition=2024", "-Cpanic=abort"])
                    .arg(format!("-Copt-level={opt}"))
                    .arg(&source)
                    .arg("-o")
                    .arg(&executable),
                Duration::from_secs(60),
            )
            .unwrap();
            assert!(
                output.status.success(),
                "{name}, O{opt}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            let output =
                support::output(&mut Command::new(&executable), Duration::from_secs(15)).unwrap();
            assert!(
                output.status.success(),
                "{name}, O{opt}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(output.stdout, b"lazy lock ok\n");
            assert!(output.stderr.is_empty());
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn non_send_initializers_cannot_be_shared_between_threads() {
    let directory =
        std::env::temp_dir().join(format!("urc-lazy-lock-reject-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let source = directory.join("non_send.rs");
    std::fs::write(
        &source,
        r#"
use std::sync::LazyLock;
fn require_sync<T: Sync>(_: &T) {}
fn main() {
    let value = std::rc::Rc::new(42u32);
    let lazy = LazyLock::new(move || *value);
    require_sync(&lazy);
}
"#,
    )
    .unwrap();
    for compiler in ["rustc", env!("CARGO_BIN_EXE_urc")] {
        let output = support::output(
            Command::new(compiler)
                .env("RUSTC_BOOTSTRAP", "1")
                .args(["--edition=2024", "--emit=metadata"])
                .arg(&source)
                .arg("--out-dir")
                .arg(&directory),
            Duration::from_secs(30),
        )
        .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success(),
            "{compiler} accepted a non-Send initializer"
        );
        assert!(stderr.contains("E0277"), "{compiler}: {stderr}");
    }
    std::fs::remove_dir_all(directory).unwrap();
}
