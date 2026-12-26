//! Compare actual terminal, pipe, and file descriptors with rustc's std.
#![cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(
        target_os = "macos",
        any(target_arch = "aarch64", target_arch = "x86_64")
    )
))]
mod support;
#[path = "support/terminal.rs"]
mod terminal;

use std::fs::File;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::Duration;

#[test]
fn terminal_detection_matches_rustc_for_each_descriptor() {
    let root = std::env::temp_dir().join(format!("urc-terminal-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs/terminal.rs");
    let pty = terminal::Pty::open().unwrap();
    for compiler in ["rustc", env!("CARGO_BIN_EXE_urc")] {
        for opt in ["0", "2"] {
            let exe = root.join("terminal");
            let compiled = support::output(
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
                compiled.status.success(),
                "{compiler}: {}",
                String::from_utf8_lossy(&compiled.stderr)
            );
            for mask in 0..8 {
                let report = root.join("report");
                let mut command = Command::new(&exe);
                command
                    .arg(&report)
                    .arg(&pty.path)
                    .env("TERM", "xterm-256color");
                command.stdin(if mask & 1 != 0 {
                    Stdio::from(pty.slave.try_clone().unwrap())
                } else {
                    Stdio::null()
                });
                command.stdout(if mask & 2 != 0 {
                    Stdio::from(pty.slave.try_clone().unwrap())
                } else {
                    Stdio::from(File::create(root.join("stdout")).unwrap())
                });
                command.stderr(if mask & 4 != 0 {
                    Stdio::from(pty.slave.try_clone().unwrap())
                } else {
                    Stdio::from(File::create(root.join("stderr")).unwrap())
                });
                let status = terminal::status(&mut command, Duration::from_secs(10)).unwrap();
                assert!(
                    status.success(),
                    "{compiler}, O{opt}, mask {mask}: {status}"
                );
                let bits: String = (0..3)
                    .map(|bit| if mask & (1 << bit) != 0 { '1' } else { '0' })
                    .collect();
                let expected = format!(
                    "{}11100{}",
                    bits.repeat(4),
                    if mask & 2 != 0 { '1' } else { '0' }
                );
                assert_eq!(
                    std::fs::read_to_string(&report).unwrap(),
                    expected,
                    "{compiler}, O{opt}, mask {mask}"
                );
            }
            // A pipe must remain non-terminal even when TERM names a color terminal.
            let report = root.join("pipe-report");
            let mut piped = Command::new(&exe);
            piped
                .arg(&report)
                .arg(&pty.path)
                .env("TERM", "xterm-256color")
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            assert!(
                terminal::status(&mut piped, Duration::from_secs(10))
                    .unwrap()
                    .success()
            );
            assert_eq!(
                std::fs::read_to_string(report).unwrap(),
                "000000000000111000"
            );
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}
