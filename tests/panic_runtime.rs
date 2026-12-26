//! Exercise abort-mode panic hooks in subprocesses with bounded deadlines.
#![cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(
        target_os = "macos",
        any(target_arch = "aarch64", target_arch = "x86_64")
    )
))]
mod support;

use std::os::unix::process::ExitStatusExt;
use std::process::Command;
use std::time::Duration;

#[test]
fn aborting_hooks_match_rustc() {
    let dir = std::env::temp_dir().join(format!("urc-panic-hooks-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("hook.rs");
    std::fs::write(
        &source,
        r#"
struct Payload(u32);

impl Drop for Payload {
    fn drop(&mut self) {
        eprintln!("unexpected payload destructor");
    }
}

fn main() {
    let mode = std::env::args().nth(1).unwrap();
    assert!(!std::thread::panicking());
    std::panic::set_hook(Box::new(|_| eprintln!("retired hook")));
    drop(std::panic::take_hook());
    let recursive = mode == "recursive";
    let mutating = mode == "mutating";
    let worker = mode == "worker";
    std::panic::set_hook(Box::new(move |info| {
        assert!(std::thread::panicking());
        let location = info.location().unwrap();
        assert!(location.file().ends_with("hook.rs"));
        assert!(location.line() > 0 && location.column() > 0);
        if recursive {
            eprintln!("entering recursive hook");
            panic!("nested panic");
        }
        if mutating {
            eprintln!("attempting to replace the running hook");
            drop(std::panic::take_hook());
        }
        if worker {
            assert!(std::thread::spawn(|| !std::thread::panicking()).join().unwrap());
        }
        if let Some(message) = info.payload().downcast_ref::<&str>() {
            assert_eq!(info.payload_as_str(), Some(*message));
            eprintln!("literal: {message}");
        } else if let Some(message) = info.payload().downcast_ref::<String>() {
            assert_eq!(info.payload_as_str(), Some(message.as_str()));
            eprintln!("formatted: {message}");
        } else {
            assert_eq!(info.payload_as_str(), None);
            eprintln!("typed: {}", info.payload().downcast_ref::<Payload>().unwrap().0);
        }
    }));
    match mode.as_str() {
        "literal" | "recursive" | "mutating" => panic!("panic literal"),
        "worker" => {
            std::thread::spawn(|| {
                assert!(!std::thread::panicking());
                let value = std::hint::black_box(42);
                panic!("worker value {value}");
            }).join().unwrap();
        }
        "bounds" => {
            let index = std::hint::black_box(5);
            let _ = std::hint::black_box([1, 2])[index];
        }
        "typed" => std::panic::panic_any(Payload(37)),
        "typed-string" => std::panic::panic_any(String::from("owned")),
        "resume" => std::panic::resume_unwind(Box::new(Payload(40))),
        "default" => {
            drop(std::panic::take_hook());
            panic!("restored default");
        }
        _ => unreachable!(),
    }
}
"#,
    )
    .unwrap();

    for (name, compiler) in [("rustc", "rustc"), ("urc", env!("CARGO_BIN_EXE_urc"))] {
        for edition in ["2021", "2024"] {
            for opt in ["0", "2"] {
                let exe = dir.join(format!("{name}-{edition}-{opt}"));
                let built = support::output(
                    Command::new(compiler)
                        .env("RUSTC_BOOTSTRAP", "1")
                        .args([
                            &format!("--edition={edition}"),
                            &format!("-Copt-level={opt}"),
                            "-Cpanic=abort",
                        ])
                        .arg(&source)
                        .arg("-o")
                        .arg(&exe),
                    Duration::from_secs(60),
                )
                .unwrap();
                assert!(
                    built.status.success(),
                    "{name}: {}",
                    String::from_utf8_lossy(&built.stderr)
                );
                for (case, expected, exact) in [
                    ("literal", "literal: panic literal\n", true),
                    ("worker", "formatted: worker value 42\n", true),
                    (
                        "bounds",
                        "formatted: index out of bounds: the len is 2 but the index is 5\n",
                        true,
                    ),
                    ("typed", "typed: 37\n", true),
                    ("typed-string", "formatted: owned\n", true),
                    ("resume", "", true),
                    ("recursive", "entering recursive hook\n", false),
                    (
                        "mutating",
                        "attempting to replace the running hook\n",
                        false,
                    ),
                    ("default", "restored default", false),
                ] {
                    let result =
                        support::output(Command::new(&exe).arg(case), Duration::from_secs(10))
                            .unwrap();
                    let stderr = String::from_utf8_lossy(&result.stderr);
                    assert_eq!(result.status.signal(), Some(6), "{name} {case}: {stderr}");
                    assert!(result.stdout.is_empty(), "{name} {case}");
                    assert!(!stderr.contains("retired hook"), "{name} {case}: {stderr}");
                    if exact {
                        assert_eq!(stderr, expected, "{name} {case}");
                    } else {
                        assert_eq!(
                            stderr.matches(expected).count(),
                            1,
                            "{name} {case}: {stderr}"
                        );
                    }
                }
            }
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}
