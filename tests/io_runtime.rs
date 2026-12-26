//! Compare error ownership, platform error reporting and interrupted I/O with
//! rustc. Negative cases must fail before an object file can be published.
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
fn io_error_payloads_os_messages_and_streams_match_rustc() {
    let directory = std::env::temp_dir().join(format!("urc-io-runtime-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    for edition in ["2021", "2024"] {
        for opt in ["0", "2"] {
            for fixture in ["io_error_payloads", "io_retry"] {
                let source = Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join(format!("tests/run-pass/{fixture}.rs"));
                let mut expected_os = None;
                for (name, compiler) in [("rustc", "rustc"), ("urc", env!("CARGO_BIN_EXE_urc"))] {
                    let executable = directory.join(format!("{fixture}-{name}-{edition}-{opt}"));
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
                        "{name} {fixture} {edition} O{opt}: {}",
                        String::from_utf8_lossy(&output.stderr)
                    );
                    let output =
                        support::output(&mut Command::new(&executable), Duration::from_secs(20))
                            .unwrap();
                    assert!(
                        output.status.success(),
                        "{name} {fixture} {edition} O{opt}: {}",
                        String::from_utf8_lossy(&output.stderr)
                    );
                    assert_eq!(
                        output.stdout,
                        std::fs::read(source.with_extension("stdout")).unwrap()
                    );
                    assert!(output.stderr.is_empty());
                    if fixture == "io_error_payloads" {
                        let output = support::output(
                            Command::new(&executable).arg("os"),
                            Duration::from_secs(20),
                        )
                        .unwrap();
                        assert!(output.status.success());
                        assert!(output.stderr.is_empty());
                        if let Some(expected) = &expected_os {
                            assert_eq!(&output.stdout, expected, "OS errors {edition} O{opt}");
                        } else {
                            expected_os = Some(output.stdout);
                        }
                    } else {
                        let output = support::output(
                            Command::new(&executable).arg("bad-formatter"),
                            Duration::from_secs(10),
                        )
                        .unwrap();
                        assert!(
                            !output.status.success(),
                            "{name} swallowed a broken Display implementation"
                        );
                        assert!(output.stdout.is_empty());
                        assert!(
                            String::from_utf8_lossy(&output.stderr)
                                .contains("formatting trait implementation returned an error")
                        );
                    }
                }
            }
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}
#[test]
fn error_constructors_reject_invalid_and_non_send_payloads() {
    let directory = std::env::temp_dir().join(format!("urc-io-rejections-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let cases = [
        (
            "not_error",
            r#"fn main(){let _=std::io::Error::new(std::io::ErrorKind::Other,42);} "#,
        ),
        (
            "not_send",
            r#"#[derive(Debug)]struct Payload(std::rc::Rc<String>);impl std::fmt::Display for Payload{fn fmt(&self,f:&mut std::fmt::Formatter<'_>)->std::fmt::Result{f.write_str("payload")}}impl std::error::Error for Payload{}fn main(){let _=std::io::Error::other(Payload(std::rc::Rc::new(String::from("local"))));}"#,
        ),
    ];
    for (case, source) in cases {
        let input = directory.join(format!("{case}.rs"));
        std::fs::write(&input, source).unwrap();
        for (name, compiler) in [("rustc", "rustc"), ("urc", env!("CARGO_BIN_EXE_urc"))] {
            let object = directory.join(format!("{case}-{name}.o"));
            let output = support::output(
                Command::new(compiler)
                    .env("RUSTC_BOOTSTRAP", "1")
                    .args(["--edition=2021", "--emit=obj"])
                    .arg(&input)
                    .arg("-o")
                    .arg(&object),
                Duration::from_secs(60),
            )
            .unwrap();
            assert!(!output.status.success(), "{name} accepted {case}");
            assert!(!object.exists(), "{name} published an object for {case}");
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}
