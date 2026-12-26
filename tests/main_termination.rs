//! Entry status, aggregate return ABI and main-thread TLS match rustc.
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
fn main_reports_results_and_cleans_up_thread_locals() {
    let root = std::env::temp_dir().join(format!("urc-main-return-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let fixture = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs/main_termination.rs"),
    )
    .unwrap();
    let cleanup = "struct Guard;impl Drop for Guard{fn drop(&mut self){println!(\"main TLS dropped\");}}std::thread_local!{static KEY:Guard=Guard;}\n";
    let cases = [
        (
            "aggregate",
            fixture,
            vec!["37"],
            37,
            "main returned\nreport 37\nmain TLS dropped\n",
            "",
        ),
        (
            "result_error",
            format!(
                "{cleanup}fn main()->Result<(),&'static str>{{KEY.with(|_|());Err(\"expected failure\")}}"
            ),
            vec![],
            1,
            "main TLS dropped\n",
            "Error: \"expected failure\"\n",
        ),
        (
            "result_ok",
            format!(
                "{cleanup}fn main()->Result<std::process::ExitCode,&'static str>{{KEY.with(|_|());Ok(std::process::ExitCode::from(23))}}"
            ),
            vec![],
            23,
            "main TLS dropped\n",
            "",
        ),
        (
            "unit",
            format!("{cleanup}fn main(){{KEY.with(|_|());println!(\"main returned\");}}"),
            vec![],
            0,
            "main returned\nmain TLS dropped\n",
            "",
        ),
        (
            "never",
            "fn main()->!{std::process::exit(19)}".to_string(),
            vec![],
            19,
            "",
            "",
        ),
    ];
    for (name, source, args, status, stdout, stderr) in cases {
        let source_file = root.join(format!("{name}.rs"));
        std::fs::write(&source_file, source).unwrap();
        for compiler in ["rustc", env!("CARGO_BIN_EXE_urc")] {
            for opt in ["0", "2"] {
                let exe = root.join(format!("{name}-O{opt}"));
                let compile = support::output(
                    Command::new(compiler)
                        .env("RUSTC_BOOTSTRAP", "1")
                        .args(["--edition=2021", &format!("-Copt-level={opt}")])
                        .arg(&source_file)
                        .arg("-o")
                        .arg(&exe),
                    Duration::from_secs(60),
                )
                .unwrap();
                assert!(
                    compile.status.success(),
                    "{compiler}, {name}, O{opt}: {}",
                    String::from_utf8_lossy(&compile.stderr)
                );
                let output =
                    support::output(Command::new(exe).args(&args), Duration::from_secs(20))
                        .unwrap();
                assert_eq!(
                    output.status.code(),
                    Some(status),
                    "{compiler}, {name}, O{opt}: {}",
                    String::from_utf8_lossy(&output.stderr)
                );
                assert_eq!(
                    output.stdout,
                    stdout.as_bytes(),
                    "{compiler}, {name}, O{opt}"
                );
                assert_eq!(
                    output.stderr,
                    stderr.as_bytes(),
                    "{compiler}, {name}, O{opt}"
                );
            }
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn invalid_main_signatures_do_not_emit_objects() {
    let root = std::env::temp_dir().join(format!("urc-main-invalid-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    for (index, source) in [
        "fn main(value:u32){let _=value;}",
        "unsafe fn main(){}",
        "extern \"C\" fn main(){}",
        "fn main<T>(){}",
        "fn main()->u32{42}",
    ]
    .iter()
    .enumerate()
    {
        let source_file = root.join(format!("invalid_{index}.rs"));
        std::fs::write(&source_file, source).unwrap();
        for (number, compiler) in ["rustc", env!("CARGO_BIN_EXE_urc")].iter().enumerate() {
            let object = root.join(format!("invalid_{index}_{number}.o"));
            let output = support::output(
                Command::new(compiler)
                    .env("RUSTC_BOOTSTRAP", "1")
                    .args(["--edition=2021", "--emit=obj"])
                    .arg(&source_file)
                    .arg("-o")
                    .arg(&object),
                Duration::from_secs(60),
            )
            .unwrap();
            assert!(!output.status.success(), "{compiler} accepted {source}");
            assert!(
                !object.exists(),
                "{compiler} emitted an object for {source}"
            );
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}
