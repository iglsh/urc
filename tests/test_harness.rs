//! Native libtest-compatible entry points and truthful failure reporting.
#![cfg(unix)]
use std::path::Path;
use std::process::{Command, Output};
fn run(exe: &Path, args: &[&str]) -> Output {
    Command::new(exe).args(args).output().unwrap()
}
fn compile(source: &Path, exe: &Path, opt: &str, extra: &[&str]) {
    let out = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .args([
            "--test",
            "--edition=2021",
            "-C",
            &format!("opt-level={opt}"),
        ])
        .args(extra)
        .arg(source)
        .arg("-o")
        .arg(exe)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
#[test]
fn native_tests_filter_list_ignore_panic_and_crash_in_both_modes() {
    let root = std::env::temp_dir().join(format!("urc-tests-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = root.join("input.rs");
    let exe = root.join("tests");
    std::fs::write(
        &source,
        r#"
        fn main(){panic!("binary main must not run");}
        #[cfg(test)] mod tests {
            #[test] fn pass(){println!("CAPTURE_TOKEN");assert_eq!(2+2,4);}
            #[core::prelude::v1::test] fn pass_result()->Result<(), &'static str>{Ok(())}
            #[test] #[should_panic(expected="needle")] fn expected(){panic!("needle message");}
            #[test] #[ignore="slow"] fn r#type(){}
            mod private { #[test] fn nested(){assert!(true);} }
            #[test] fn bad_assert(){assert_eq!(1,2);}
            #[test] #[should_panic(expected="needle")] fn wrong_message(){panic!("different");}
            #[test] #[ignore] fn crash(){std::process::abort();}
            #[test] fn error_result()->Result<(), &'static str>{Err("failure result")}
            #[test] #[should_panic] fn did_not_panic(){}
        }
    "#,
    )
    .unwrap();
    for opt in ["0", "2"] {
        compile(&source, &exe, opt, &[]);
        let listed = run(&exe, &["--list", "--format", "terse"]);
        assert!(listed.status.success());
        let list = String::from_utf8_lossy(&listed.stdout);
        assert_eq!(
            list.lines().filter(|line| line.ends_with(": test")).count(),
            10,
            "{list}"
        );
        assert!(list.contains("tests::private::nested: test"));
        assert!(list.contains("tests::r#type: test"));
        let output = run(&exe, &["tests::pass", "--exact", "--test-threads", "1"]);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let text = String::from_utf8_lossy(&output.stdout);
        assert!(text.contains("1 passed; 0 failed"), "{text}");
        assert!(!text.contains("CAPTURE_TOKEN"));
        let output = run(&exe, &["tests::pass", "--exact", "--nocapture"]);
        assert!(output.status.success());
        assert!(String::from_utf8_lossy(&output.stdout).contains("CAPTURE_TOKEN"));
        let output = run(&exe, &["--ignored", "type"]);
        assert!(output.status.success());
        assert!(String::from_utf8_lossy(&output.stdout).contains("1 passed; 0 failed; 0 ignored"));
        let output = run(&exe, &[]);
        assert_eq!(output.status.code(), Some(101));
        let text = String::from_utf8_lossy(&output.stdout);
        assert!(text.contains("4 passed; 4 failed; 2 ignored"), "{text}");
        assert!(
            text.contains("test tests::expected - should panic ... ok"),
            "{text}"
        );
        assert!(!run(&exe, &["--ignored", "crash"]).status.success());
        let output = run(&exe, &["--test-threads=0"]);
        assert_eq!(output.status.code(), Some(101));
    }
    std::fs::remove_dir_all(root).unwrap();
}
#[test]
fn dependency_tests_are_not_enabled_by_a_test_consumer() {
    let root = std::env::temp_dir().join(format!("urc-test-deps-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let library = root.join("dependency.rs");
    std::fs::write(
        &library,
        "pub fn value()->u32{42}\n#[test] fn excluded(){missing_in_dependency!();}\n",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .args([
            "--edition=2021",
            "--crate-type=lib",
            "--crate-name=dependency",
            "--emit=metadata,link",
            "--out-dir",
        ])
        .arg(&root)
        .arg(library)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let source = root.join("consumer.rs");
    std::fs::write(
        &source,
        "#![no_std]\n#[test] fn value(){assert_eq!(dependency::value(),42);}\n",
    )
    .unwrap();
    let exe = root.join("test-consumer");
    let external = format!("dependency={}", root.join("libdependency.rmeta").display());
    compile(&source, &exe, "0", &["--extern", &external]);
    let output = run(&exe, &[]);
    assert!(
        output.status.success(),
        "{} {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(String::from_utf8_lossy(&output.stdout).contains("1 passed; 0 failed"));
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn should_panic_matches_only_the_string_payload() {
    let root = std::env::temp_dir().join(format!("urc-panic-payload-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = root.join("marker.rs");
    let exe = root.join("tests");
    std::fs::write(
        &source,
        r#"
#[test]
#[should_panic(expected = "\x50\u{41}")]
fn marker_is_not_a_payload() { panic!("ordinary message"); }
#[test]
#[should_panic(expected = "marker.rs")]
fn location_is_not_a_payload() { panic!("ordinary message"); }
#[test]
#[should_panic(expected = "")]
fn opaque_is_not_a_string() { std::panic::panic_any(1u32); }
#[test]
#[should_panic(expected = "")]
fn empty_string_matches() { panic!(""); }
#[test]
#[should_panic]
fn opaque_still_panics() { std::panic::panic_any(1u32); }
"#,
    )
    .unwrap();
    for opt in ["0", "2"] {
        compile(&source, &exe, opt, &[]);
        let output = run(&exe, &[]);
        assert_eq!(output.status.code(), Some(101));
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(stdout.contains("2 passed; 3 failed"), "{stdout}");
        for name in [
            "marker_is_not_a_payload",
            "location_is_not_a_payload",
            "opaque_is_not_a_string",
        ] {
            assert!(
                stdout.contains(&format!("test {name} - should panic ... FAILED")),
                "{stdout}"
            );
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn native_hook_and_expected_panic_share_one_formatted_message() {
    let root = std::env::temp_dir().join(format!("urc-test-hook-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = root.join("hook.rs");
    let exe = root.join("hook");
    std::fs::write(
        &source,
        r#"
struct Message;
impl std::fmt::Display for Message {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        eprintln!("DISPLAY_CALLED");
        f.write_str("message from Display")
    }
}

#[test]
#[should_panic(expected = "message from Display")]
fn hook_and_harness() {
    std::panic::set_hook(Box::new(|info| {
        if let Some(message) = info.payload().downcast_ref::<String>() {
            eprintln!("HOOK_PAYLOAD: {message}");
        }
    }));
    panic!("{}", Message);
}

#[test]
#[should_panic(expected = "owned panic")]
fn owned_panic() {
    std::panic::panic_any(String::from("owned panic"));
}

#[test]
#[should_panic(expected = "resumed panic")]
fn resumed_panic() {
    std::panic::set_hook(Box::new(|_| eprintln!("UNEXPECTED_HOOK")));
    std::panic::resume_unwind(Box::new("resumed panic"));
}
"#,
    )
    .unwrap();
    compile(&source, &exe, "2", &[]);
    // Hooks are for the whole process.
    let output = run(&exe, &["--nocapture", "--test-threads=1"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{output:?}");
    assert!(!stderr.contains("UNEXPECTED_HOOK"), "{stderr}");
    assert!(String::from_utf8_lossy(&output.stdout).contains("3 passed; 0 failed"));
    assert_eq!(stderr.matches("DISPLAY_CALLED").count(), 1, "{stderr}");
    assert!(
        stderr.contains("HOOK_PAYLOAD: message from Display"),
        "{stderr}"
    );
    std::fs::remove_dir_all(root).unwrap();
}
