//! Native startup supplies real arguments and preserves non-UTF-8 OS strings.
#![cfg(unix)]
use std::os::unix::ffi::OsStringExt;
use std::process::Command;

#[test]
fn process_arguments_are_exact_double_ended_and_lazily_unicode() {
    let root = std::env::temp_dir().join(format!("urc-arguments-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let input = root.join("input.rs");
    let exe = root.join("arguments");
    std::fs::write(
        &input,
        r#"
        fn main() {
            let mut os=std::env::args_os();
            assert_eq!(os.len(),4);
            assert!(os.next().unwrap().to_str().unwrap().ends_with("arguments"));
            assert_eq!(os.next_back().unwrap().as_encoded_bytes(), &[255,122]);
            assert_eq!(os.next().unwrap().to_str().unwrap(),"hello there");
            assert_eq!(os.next().unwrap().to_str().unwrap(),"--version");
            assert_eq!(os.len(),0);
            assert!(os.next().is_none());
            let mut unicode=std::env::args();
            assert_eq!(unicode.len(),4);
            assert!(unicode.next().unwrap().ends_with("arguments"));
            assert_eq!(unicode.next().unwrap(),"hello there");
            assert_eq!(unicode.next().unwrap(),"--version");
            // Do not consume the non-Unicode fourth argument through args().
            println!("arguments ok");
        }
    "#,
    )
    .unwrap();
    for opt in ["0", "2"] {
        let output = Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--edition=2021", "-C", &format!("opt-level={opt}")])
            .arg(&input)
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let output = Command::new(&exe)
            .args(["hello there", "--version"])
            .arg(std::ffi::OsString::from_vec(vec![255, 122]))
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"arguments ok\n");
    }
    std::fs::remove_dir_all(root).unwrap();
}
