//! Exercise the demand queue and optimizer through actual native artifacts.
#![cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(
        target_os = "macos",
        any(target_arch = "aarch64", target_arch = "x86_64")
    )
))]
use std::path::PathBuf;
use std::process::{Command, Output};

struct Fixture(PathBuf);
impl Fixture {
    fn new(name: &str, program: &str, no_core: bool) -> Self {
        let dir = std::env::temp_dir().join(format!("hyprlift-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let core = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/ui/minicore.rs");
        let prefix = if no_core {
            format!(
                "#![feature(no_core,lang_items,auto_traits,rustc_attrs,unboxed_closures,intrinsics,decl_macro)]\n#![allow(internal_features,unused)]\n#![no_core]\n#![no_main]\n#[path={core:?}] mod minicore; use minicore::*;\n"
            )
        } else {
            String::new()
        };
        std::fs::write(dir.join("input.rs"), prefix + program).unwrap();
        Self(dir)
    }

    fn compile(&self, opt: &str, extra: &[&str], filename: &str) -> Output {
        Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args([
                "--edition=2021",
                "--crate-name=example",
                "--urc-time",
                "--out-dir",
            ])
            .arg(&self.0)
            .arg(format!("-Copt-level={opt}"))
            .args(extra)
            .arg(self.0.join("input.rs"))
            .arg("-o")
            .arg(self.0.join(filename))
            .output()
            .unwrap()
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
fn success(output: Output) -> Output {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

#[test]
fn static_callbacks_and_recursion_are_discovered_by_emission() {
    let f = Fixture::new(
        "requests",
        r#"
        fn recurse(n:u64)->u64 {if n==0 {42} else {recurse(n-1)}}
        static CALLBACK: fn(u64)->u64 = recurse;
        #[no_mangle] pub extern "C" fn main()->i32 {
            if CALLBACK(3)==42 {0} else {1}
        }
    "#,
        true,
    );
    for opt in ["0", "2"] {
        success(f.compile(opt, &[], "app"));
        success(Command::new(f.0.join("app")).output().unwrap());
    }
}

#[test]
fn removed_branches_do_not_instantiate_functions() {
    let f = Fixture::new(
        "dead-edge",
        r#"
        #[rustc_builtin_macro] macro asm($($tokens:tt)*) {}
        fn unavailable()->i32 {unsafe {asm!("nop", in("ffr") 1u64);} 7}
        #[no_mangle] pub extern "C" fn main()->i32 {
            let selected = false;
            if selected {unavailable()} else {0}
        }
    "#,
        true,
    );
    for opt in ["0", "2"] {
        success(f.compile(opt, &[], "app"));
        success(Command::new(f.0.join("app")).output().unwrap());
    }
}

#[test]
fn dead_branches_do_not_hide_invalid_inline_constants() {
    let f = Fixture::new(
        "const-check",
        r#"
        fn main() { if false { const { assert!(false); } } }
    "#,
        false,
    );
    for opt in ["0", "2"] {
        let output = f.compile(opt, &["--emit=obj"], "invalid.o");
        assert!(
            !output.status.success(),
            "invalid inline const was optimized away"
        );
        assert!(!String::from_utf8_lossy(&output.stderr).contains("panicked at"));
        assert!(!f.0.join("invalid.o").exists());
    }
}

#[test]
fn native_staticlib_links_into_a_c_executable() {
    let f = Fixture::new(
        "staticlib",
        r#"
        fn identity<T>(value:T)->T {value}
        #[no_mangle] pub extern "C" fn answer()->i32 {identity(42)}
    "#,
        true,
    );
    std::fs::write(
        f.0.join("caller.c"),
        "extern int answer(void); int main(void) {return answer()!=42;}\n",
    )
    .unwrap();
    for opt in ["0", "2"] {
        success(f.compile(opt, &["--crate-type=staticlib"], "libanswer.a"));
        let contents = std::fs::read(f.0.join("libanswer.a")).unwrap();
        assert!(contents.starts_with(b"!<arch>\n"));
        assert!(contents.windows(6).any(|bytes| bytes == b"code.o"));
        success(
            Command::new("cc")
                .arg(f.0.join("caller.c"))
                .arg(f.0.join("libanswer.a"))
                .arg("-o")
                .arg(f.0.join("caller"))
                .output()
                .unwrap(),
        );
        success(Command::new(f.0.join("caller")).output().unwrap());
    }
}

#[test]
fn invalid_optimization_levels_are_rejected() {
    let f = Fixture::new("flags", "fn main() {}", false);
    let output = f.compile("fastest", &[], "app");
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("invalid opt-level"));
}

#[test]
fn metadata_only_does_not_emit_an_unrequested_library_archive() {
    let f = Fixture::new(
        "metadata",
        "#[no_mangle] pub extern \"C\" fn answer()->i32 {42}",
        true,
    );
    success(f.compile(
        "2",
        &["--crate-type=lib", "--emit=metadata"],
        "custom.rmeta",
    ));
    assert!(f.0.join("custom.rmeta").is_file());
    assert!(!f.0.join("libexample.rlib").exists());
    assert!(!f.0.join("libexample.rmeta").exists());

    let explicit = format!("--emit=metadata={}", f.0.join("explicit.rmeta").display());
    success(f.compile("2", &["--crate-type=lib", &explicit], "unused"));
    assert!(f.0.join("explicit.rmeta").is_file());
    assert!(!f.0.join("unused").exists());
}

#[test]
fn dependency_files_go_where_they_are_asked_for() {
    let f = Fixture::new("dep-info", "fn main() {}", false);
    let explicit = f.0.join("explicit.d");
    let emit = format!("--emit=dep-info={},link", explicit.display());
    success(f.compile("0", &[&emit], "program"));
    assert!(explicit.is_file() && f.0.join("program").is_file());
    success(f.compile("0", &["--emit=dep-info,link"], "other"));
    assert!(f.0.join("other.d").is_file());
    success(f.compile("0", &["--emit=dep-info"], "only"));
    let only = std::fs::read_to_string(f.0.join("only")).unwrap();
    assert!(
        only.contains("example.rs") || only.contains(".rs:"),
        "{only}"
    );
}

#[test]
fn rust_dylibs_export_symbols_and_serve_rust_consumers() {
    let f = Fixture::new(
        "rust-dylib",
        "pub fn twice<T: Clone>(t: T) -> (T, T) { (t.clone(), t) }\n\
         #[unsafe(no_mangle)] pub extern \"C\" fn dylib_answer() -> u32 { 42 }",
        false,
    );
    let library = f.0.join(if cfg!(target_os = "macos") {
        "liban_example.dylib"
    } else {
        "liban_example.so"
    });
    let args = ["--crate-type=dylib", "--crate-name=an_example"];
    success(f.compile("0", &args, library.to_str().unwrap()));
    let user = f.0.join("user.rs");
    std::fs::write(
        &user,
        "fn main() { assert_eq!(an_example::twice(7), (7, 7)); \
         assert_eq!(an_example::dylib_answer(), 42); }",
    )
    .unwrap();
    let program = f.0.join("user");
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .arg("--extern")
        .arg(format!("an_example={}", library.display()))
        .arg(&user)
        .arg("-o")
        .arg(&program)
        .output()
        .unwrap();
    success(output);
    success(std::process::Command::new(&program).output().unwrap());
}
