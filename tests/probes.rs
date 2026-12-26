//! What build scripts ask of a compiler to find out what it can do.
use std::io::Write;
use std::process::{Command, Output, Stdio};

fn compile(compiler: &str, arguments: &[&str], source: &str) -> Output {
    let mut child = Command::new(compiler)
        .args(arguments)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    input.write_all(source.as_bytes()).unwrap();
    drop(input);
    child.wait_with_output().unwrap()
}

#[test]
fn source_comes_from_standard_input() {
    let root = std::env::temp_dir().join(format!("urc-probes-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let directory = root.to_str().unwrap();
    let program = root.join("program");
    let source = "fn main(){println!(\"{} {}\",file!(),module_path!())}";
    let mut said = Vec::new();
    for compiler in [env!("CARGO_BIN_EXE_urc"), "rustc"] {
        // As `autocfg` does it.
        for (source, works) in [
            ("extern crate std as probe;", true),
            (
                "pub trait Probe: ::std::iter::FusedIterator + Sized {}",
                true,
            ),
            ("extern crate nonexistent as probe;", false),
            ("pub type Probe = ::std::nothing::Nothing;", false),
        ] {
            for emit in ["--emit=llvm-ir", "--emit=dep-info,metadata"] {
                let name = ["--crate-name", "probe0", "--crate-type=lib"];
                let place = ["--out-dir", directory, emit, "-"];
                let output = compile(compiler, &[&name[..], &place].concat(), source);
                let errors = String::from_utf8_lossy(&output.stderr);
                assert_eq!(
                    output.status.success(),
                    works,
                    "{compiler}: {source}: {errors}"
                );
                assert!(works || errors.contains("--> <anon>:1:"), "{errors}");
            }
        }
        let arguments = ["--edition=2021", "-", "-o", program.to_str().unwrap()];
        let output = compile(compiler, &arguments, source);
        assert!(output.status.success(), "{output:?}");
        said.push(Command::new(&program).output().unwrap().stdout);
    }
    assert_eq!(said[0], b"<anon> rust_out\n");
    assert_eq!(said[0], said[1]);
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn the_version_is_that_of_the_toolchain() {
    let ask = |compiler: &str| {
        let output = Command::new(compiler).arg("-vV").output().unwrap();
        String::from_utf8(output.stdout).unwrap()
    };
    let (own, rustc) = (ask(env!("CARGO_BIN_EXE_urc")), ask("rustc"));
    let field = |text: &str, name: &str| {
        let line = text.lines().find(|line| line.starts_with(name));
        line.map(str::to_owned)
            .unwrap_or_else(|| panic!("no {name} in {text}"))
    };
    for name in [
        "binary: ",
        "commit-hash: ",
        "commit-date: ",
        "host: ",
        "release: ",
    ] {
        assert_eq!(field(&own, name), field(&rustc, name));
    }
    assert!(
        own.lines()
            .next()
            .unwrap()
            .starts_with(rustc.lines().next().unwrap())
    );
}

/// Unstable library items take a feature, and features a nightly toolchain.
#[test]
fn unstable_library_items_take_a_feature() {
    let root = std::env::temp_dir().join(format!("urc-unstable-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let arguments = [
        "--edition=2021",
        "--crate-type=lib",
        "--emit=metadata",
        "--out-dir",
        root.to_str().unwrap(),
        "-",
    ];
    // Each with the codes of its errors.
    let programs = [
        ("use std::intrinsics::size_of;", "E0658"),
        ("use std::simd::*;", "E0658"),
        ("pub type Probe = core::sync::atomic::AtomicU128;", "E0658"),
        (
            "pub fn probe() { let _ = std::mem::variant_count::<Option<u8>>(); }",
            "E0658",
        ),
        (
            "pub fn probe() { let _ = 5i32.carrying_add(1, false); }",
            "E0658",
        ),
        (
            "pub fn probe() { let _ = i32::carrying_add(5, 1, false); }",
            "E0658",
        ),
        ("#![feature(portable_simd)] use std::simd::*;", "E0554"),
        // The library's macros and derives may use what others may not.
        (
            "#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
             pub struct Probe { a: u8, b: String }
             pub fn probe() { println!(\"{:?}\", vec![Probe::default()]); assert!(true); }
             thread_local!(static PROBE: u8 = const { 1 });",
            "",
        ),
    ];
    let stable = String::from_utf8(Command::new("rustc").arg("-vV").output().unwrap().stdout);
    let stable = !(stable.unwrap().lines())
        .any(|line| line.starts_with("release: ") && line[9..].contains('-'));
    for compiler in [env!("CARGO_BIN_EXE_urc"), "rustc"] {
        for (source, code) in programs {
            if code == "E0554" && !stable {
                continue;
            }
            let output = compile(compiler, &arguments, source);
            let errors = String::from_utf8_lossy(&output.stderr);
            assert_eq!(
                output.status.success(),
                code.is_empty(),
                "{compiler}: {source}: {errors}"
            );
            assert!(errors.contains(code), "{compiler}: {source}: {errors}");
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}

/// Attributes that aren't the compiler's own are resolved like other macros, whatever they
/// were imported as, and are an error if there is no such macro.
#[test]
fn attributes_are_resolved_like_other_macros() {
    let root = std::env::temp_dir().join(format!("urc-attributes-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let tests = root.join("tests");
    let source = "use core::prelude::v1::test as maybe;
        #[maybe] fn a() {}
        #[test] fn b() {}
        mod m { pub use core::prelude::v1::test as other; }
        #[m::other] #[should_panic] fn c() { panic!() }
        #[rustfmt::skip] #[clippy::msrv = \"1.80\"] fn d() {}
        fn main() { d() }";
    for compiler in [env!("CARGO_BIN_EXE_urc"), "rustc"] {
        let arguments = [
            "--edition=2021",
            "--test",
            "-o",
            tests.to_str().unwrap(),
            "-",
        ];
        let output = compile(compiler, &arguments, source);
        let errors = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{compiler}: {errors}");
        let output = Command::new(&tests).output().unwrap();
        let output = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.contains("3 passed; 0 failed"),
            "{compiler}: {output}"
        );

        let out = root.to_str().unwrap();
        let arguments = ["--edition=2021", "--crate-type=lib", "--out-dir", out, "-"];
        for name in ["nope", "serde"] {
            let source = format!("#[derive(Clone)] #[{name}] pub struct Probe;");
            let output = compile(compiler, &arguments, &source);
            let errors = String::from_utf8_lossy(&output.stderr);
            assert!(!output.status.success(), "{compiler}: {name}");
            let expected = format!("cannot find attribute `{name}` in this scope");
            assert!(errors.contains(&expected), "{compiler}: {errors}");
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}

/// Whether a future is `Send` depends on what it keeps over its `.await`s, not on all it uses.
#[test]
fn futures_are_send_by_what_they_keep() {
    let root = std::env::temp_dir().join(format!("urc-futures-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let prelude = "#![allow(unused)]
        use std::{cell::Cell, future::Future, pin::Pin, rc::Rc, sync::Mutex};
        fn send<T: Send>(_: T) {}
        fn sync<T: Sync>(_: T) {}
        async fn tick() {}
        async fn take<T>(_: T) {}
        async fn keep<T>(make: impl Fn() -> T) { let value = make(); tick().await; }
        async fn inner() { let r = Rc::new(1); tick().await; }
        async fn outer() { inner().await }
        ";
    let (accepted, refused) = (true, false);
    let programs = [
        (
            accepted,
            "send(async { let r = Rc::new(1); drop(r); tick().await; });",
        ),
        (
            accepted,
            "send(async { { let r = Rc::new(1); } tick().await; });",
        ),
        (
            accepted,
            "send(async { let n = *Rc::new(5); take(n).await; });",
        ),
        (
            accepted,
            "send(async { let c = Cell::new(1); tick().await; c.set(2); });",
        ),
        (accepted, "send(keep(|| 1));"),
        (
            accepted,
            "fn count(n: u32) -> Pin<Box<dyn Future<Output = ()> + Send>> {
                 Box::pin(async move { if n > 0 { count(n - 1).await } })
             }",
        ),
        (
            refused,
            "send(async { let r = Rc::new(1); tick().await; });",
        ),
        (
            refused,
            "send(async { let r = Rc::new(1); r.clone(); drop(r); tick().await; });",
        ),
        (refused, "send(async { take(*Rc::new(5)).await; });"),
        (
            refused,
            "sync(async { let c = Cell::new(1); tick().await; c.set(2); });",
        ),
        (
            refused,
            "send(async { let m = Mutex::new(1); let guard = m.lock(); tick().await; });",
        ),
        (refused, "send(keep(|| Rc::new(1)));"),
        (refused, "send(outer());"),
        (
            refused,
            "let _: Pin<Box<dyn Future<Output = ()> + Send>> = Box::pin(inner());",
        ),
    ];
    let out = root.to_str().unwrap();
    let arguments = ["--edition=2024", "--emit=metadata", "--out-dir", out, "-"];
    for compiler in [env!("CARGO_BIN_EXE_urc"), "rustc"] {
        for (accepts, body) in programs {
            let source = format!("{prelude} fn main() {{ {body} }}");
            let output = compile(compiler, &arguments, &source);
            let errors = String::from_utf8_lossy(&output.stderr);
            assert_eq!(
                output.status.success(),
                accepts,
                "{compiler}: {body}: {errors}"
            );
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}

/// What build scripts and generated code ask of the driver: metadata on the standard output,
/// a crate of the sysroot by name only, and modules next to an included file.
#[test]
fn output_sysroot_crates_and_included_modules() {
    let root = std::env::temp_dir().join(format!("urc-driver-{}", std::process::id()));
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::create_dir_all(root.join("data/parts")).unwrap();
    let write = |name: &str, text: &str| std::fs::write(root.join(name), text).unwrap();
    write(
        "src/main.rs",
        // With the line ends of another system, which strings don't keep.
        "include!(\"../data/all.rs\");\r\nfn main() {\r\n    assert_eq!(part::X + next::Y, 3);\r\n    \
         assert_eq!((\"a\r\nb\", r\"\r\n\", b\"\r\n\"), (\"a\\nb\", \"\\n\", b\"\\n\"));\r\n}",
    );
    write(
        "data/all.rs",
        "#[path = \"parts/one.data\"] mod part; mod next;",
    );
    write("data/parts/one.data", "pub const X: u8 = 1;");
    write("data/next.rs", "pub const Y: u8 = 2;");
    write(
        "macros.rs",
        "use ::proc_macro::*; #[proc_macro] pub fn m(t: TokenStream) -> TokenStream { t }",
    );
    write("empty.rs", "pub fn f() {}");
    write(
        "typed.rs",
        "//! Docs [x]\n#![allow(unused)] /* a */ #![crate_type = \"lib\"]\n#![crate_name = \"named\"]\npub fn f() -> u8 { 3 }",
    );
    write(
        "user.rs",
        "extern crate named; fn main() { assert_eq!(named::f(), 3) }",
    );
    for compiler in [env!("CARGO_BIN_EXE_urc"), "rustc"] {
        let run = |arguments: &[&str]| {
            let mut command = Command::new(compiler);
            command.current_dir(&root).arg("--edition=2021");
            let output = command.args(arguments).output().unwrap();
            let errors = String::from_utf8_lossy(&output.stderr);
            assert!(
                output.status.success(),
                "{compiler}: {arguments:?}: {errors}"
            );
            output.stdout
        };
        run(&["src/main.rs", "-o", "main"]);
        assert!(Command::new(root.join("main")).status().unwrap().success());
        run(&[
            "macros.rs",
            "--crate-type=proc-macro",
            "--extern=proc_macro",
        ]);
        let metadata = run(&[
            "empty.rs",
            "--crate-type=rlib",
            "--emit=metadata",
            "-o",
            "-",
        ]);
        assert!(!metadata.is_empty(), "{compiler}");
        assert!(!root.join("-").exists(), "{compiler}");
        // The crate's type and name are in its source, and it's found by name in `-L`.
        let out = format!("--out-dir={}", if compiler == "rustc" { "r" } else { "u" });
        run(&["typed.rs", &out]);
        run(&["user.rs", "-L", &out["--out-dir=".len()..], "-o", "user"]);
        assert!(Command::new(root.join("user")).status().unwrap().success());
        let name = run(&["typed.rs", "--print=crate-name"]);
        assert_eq!(name, b"named\n", "{compiler}");
    }
    std::fs::remove_dir_all(root).unwrap();
}
