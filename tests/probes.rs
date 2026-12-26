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
