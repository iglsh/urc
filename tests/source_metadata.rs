use std::process::Command;

#[test]
fn equivalent_cfg_sets_produce_identical_interfaces_and_archives() {
    let root = std::env::temp_dir().join(format!("urc-stable-metadata-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = root.join("input.rs");
    std::fs::write(&source, "pub fn value()->u32 {42}\n").unwrap();
    let compile = |cfgs: &[&str], provisional: bool| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_urc"));
        cmd.env("RUSTC_BOOTSTRAP", "1");
        cmd.args([
            "--crate-type=lib",
            "--crate-name=stable",
            "--emit=metadata,link",
            "--out-dir",
        ])
        .arg(&root)
        .arg(&source);
        for cfg in cfgs {
            cmd.args(["--cfg", cfg]);
        }
        if provisional {
            cmd.env("URC_PIPELINED_INTERFACE", "1")
                .args(["--error-format=json", "--json=artifacts"]);
        }
        let output = cmd.output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        (
            std::fs::read(root.join("libstable.rmeta")).unwrap(),
            std::fs::read(root.join("libstable.rlib")).unwrap(),
        )
    };
    let first = compile(&["alpha", "beta", "gamma"], false);
    assert!(String::from_utf8_lossy(&first.0).contains("\ncrate-name=stable\n"));
    assert_eq!(first, compile(&["gamma", "beta", "alpha"], false));
    assert_eq!(first, compile(&["beta", "alpha", "gamma"], true));
    assert_ne!(first, compile(&["alpha", "beta"], false));
    std::fs::remove_dir_all(root).unwrap();
}

/// A crate that depends on another reads that one's source again, without the variables
/// its build script set.
#[test]
fn interfaces_keep_the_environment_their_source_reads() {
    let root = std::env::temp_dir().join(format!("urc-env-metadata-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(root.join("table.in"), "pub const VALUE: u32 = 42;\n").unwrap();
    std::fs::write(
        root.join("table.rs"),
        "include!(env!(\"TABLE_PATH\"));\npub fn unset() -> bool { option_env!(\"TABLE_UNSET\").is_none() }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("app.rs"),
        "fn main() { assert_eq!(table::VALUE, 42); assert!(table::unset()); }\n",
    )
    .unwrap();
    let run = |cmd: &mut Command| {
        let output = cmd.output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    };
    run(Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .args(["--crate-type=lib", "--crate-name=table", "--out-dir"])
        .arg(&root)
        .arg(root.join("table.rs"))
        .env("TABLE_PATH", root.join("table.in")));
    run(Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .arg(root.join("app.rs"))
        .arg("--extern")
        .arg(format!("table={}", root.join("libtable.rlib").display()))
        .arg("-o")
        .arg(root.join("app"))
        .env_remove("TABLE_PATH"));
    run(&mut Command::new(root.join("app")));
    std::fs::remove_dir_all(root).unwrap();
}

/// Another build of a crate, or the `libc` std has for itself, doesn't stand in for a missing one.
#[test]
fn a_missing_artifact_is_an_error() {
    let root = std::env::temp_dir().join(format!("urc-missing-crate-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let write = |name: &str, content: &str| std::fs::write(root.join(name), content).unwrap();
    write("libc.rs", "pub fn value() -> u32 { 1 }\n");
    write("middle.rs", "pub fn value() -> u32 { libc::value() }\n");
    write("app.rs", "fn main() { middle::value(); }\n");
    let urc = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .current_dir(&root)
            .args(["-L", "."])
            .args(args)
            .output()
            .unwrap();
        (
            output.status.success(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    };
    let lib = "--crate-type=lib";
    for extra in ["-Cextra-filename=-1", "-Cextra-filename=-2"] {
        let (built, errors) = urc(&[lib, "libc.rs", extra]);
        assert!(built, "{errors}");
    }
    let (built, errors) = urc(&[lib, "middle.rs", "--extern", "libc=liblibc-1.rlib"]);
    assert!(built, "{errors}");
    let app = ["app.rs", "--extern", "middle=libmiddle.rlib"];
    let (built, errors) = urc(&app);
    assert!(built, "{errors}");

    std::fs::remove_file(root.join("liblibc-1.rlib")).unwrap();
    std::fs::remove_file(root.join("liblibc-1.rmeta")).unwrap();
    let (built, errors) = urc(&app);
    assert!(!built);
    assert!(
        errors.contains("can't find crate for `libc` which `middle` depends on"),
        "{errors}"
    );
    let (built, errors) = urc(&["app.rs", "--extern", "middle=libmiddle-0.rlib"]);
    assert!(!built);
    assert!(errors.contains("can't find crate for `middle`"), "{errors}");
    std::fs::remove_dir_all(root).unwrap();
}
