//! Compile installed Rust sources as roots, rather than only loading their
//! interfaces as dependencies. A deadline turns query deadlocks into failures.
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

fn run_bounded(command: &mut Command, log: &Path) -> (ExitStatus, String) {
    let file = std::fs::File::create(log).unwrap();
    let mut child = command
        .stdout(Stdio::from(file.try_clone().unwrap()))
        .stderr(Stdio::from(file))
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(60);
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!(
                "compiler hung: {command:?}\n{}",
                std::fs::read_to_string(log).unwrap()
            );
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    (status, std::fs::read_to_string(log).unwrap())
}

fn check_source(name: &str, source: &Path, sysroot: &Path, threads: usize) {
    let out = std::env::temp_dir().join(format!(
        "urc-sysroot-source-{}-{name}-{threads}",
        std::process::id()
    ));
    std::fs::create_dir_all(&out).unwrap();
    let log = out.join("compile.log");
    let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
    command.env("RUSTC_BOOTSTRAP", "1");
    command
        .args([
            "--edition=2024",
            "--crate-type=lib",
            "--emit=metadata",
            // The bundled library has implementations only a standard library may have.
            "--cap-lints=allow",
            "--crate-name",
            name,
        ])
        .arg("--sysroot")
        .arg(sysroot)
        .arg("--out-dir")
        .arg(&out)
        .env("RAYON_NUM_THREADS", threads.to_string())
        .arg(source);
    let (status, diagnostics) = run_bounded(&mut command, &log);
    assert!(
        status.success(),
        "{name} with {threads} workers: {diagnostics}"
    );
    assert!(out.join(format!("lib{name}.rmeta")).is_file());
    std::fs::remove_dir_all(out).unwrap();
}

#[test]
fn inaccessible_loaded_crates_do_not_keep_import_resolution_running() {
    let root = std::env::temp_dir().join(format!("urc-import-progress-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(root.join("available.rs"), "pub fn value()->u32 {42}").unwrap();
    std::fs::write(
        root.join("producer.rs"),
        "use available; pub fn value()->u32 {0}",
    )
    .unwrap();
    std::fs::write(
        root.join("libproducer.rmeta"),
        format!(
            "URC_META\nsource={}\nedition=2021\n",
            root.join("producer.rs").display()
        ),
    )
    .unwrap();
    std::fs::write(
        root.join("consumer.rs"),
        "pub fn value()->u32 {available::value()}",
    )
    .unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
    command.env("RUSTC_BOOTSTRAP", "1");
    command.current_dir(&root).args([
        "--edition=2021",
        "--crate-type=lib",
        "--emit=metadata",
        "--extern",
        "available=available.rs",
        "--extern",
        "producer=libproducer.rmeta",
        "consumer.rs",
    ]);
    let (status, diagnostic) = run_bounded(&mut command, &root.join("compile.log"));
    assert!(
        !status.success(),
        "an undeclared dependency import was accepted"
    );
    assert!(
        diagnostic.contains("unresolved import `available`"),
        "{diagnostic}"
    );
    std::fs::remove_dir_all(root).unwrap();
}

fn rust_sources() -> Option<(PathBuf, PathBuf)> {
    let output = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .unwrap();
    assert!(output.status.success());
    let sysroot = PathBuf::from(String::from_utf8(output.stdout).unwrap().trim());
    let library = sysroot.join("lib/rustlib/src/rust/library");
    if !library.join("core/src/lib.rs").is_file() {
        eprintln!("skipping installed sysroot source checks: rust-src is absent");
        return None;
    }
    Some((sysroot, library))
}

#[test]
fn installed_core_keeps_its_own_language_items() {
    let Some((sysroot, library)) = rust_sources() else {
        return;
    };
    check_source("core", &library.join("core/src/lib.rs"), &sysroot, 4);
}

#[test]
fn installed_core_ignores_metadata_for_a_crate_with_a_shared_prefix() {
    let Some((sysroot, _)) = rust_sources() else {
        return;
    };
    let root = std::env::temp_dir().join(format!("urc-sysroot-prefix-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(
        root.join("libcore_foundation-123.rmeta"),
        "URC_META\ncrate-name=core_foundation\nedition=2018\n",
    )
    .unwrap();
    std::fs::write(
        root.join("consumer.rs"),
        "#![no_std]\npub fn nonzero() -> Option<core::num::NonZeroI8> { core::num::NonZeroI8::new(1) }",
    )
    .unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
    command.env("RUSTC_BOOTSTRAP", "1");
    command
        .current_dir(&root)
        .args(["--edition=2024", "--crate-type=lib", "--emit=metadata"])
        .arg("--sysroot")
        .arg(sysroot)
        .args(["-L", "dependency=.", "consumer.rs"]);
    let (status, diagnostics) = run_bounded(&mut command, &root.join("compile.log"));
    assert!(status.success(), "{diagnostics}");
    assert!(root.join("libconsumer.rmeta").is_file());
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
#[cfg(unix)]
fn default_sysroot_uses_active_rustc_with_multiple_toolchains() {
    let Some((sysroot, _)) = rust_sources() else {
        return;
    };
    let root = std::env::temp_dir().join(format!("urc-active-sysroot-{}", std::process::id()));
    let other_core = root.join(
        ".rustup/toolchains/1.98.1-x86_64-unknown-linux-gnu/lib/rustlib/src/rust/library/core/src",
    );
    std::fs::create_dir_all(&other_core).unwrap();
    std::fs::write(
        other_core.join("lib.rs"),
        "compile_error!(\"wrong toolchain\");",
    )
    .unwrap();
    std::fs::write(
        root.join("consumer.rs"),
        "#![no_std]\npub fn nonzero() -> Option<core::num::NonZeroI8> { core::num::NonZeroI8::new(1) }",
    )
    .unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
    command.env("RUSTC_BOOTSTRAP", "1");
    command
        .current_dir(&root)
        .env("HOME", &root)
        .env("PATH", sysroot.join("bin"))
        .args([
            "--edition=2024",
            "--crate-type=lib",
            "--emit=metadata",
            "consumer.rs",
        ]);
    let (status, diagnostics) = run_bounded(&mut command, &root.join("compile.log"));
    assert!(status.success(), "{diagnostics}");
    assert!(root.join("libconsumer.rmeta").is_file());
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(
        target_os = "macos",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )
))]
fn std_interface_uses_its_declared_core_without_loading_a_second_copy() {
    let Some((sysroot, library)) = rust_sources() else {
        return;
    };
    let root = std::env::temp_dir().join(format!("urc-std-core-identity-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(
        root.join("libcore.rmeta"),
        format!(
            "URC_META\nsource={}\nedition=2024\n",
            library.join("core/src/lib.rs").display()
        ),
    )
    .unwrap();
    std::fs::write(
        root.join("std.rs"),
        r#"#![no_std]
pub use core::*;
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! { unsafe { abort() } }
unsafe extern "C" { fn abort() -> !; }
"#,
    )
    .unwrap();
    std::fs::write(
        root.join("libstd.rmeta"),
        format!(
            "URC_META\nsource={}\nedition=2021\nextern=core={}\n",
            root.join("std.rs").display(),
            root.join("libcore.rmeta").display()
        ),
    )
    .unwrap();
    std::fs::write(
        root.join("main.rs"),
        r#"
#![feature(ptr_metadata)]
fn main() {
    let values = [10u32, 20, 30];
    let slice: &[u32] = &values;
    assert!(std::ptr::metadata(slice) == 3);
    assert!(slice.len() == 3);
}
"#,
    )
    .unwrap();
    let executable = root.join("main");
    let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
    command.env("RUSTC_BOOTSTRAP", "1");
    command
        .arg("--sysroot")
        .arg(sysroot)
        .args(["--edition=2021", "--extern"])
        .arg(format!("std={}", root.join("libstd.rmeta").display()))
        .arg(root.join("main.rs"))
        .arg("-o")
        .arg(&executable);
    let (status, diagnostics) = run_bounded(&mut command, &root.join("compile.log"));
    assert!(status.success(), "{diagnostics}");
    let (status, diagnostics) = run_bounded(&mut Command::new(executable), &root.join("run.log"));
    assert!(status.success(), "{diagnostics}");
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn installed_alloc_const_bounds_do_not_deadlock() {
    let Some((sysroot, library)) = rust_sources() else {
        return;
    };
    for threads in [1, 4] {
        check_source(
            "alloc",
            &library.join("alloc/src/lib.rs"),
            &sysroot,
            threads,
        );
    }
}

#[test]
#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(
        target_os = "macos",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )
))]
fn prepared_sysroot_discovers_std_and_preserves_renamed_core_identity() {
    let Some((sysroot, library)) = rust_sources() else {
        return;
    };
    let root = std::env::temp_dir().join(format!("urc-prepared-sysroot-{}", std::process::id()));
    let prepared = root.join("prepared");
    let interfaces = prepared
        .join("lib/rustlib")
        .join(urc_span::target::Target::host().triple)
        .join("lib");
    std::fs::create_dir_all(&interfaces).unwrap();
    let compiler = env!("CARGO_BIN_EXE_urc");
    let mut core = Command::new(compiler);
    core.env("RUSTC_BOOTSTRAP", "1");
    core.args([
        "--crate-name=core",
        "--crate-type=lib",
        "--edition=2024",
        "--emit=metadata",
    ])
    .arg("--sysroot")
    .arg(&sysroot)
    .arg("--out-dir")
    .arg(&interfaces)
    .arg(library.join("core/src/lib.rs"));
    let (status, diagnostic) = run_bounded(&mut core, &root.join("core.log"));
    assert!(status.success(), "{diagnostic}");
    let source = root.join("std.rs");
    std::fs::write(
        &source,
        r#"#![no_std]
extern crate rustc_std_workspace_core as upstream;
pub use upstream::*;
#[panic_handler]
fn panic(_: &upstream::panic::PanicInfo<'_>) -> ! { unsafe { abort() } }
unsafe extern "C" { fn abort() -> !; }
"#,
    )
    .unwrap();
    let mut std = Command::new(compiler);
    std.env("RUSTC_BOOTSTRAP", "1");
    std.args([
        "--crate-name=std",
        "--crate-type=lib",
        "--edition=2024",
        "--emit=metadata",
    ])
    .arg("--sysroot")
    .arg(&sysroot)
    .arg("--out-dir")
    .arg(&interfaces)
    .arg("--extern")
    .arg(format!(
        "rustc_std_workspace_core={}",
        interfaces.join("libcore.rmeta").display()
    ))
    .arg(source);
    let (status, diagnostic) = run_bounded(&mut std, &root.join("std.log"));
    assert!(status.success(), "{diagnostic}");
    let source = root.join("main.rs");
    std::fs::write(
        &source,
        r#"fn main() {
    let values = [10, 20, 30];
    let slice: &[i32] = &values;
    assert!(slice.len() == 3);
    assert!(std::mem::size_of_val(slice) == 12);
}"#,
    )
    .unwrap();
    let executable = root.join("program");
    let mut main = Command::new(compiler);
    main.env("RUSTC_BOOTSTRAP", "1");
    main.arg("--sysroot")
        .arg(prepared)
        .arg("--edition=2021")
        .arg(source)
        .arg("-o")
        .arg(&executable);
    let (status, diagnostic) = run_bounded(&mut main, &root.join("main.log"));
    assert!(status.success(), "{diagnostic}");
    let (status, diagnostic) = run_bounded(&mut Command::new(executable), &root.join("run.log"));
    assert!(status.success(), "{diagnostic}");
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn bundled_std_compiles_as_a_root() {
    let Some((sysroot, _)) = rust_sources() else {
        return;
    };
    check_source(
        "std",
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("library/std/src/lib.rs"),
        &sysroot,
        4,
    );
}
