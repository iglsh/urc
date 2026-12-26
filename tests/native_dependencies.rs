#![cfg(target_os = "macos")]
use std::process::Command;

fn ok(command: &mut Command) -> std::process::Output {
    let output = command.output().unwrap();
    assert!(
        output.status.success(),
        "{command:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

#[test]
fn native_archives_and_frameworks_survive_transitive_source_metadata() {
    let dir = std::env::temp_dir().join(format!("urc native dependencies {}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let peer = dir.join("peer.c");
    let base = dir.join("base.rs");
    let middle = dir.join("middle.rs");
    let main = dir.join("main.rs");
    std::fs::write(
        &peer,
        "int producer_9_native_add(int a,int b) {return a+b;}\n",
    )
    .unwrap();
    std::fs::write(
        &base,
        r#"
        #[cfg_attr(target_vendor="apple", link(name="CoreFoundation",kind="framework"))]
        unsafe extern "C" {}
        #[cfg(any())]
        #[link(name="FrameworkThatMustNotBeLinked",kind="framework")]
        unsafe extern "C" {}
        unsafe extern "C" {
            #[link_name=concat!(env!("CARGO_PKG_NAME"),"_",env!("CARGO_PKG_VERSION_MAJOR"),"_native_add")]
            fn native_add(a:i32,b:i32)->i32;
            fn CFAbsoluteTimeGetCurrent()->f64;
        }
        pub fn value()->i32 {unsafe {native_add(17,25)}}
        pub fn time()->f64 {unsafe {CFAbsoluteTimeGetCurrent()}}
    "#,
    )
    .unwrap();
    std::fs::write(
        &middle,
        "pub fn value()->i32 {base::value()} pub fn time()->f64 {base::time()}\n",
    )
    .unwrap();
    std::fs::write(
        &main,
        r#"
        unsafe extern "C" {fn puts(value:*const u8)->i32;}
        fn main() {
            assert!(middle::value()==42 && middle::time()>0.0);
            unsafe {puts(b"native dependencies passed\0".as_ptr());}
        }
    "#,
    )
    .unwrap();
    for (arch, target) in [
        ("arm64", "aarch64-apple-darwin"),
        ("x86_64", "x86_64-apple-darwin"),
    ] {
        let out = dir.join(arch);
        std::fs::create_dir_all(&out).unwrap();
        let object = out.join("peer.o");
        let archive = out.join("libpeer.a");
        ok(Command::new("clang")
            .args(["-arch", arch, "-c"])
            .arg(&peer)
            .arg("-o")
            .arg(&object));
        ok(Command::new("ar").arg("rcs").arg(&archive).arg(&object));
        let compiler = env!("CARGO_BIN_EXE_urc");
        ok(Command::new(compiler)
            .env("RUSTC_BOOTSTRAP", "1")
            .args([
                "--edition=2021",
                "--target",
                target,
                "--crate-name=base",
                "--crate-type=lib",
                "--emit=metadata",
                "-lstatic=peer",
                "-L",
            ])
            .arg(format!("native={}", out.display()))
            .env("CARGO_PKG_NAME", "producer")
            .env("CARGO_PKG_VERSION_MAJOR", "9")
            .arg(&base)
            .arg("--out-dir")
            .arg(&out));
        ok(Command::new(compiler)
            .env("RUSTC_BOOTSTRAP", "1")
            .args([
                "--edition=2021",
                "--target",
                target,
                "--crate-name=middle",
                "--crate-type=lib",
                "--emit=metadata",
                "--extern",
            ])
            .arg(format!("base={}", out.join("libbase.rmeta").display()))
            .arg(&middle)
            .arg("--out-dir")
            .arg(&out));
        let exe = out.join("app");
        ok(Command::new(compiler)
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--edition=2021", "--target", target, "--extern"])
            .arg(format!("middle={}", out.join("libmiddle.rmeta").display()))
            .arg(&main)
            .arg("-o")
            .arg(&exe));
        if (arch == "arm64" && cfg!(target_arch = "aarch64"))
            || (arch == "x86_64" && cfg!(target_arch = "x86_64"))
        {
            assert_eq!(
                ok(&mut Command::new(exe)).stdout,
                b"native dependencies passed\n"
            );
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn downstream_impls_do_not_change_dependency_inference_or_native_dispatch() {
    let dir = std::env::temp_dir().join(format!("urc-inference-visibility-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let producer = dir.join("producer.rs");
    std::fs::write(
        &producer,
        r#"
        use std::borrow::Borrow;
        use std::mem::MaybeUninit;
        pub trait Read { fn value(&self)->u32; }
        pub fn dispatch<T:Read>(value:T)->u32 {value.value()}
        pub fn copy<T:Copy>(source:&[T], target:&mut [MaybeUninit<T>]) {
            let slices=[unsafe {std::slice::from_raw_parts(source.as_ptr().cast(),source.len())}];
            for slice in slices {
                let bytes=slice.borrow().as_ref();
                let len=bytes.len();
                target[..len].copy_from_slice(bytes);
            }
        }
    "#,
    )
    .unwrap();
    let consumer = dir.join("consumer.rs");
    std::fs::write(
        &consumer,
        r#"
        struct Foreign;
        impl AsRef<Foreign> for [u8] {fn as_ref(&self)->&Foreign {loop {}}}
        impl producer::Read for Foreign {fn value(&self)->u32 {42}}
        fn main() {
            let source=[17_u32,42];
            let mut target=[std::mem::MaybeUninit::uninit();2];
            producer::copy(&source,&mut target);
            if unsafe {target[0].assume_init()} != 17 || unsafe {target[1].assume_init()} != 42 {
                std::process::exit(7);
            }
            if producer::dispatch(Foreign) != 42 {std::process::exit(8);}
        }
    "#,
    )
    .unwrap();
    let compiler = env!("CARGO_BIN_EXE_urc");
    ok(Command::new(compiler)
        .env("RUSTC_BOOTSTRAP", "1")
        .args([
            "--edition=2021",
            "--crate-name=producer",
            "--crate-type=lib",
            "--emit=metadata",
            "--out-dir",
        ])
        .arg(&dir)
        .arg(&producer));
    let executable = dir.join("app");
    ok(Command::new(compiler)
        .env("RUSTC_BOOTSTRAP", "1")
        .args(["--edition=2021", "--extern"])
        .arg(format!(
            "producer={}",
            dir.join("libproducer.rmeta").display()
        ))
        .arg(consumer)
        .arg("-o")
        .arg(&executable));
    ok(&mut Command::new(executable));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn unix_working_directory_round_trip_preserves_relative_paths_and_errors() {
    let dir = std::env::temp_dir().join(format!("urc-working-directory-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("child")).unwrap();
    std::fs::write(dir.join("child/value"), "working directory").unwrap();
    let source = dir.join("main.rs");
    std::fs::write(
        &source,
        r#"
        fn main() {
            let original=std::env::current_dir().unwrap();
            if !original.is_absolute() {std::process::exit(7);}
            std::env::set_current_dir("child").unwrap();
            unsafe extern "C" {fn open(path:*const u8,flags:i32)->i32;fn close(fd:i32)->i32;}
            let fd=unsafe {open(b"value\0".as_ptr(),0)};
            if fd < 0 {std::process::exit(8);}
            unsafe {close(fd);}
            if std::env::current_dir().unwrap() == original {std::process::exit(9);}
            std::env::set_current_dir(&original).unwrap();
            if std::env::current_dir().unwrap() != original {std::process::exit(10);}
            if std::env::set_current_dir("missing-directory").is_ok() {std::process::exit(11);}
            if std::env::set_current_dir("invalid\0path").is_ok() {std::process::exit(12);}
        }
    "#,
    )
    .unwrap();
    let executable = dir.join("app");
    ok(Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .arg("--edition=2021")
        .arg(source)
        .arg("-o")
        .arg(&executable));
    ok(Command::new(executable).current_dir(&dir));
    std::fs::remove_dir_all(dir).unwrap();
}
