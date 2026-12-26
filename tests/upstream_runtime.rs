//! Compiler/runtime boundaries used by the upstream standard library.
#![cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(
        target_os = "macos",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )
))]

mod support;
use std::process::Command;
use std::time::Duration;

#[test]
fn aborting_catch_unwind_invokes_the_callback_and_returns_false() {
    let root = std::env::temp_dir().join(format!("urc-catch-intrinsic-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = root.join("input.rs");
    std::fs::write(
        &source,
        r#"
#![feature(core_intrinsics)]
#![allow(internal_features)]
unsafe fn call(data: *mut [u64; 64]) {
    unsafe { *data = [42; 64]; }
}
unsafe fn catch(_: *mut [u64; 64], _: *mut u8) { std::process::abort(); }
fn main() {
    let mut data = [7; 64];
    let failed = unsafe { core::intrinsics::catch_unwind(call, &mut data, catch) };
    assert!(!failed);
    assert!(data == [42; 64]);
}
"#,
    )
    .unwrap();
    for compiler in ["rustc", env!("CARGO_BIN_EXE_urc")] {
        for opt in ["0", "2"] {
            let executable = root.join("program");
            let compile = support::output(
                Command::new(compiler)
                    .env("RUSTC_BOOTSTRAP", "1")
                    .env("RUSTC_BOOTSTRAP", "1")
                    .args(["--edition=2024", "-Cpanic=abort"])
                    .arg(format!("-Copt-level={opt}"))
                    .arg(&source)
                    .arg("-o")
                    .arg(&executable),
                Duration::from_secs(60),
            )
            .unwrap();
            assert!(
                compile.status.success(),
                "{compiler} O{opt}: {}",
                String::from_utf8_lossy(&compile.stderr)
            );
            let result =
                support::output(&mut Command::new(executable), Duration::from_secs(10)).unwrap();
            assert!(
                result.status.success(),
                "{compiler} O{opt}: {}",
                String::from_utf8_lossy(&result.stderr)
            );
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn native_thread_local_statics_belong_to_their_thread() {
    let root = std::env::temp_dir().join(format!("urc-native-tls-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = root.join("input.rs");
    std::fs::write(
        &source,
        r#"
#![feature(thread_local)]
use std::cell::Cell;
#[repr(align(16))]
struct Aligned(Cell<u8>);
#[thread_local] static mut VALUE: u32 = 17;
#[thread_local] static ZERO: Cell<[u64; 9]> = Cell::new([0; 9]);
#[thread_local] static ALIGNED: Aligned = Aligned(Cell::new(5));
#[thread_local] static NAME: Cell<&str> = Cell::new("initial");
fn read() -> (u32, u64, u8, &'static str) {
    assert_eq!(std::hint::black_box(&raw const ALIGNED as usize) % 16, 0);
    (unsafe { VALUE }, ZERO.get()[8], ALIGNED.0.get(), NAME.get())
}
fn main() {
    unsafe { VALUE = 42 };
    ZERO.set([3; 9]);
    ALIGNED.0.set(6);
    NAME.set("main");
    let there = &raw const VALUE as usize;
    std::thread::spawn(move || {
        assert_ne!(&raw const VALUE as usize, there);
        assert_eq!(read(), (17, 0, 5, "initial"));
        unsafe { VALUE = 1 };
        ZERO.set([1; 9]);
    }).join().unwrap();
    assert_eq!(read(), (42, 3, 6, "main"));
}
"#,
    )
    .unwrap();
    for opt in ["0", "2"] {
        let program = root.join(format!("native-tls-{opt}"));
        let result = support::output(
            Command::new(env!("CARGO_BIN_EXE_urc"))
                .env("RUSTC_BOOTSTRAP", "1")
                .args(["--edition=2021", &format!("-Copt-level={opt}")])
                .arg(&source)
                .arg("-o")
                .arg(&program),
            Duration::from_secs(60),
        )
        .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let result = support::output(&mut Command::new(&program), Duration::from_secs(10)).unwrap();
        assert!(
            result.status.success(),
            "O{opt}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn math_intrinsics_match_rustc_for_signed_exponents_and_ieee_values() {
    let root = std::env::temp_dir().join(format!("urc-powi-intrinsics-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = root.join("input.rs");
    std::fs::write(&source, r#"
#![feature(core_intrinsics)]
#![allow(internal_features)]
macro_rules! check {
    ($ty:ty, $powi:ident) => {
        for base in [0.0 as $ty, -0.0, 1.0, -1.0, 2.0, -2.0, 0.5, -0.5,
                     <$ty>::INFINITY, <$ty>::NEG_INFINITY, <$ty>::NAN] {
            for exponent in [i32::MIN, -1074, -127, -3, -2, -1, 0, 1, 2, 3, 127, 1024, i32::MAX] {
                let result = core::intrinsics::$powi(std::hint::black_box(base), std::hint::black_box(exponent));
                if result.is_nan() { println!("nan"); }
                else { println!("{}", result.to_bits()); }
            }
        }
    };
}
fn main() {
    check!(f32, powif32);
    check!(f64, powif64);
    let x32 = std::hint::black_box(1.0f32 + f32::EPSILON);
    let y32 = std::hint::black_box(1.0f32 - f32::EPSILON);
    let fused32 = core::intrinsics::fmaf32(x32, y32, std::hint::black_box(-1.0));
    assert!(fused32 != 0.0);
    println!("{}", fused32.to_bits());
    let x64 = std::hint::black_box(1.0f64 + f64::EPSILON);
    let y64 = std::hint::black_box(1.0f64 - f64::EPSILON);
    let fused64 = core::intrinsics::fmaf64(x64, y64, std::hint::black_box(-1.0));
    assert!(fused64 != 0.0);
    println!("{}", fused64.to_bits());
    println!("{}", core::intrinsics::exp2f32(std::hint::black_box(-3.0)).to_bits());
    println!("{}", core::intrinsics::exp2f64(std::hint::black_box(-3.0)).to_bits());
}
"#).unwrap();
    for edition in ["2021", "2024"] {
        for opt in ["0", "2"] {
            let mut outputs = Vec::new();
            for compiler in ["rustc", env!("CARGO_BIN_EXE_urc")] {
                let executable = root.join("program");
                let compile = support::output(
                    Command::new(compiler)
                        .env("RUSTC_BOOTSTRAP", "1")
                        .env("RUSTC_BOOTSTRAP", "1")
                        .arg(format!("--edition={edition}"))
                        .arg(format!("-Copt-level={opt}"))
                        .arg(&source)
                        .arg("-o")
                        .arg(&executable),
                    Duration::from_secs(60),
                )
                .unwrap();
                assert!(
                    compile.status.success(),
                    "{compiler} {edition} O{opt}: {}",
                    String::from_utf8_lossy(&compile.stderr)
                );
                let result =
                    support::output(&mut Command::new(executable), Duration::from_secs(10))
                        .unwrap();
                assert!(
                    result.status.success(),
                    "{compiler}: {}",
                    String::from_utf8_lossy(&result.stderr)
                );
                outputs.push(result.stdout);
            }
            assert_eq!(outputs[0], outputs[1], "{edition} O{opt}");
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}
