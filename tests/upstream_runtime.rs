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
fn native_thread_local_statics_are_rejected_instead_of_becoming_shared_globals() {
    let root = std::env::temp_dir().join(format!("urc-native-tls-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = root.join("input.rs");
    std::fs::write(&source, "#![feature(thread_local)]\n#[thread_local] static mut VALUE: u32 = 17;\nfn main() { unsafe { core::ptr::write_volatile(&raw mut VALUE, 42); } }\n").unwrap();
    let object = root.join("input.o");
    let output = support::output(
        Command::new(env!("CARGO_BIN_EXE_urc"))
            .args(["--edition=2024", "--emit=obj"])
            .arg(&source)
            .arg("-o")
            .arg(&object),
        Duration::from_secs(60),
    )
    .unwrap();
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("native #[thread_local] storage is not implemented"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(!object.exists());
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
