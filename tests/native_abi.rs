//! Cross-language ABI checks use clang only for the C peer. Rust is compiled by
//! urc and linked as native Mach-O, including a cross-link for the other CPU.
#![cfg(target_os = "macos")]
use std::path::Path;
use std::process::Command;

#[path = "support/mod.rs"]
mod bounded;

fn ok(command: &mut Command) -> std::process::Output {
    let out = command.output().unwrap();
    assert!(
        out.status.success(),
        "{command:?}: {}\n{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    out
}

#[test]
fn trait_object_tables_link_for_both_apple_architectures() {
    let dir = std::env::temp_dir().join(format!("urc-dyn-abi-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/run-pass/dyn_dispatch.rs");
    for (arch, target, cpu) in [
        ("arm64", "aarch64-apple-darwin", 0x0100000c_u32),
        ("x86_64", "x86_64-apple-darwin", 0x01000007),
    ] {
        let exe = dir.join(arch);
        ok(Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args([
                "--edition=2021",
                "--target",
                target,
                "-Coverflow-checks=off",
            ])
            .arg(&source)
            .arg("-o")
            .arg(&exe));
        let data = std::fs::read(&exe).unwrap();
        assert_eq!(u32::from_le_bytes(data[4..8].try_into().unwrap()), cpu);
        if (arch == "arm64" && cfg!(target_arch = "aarch64"))
            || (arch == "x86_64" && cfg!(target_arch = "x86_64"))
        {
            let output = ok(&mut Command::new(exe));
            assert_eq!(output.stdout, b"10 8 16\n20 12 24\n");
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn memory_intrinsics_link_for_both_apple_architectures() {
    let dir = std::env::temp_dir().join(format!("urc-memory-abi-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("memory.rs");
    let minicore = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ui/minicore.rs");
    let prefix = format!(
        "#![feature(no_core,lang_items,auto_traits,rustc_attrs,unboxed_closures,intrinsics,decl_macro)]\n#![no_core]\n#![no_main]\n#[path={minicore:?}] mod minicore;\nuse minicore::*;\n"
    );
    std::fs::write(
        &source,
        prefix
            + r#"
        extern "rust-intrinsic" {
            #[rustc_intrinsic] fn write_bytes<T>(p:*mut T,value:u8,count:usize);
            #[rustc_intrinsic] fn write_via_move<T>(p:*mut T,value:T);
            #[rustc_intrinsic] fn copy_nonoverlapping<T>(src:*const T,dst:*mut T,count:usize);
            #[rustc_intrinsic] fn copy<T>(src:*const T,dst:*mut T,count:usize);
            #[rustc_intrinsic] fn volatile_load<T>(src:*const T)->T;
            #[rustc_intrinsic] fn volatile_store<T>(dst:*mut T,value:T);
            #[rustc_intrinsic] fn carrying_mul_add(a:u64,b:u64,carry:u64,add:u64)->(u64,u64);
            #[rustc_intrinsic] fn raw_eq<T>(a:&T,b:&T)->bool;
            #[rustc_intrinsic] fn saturating_add<T>(a:T,b:T)->T;
            #[rustc_intrinsic] fn saturating_sub<T>(a:T,b:T)->T;
            #[rustc_intrinsic] fn ctlz<T>(v:T)->u32;
            #[rustc_intrinsic] fn disjoint_bitor<T>(a:T,b:T)->T;
            #[rustc_intrinsic] fn three_way_compare<T>(a:T,b:T)->i8;
        }
        #[no_mangle] pub extern "C" fn main()->i32 {unsafe {
            let mut data=[0u32;40];
            let pointer=&mut data as *mut [u32;40] as *mut u32;
            write_bytes(pointer,0xab,40);
            let filled=raw_eq(&data,&[0xababababu32;40]);
            write_via_move(&mut data,[7u32;40]);
            let moved=raw_eq(&data,&[7u32;40]);
            let different=raw_eq(&data,&[8u32;40]);
            let mut copied_data=[0u32;40];
            copy_nonoverlapping(pointer as *const u32,&mut copied_data as *mut [u32;40] as *mut u32,40);
            let copied=raw_eq(&copied_data,&data);
            let carry=carrying_mul_add(18446744073709551615u64,1,1,0);
            let mut volatile=0u64;
            volatile_store(&mut volatile,0xfedcba9876543210);
            let volatile_ok=volatile_load(&volatile)==0xfedcba9876543210;
            let mut wide_volatile=0u128;
            volatile_store(&mut wide_volatile,0xfedcba9876543210_0123456789abcdef);
            let volatile_ok=volatile_ok && volatile_load(&wide_volatile)==0xfedcba9876543210_0123456789abcdef;
            let mut overlap=[1u32,2,3,4];
            copy(&overlap[0],&mut overlap[1],3);
            let overlap_ok=overlap[0]==1 && overlap[1]==1 && overlap[2]==2 && overlap[3]==3;
            minicore::libc::printf("%u %u %u %u %u %u %u %u %d %u %u %u\n\0" as *const str as *const u8,
                filled as u32,moved as u32,different as u32,copied as u32,raw_eq(&(),&()) as u32,
                ctlz(0u8),ctlz(1u8),disjoint_bitor(0xf0u8,0x0fu8) as u32,
                three_way_compare(-128i8,127i8) as i32,(carry.0==0 && carry.1==1) as u32,
                volatile_ok as u32,overlap_ok as u32);
            let top = 170141183460469231731687303715884105727i128;
            let bottom = -top - 1;
            let unsigned_top = 340282366920938463463374607431768211455u128;
            let saturated = saturating_add(top, 1) == top
                && saturating_sub(bottom, 1) == bottom
                && saturating_add(unsigned_top, 1) == unsigned_top
                && saturating_sub(0u128, 1) == 0;
            (!saturated) as i32
        }}
    "#,
    )
    .unwrap();
    for (arch, target, cpu) in [
        ("arm64", "aarch64-apple-darwin", 0x0100000c_u32),
        ("x86_64", "x86_64-apple-darwin", 0x01000007),
    ] {
        let exe = dir.join(arch);
        ok(Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args([
                "--edition=2021",
                "--target",
                target,
                "-Coverflow-checks=off",
            ])
            .arg(&source)
            .arg("-o")
            .arg(&exe));
        let data = std::fs::read(&exe).unwrap();
        assert_eq!(u32::from_le_bytes(data[4..8].try_into().unwrap()), cpu);
        if (arch == "arm64" && cfg!(target_arch = "aarch64"))
            || (arch == "x86_64" && cfg!(target_arch = "x86_64"))
        {
            let output = ok(&mut Command::new(exe));
            assert_eq!(output.stdout, b"1 1 0 1 1 8 7 255 -1 1 1 1\n");
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn atomic_load_links_for_both_apple_architectures() {
    let dir = std::env::temp_dir().join(format!("urc-atomic-abi-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/run-pass/atomic_load.rs");
    for (arch, target, cpu) in [
        ("arm64", "aarch64-apple-darwin", 0x0100000c_u32),
        ("x86_64", "x86_64-apple-darwin", 0x01000007),
    ] {
        let exe = dir.join(arch);
        ok(Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args([
                "--edition=2021",
                "--target",
                target,
                "-Coverflow-checks=off",
            ])
            .arg(&source)
            .arg("-o")
            .arg(&exe));
        let data = std::fs::read(&exe).unwrap();
        assert_eq!(u32::from_le_bytes(data[4..8].try_into().unwrap()), cpu);
        if (arch == "arm64" && cfg!(target_arch = "aarch64"))
            || (arch == "x86_64" && cfg!(target_arch = "x86_64"))
        {
            let output = ok(&mut Command::new(exe));
            assert_eq!(
                output.stdout,
                b"7 4660 2309737967 1311768467463790320 42 1\n"
            );
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn inline_constants_and_shuffle_indices_fail_before_object_emission() {
    let dir = std::env::temp_dir().join(format!("urc-inline-const-failure-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, source, expected) in [
        (
            "unit",
            "fn main() { const { assert!(false, \"invalid unit constant\"); }; }",
            "evaluation panicked: invalid unit constant",
        ),
        (
            "loop",
            "fn main() { let _: usize = const { loop {} }; }",
            "step limit",
        ),
        (
            "layout_loop",
            "const fn length()->usize { loop {} } fn main() { core::hint::black_box([0u8; length()]); }",
            "lay out",
        ),
        (
            "overflow",
            "const fn bad()->[u8;1] { let mut n=255u8; let mut i=0; while i<1 { n+=1; i+=1; } [n] } fn main(){ let _=const{bad()}; }",
            "constant",
        ),
        (
            "index",
            "fn main() { let _ = const { let a=[1,2]; let mut i=0; while i<3 { i+=1; } a[i] }; }",
            "constant",
        ),
        (
            "assume",
            "#![feature(core_intrinsics)] fn main() { const { unsafe { core::intrinsics::assume(false); } }; }",
            "constant evaluation violated an intrinsic assumption",
        ),
        (
            "disjoint_bitor",
            "#![feature(core_intrinsics)] fn main() { const { let _ = unsafe { core::intrinsics::disjoint_bitor(3u32, 1) }; }; }",
            "disjoint_bitor operands overlap during constant evaluation",
        ),
        (
            "shuffle",
            r#"#![feature(repr_simd, core_intrinsics)]
            use core::intrinsics::simd::simd_shuffle;
            #[repr(simd)] #[derive(Copy,Clone)] struct V([u8;2]);
            #[repr(simd)] struct I([u32;2]);
            fn main(){ let _:V=unsafe{simd_shuffle(V([1,2]),V([3,4]),const{I([0,4])})}; }
        "#,
            "shuffle index out of bounds",
        ),
        (
            "lane_range",
            r#"#![feature(repr_simd, core_intrinsics)]
            use core::intrinsics::simd::simd_extract;
            #[repr(simd)] struct V([u8;2]);
            fn main(){ let _:u8=unsafe{simd_extract(V([1,2]),2u32)}; }
            "#,
            "lane index out of bounds",
        ),
        (
            "lane_cast",
            r#"#![feature(repr_simd, core_intrinsics)]
            use core::intrinsics::simd::simd_extract;
            #[repr(simd)] struct V([u8;2]);
            fn main(){ let _:u8=unsafe{simd_extract(V([1,2]),0usize as u32)}; }
            "#,
            "must be constant",
        ),
        (
            "cyclic_layout",
            "struct Bad([u8; core::mem::size_of::<Bad>()]); fn main() { core::hint::black_box(core::mem::size_of::<Bad>()); }",
            "constant",
        ),
        (
            "absolute_pointer",
            "fn main() { let _ = const { unsafe { *(!0usize as *const u8) } }; }",
            "constant dereference without a symbolic pointer",
        ),
        (
            "write_bounds",
            "fn main() { const { let mut data=[0u8;2]; unsafe { core::ptr::write_bytes(data.as_mut_ptr().add(1),0,2); } }; }",
            "constant byte write outside allocation",
        ),
        (
            "write_immutable",
            "fn main() { const { let data=[0u8;2]; unsafe { core::ptr::write_bytes(&raw const data as *mut u8,0,1); } }; }",
            "mutable local allocation",
        ),
        (
            "write_alignment",
            "fn main() { const { let mut data=[0u32;2]; unsafe { core::ptr::write_bytes((&raw mut data as *mut u8).add(1) as *mut u32,0,1); } }; }",
            "misaligned constant byte write",
        ),
        (
            "write_zero_alignment",
            "fn main() { const { unsafe { core::ptr::write_bytes(1usize as *mut u32,0,0); } }; }",
            "non-null aligned pointer",
        ),
    ] {
        let source_path = dir.join(format!("{name}.rs"));
        std::fs::write(&source_path, source).unwrap();
        for target in ["aarch64-apple-darwin", "x86_64-apple-darwin"] {
            let object = dir.join(format!("{name}-{target}.o"));
            let output = Command::new(env!("CARGO_BIN_EXE_urc"))
                .env("RUSTC_BOOTSTRAP", "1")
                .args([
                    "--edition=2021",
                    "--emit=obj",
                    "-Coverflow-checks=off",
                    "--target",
                    target,
                ])
                .arg(&source_path)
                .arg("-o")
                .arg(&object)
                .output()
                .unwrap();
            let diagnostic = String::from_utf8_lossy(&output.stderr);
            assert!(!output.status.success(), "{name}: {diagnostic}");
            assert!(
                diagnostic.contains(expected) && !diagnostic.contains("panicked at"),
                "{name}: {diagnostic}"
            );
            assert!(!object.exists(), "{name}: emitted an invalid object");
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn aggregate_constant_assertions_fail_without_emitting_objects() {
    let dir = std::env::temp_dir().join(format!("urc-const-failure-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("bad_constant.rs");
    std::fs::write(
        &source,
        r#"
        struct Pair { label: &'static str, value: usize }
        const BAD: Pair = {
            let layout = core::alloc::Layout::new::<u64>();
            assert!(layout.size() == 0, "this assertion must fail");
            Pair { label: "bad", value: 7 }
        };
        fn main() { std::hint::black_box(BAD); }
    "#,
    )
    .unwrap();
    for target in ["aarch64-apple-darwin", "x86_64-apple-darwin"] {
        let object = dir.join(format!("{target}.o"));
        let output = Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--edition=2021", "--emit=obj", "--target", target])
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap();
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{diagnostic}");
        assert!(
            diagnostic.contains("constant") && !diagnostic.contains("panicked at"),
            "{diagnostic}"
        );
        assert!(
            !object.exists(),
            "emitted an object with an invalid constant"
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn allocation_drop_and_closure_shims_link_for_both_apple_architectures() {
    let dir = std::env::temp_dir().join(format!("urc-runtime-abi-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for name in [
        "indirect_assignment_cleanup",
        "enum_partial_cleanup",
        "io_error_payloads",
        "io_retry",
        "thread_parking",
        "match_guard_ownership",
        "closure_pattern_ownership",
        "condition_temporary_scopes",
        "thread_local_lifecycle",
        "thread_stack",
        "promoted_receivers",
        "promoted_enum_tables",
        "float_literal_rounding",
        "promoted_floats",
        "boxed_once",
        "boxed_once_custom",
        "box_move_cleanup",
        "boxed_move",
        "global_allocator",
        "drop_glue",
        "closure_fn_pointer",
        "zeroed_values",
        "simd_integer",
        "type_ids",
        "select_unpredictable",
        "const_functions",
        "typed_swap",
        "atomic_compare_exchange",
        "atomic_rmw",
        "fn_pointer_address",
        "wide_integer",
        "integer_float_casts",
        "const_array_tables",
        "const_relocations",
        "bit_reverse",
        "unwind_safe_call",
        "value_layout",
        "simd_shuffle",
        "const_loops",
        "iterator_specialization",
        "simd_shifts",
        "const_layout_offsets",
        "simd_casts",
        "float_remainder",
        "integer_rotations",
        "dyn_trait_impl",
        "float_math",
        "simd_arithmetic",
        "type_names",
        "pattern_parameters",
        "aggregate_copies",
        "const_memory",
        "slice_drop",
        "const_trait_calls",
        "flatten_folds",
        "enum_drop",
        "closure_constants",
        "neon_platform",
        "neon_hash",
        "async_poll",
        "async_state",
        "const_generic_constructor",
        "dst_layout",
        "wide_carry",
        "caller_locations",
        "integer_intrinsic_fallbacks",
        "scalar_widen",
        "constructor_functions",
        "static_unsize",
        "const_layout_methods",
        "aggregate_patterns",
        "const_byte_patterns",
        "input_barrier",
    ] {
        let source =
            Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/run-pass/{name}.rs"));
        let expected = std::fs::read(source.with_extension("stdout")).unwrap();
        for (arch, target, cpu) in [
            ("arm64", "aarch64-apple-darwin", 0x0100000c_u32),
            ("x86_64", "x86_64-apple-darwin", 0x01000007),
        ] {
            let exe = dir.join(format!("{name}-{arch}"));
            ok(Command::new(env!("CARGO_BIN_EXE_urc"))
                .env("RUSTC_BOOTSTRAP", "1")
                .args([
                    "--edition=2021",
                    "--target",
                    target,
                    if matches!(
                        name,
                        "simd_shuffle"
                            | "const_loops"
                            | "simd_shifts"
                            | "const_layout_offsets"
                            | "simd_casts"
                            | "float_remainder"
                            | "integer_rotations"
                            | "simd_arithmetic"
                            | "slice_drop"
                            | "const_trait_calls"
                            | "flatten_folds"
                            | "enum_drop"
                            | "closure_constants"
                            | "neon_platform"
                            | "neon_hash"
                    ) {
                        "-Coverflow-checks=on"
                    } else {
                        "-Coverflow-checks=off"
                    },
                ])
                .arg(&source)
                .arg("-o")
                .arg(&exe));
            let data = std::fs::read(&exe).unwrap();
            assert_eq!(u32::from_le_bytes(data[4..8].try_into().unwrap()), cpu);
            if (arch == "arm64" && cfg!(target_arch = "aarch64"))
                || (arch == "x86_64" && cfg!(target_arch = "x86_64"))
            {
                assert_eq!(ok(&mut Command::new(&exe)).stdout, expected, "{name}");
            }
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn zero_validity_aborts_for_invalid_fields_and_discriminants() {
    use std::os::unix::process::ExitStatusExt;
    let dir = std::env::temp_dir().join(format!("urc-zero-validity-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("invalid.rs");
    std::fs::write(&source, r#"
        #![feature(core_intrinsics)]
        #![allow(internal_features)]
        unsafe extern "C" { fn getenv(name: *const u8) -> *const u8; }
        struct HasReference { a: u64, b: &'static u8, c: u64 }
        #[repr(i8)] enum Gap { Negative = -1, Positive = 1 }
        fn main() {
            let mode = unsafe { getenv(b"URC_ZERO_CASE\0".as_ptr()) };
            if mode.is_null() { return; }
            unsafe {
                match *mode {
                    b'r' => core::intrinsics::assert_zero_valid::<HasReference>(),
                    b'n' => core::intrinsics::assert_zero_valid::<(u64, core::num::NonZeroU32, u64)>(),
                    b'e' => core::intrinsics::assert_zero_valid::<Gap>(),
                    _ => core::intrinsics::assert_zero_valid::<Option<&u8>>(),
                }
            }
        }
    "#).unwrap();
    let exe = dir.join("invalid");
    ok(Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .args(["--edition=2021", "-Coverflow-checks=off"])
        .arg(&source)
        .arg("-o")
        .arg(&exe));
    ok(Command::new(&exe).env("URC_ZERO_CASE", "valid"));
    for mode in ["reference", "nonzero", "enum"] {
        let out = Command::new(&exe)
            .env("URC_ZERO_CASE", mode)
            .output()
            .unwrap();
        assert_eq!(out.status.signal(), Some(6), "{mode}: {:?}", out.status);
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn wide_integer_checks_panic_before_invalid_operations() {
    let dir = std::env::temp_dir().join(format!("urc-wide-checks-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("checked.rs");
    std::fs::write(
        &source,
        r#"
        unsafe extern "C" { fn getenv(name: *const u8) -> *const u8; }
        fn main() {
            let mode = unsafe { getenv(b"URC_WIDE_CASE\0".as_ptr()) };
            if mode.is_null() { return; }
            let a = core::hint::black_box(u128::MAX);
            let b = core::hint::black_box(2u128);
            let result = match unsafe { *mode } {
                b'a' => a + 1,
                b's' => 0u128 - b,
                b'm' => a * b,
                b'l' => 1u128 << core::hint::black_box(128u32),
                b'r' => 1u128 >> core::hint::black_box(128u32),
                b'd' => a / core::hint::black_box(0u128),
                b'i' => (core::hint::black_box(i128::MIN) / -1) as u128,
                b'n' => (-core::hint::black_box(i128::MIN)) as u128,
                _ => (u64::MAX as u128) * 2 + 1,
            };
            core::hint::black_box(result);
        }
    "#,
    )
    .unwrap();
    let exe = dir.join("checked");
    ok(Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .args(["--edition=2021", "-Coverflow-checks=on"])
        .arg(&source)
        .arg("-o")
        .arg(&exe));
    ok(Command::new(&exe).env("URC_WIDE_CASE", "valid"));
    for mode in [
        "add",
        "subtract",
        "multiply",
        "left",
        "right",
        "divide-zero",
        "invalid-signed-division",
        "negate",
    ] {
        let output = Command::new(&exe)
            .env("URC_WIDE_CASE", mode)
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(101),
            "{mode}: {:?}",
            output.status
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn atomic_updates_survive_thread_contention() {
    let dir = std::env::temp_dir().join(format!("urc-cas-threads-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("counter.rs");
    std::fs::write(&source, r#"
        use core::sync::atomic::{AtomicU64, Ordering};
        unsafe extern "C" { fn c_contend(value: *const AtomicU64) -> i32; }
        #[no_mangle]
        pub unsafe extern "C" fn rust_increment(value: *const AtomicU64) {
            let value = unsafe { &*value };
            let mut i = 0;
            while i < 5000 {
                if i & 1 == 0 {
                    value.fetch_add(1, Ordering::SeqCst);
                } else {
                    let mut old = value.load(Ordering::Relaxed);
                    loop {
                        match value.compare_exchange_weak(old, old + 1, Ordering::SeqCst, Ordering::Relaxed) {
                            Ok(_) => break,
                            Err(next) => old = next,
                        }
                    }
                }
                i += 1;
            }
        }
        fn main() {
            let counter = AtomicU64::new(0);
            assert!(unsafe { c_contend(&counter) } == 0);
            assert!(counter.load(Ordering::SeqCst) == 20000);
        }
    "#).unwrap();
    let peer = dir.join("threads.c");
    std::fs::write(&peer, r#"
        #include <pthread.h>
        extern void rust_increment(const void *);
        static void *worker(void *value) { rust_increment(value); return 0; }
        int c_contend(const void *value) {
            pthread_t threads[4];
            int count = 0;
            while (count < 4 && pthread_create(&threads[count], 0, worker, (void *)value) == 0) ++count;
            for (int i = 0; i < count; ++i) pthread_join(threads[i], 0);
            return count == 4 ? 0 : 1;
        }
    "#).unwrap();
    for (arch, target) in [
        ("arm64", "aarch64-apple-darwin"),
        ("x86_64", "x86_64-apple-darwin"),
    ] {
        let object = dir.join(format!("{arch}.o"));
        ok(Command::new("clang")
            .args(["-arch", arch, "-O2", "-c"])
            .arg(&peer)
            .arg("-o")
            .arg(&object));
        let exe = dir.join(arch);
        ok(Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args([
                "--edition=2021",
                "--target",
                target,
                "-Coverflow-checks=off",
            ])
            .arg(&source)
            .arg(format!("-Clink-arg={}", object.display()))
            .arg("-o")
            .arg(&exe));
        if (arch == "arm64" && cfg!(target_arch = "aarch64"))
            || (arch == "x86_64" && cfg!(target_arch = "x86_64"))
        {
            ok(&mut Command::new(&exe));
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn apple_c_abi_and_both_macho_architectures() {
    let dir = std::env::temp_dir().join(format!("urc-apple-abi-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let minicore = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ui/minicore.rs");
    let rust = format!("#[path={:?}] mod minicore;\n", minicore);
    let rust = format!(
        "{}\n{rust}\n{}",
        r#"
        #![feature(no_core, lang_items, auto_traits, rustc_attrs, unboxed_closures, intrinsics, decl_macro)]
        #![allow(internal_features, unused)]
        #![no_core]
        #![no_main]
    "#,
        r#"
        use minicore::*;
        #[repr(C)] pub struct Four { a:f32,b:f32,c:f32,d:f32 }
        #[repr(C)] pub struct Big { a:u64,b:u64,c:u64 }
        #[repr(C)] pub struct Mixed { a:[f32;2],b:u64 }
        #[repr(C,packed)] pub struct Packed { a:u8,b:f64 }
        extern "C" {
            fn c_check()->i32;
            fn c_small(a:i8,b:u8,c:i16,d:u16,e:i32,f:u32,g:i64,h:u64,i:i8,j:i16)->i64;
            fn c_float(a:Four)->Four;
            fn c_big(a:Big,b:u64)->Big;
            fn c_narrow(value:i8)->i8;
            fn c_mixed(value:Mixed)->Mixed;
            fn c_packed(value:Packed)->Packed;
            fn c_floats(a:f64,b:f64,c:f64,d:f64,e:f64,f:f64,g:f64,h:f64,i:f32,j:f32)->f64;
            static C_VALUE:u64;
        }
        #[no_mangle] pub extern "C" fn rust_small(a:i8,b:u8,c:i16,d:u16,e:i32,f:u32,g:i64,h:u64,i:i8,j:i16)->i64 {
            a as i64+b as i64+c as i64+d as i64+e as i64+f as i64+g+h as i64+i as i64+j as i64
        }
        #[no_mangle] pub extern "C" fn rust_float(a:Four)->Four { Four {a:a.a+1.0,b:a.b+2.0,c:a.c+3.0,d:a.d+4.0} }
        #[no_mangle] pub extern "C" fn rust_big(a:Big,b:u64)->Big { Big {a:a.a+b,b:a.b+2,c:a.c+3} }
        #[no_mangle] pub extern "C" fn rust_narrow(value:i8)->i8 {value}
        #[no_mangle] pub extern "C" fn rust_mixed(value:Mixed)->Mixed {Mixed{a:[value.a[0]+1.0,value.a[1]+2.0],b:value.b+3}}
        #[no_mangle] pub extern "C" fn rust_packed(value:Packed)->Packed {Packed{a:value.a+1,b:value.b+2.0}}
        #[no_mangle] pub extern "C" fn rust_floats(a:f64,b:f64,c:f64,d:f64,e:f64,f:f64,g:f64,h:f64,i:f32,j:f32)->f64 {
            a+b+c+d+e+f+g+h+i as f64+j as f64
        }
        #[no_mangle] pub extern "C" fn rust_check()->i32 {
            unsafe {
                let f:unsafe extern "C" fn(i8,u8,i16,u16,i32,u32,i64,u64,i8,i16)->i64=c_small;
                if f(-1,2,-3,4,-5,6,-7,8,-9,-10)!=-15 {return 11;}
                let p=c_float(Four{a:1.0,b:2.0,c:3.0,d:4.0});
                if p.a!=2.0 || p.b!=4.0 || p.c!=6.0 || p.d!=8.0 {return 12;}
                let p=c_big(Big{a:1,b:2,c:3},4);
                if p.a!=5 || p.b!=4 || p.c!=6 {return 13;}
                if c_floats(1.0,2.0,3.0,4.0,5.0,6.0,7.0,8.0,9.0,10.0)!=55.0 {return 14;}
                if C_VALUE!=1234 {return 15;}
                if c_narrow(-1)!=-1 {return 16;}
                let m=c_mixed(Mixed{a:[1.0,2.0],b:3});
                if m.a[0]!=2.0 || m.a[1]!=4.0 || m.b!=6 {return 17;}
                let p=c_packed(Packed{a:1,b:2.0});
                if p.a!=2 || p.b!=4.0 {return 18;}
            }
            0
        }
        #[no_mangle] pub extern "C" fn main()->i32 { unsafe {c_check()} }
    "#
    );
    let c = r#"
        typedef struct {float a,b,c,d;} Four;
        typedef struct {unsigned long a,b,c;} Big;
        typedef struct {float a[2];unsigned long b;} Mixed;
        typedef struct __attribute__((packed)) {unsigned char a;double b;} Packed;
        const unsigned long C_VALUE=1234;
        extern long rust_small(signed char,unsigned char,short,unsigned short,int,unsigned int,long,unsigned long,signed char,short);
        extern Four rust_float(Four);
        extern Big rust_big(Big,unsigned long);
        extern signed char rust_narrow(signed char);
        extern Mixed rust_mixed(Mixed);
        extern Packed rust_packed(Packed);
        extern double rust_floats(double,double,double,double,double,double,double,double,float,float);
        extern int rust_check(void);
        long c_small(signed char a,unsigned char b,short c,unsigned short d,int e,unsigned int f,long g,unsigned long h,signed char i,short j) {return a+b+c+d+e+f+g+h+i+j;}
        Four c_float(Four p) {return (Four){p.a+1,p.b+2,p.c+3,p.d+4};}
        Big c_big(Big p,unsigned long x) {return (Big){p.a+x,p.b+2,p.c+3};}
        signed char c_narrow(signed char value) {return value;}
        Mixed c_mixed(Mixed value) {return (Mixed){{value.a[0]+1,value.a[1]+2},value.b+3};}
        Packed c_packed(Packed value) {return (Packed){value.a+1,value.b+2};}
        double c_floats(double a,double b,double c,double d,double e,double f,double g,double h,float i,float j) {return a+b+c+d+e+f+g+h+i+j;}
        int c_check(void) {
            if(rust_small(-1,2,-3,4,-5,6,-7,8,-9,-10)!=-15) return 21;
            Four f=rust_float((Four){1,2,3,4});
            if(f.a!=2||f.b!=4||f.c!=6||f.d!=8) return 22;
            Big b=rust_big((Big){1,2,3},4);
            if(b.a!=5||b.b!=4||b.c!=6) return 23;
            if(rust_narrow(-1)!=-1) return 24;
            if(rust_floats(1,2,3,4,5,6,7,8,9,10)!=55) return 25;
            Mixed m=rust_mixed((Mixed){{1,2},3});
            if(m.a[0]!=2||m.a[1]!=4||m.b!=6) return 26;
            Packed p=rust_packed((Packed){1,2});
            if(p.a!=2||p.b!=4) return 27;
            return rust_check();
        }
    "#;
    std::fs::write(dir.join("peer.c"), c).unwrap();
    std::fs::write(dir.join("main.rs"), rust).unwrap();
    let wrapper = dir.join("ld64.wrapper");
    std::fs::write(
        &wrapper,
        r#"#!/bin/sh
if [ -n "${IGEL_URC+x}" ]; then echo 'compiler mode leaked to linker' >&2; exit 88; fi
exec /usr/bin/ld "$@"
"#,
    )
    .unwrap();
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();
    for (arch, target) in [
        ("arm64", "aarch64-apple-darwin"),
        ("x86_64", "x86_64-apple-darwin"),
    ] {
        let peer = dir.join(format!("peer-{arch}.o"));
        let exe = dir.join(arch);
        ok(Command::new("cc")
            .args(["-O2", "-arch", arch, "-c"])
            .arg(dir.join("peer.c"))
            .arg("-o")
            .arg(&peer));
        let mut compiler = Command::new(env!("CARGO_BIN_EXE_urc"));
        compiler.env("RUSTC_BOOTSTRAP", "1");
        if arch == "arm64" {
            compiler
                .env("IGEL_URC", "1")
                .arg(format!("-Clinker={}", wrapper.display()))
                .arg("-Clinker-flavor=ld64.lld");
        }
        ok(compiler
            .args([
                "--edition=2021",
                "--target",
                target,
                "-Coverflow-checks=off",
            ])
            .arg(dir.join("main.rs"))
            .arg(format!("-Clink-arg={}", peer.display()))
            .arg("-o")
            .arg(&exe));
        if (arch == "arm64" && cfg!(target_arch = "aarch64"))
            || (arch == "x86_64" && cfg!(target_arch = "x86_64"))
        {
            ok(&mut Command::new(&exe));
        }
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn apple_dynamic_library_exports_and_static_library_selection() {
    let dir = std::env::temp_dir().join(format!("urc-apple-dylib-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let minicore = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ui/minicore.rs");
    std::fs::write(dir.join("answer.rs"), format!(r#"
        #![feature(no_core, lang_items, auto_traits, rustc_attrs, unboxed_closures, intrinsics, decl_macro)]
        #![allow(internal_features, unused)]
        #![no_core]
        #[path={minicore:?}] mod minicore;
        use minicore::*;
        extern "C" {{fn peer()->i32;}}
        #[no_mangle] pub extern "C" fn answer()->i32 {{unsafe {{peer()+2}}}}
    "#)).unwrap();
    std::fs::write(dir.join("peer.c"), "int peer(void) {return 40;}\n").unwrap();
    std::fs::write(dir.join("wrong.c"), "int peer(void) {return 900;}\n").unwrap();
    std::fs::write(
        dir.join("main.c"),
        "extern int answer(void); int main(void) {return answer()!=42;}\n",
    )
    .unwrap();
    for (arch, target) in [
        ("arm64", "aarch64-apple-darwin"),
        ("x86_64", "x86_64-apple-darwin"),
    ] {
        let output = dir.join(arch);
        std::fs::create_dir_all(&output).unwrap();
        let peer = output.join("peer.o");
        ok(Command::new("cc")
            .args(["-arch", arch, "-c"])
            .arg(dir.join("peer.c"))
            .arg("-o")
            .arg(&peer));
        ok(Command::new("ar")
            .arg("crs")
            .arg(output.join("libpeer.a"))
            .arg(&peer));
        // The conflicting dylib must never satisfy `-l static=peer`.
        ok(Command::new("cc")
            .args(["-arch", arch, "-dynamiclib"])
            .arg(dir.join("wrong.c"))
            .arg("-o")
            .arg(output.join("libpeer.dylib")));
        ok(Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args([
                "--crate-type=cdylib",
                "--crate-name=answer",
                "--target",
                target,
                "-Coverflow-checks=off",
            ])
            .arg(dir.join("answer.rs"))
            .arg("--out-dir")
            .arg(&output)
            .arg("-L")
            .arg(format!("native={}", output.display()))
            .args(["-l", "static=peer"]));
        let library = output.join("libanswer.dylib");
        let bytes = std::fs::read(&library).unwrap();
        assert_eq!(
            u32::from_le_bytes(bytes[12..16].try_into().unwrap()),
            6,
            "MH_DYLIB"
        );
        let exe = output.join("consumer");
        ok(Command::new("cc")
            .args(["-arch", arch])
            .arg(dir.join("main.c"))
            .arg(&library)
            .arg("-o")
            .arg(&exe));
        if (arch == "arm64" && cfg!(target_arch = "aarch64"))
            || (arch == "x86_64" && cfg!(target_arch = "x86_64"))
        {
            ok(&mut Command::new(&exe));
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn aggregate_main_termination_links_for_both_apple_architectures() {
    let root = std::env::temp_dir().join(format!("urc-main-abi-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs/main_termination.rs");
    for target in ["aarch64-apple-darwin", "x86_64-apple-darwin"] {
        let exe = root.join(target);
        let compiled = bounded::output(
            Command::new(env!("CARGO_BIN_EXE_urc"))
                .env("RUSTC_BOOTSTRAP", "1")
                .args(["--edition=2021", "--target", target])
                .arg(&source)
                .arg("-o")
                .arg(&exe),
            std::time::Duration::from_secs(60),
        )
        .unwrap();
        assert!(
            compiled.status.success(),
            "{}",
            String::from_utf8_lossy(&compiled.stderr)
        );
        if (target.starts_with("aarch64") && cfg!(target_arch = "aarch64"))
            || (target.starts_with("x86_64") && cfg!(target_arch = "x86_64"))
        {
            let result = bounded::output(
                Command::new(exe).arg("37"),
                std::time::Duration::from_secs(20),
            )
            .unwrap();
            assert_eq!(
                result.status.code(),
                Some(37),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
            assert_eq!(
                result.stdout,
                b"main returned\nreport 37\nmain TLS dropped\n"
            );
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}
