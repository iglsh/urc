use std::path::Path;
use std::process::Command;
use std::time::Duration;
mod support;

#[test]
fn custom_receiver_conflicts_are_ambiguous() {
    let output = compile("tests/compile-fail/arbitrary_self_ambiguous.rs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(stderr.contains("error[E0034]"), "{stderr}");
}

#[test]
fn private_methods_are_rejected() {
    let output = compile("tests/compile-fail/private_associated_items.rs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert_eq!(stderr.matches("error[E0624]").count(), 3, "{stderr}");
    assert!(stderr.contains("due to 3 previous errors"), "{stderr}");
}

#[test]
fn custom_receiver_calls_do_not_require_the_feature_in_the_consumer() {
    let dir = std::env::temp_dir().join(format!("urc-custom-receiver-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("producer.rs"),
        r#"
        #![feature(arbitrary_self_types)]
        use std::ops::Deref;
        pub struct Ptr<T>(pub T);
        impl<T> Deref for Ptr<T> {
            type Target = T;
            fn deref(&self) -> &T { &self.0 }
        }
        pub struct Value;
        impl Value {
            pub fn get(self: &Ptr<Self>) {}
        }
        "#,
    )
    .unwrap();
    std::fs::write(
        dir.join("consumer.rs"),
        "pub fn call() { producer::Ptr(producer::Value).get(); }",
    )
    .unwrap();
    let build = |args: &[&str]| {
        support::output(
            Command::new(env!("CARGO_BIN_EXE_urc"))
                .env("RUSTC_BOOTSTRAP", "1")
                .current_dir(&dir)
                .args(["--edition=2021", "--crate-type=lib", "--emit=metadata"])
                .args(args),
            Duration::from_secs(120),
        )
        .unwrap()
    };
    let producer = build(&["producer.rs"]);
    assert!(
        producer.status.success(),
        "{}",
        String::from_utf8_lossy(&producer.stderr)
    );
    let consumer = build(&["consumer.rs", "--extern", "producer=libproducer.rmeta"]);
    std::fs::remove_dir_all(dir).unwrap();
    assert!(
        consumer.status.success(),
        "{}",
        String::from_utf8_lossy(&consumer.stderr)
    );
}

#[test]
fn coerce_pointee_rejects_invalid_wrapper_layouts() {
    let output = compile("tests/compile-fail/coerce_pointee_layout.rs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(stderr.contains("invalid pointer wrapper"), "{stderr}");
    assert!(stderr.contains("NotTransparent"), "{stderr}");
    assert!(stderr.contains("TwoPointers"), "{stderr}");
}

#[test]
fn crate_level_cfg_disables_collection_and_expansion() {
    let output = compile("tests/compile-pass/disabled_crate.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn plain_transmute_proofs_reject_invalid_bits_padding_and_sizes() {
    let output = compile("tests/compile-fail/plain_transmute_proofs.rs");
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    let native_layout = cfg!(any(
        all(
            target_arch = "x86_64",
            any(target_os = "linux", target_os = "macos")
        ),
        all(target_arch = "aarch64", target_os = "macos"),
    ));
    let expected = if native_layout { 10 } else { 5 };
    assert_eq!(stderr.matches("error[E0277]").count(), expected, "{stderr}");
}

#[test]
fn transmute_layout_proofs_reject_padding_provenance_and_invalid_tags() {
    let output = compile("tests/compile-fail/transmute_layout_proofs.rs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(stderr.matches("error[E0277]").count(), 6, "{stderr}");
}

#[test]
fn unknown_derives_are_errors() {
    for (fixture, name) in [
        ("unknown_derive", "Serialize"),
        ("unknown_derive", "Error"),
        ("unknown_local_derive", "missing::Derive"),
    ] {
        let output = compile(&format!("tests/compile-fail/{fixture}.rs"));
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success());
        let expected = format!("cannot find derive macro `{name}` in this scope");
        assert!(stderr.contains(&expected), "{stderr}");
    }
}

#[test]
fn macros_exported_from_bodies_resolve_in_dependents() {
    let stderr = compile_dependent(
        r#"
        const _: () = {
            fn hidden() {
                #[macro_export]
                macro_rules! from_function { ($t:item) => { $t } }
            }
            #[macro_export]
            macro_rules! from_const { ($t:item) => { $t } }
        };
        "#,
        r#"
        use producer::from_function;
        producer::from_const! { pub fn first() -> u8 { 1 } }
        from_function! { pub fn second() -> u8 { first() } }
        "#,
    );
    assert_eq!(stderr, "");
}

/// Compiles `consumer` against `producer`, and returns the consumer's diagnostics.
fn compile_dependent(producer: &str, consumer: &str) -> String {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "urc-dependent-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("producer.rs"), producer).unwrap();
    std::fs::write(dir.join("consumer.rs"), consumer).unwrap();
    let build = |args: &[&str]| {
        support::output(
            Command::new(env!("CARGO_BIN_EXE_urc"))
                .env("RUSTC_BOOTSTRAP", "1")
                .current_dir(&dir)
                .args(["--edition=2021", "--crate-type=lib", "--emit=metadata"])
                .args(args),
            Duration::from_secs(120),
        )
        .unwrap()
    };
    let output = build(&["producer.rs"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = build(&["consumer.rs", "--extern", "producer=libproducer.rmeta"]);
    std::fs::remove_dir_all(dir).unwrap();
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn boxed_closures_receive_the_nested_trait_object_signature() {
    let output = compile("tests/compile-pass/nested_boxed_once.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn compile(source: &str) -> std::process::Output {
    compile_with_edition(source, "2021")
}

fn compile_with_edition(source: &str, edition: &str) -> std::process::Output {
    compile_to(source, edition, "metadata")
}

fn compile_to(source: &str, edition: &str, emit: &str) -> std::process::Output {
    // Metadata fixtures must not leave artifacts in the repository root.
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let out_dir = std::env::temp_dir().join(format!(
        "urc-compile-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&out_dir).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join(source);
    let is_program = std::fs::read_to_string(&source)
        .unwrap()
        .contains("fn main");
    let kind = if is_program { "bin" } else { "lib" };
    let output = support::output(
        Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--edition", edition, "--emit", emit, "--crate-type", kind])
            .arg("--out-dir")
            .arg(&out_dir)
            .arg(source),
        Duration::from_secs(120),
    )
    .unwrap();
    std::fs::remove_dir_all(out_dir).unwrap();
    output
}

#[test]
fn producer_sysroot_aliases_are_scoped_to_their_crate() {
    let dir = std::env::temp_dir().join(format!("urc-producer-alias-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("producer.rs"),
        r#"
        #![no_std]
        extern crate alloc as private_alloc;
        extern crate self as owner;
        use private_alloc::alloc::Layout;
        pub type Number = u32;
        pub fn identity(value: owner::Number)->Number {value}
        pub fn layout()->Layout {Layout::new::<Number>()}
    "#,
    )
    .unwrap();
    std::fs::write(
        dir.join("consumer.rs"),
        "pub fn value()->u32 {let _=producer::layout();producer::identity(42)}\n",
    )
    .unwrap();
    let build = |name: &str, dependency: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
        command.env("RUSTC_BOOTSTRAP", "1");
        command
            .current_dir(&dir)
            .args(["--edition=2021", "--crate-type=lib", "--emit=metadata"]);
        if dependency {
            command.args(["--extern", "producer=libproducer.rmeta"]);
        }
        command.arg(format!("{name}.rs")).output().unwrap()
    };
    for (name, dependency) in [("producer", false), ("consumer", true)] {
        let output = build(name, dependency);
        assert!(
            output.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    std::fs::write(
        dir.join("consumer.rs"),
        "pub fn invalid()->private_alloc::alloc::Layout {producer::layout()}\n",
    )
    .unwrap();
    let output = build("consumer", true);
    assert!(
        !output.status.success(),
        "an explicit producer alias leaked to its consumer"
    );
    assert!(String::from_utf8_lossy(&output.stderr).contains("private_alloc"));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn std_reexports_core_unwind_auto_traits_and_their_negative_impls() {
    let output = compile("tests/compile-pass/unwind_auto_traits.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = compile("tests/compile-fail/unwind_auto_traits.rs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "mutable references and UnsafeCell acquired unwind safety"
    );
    assert!(
        stderr.contains("UnwindSafe") && stderr.contains("RefUnwindSafe"),
        "{stderr}"
    );
}

#[test]
fn pending_dependency_aliases_do_not_discover_namesake_crates() {
    let dir = std::env::temp_dir().join(format!("urc-pending-alias-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, source) in [
        (
            "foundation",
            "macro_rules! api {()=>{pub mod generated {pub const VALUE:u32=42;}};} api!();",
        ),
        (
            "wrapper",
            "extern crate foundation as model; pub use model::generated::VALUE;",
        ),
        (
            "consumer",
            "mod wrapper {} pub use ::wrapper as dep; pub fn value()->u32 {dep::VALUE}",
        ),
        (
            "decoy",
            "compile_error!(\"unrelated namesake crate was loaded\");",
        ),
    ] {
        std::fs::write(dir.join(format!("{name}.rs")), source).unwrap();
    }
    std::fs::write(
        dir.join("libmodel.rmeta"),
        format!(
            "URC_META\nsource={}\nedition=2021\n",
            dir.join("decoy.rs").display()
        ),
    )
    .unwrap();
    for (name, dependency) in [
        ("foundation", None),
        ("wrapper", Some("foundation")),
        ("consumer", Some("wrapper")),
    ] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
        command.env("RUSTC_BOOTSTRAP", "1");
        command.current_dir(&dir).args([
            "--edition=2021",
            "--crate-type=lib",
            "--emit=metadata",
            "-Ldependency=.",
        ]);
        if let Some(dependency) = dependency {
            command.args(["--extern", &format!("{dependency}=lib{dependency}.rmeta")]);
        }
        let output = command.arg(format!("{name}.rs")).output().unwrap();
        assert!(
            output.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn dependency_macros_require_imports_and_qualified_paths_do_not_fall_back() {
    let dir = std::env::temp_dir().join(format!("urc-macro-import-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("dep.rs"), r#"
        #![no_std]
        pub fn verify(value:u32) {assert!(value==42,"value: {}",value);}
        #[macro_export] macro_rules! panic {($($t:tt)*)=>{compile_error!("dependency panic leaked")};}
        #[macro_export] macro_rules! answer {()=>{42u32};}
        #[macro_export(local_inner_macros)] macro_rules! forward {($caller:ident)=>{{let no=false; if !no {answer!()+$caller!()} else {0}}};}
    "#).unwrap();
    let build = |name: &str, dependency: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
        command.env("RUSTC_BOOTSTRAP", "1");
        command
            .current_dir(&dir)
            .args(["--edition=2021", "--crate-type=lib", "--emit=metadata"]);
        if dependency {
            command.args(["--extern", "dep=libdep.rmeta"]);
        }
        command.arg(format!("{name}.rs")).output().unwrap()
    };
    let output = build("dep", false);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    for source in [
        "pub fn f()->! {panic!(\"correct std panic\")}",
        "#[macro_use] extern crate dep; pub fn f()->u32 {answer!()}",
        "pub fn f()->u32 {dep::answer!()}",
        "macro_rules! answer {()=>{false};} macro_rules! caller {()=>{1u32};} pub fn f()->u32 {dep::verify(42);dep::forward!(caller)}",
    ] {
        std::fs::write(dir.join("consumer.rs"), source).unwrap();
        let output = build("consumer", true);
        assert!(
            output.status.success(),
            "{source}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    for source in [
        "pub fn f(){missing::println!(\"bad\");}",
        "pub fn f()->u32 {answer!()}",
    ] {
        std::fs::write(dir.join("consumer.rs"), source).unwrap();
        let output = build("consumer", true);
        assert!(
            !output.status.success(),
            "unimported/incorrectly qualified macro was accepted: {source}"
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn built_in_derives_resolve_core_in_rust_2015() {
    let output = compile_with_edition("tests/compile-pass/derive_2015.rs", "2015");
    assert!(
        output.status.success(),
        "unexpected diagnostic:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn included_files_follow_the_crates_edition() {
    let output = compile_with_edition("tests/compile-pass/include_2015.rs", "2015");
    assert!(
        output.status.success(),
        "unexpected diagnostic:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn pending_imports_follow_later_macro_modules_and_glob_exports() {
    let output = compile("tests/compile-pass/import_fixed_point.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn explicit_sysroot_does_not_fall_back_to_another_installed_toolchain() {
    let dir = std::env::temp_dir().join(format!("urc-sysroot-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("input.rs");
    std::fs::write(
        &source,
        "#![no_std]\npub fn take(x: core::option::Option<u8>)->u8 {x.unwrap_or(0)}\n",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .args([
            "--edition=2021",
            "--crate-type=lib",
            "--emit=metadata",
            "--sysroot",
        ])
        .arg(&dir)
        .arg(&source)
        .arg("--out-dir")
        .arg(&dir)
        .output()
        .unwrap();
    assert!(
        !output.status.success(),
        "an absent explicit sysroot was silently replaced"
    );
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("core"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn unix_threads_have_a_safe_spawn_join_and_local_storage_surface() {
    let output = compile("tests/compile-pass/threading.rs");
    assert!(
        output.status.success(),
        "unexpected diagnostic:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn cast_targets_do_not_leak_into_branch_inference() {
    let output = compile("tests/compile-pass/cast_branch_inference.rs");
    assert!(
        output.status.success(),
        "unexpected diagnostic:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn later_uses_infer_const_generic_method_results() {
    let output = compile("tests/compile-pass/try_into_array_inference.rs");
    assert!(
        output.status.success(),
        "unexpected diagnostic:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn no_std_crate_can_explicitly_link_std() {
    let output = compile("tests/compile-pass/explicit_std.rs");
    assert!(
        output.status.success(),
        "unexpected diagnostic:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = compile("tests/compile-pass/implicit_core_shadow.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn standard_sync_primitives_have_the_expected_safe_surface() {
    let output = compile("tests/compile-pass/std_sync.rs");
    assert!(
        output.status.success(),
        "unexpected diagnostic:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn formatting_macros_keep_their_nested_delimiters_balanced() {
    let output = compile("tests/compile-pass/formatting_macros.rs");
    assert!(
        output.status.success(),
        "unexpected diagnostic:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn macro_repetitions_that_match_nothing_are_refused() {
    let dir = std::env::temp_dir().join(format!("urc-repetitions-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, matcher, refused) in [
        ("nested", "$($($i:ident)?)*", true),
        ("documentation", "$(\n/// text\n)+", true),
        ("visibility", "a [$($v:vis)*]", true),
        ("separated", "$($($i:ident)?),*", false),
        ("not_empty", "$($($i:ident)? ;)*", false),
    ] {
        let file = dir.join(format!("{name}.rs"));
        let source = format!("macro_rules! m {{ ({matcher}) => {{}} }}\nm! {{}}\nfn main() {{}}");
        let source = match name {
            "visibility" => source.replace("m! {}", "m! { a [] }"),
            "separated" => source.replace("m! {}", "m! { a, , b }"),
            _ => source,
        };
        std::fs::write(&file, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_urc"))
            .args(["--edition=2021", "--emit=metadata", "--out-dir"])
            .arg(&dir)
            .arg(file)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(!output.status.success(), refused, "{name}: {stderr}");
        assert_eq!(
            stderr.contains("repetition matches empty token tree"),
            refused,
            "{name}: {stderr}"
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn formatting_checks_trait_bounds_and_dynamic_counts() {
    let dir = std::env::temp_dir().join(format!("urc-format-types-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, source, diagnostic) in [
        (
            "display",
            "struct X; fn main(){let _=format_args!(\"{}\",X);}",
            "Display",
        ),
        (
            "width",
            "fn main(){let n=3u8;let _=format_args!(\"{:n$}\",1);}",
            "usize",
        ),
    ] {
        let file = dir.join(format!("{name}.rs"));
        std::fs::write(&file, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--edition=2021", "--emit=metadata", "--out-dir"])
            .arg(&dir)
            .arg(file)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && stderr.contains(diagnostic),
            "{stderr}"
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn inline_assembly_checks_safety_and_operands() {
    let dir = std::env::temp_dir().join(format!("urc-register-barrier-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, source, expected) in [
        (
            "input_unsafe",
            "fn main(){core::arch::asm!(\"# {}\",in(reg) 1usize,options(readonly,preserves_flags,nostack));}",
            "E0133",
        ),
        (
            "input_missing",
            "fn main(){unsafe{core::arch::asm!(\"# {}\",in(reg) missing,options(readonly,preserves_flags,nostack));}}",
            "cannot find",
        ),
        (
            "input_wide",
            "fn main(){let p=\"x\" as *const str;unsafe{core::arch::asm!(\"# {}\",in(reg) p,options(readonly,preserves_flags,nostack));}}",
            "reg",
        ),
        (
            "unsafe",
            "fn main(){let mut p=0 as *const u8;core::arch::asm!(\"/*{0}*/\",inout(reg) p);}",
            "E0133",
        ),
        (
            "missing",
            "fn main(){unsafe{core::arch::asm!(\"/*{0}*/\",inout(reg) missing);}}",
            "cannot find",
        ),
        (
            "immutable",
            "fn main(){let p=0 as *const u8;unsafe{core::arch::asm!(\"/*{0}*/\",inout(reg) p);}}",
            "immutable variable",
        ),
        (
            "wide",
            "fn main(){let mut p=\"x\" as *const str;unsafe{core::arch::asm!(\"/*{0}*/\",inout(reg) p);}}",
            "reg",
        ),
        (
            "aggregate",
            "fn main(){unsafe{core::arch::asm!(\"/*{0}*/\",in(reg) (1,2));}}",
            "cannot use value of type",
        ),
        (
            "unused",
            "fn main(){unsafe{core::arch::asm!(\"nop\",in(reg) 1);}}",
            "argument never used",
        ),
        (
            "unnamed",
            "fn main(){unsafe{core::arch::asm!(\"/*{x}*/\",in(reg) 1);}}",
            "there is no argument named `x`",
        ),
        (
            "exclusive",
            "fn main(){unsafe{core::arch::asm!(\"nop\",options(nomem,readonly));}}",
            "mutually exclusive",
        ),
        (
            "short_vreg",
            "#![feature(repr_simd)]\n#[repr(simd)] #[derive(Copy,Clone)] struct V([u8;4]);fn main(){let mut v=V([0;4]);unsafe{core::arch::asm!(\"/*{:v}*/\",inout(vreg) v);}}",
            "vreg",
        ),
        (
            "noncopy_vreg",
            "#![feature(repr_simd)]\n#[repr(simd)] struct V([u32;4]);fn main(){let mut v=V([0;4]);unsafe{core::arch::asm!(\"/*{:v}*/\",inout(vreg) v);}}",
            "implement Copy",
        ),
    ] {
        let file = dir.join(format!("{name}.rs"));
        std::fs::write(&file, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--edition=2021", "--emit=metadata", "--out-dir"])
            .arg(&dir)
            .arg(file)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && stderr.contains(expected),
            "{name}: {stderr}"
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn disjoint_impl_headers_do_not_pick_an_unknown_trait_argument() {
    let dir = std::env::temp_dir().join(format!("urc-disjoint-headers-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("main.rs");
    std::fs::write(&source,"trait Pick<T>{fn choose(&self);}\nstruct S;\nimpl Pick<u8> for S{fn choose(&self){}}\nimpl Pick<u16> for S{fn choose(&self){}}\nfn main(){S.choose();}\n").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .args(["--edition=2021", "--emit=metadata", "--out-dir"])
        .arg(&dir)
        .arg(source)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && stderr.contains("annotations needed"),
        "{stderr}"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn os_strings_and_paths_support_real_build_script_comparisons() {
    let output = compile("tests/compile-pass/os_paths.rs");
    assert!(
        output.status.success(),
        "unexpected diagnostic:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn source_metadata_carries_transitive_dependencies() {
    let dir = std::env::temp_dir().join(format!("urc-transitive-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let leaf = dir.join("leaf.rs");
    let middle = dir.join("middle.rs");
    let top = dir.join("top.rs");
    std::fs::write(&leaf, "pub fn leaf() -> u32 { 1 }").unwrap();
    std::fs::write(&middle, "pub fn middle() -> u32 { leaf::leaf() }").unwrap();
    std::fs::write(&top, "pub fn top() -> u32 { middle::middle() }").unwrap();

    let urc = env!("CARGO_BIN_EXE_urc");
    let build = |name: &str, source: &Path, dependency: Option<(&str, &Path)>| {
        let mut command = Command::new(urc);
        command.env("RUSTC_BOOTSTRAP", "1");
        command
            .args([
                "--edition",
                "2021",
                "--crate-name",
                name,
                "--crate-type",
                "lib",
            ])
            .args(["--emit", "metadata", "--out-dir"])
            .arg(&dir)
            .arg("-L")
            .arg(format!("dependency={}", dir.display()));
        if let Some((dependency_name, dependency_path)) = dependency {
            command
                .arg("--extern")
                .arg(format!("{dependency_name}={}", dependency_path.display()));
        }
        command.arg(source).output().unwrap()
    };

    assert!(build("leaf", &leaf, None).status.success());
    let leaf_meta = dir.join("libleaf.rmeta");
    let middle_output = build("middle", &middle, Some(("leaf", &leaf_meta)));
    assert!(
        middle_output.status.success(),
        "{}",
        String::from_utf8_lossy(&middle_output.stderr)
    );
    let middle_meta = dir.join("libmiddle.rmeta");
    let top_output = build("top", &top, Some(("middle", &middle_meta)));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        top_output.status.success(),
        "{}",
        String::from_utf8_lossy(&top_output.stderr)
    );
}

#[test]
fn raw_static_addresses_and_safe_foreign_statics_follow_rust_safety() {
    let output = compile_with_edition("tests/compile-fail/static_access.rs", "2024");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert_eq!(stderr.matches("error[E0133]").count(), 2, "{stderr}");
    assert!(stderr.contains("use of mutable static"), "{stderr}");
    assert!(stderr.contains("use of extern static"), "{stderr}");
}

#[test]
fn unsafe_operations_require_unsafe_context() {
    let output = compile("tests/compile-fail/unsafe_inline_asm.rs");

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("error[E0133]: use of inline assembly is unsafe"),
        "unexpected diagnostic:\n{stderr}"
    );
}

#[test]
fn named_crate_discovery_does_not_use_the_working_directory_as_a_source_root() {
    let dir = std::env::temp_dir().join(format!("urc-discovery-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    // The consumer's working directory is a different package with its own library.
    std::fs::write(
        dir.join("src/lib.rs"),
        "compile_error!(\"wrong source root\");",
    )
    .unwrap();
    let dependency = dir.join("dependency.rs");
    std::fs::write(&dependency, "pub fn value() -> u32 { 42 }").unwrap();
    let metadata = format!("URC_META\nsource={}\nedition=2021\n", dependency.display());
    std::fs::write(dir.join("libdiscovery_dependency-test.rmeta"), metadata).unwrap();
    std::fs::write(
        dir.join("consumer.rs"),
        "use discovery_dependency::value; pub fn answer() -> u32 { value() }",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .current_dir(&dir)
        .args([
            "--edition=2021",
            "--crate-type=lib",
            "--emit=metadata",
            "-L",
            "dependency=.",
            "consumer.rs",
        ])
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn local_macro_and_value_imports_do_not_load_namesake_registry_crates() {
    let dir = std::env::temp_dir().join(format!("urc-import-namespaces-{}", std::process::id()));
    for name in ["urc_namespace_macro", "urc_namespace_value"] {
        let source_dir = dir.join(format!("registry/src/test-index/{name}-1.0.0/src"));
        std::fs::create_dir_all(&source_dir).unwrap();
        std::fs::write(
            source_dir.join("lib.rs"),
            "compile_error!(\"unrelated crate loaded\");",
        )
        .unwrap();
    }
    std::fs::write(
        dir.join("consumer.rs"),
        r#"
        #[macro_export]
        macro_rules! urc_namespace_macro { () => { 42_u32 }; }
        mod exports {
            pub fn urc_namespace_value() -> u32 { 7 }
            pub use urc_namespace_macro;
            pub use urc_namespace_value as value;
        }
        pub fn answer() -> u32 {
            exports::urc_namespace_macro!() + exports::value()
        }
    "#,
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .current_dir(&dir)
        .env("CARGO_HOME", &dir)
        .args([
            "--edition=2021",
            "--crate-type=lib",
            "--emit=metadata",
            "consumer.rs",
        ])
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn source_metadata_is_independent_of_the_consumers_working_directory() {
    let dir = std::env::temp_dir().join(format!("urc-cross-directory-{}", std::process::id()));
    for package in ["leaf", "middle", "top"] {
        std::fs::create_dir_all(dir.join(package).join("src")).unwrap();
    }
    std::fs::write(dir.join("leaf/src/lib.rs"), "pub fn value() -> u32 { 42 }").unwrap();
    std::fs::write(
        dir.join("middle/src/lib.rs"),
        "pub fn value() -> u32 { leaf::value() }",
    )
    .unwrap();
    std::fs::write(
        dir.join("top/src/lib.rs"),
        "pub fn value() -> u32 { middle::value() }",
    )
    .unwrap();
    let build = |package: &str, dependency: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
        command.env("RUSTC_BOOTSTRAP", "1");
        command.current_dir(dir.join(package)).args([
            "--edition=2021",
            "--crate-type=lib",
            "--emit=metadata",
            "--crate-name",
            package,
        ]);
        if let Some(dependency) = dependency {
            command.arg("--extern").arg(format!(
                "{dependency}=../{dependency}/lib{dependency}.rmeta"
            ));
        }
        command.arg("src/lib.rs").output().unwrap()
    };
    let leaf = build("leaf", None);
    assert!(
        leaf.status.success(),
        "{}",
        String::from_utf8_lossy(&leaf.stderr)
    );
    let middle = build("middle", Some("leaf"));
    assert!(
        middle.status.success(),
        "{}",
        String::from_utf8_lossy(&middle.stderr)
    );
    let top = build("top", Some("middle"));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        top.status.success(),
        "{}",
        String::from_utf8_lossy(&top.stderr)
    );
}

#[test]
fn workspace_pointer_array_callback_and_shift_inference() {
    let output = compile("tests/compile-pass/workspace_inference.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn expression_fragments_can_forward_literals() {
    let output = compile("tests/compile-pass/forwarded_literals.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn forwarding_an_expression_does_not_make_it_a_literal() {
    let output = compile("tests/compile-fail/forwarded_nonliteral.rs");
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("expected a literal"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn linker_standard_library_interfaces() {
    let output = compile("tests/compile-pass/linker_std.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn private_macros_can_be_reexported_to_sibling_glob_imports() {
    let output = compile("tests/compile-pass/macro_reexport_glob.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn later_arguments_determine_associated_type_equalities() {
    let output = compile("tests/compile-pass/projection_arguments.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = compile("tests/compile-fail/projection_arguments.rs");
    assert!(
        !output.status.success(),
        "an incompatible associated type was accepted"
    );
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("mismatched types"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn late_no_std_dependencies_do_not_change_the_consumers_prelude() {
    let dir = std::env::temp_dir().join(format!("urc-crate-preludes-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let dependency = dir.join("dependency.rs");
    std::fs::write(&dependency, "#![no_std] pub fn value() -> u8 { 42 }").unwrap();
    std::fs::write(
        dir.join("liblate_dependency-test.rmeta"),
        format!("URC_META\nsource={}\nedition=2015\n", dependency.display()),
    )
    .unwrap();
    std::fs::write(
        dir.join("consumer.rs"),
        r#"
        use late_dependency;
        pub fn value(bytes: &[u8]) -> (String, [u8; 4]) {
            let _ = late_dependency::value();
            ("name".to_string(), bytes.try_into().unwrap())
        }
    "#,
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .current_dir(&dir)
        .args([
            "--edition=2024",
            "--crate-type=lib",
            "--emit=metadata",
            "-L",
            "dependency=.",
            "consumer.rs",
        ])
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn generic_forwarding_keeps_distinct_iterator_bounds() {
    let output = compile("tests/compile-pass/generic_forwarding.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn macro_imports_do_not_expose_private_modules_with_the_same_name() {
    let dir = std::env::temp_dir().join(format!("urc-private-namespace-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("dependency.rs"),
        r#"
        mod dependency {}
        #[macro_export] macro_rules! dependency { () => { 42_u32 }; }
        pub mod ule { pub trait Marker {} }
    "#,
    )
    .unwrap();
    std::fs::write(
        dir.join("consumer.rs"),
        r#"
        use dependency::{dependency, ule::Marker};
        pub fn value() -> u32 { dependency!() }
        pub fn bounded<T: Marker>() {}
    "#,
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .current_dir(&dir)
        .args([
            "--edition=2021",
            "--crate-type=lib",
            "--emit=metadata",
            "--extern",
            "dependency=dependency.rs",
            "consumer.rs",
        ])
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn transitive_metadata_preserves_dependency_renames() {
    let dir = std::env::temp_dir().join(format!("urc-renamed-deps-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("leaf.rs"),
        "pub struct Value; pub fn value() -> Value { Value }",
    )
    .unwrap();
    std::fs::write(
        dir.join("middle.rs"),
        "pub use renamed::Value; pub fn value() -> Value { renamed::value() }",
    )
    .unwrap();
    std::fs::write(
        dir.join("top.rs"),
        "pub fn value() -> canonical::Value { middle::value() }",
    )
    .unwrap();
    let build = |name: &str, dependency: Option<(&str, &str)>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
        command.env("RUSTC_BOOTSTRAP", "1");
        command.current_dir(&dir).args([
            "--edition=2021",
            "--crate-type=lib",
            "--emit=metadata",
            "--crate-name",
            name,
        ]);
        if let Some((alias, crate_name)) = dependency {
            command.arg("--extern").arg(format!(
                "{alias}={}",
                dir.join(format!("lib{crate_name}.rmeta")).display()
            ));
        }
        if name == "top" {
            command
                .arg("--extern")
                .arg(format!("canonical={}", dir.join("libleaf.rmeta").display()));
        }
        command.arg(format!("{name}.rs")).output().unwrap()
    };
    for (name, dependency) in [
        ("leaf", None),
        ("middle", Some(("renamed", "leaf"))),
        ("top", Some(("middle", "middle"))),
    ] {
        let output = build(name, dependency);
        assert!(
            output.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn boxed_trait_objects_support_consuming_receivers() {
    let output = compile("tests/compile-pass/boxed_object_receiver.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = compile("tests/compile-fail/boxed_object_receiver.rs");
    assert!(
        !output.status.success(),
        "a borrowed trait object cannot satisfy a boxed receiver"
    );
}

#[test]
fn nested_iterator_projections_resolve_before_collect() {
    let output = compile("tests/compile-pass/nested_iterator_projection.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = compile("tests/compile-fail/nested_iterator_projection.rs");
    assert!(
        !output.status.success(),
        "collecting u32 items into Vec<String> was accepted"
    );
}

#[test]
fn mutable_reference_captures_distinguish_reborrows_moves_and_shared_reads() {
    let output = compile("tests/compile-pass/mutable_reference_capture.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = compile("tests/compile-fail/mutable_reference_capture.rs");
    assert!(
        !output.status.success(),
        "a shared capture requiring Sync was accepted for T: Send"
    );
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("core::marker::Send"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("core::ops::function::FnMut"),
        "consuming a captured FnOnce closure must prevent FnMut"
    );
}

#[test]
fn recursive_auto_traits_are_coinductive_without_accepting_negative_impls() {
    let output = compile("tests/compile-pass/recursive_auto_traits.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = compile("tests/compile-fail/recursive_auto_traits.rs");
    assert!(
        !output.status.success(),
        "Rc must prevent recursive owning types from implementing Send"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        ["BadA", "BadB", "Mid", "Leaf"]
            .iter()
            .all(|name| stderr.contains(name)),
        "{stderr}"
    );
    let output = compile("tests/compile-fail/ordinary_trait_cycle.rs");
    assert!(
        !output.status.success(),
        "ordinary trait cycles must not be accepted coinductively"
    );
}

#[test]
fn branch_coercion_preserves_try_inference_obligations() {
    let output = compile("tests/compile-pass/branch_try_inference.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = compile("tests/compile-fail/branch_try_inference.rs");
    assert!(
        !output.status.success(),
        "a missing error conversion was accepted"
    );
}

#[test]
fn nested_layer_projections_reuse_closed_answers() {
    let output = compile("tests/compile-pass/nested_layers.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn comparisons_allow_different_enum_instantiations() {
    let output = compile("tests/compile-pass/heterogeneous_comparison.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn trait_associated_bounds_do_not_cache_temporary_cycle_answers() {
    let output = compile("tests/compile-pass/trait_predicate_cycle.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn forwarded_tokens_keep_their_source_edition() {
    let dir = std::env::temp_dir().join(format!("urc-macro-editions-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("producer.rs"),
        r#"
        #[macro_export] macro_rules! relay { ($($tt:tt)*) => { $($tt)* }; }
        #[macro_export] macro_rules! modern { () => { async { 1u32 } }; }
    "#,
    )
    .unwrap();
    std::fs::write(
        dir.join("consumer.rs"),
        r#"
        extern crate producer;
        producer::relay! {
            pub fn legacy() -> ::std::result::Result<u32, ()> {
                try!(Ok(()));
                Ok(1)
            }
        }
        pub fn modern() { let _ = producer::modern!(); }
    "#,
    )
    .unwrap();
    let producer = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .current_dir(&dir)
        .args([
            "--edition=2021",
            "--crate-type=lib",
            "--emit=metadata",
            "producer.rs",
        ])
        .output()
        .unwrap();
    assert!(
        producer.status.success(),
        "{}",
        String::from_utf8_lossy(&producer.stderr)
    );
    let consumer = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .current_dir(&dir)
        .args([
            "--edition=2015",
            "--crate-type=lib",
            "--emit=metadata",
            "--extern",
            "producer=libproducer.rmeta",
            "consumer.rs",
        ])
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        consumer.status.success(),
        "{}",
        String::from_utf8_lossy(&consumer.stderr)
    );
    assert!(
        !compile_with_edition("tests/compile-fail/try_2018.rs", "2018")
            .status
            .success()
    );
}

#[test]
fn environment_mutation_follows_callers_edition_safety() {
    for edition in ["2015", "2021"] {
        let output = compile_with_edition("tests/compile-pass/environment_mutation.rs", edition);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let output = compile_with_edition("tests/compile-pass/environment_mutation.rs", "2024");
    assert!(
        !output.status.success(),
        "Rust 2024 environment mutation requires unsafe"
    );
    assert!(String::from_utf8_lossy(&output.stderr).contains("E0133"));
    let output = compile_with_edition("tests/compile-pass/environment_mutation_2024.rs", "2024");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = compile_with_edition("tests/compile-fail/unsafe_function_call.rs", "2021");
    assert!(
        !output.status.success(),
        "ordinary unsafe functions stay unsafe in legacy editions"
    );
    assert!(String::from_utf8_lossy(&output.stderr).contains("E0133"));
}

#[test]
fn native_targets_are_validated_without_restricting_metadata_checks() {
    let dir = std::env::temp_dir().join(format!("urc-native-targets-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("empty.rs");
    std::fs::write(&source, "fn main() {}\n").unwrap();
    let build = |target: &str, emit: &str| {
        Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--target", target, "--emit", emit, "--out-dir"])
            .arg(&dir)
            .arg(&source)
            .output()
            .unwrap()
    };
    for target in ["aarch64-unknown-linux-gnu", "riscv64gc-unknown-linux-gnu"] {
        let output = build(target, "obj");
        assert!(!output.status.success());
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("native code generation") && stderr.contains(target),
            "{stderr}"
        );
        assert!(
            !dir.join("empty").exists(),
            "an unsupported target must not produce an ELF object"
        );
        let output = build(target, "metadata");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    for (target, cpu) in [
        ("aarch64-apple-darwin", 0x0100000c_u32),
        ("x86_64-apple-darwin", 0x01000007),
    ] {
        let output = build(target, "obj");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let object = std::fs::read(dir.join("empty")).unwrap();
        assert_eq!(&object[..4], &0xfeedfacf_u32.to_le_bytes());
        assert_eq!(&object[4..8], &cpu.to_le_bytes());
    }
    let output = build("x86_64-unknown-linux-gnu", "obj");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        std::fs::read(dir.join("empty"))
            .unwrap()
            .starts_with(b"\x7fELF")
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn iterator_monomorphization_does_not_leak_inference_variables() {
    let dir = std::env::temp_dir().join(format!("urc-native-iterator-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .args([
            "--target",
            "x86_64-unknown-linux-gnu",
            "--emit",
            "obj",
            "-C",
            "overflow-checks=off",
            "--out-dir",
        ])
        .arg(&dir)
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/compile-pass/native_iterator.rs"))
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !stderr.contains("panicked") && !stderr.contains("index out of bounds: the len"),
        "{stderr}"
    );
    // Native collection must finish inference before it reaches the remaining
    // allocation/constant-evaluation gaps, and report a normal diagnostic.
    // Parallel codegen may encounter either category first and stops there.
    assert!(!stderr.contains("type annotations needed"), "{stderr}");
    assert!(
        output.status.success()
            || (output.status.code() == Some(1)
                && (stderr.contains("isn't supported yet")
                    || stderr.contains("can't evaluate the constant"))),
        "{stderr}"
    );
}

#[test]
fn dependency_body_pruning_preserves_opaque_and_async_semantics() {
    let dir = std::env::temp_dir().join(format!("urc-signature-bodies-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("dep.rs"),
        r#"
        pub fn mapper()->impl Fn(u32)->u32 { |n|n+1 }
        pub fn not_send()->impl Fn()->u32 {
            let data=std::rc::Rc::new(42_u32);
            move || *data
        }
        pub async fn value()->u32 {42}
    "#,
    )
    .unwrap();
    std::fs::write(
        dir.join("good.rs"),
        r#"
        fn require<T:Send>(_:T) {}
        pub fn use_it()->u32 {require(dep::mapper());dep::mapper()(2)}
        pub async fn future()->u32 {dep::value().await}
    "#,
    )
    .unwrap();
    std::fs::write(
        dir.join("bad.rs"),
        r#"
        fn require<T:Send>(_:T) {}
        pub fn reject(){require(dep::not_send());}
    "#,
    )
    .unwrap();
    let build = |name: &str, dependency: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
        command.env("RUSTC_BOOTSTRAP", "1");
        command
            .current_dir(&dir)
            .args(["--edition=2021", "--crate-type=lib", "--emit=metadata"]);
        if dependency {
            command.args(["--extern", "dep=libdep.rmeta"]);
        }
        command.arg(format!("{name}.rs")).output().unwrap()
    };
    for (name, dependency) in [("dep", false), ("good", true)] {
        let output = build(name, dependency);
        assert!(
            output.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let output = build("bad", true);
    assert!(
        !output.status.success(),
        "an opaque closure capturing Rc must not become Send"
    );
    assert!(String::from_utf8_lossy(&output.stderr).contains("Send"));
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn unsupported_requested_panic_bodies_stop_before_codegen() {
    let dir = std::env::temp_dir().join(format!("urc-requested-panic-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("checked.rs");
    let original = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ui/minicore.rs");
    let minicore = dir.join("minicore.rs");
    let text = std::fs::read_to_string(original).unwrap();
    // The fixture supplies an unsupported implementation of this one handler.
    std::fs::write(
        &minicore,
        text.lines()
            .filter(|line| !line.contains("panic_const_add_overflow ="))
            .collect::<Vec<_>>()
            .join("\n"),
    )
    .unwrap();
    let mut text = format!("#[path={minicore:?}] mod minicore;\nuse minicore::*;\n");
    text.insert_str(0,"#![feature(no_core,lang_items,auto_traits,rustc_attrs,unboxed_closures,intrinsics,decl_macro)]\n#![no_core]\n");
    text.push_str(
        r#"
        #[rustc_builtin_macro] macro asm($($tokens:tt)*) {}
        #[lang="panic_const_add_overflow"] fn overflow()->! {
            unsafe {asm!("nop", in("k0") 1u64);} loop {}
        }
        #[no_mangle] pub extern "C" fn sum(a:u64,b:u64)->u64 {a+b}
    "#,
    );
    std::fs::write(&source, text).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .args([
            "--crate-type=lib",
            "--emit=obj",
            "--target=x86_64-unknown-linux-gnu",
            "-Coverflow-checks=on",
            "--out-dir",
        ])
        .arg(&dir)
        .arg(&source)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!stderr.contains("panicked"), "{stderr}");
    assert!(
        output.status.code() == Some(1) && stderr.contains("only be used as a clobber"),
        "{stderr}"
    );
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn backend_errors_cancel_remaining_codegen_and_emit_no_object() {
    let dir = std::env::temp_dir().join(format!("urc-codegen-stop-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let minicore = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ui/minicore.rs");
    let mut text = format!(
        "#![feature(no_core,lang_items,auto_traits,rustc_attrs,unboxed_closures,intrinsics,decl_macro)]\n#![no_core]\n#[path={minicore:?}] mod minicore;\nuse minicore::*;\n"
    );
    text.push_str(
        r#"extern "rust-intrinsic" {#[rustc_intrinsic] fn unsupported_backend<T>(x:T)->T;}"#,
    );
    for index in 0..64 {
        text.push_str(&format!(
            "#[no_mangle] pub fn fail_{index}()->u64 {{unsafe{{unsupported_backend(42u64)}}}}\n"
        ));
    }
    let source = dir.join("fail.rs");
    std::fs::write(&source, text).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .args(["--crate-type=lib", "--emit=obj", "--out-dir"])
        .arg(&dir)
        .arg(source)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    // Enough to be useful, but not every one of the 64. Workers stop at slightly
    // different times.
    let reported = stderr.matches("intrinsic `unsupported_backend`").count();
    assert!((1..64).contains(&reported), "{stderr}");
    assert!(
        !dir.join("fail.o").exists(),
        "failed codegen wrote an object"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn pipelined_interfaces_are_provisional_until_validation_succeeds() {
    let dir = std::env::temp_dir().join(format!("urc-interface-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("producer.rs");
    let metadata = dir.join("libproducer.rmeta");
    let dep_info = dir.join("producer.d");
    let build = |pipeline: bool| {
        Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .env("URC_PIPELINED_INTERFACE", if pipeline { "1" } else { "0" })
            .args([
                "--crate-type=lib",
                "--crate-name=producer",
                "--edition=2021",
                "--emit=dep-info,metadata",
                "--json=artifacts",
                "--out-dir",
            ])
            .arg(&dir)
            .arg(&source)
            .output()
            .unwrap()
    };
    std::fs::write(&source, "pub fn value() -> u32 { 42 }").unwrap();
    let normal = build(false);
    assert!(
        normal.status.success(),
        "{}",
        String::from_utf8_lossy(&normal.stderr)
    );
    let expected = std::fs::read(&metadata).unwrap();
    let early = build(true);
    assert!(
        early.status.success(),
        "{}",
        String::from_utf8_lossy(&early.stderr)
    );
    assert_eq!(std::fs::read(&metadata).unwrap(), expected);
    let events = String::from_utf8_lossy(&early.stderr);
    assert!(
        events.find("\"emit\":\"dep-info\"").unwrap()
            < events.find("\"emit\":\"metadata\"").unwrap(),
        "{events}"
    );
    std::fs::write(&source, "pub fn value() -> u32 { false }").unwrap();
    let invalid = build(true);
    assert!(!invalid.status.success());
    let stderr = String::from_utf8_lossy(&invalid.stderr);
    // The interface event precedes type checking, but never signifies success.
    let event = stderr.find("\"emit\":\"metadata\"").expect(&stderr);
    let error = stderr.find("error[E0308]").expect(&stderr);
    assert!(event < error, "{stderr}");
    assert!(!metadata.exists());
    assert!(!dep_info.exists());
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn exact_companion_metadata_works_before_its_archive_exists() {
    let dir = std::env::temp_dir().join(format!("urc-companion-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("dependency.rs");
    std::fs::write(
        &source,
        r#"
        #[cfg(feature = "selected")] pub fn value() -> u32 { 42 }
        #[cfg(not(feature = "selected"))] pub fn value() -> bool { false }
        pub async fn edition_marker() {}
    "#,
    )
    .unwrap();
    let metadata = dir.join("liboriginal-version2.rmeta");
    std::fs::write(
        &metadata,
        format!(
            "URC_META\nsource={}\nedition=2021\ncfg=feature=\"selected\"\n",
            source.display()
        ),
    )
    .unwrap();
    let decoy = dir.join("decoy.rs");
    std::fs::write(&decoy, "compile_error!(\"wrong dependency version\");").unwrap();
    std::fs::write(
        dir.join("librenamed-version1.rmeta"),
        format!("URC_META\nsource={}\nedition=2015\n", decoy.display()),
    )
    .unwrap();
    let consumer = dir.join("consumer.rs");
    std::fs::write(&consumer, "pub fn answer() -> u32 { renamed::value() }").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .args([
            "--crate-type=lib",
            "--edition=2021",
            "--emit=metadata",
            "--out-dir",
        ])
        .arg(&dir)
        .arg("--extern")
        .arg(format!(
            "renamed={}",
            metadata.with_extension("rlib").display()
        ))
        .arg("-L")
        .arg(format!("dependency={}", dir.display()))
        .arg(consumer)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn dependency_signature_parsing_retains_api_affecting_bodies() {
    let dir = std::env::temp_dir().join(format!("urc-interface-bodies-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let dependency = dir.join("dependency.rs");
    std::fs::write(
        &dependency,
        r#"
        pub const fn size() -> usize { 3 }
        pub async fn later() -> u32 { 7 }
        pub fn values() -> impl Iterator<Item=u32> { [7_u32].into_iter() }
        pub trait Read { fn value() -> u32 { 7 } }
        pub struct Value;
        fn register() { impl Read for Value {} }
        fn register_macro() {
            #[macro_export] macro_rules! number { () => {7_u32}; }
        }
        pub fn inert() -> u32 { let mut x=0; for i in 0..4 { x+=i; } x+1 }
        pub fn inner() -> u32 { #![allow(unused)] 7 }
    "#,
    )
    .unwrap();
    let build = |source: &Path, name: &str, dependency: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
        command.env("RUSTC_BOOTSTRAP", "1");
        command
            .args([
                "--edition=2021",
                "--crate-type=lib",
                "--emit=metadata",
                "--crate-name",
            ])
            .arg(name)
            .arg("--out-dir")
            .arg(&dir);
        if dependency {
            command.arg("--extern").arg(format!(
                "dependency={}",
                dir.join("libdependency.rmeta").display()
            ));
        }
        command.arg(source).output().unwrap()
    };
    let producer = build(&dependency, "dependency", false);
    assert!(
        producer.status.success(),
        "{}",
        String::from_utf8_lossy(&producer.stderr)
    );
    let consumer = dir.join("consumer.rs");
    std::fs::write(&consumer, r#"
        use dependency::Read;
        pub fn answer() -> u32 {
            let _: [u8;dependency::size()] = [0;3];
            let _ = dependency::later();
            let _: u32 = dependency::values().next().unwrap();
            dependency::number!() + dependency::Value::value() + dependency::inert() + dependency::inner()
        }
    "#).unwrap();
    let output = build(&consumer, "consumer", true);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn method_candidate_caches_follow_block_scopes_and_object_bounds() {
    let output = compile("tests/compile-pass/method_candidate_scopes.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn rigid_parameters_keep_blanket_aliased_and_reference_impl_candidates() {
    let output = compile("tests/compile-pass/rigid_trait_candidates.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn async_futures_reject_unpin_and_non_send_captures() {
    let dir = std::env::temp_dir().join(format!("urc-future-bounds-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, source, expected) in [
        (
            "unpin",
            "fn need<T: Unpin>(_: T) {} fn main() { need(async { 1u32 }); }",
            "Unpin",
        ),
        (
            "send",
            "fn need<T: Send>(_: T) {} fn main() { let value = std::rc::Rc::new(1u32); need(async move { value }); }",
            "Send",
        ),
    ] {
        let file = dir.join(format!("{name}.rs"));
        std::fs::write(&file, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--edition=2021", "--emit=metadata", "--out-dir"])
            .arg(&dir)
            .arg(&file)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && stderr.contains(expected),
            "{name}: {stderr}"
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn closure_kinds_learned_late_are_still_checked() {
    let output = compile("tests/compile-fail/late_closure_kind.rs");
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("core::ops::function::Fn<()>"), "{stderr}");
}

#[test]
fn transparent_macros_resolve_dollar_crate_in_the_crate_they_expand_in() {
    let root = std::env::temp_dir().join(format!("urc-transparent-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(
        root.join("a.rs"),
        r#"#![feature(decl_macro, rustc_attrs)]
        #![allow(internal_features)]
        mod private { pub(crate) struct Number { pub n: u32 } }
        #[rustc_macro_transparency = "transparent"]
        macro early() { if let Some(x) = value { return x + $crate::private::Number { n: 3 }.n; } }
        pub fn generic<T>(value: Option<u32>, _: T) -> u32 { early!(); 7 }"#,
    )
    .unwrap();
    std::fs::write(
        root.join("b.rs"),
        "fn main() { assert_eq!(a::generic(Some(4), 'c') + a::generic(None, 0), 14); }",
    )
    .unwrap();
    let urc = |args: &[&str]| {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .current_dir(&root)
            .arg("--edition=2024")
            .args(args)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    };
    urc(&["--crate-type=rlib", "--crate-name=a", "a.rs"]);
    urc(&["b.rs", "--extern", "a=liba.rlib"]);
    let status = std::process::Command::new(root.join("b")).status().unwrap();
    assert!(status.success());
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn invalid_method_scopes_and_closure_coercions_match_rustc_codes() {
    for (fixture, code, count) in [
        ("methods_of_unimported_traits", "E0599", 2),
        ("capturing_closure_to_fn", "E0308", 1),
    ] {
        let output = compile(&format!("tests/compile-fail/{fixture}.rs"));
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{fixture}");
        assert_eq!(
            stderr.matches(&format!("error[{code}]")).count(),
            count,
            "{stderr}"
        );
    }
}

#[test]
fn endless_types_are_errors() {
    let directory = std::env::temp_dir().join(format!("urc-endless-types-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    for (name, source, error) in [
        (
            "wider",
            "trait Endless { fn go(&self); }
             impl<T> Endless for T { fn go(&self) { (self, self).go(); } }
             fn main() { ().go(); }",
            "reached the recursion limit while instantiating `wider::",
        ),
        (
            "deeper",
            "fn go<T: Iterator>(mut it: T, more: bool) { it.next(); if more { go(&mut it, more) } }
             fn main() { go(None::<()>.into_iter(), std::env::args().len() > 5); }",
            "reached the recursion limit while instantiating `",
        ),
        (
            "itself",
            "trait Has { type Part; }
             impl Has for () { type Part = Whole<()>; }
             struct Whole<T: Has>(T::Part);
             fn take<T: Has>(_: Option<Whole<T>>) {}
             fn main() { take::<()>(None); }",
            "cycle detected when computing layout of `itself::Whole<()>`",
        ),
    ] {
        let file = directory.join(format!("{name}.rs"));
        std::fs::write(&file, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_urc"))
            .arg(&file)
            .arg("-o")
            .arg(directory.join(name))
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{stderr}");
        assert!(stderr.contains(error), "{stderr}");
    }
    std::fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn moves_and_borrows_are_checked() {
    refused_where_marked("tests/compile-fail/moves_and_borrows.rs");
    refused_where_marked("tests/compile-fail/borrows_of_parts.rs");
}

#[test]
fn matches_are_checked() {
    refused_where_marked("tests/compile-fail/matches.rs");
}

#[test]
fn items_are_checked() {
    refused_where_marked("tests/compile-fail/items.rs");
}

#[test]
fn lifetimes_are_declared() {
    refused_where_marked("tests/compile-fail/lifetimes.rs");
}

#[test]
fn dangling_references_are_refused() {
    refused_where_marked("tests/compile-fail/dangling.rs");
}

#[test]
fn borrows_go_on_through_calls() {
    refused_where_marked("tests/compile-fail/borrows_through_calls.rs");
}

#[test]
fn borrows_go_on_through_closures() {
    refused_where_marked("tests/compile-fail/borrows_through_closures.rs");
    refused_where_marked("tests/compile-fail/escaping_closures.rs");
}

#[test]
fn type_parameters_live_long_enough() {
    refused_where_marked("tests/compile-fail/parameters_that_outlive.rs");
}

#[test]
fn what_never_ends_is_refused() {
    refused_where_marked("tests/compile-fail/what_never_ends.rs");
    refused_where_marked("tests/compile-fail/opaque_in_itself.rs");
    refused_where_marked("tests/compile-fail/macros_without_end.rs");
}

#[test]
fn constants_that_fail_for_a_type_are_refused() {
    refused_where_marked_as("tests/compile-fail/constants_of_instances.rs", "obj");
    refused_where_marked("tests/compile-fail/invalid_constants.rs");
}

#[test]
fn values_and_impls_that_do_not_fit_are_refused() {
    refused_where_marked("tests/compile-fail/lost_values.rs");
    refused_where_marked("tests/compile-fail/conflicting_impls.rs");
}

#[test]
fn programs_have_a_main() {
    refused_where_marked("tests/compile-fail/main_that_returns_a_number.rs");
    refused_where_marked("tests/compile-fail/no_main.rs");
}

#[test]
fn borrows_go_on_until_a_drop() {
    refused_where_marked("tests/compile-fail/borrows_until_drop.rs");
}

#[test]
fn lifetimes_are_what_signatures_say() {
    refused_where_marked("tests/compile-fail/lifetimes_of_signatures.rs");
    refused_where_marked("tests/compile-fail/written_lifetimes.rs");
}

/// The errors are those of the lines with `//~ CODE`, or `//~ ERROR` for one without a code, and
/// no others.
fn refused_where_marked(fixture: &str) {
    refused_where_marked_as(fixture, "metadata");
}

fn refused_where_marked_as(fixture: &str, emit: &str) {
    let source = std::fs::read_to_string(fixture).unwrap();
    let expected: Vec<(usize, &str)> = (1..)
        .zip(source.lines())
        .filter_map(|(line, text)| Some((line, text.split_once("//~ ")?.1)))
        .flat_map(|(line, codes)| codes.split(' ').map(move |code| (line, code)))
        .collect();
    let output = compile_to(fixture, "2021", emit);
    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    let mut found = Vec::new();
    let mut lines = stderr.lines();
    while let Some(line) = lines.next() {
        let code = match line.strip_prefix("error[").and_then(|l| l.split_once(']')) {
            Some((code, _)) => code,
            None if line.starts_with("error: ") => "ERROR",
            None => continue,
        };
        if let Some(place) = lines.next().filter(|place| place.contains("-->")) {
            let line = place.rsplit(':').nth(1).unwrap();
            found.push((line.parse().unwrap(), code));
        }
    }
    found.sort_unstable();
    assert_eq!(found, expected, "{stderr}");
}
