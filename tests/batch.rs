use std::path::PathBuf;
use std::process::Command;

fn success(command: &mut Command) -> std::process::Output {
    let output = command.output().unwrap();
    assert!(
        output.status.success(),
        "{command:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

#[test]
fn workspace_check_preserves_source_contexts_and_checks_dependency_bodies() {
    let root = std::env::temp_dir().join(format!("urc-batch-contexts-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let root = root.canonicalize().unwrap();
    let macro_source = root.join("macros.rs");
    std::fs::write(&macro_source,r#"
        extern crate proc_macro;
        #[proc_macro_attribute]
        pub fn validate(_:proc_macro::TokenStream,item:proc_macro::TokenStream)->proc_macro::TokenStream {
            let expected=std::env::var("CARGO_MANIFEST_DIR").unwrap();
            assert_eq!(std::env::current_dir().unwrap(),std::path::Path::new(&expected).canonicalize().unwrap());
            assert_eq!(std::env::var("PACKAGE_TAG").unwrap(),std::env::var("CARGO_PKG_NAME").unwrap());
            item
        }
    "#).unwrap();
    let library = root.join(format!("macros{}", std::env::consts::DLL_SUFFIX));
    success(
        Command::new("rustc")
            .args(["--crate-type=proc-macro", "--edition=2021"])
            .arg(macro_source)
            .arg("-o")
            .arg(&library),
    );
    let sysroot = success(Command::new("rustc").args(["--print", "sysroot"]));
    let sysroot = String::from_utf8(sysroot.stdout).unwrap().trim().to_owned();
    let mut units = Vec::new();
    for (name, custom_cfg) in [("alpha", true), ("beta", false)] {
        let directory = root.join(name);
        std::fs::create_dir_all(directory.join("src")).unwrap();
        std::fs::create_dir_all(directory.join("out")).unwrap();
        std::fs::write(
            directory.join("out/generated.rs"),
            "pub const GENERATED:u32=42;\n",
        )
        .unwrap();
        std::fs::write(
            directory.join("src/chosen.rs"),
            "pub fn file_name(){let _: [();13]=[();file!().len()];}\n",
        )
        .unwrap();
        std::fs::write(
            directory.join("src/other.rs"),
            "pub fn file_name(){let _: [();12]=[();file!().len()];}\n",
        )
        .unwrap();
        std::fs::write(directory.join("src/lib.rs"),format!(r#"
            #[cfg(producer_alpha)] #[path="chosen.rs"] mod selected;
            #[cfg(not(producer_alpha))] #[path="other.rs"] mod selected;
            pub fn nested_file_name() {{selected::file_name();}}
            include!(concat!(env!("OUT_DIR"),"/generated.rs"));
            #[shared::validate]
            pub fn value()->&'static str {{env!("PACKAGE_TAG")}}
            pub fn file_name() {{let _: [();10]=[();file!().len()];}}
            pub fn configuration()->bool {{cfg!(producer_alpha)}}
            pub fn shifts(key:&u128,more:&u32)->(u128,usize) {{((key>>32)&((1<<33)-1),1<<more)}}
            pub fn check_configuration() {{let _: [();{expected}]=[();cfg!(producer_alpha) as usize];}}
        "#,expected=usize::from(custom_cfg))).unwrap();
        let environment = serde_json::json!({
            "CARGO_PKG_NAME":name,"PACKAGE_TAG":name,"CARGO_MANIFEST_DIR":directory,
            "OUT_DIR":directory.join("out"),
        });
        let mut arguments = vec![
            "--edition=2021".to_owned(),
            "--crate-type=lib".into(),
            "--emit=metadata".into(),
            "--crate-name".into(),
            name.into(),
            "--out-dir".into(),
            directory.join("artifacts").display().to_string(),
            "--sysroot".into(),
            sysroot.clone(),
            "--extern".into(),
            format!("shared={}", library.display()),
            "src/lib.rs".into(),
        ];
        if custom_cfg {
            arguments.extend(["--cfg".into(), "producer_alpha".into()]);
        }
        let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
        command.env("RUSTC_BOOTSTRAP", "1");
        command.current_dir(&directory).args(&arguments);
        for (key, value) in environment.as_object().unwrap() {
            command.env(key, value.as_str().unwrap());
        }
        success(&mut command);
        units.push(serde_json::json!({"cwd":directory,"args":arguments,"env":environment}));
    }
    let manifest = root.join("manifest.json");
    std::fs::write(
        &manifest,
        serde_json::to_vec(&serde_json::json!({"units":units,"threads":2,"progress":true}))
            .unwrap(),
    )
    .unwrap();
    let check = || {
        Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--sysroot", &sysroot, "--urc-check-batch"])
            .arg(&manifest)
            .output()
            .unwrap()
    };
    let output = check();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let progress: Vec<serde_json::Value> = String::from_utf8_lossy(&output.stderr)
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .filter(|message| message["$message_type"] == "urc-progress")
        .collect();
    for name in ["alpha", "beta"] {
        let interface = root.join(name).join(format!("artifacts/lib{name}.rmeta"));
        let events: Vec<_> = progress
            .iter()
            .filter(|event| event["interface"].as_str() == interface.to_str())
            .collect();
        assert!(
            events.iter().any(|event| event["phase"] == "resolving"),
            "{progress:?}"
        );
        assert_eq!(
            events
                .iter()
                .filter(|event| event["finished"] == true)
                .count(),
            1,
            "{progress:?}"
        );
    }
    let beta = root.join("beta/src/lib.rs");
    let original = std::fs::read_to_string(&beta).unwrap();
    std::fs::write(
        &beta,
        format!("{original}\npub fn invalid()->u32 {{false}}\n"),
    )
    .unwrap();
    let output = check();
    assert!(
        !output.status.success(),
        "invalid dependency body was not checked"
    );
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("E0308"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    std::fs::write(&beta, original).unwrap();
    assert!(check().status.success());
    let interface: PathBuf = root.join("beta/artifacts/libbeta.rmeta");
    let metadata = std::fs::read(&interface).unwrap();
    std::fs::write(&interface, "invalid source interface").unwrap();
    assert!(
        !check().status.success(),
        "invalid producer interface was accepted"
    );
    std::fs::write(&interface, metadata).unwrap();
    std::fs::remove_file(interface).unwrap();
    let output = check();
    assert!(
        !output.status.success(),
        "missing producer interface was accepted"
    );
    let _ = std::fs::remove_dir_all(root);
}

/// Programs of a workspace get the functions that are already compiled for another one. What
/// is their own must stay so.
#[test]
fn native_programs_of_a_workspace_share_only_what_they_have_in_common() {
    let root = std::env::temp_dir().join(format!("urc-batch-native-{}", std::process::id()));
    std::fs::create_dir_all(root.join("out")).unwrap();
    let root = root.canonicalize().unwrap();
    let sysroot = success(Command::new("rustc").args(["--print", "sysroot"]));
    let sysroot = String::from_utf8(sysroot.stdout).unwrap().trim().to_owned();
    let library = r#"
        use std::any::{Any, TypeId};
        use std::cell::Cell;
        use std::collections::BTreeMap;
        use std::sync::atomic::{AtomicU32, Ordering};
        pub static COUNT: AtomicU32 = AtomicU32::new(40);
        #[unsafe(no_mangle)]
        pub static mut SHARED_VALUE: u32 = 7;
        thread_local!(static LOCAL: Cell<u32> = const { Cell::new(1) });
        extern "C" { fn own(value: u32) -> u32; }
        #[unsafe(no_mangle)]
        pub extern "C" fn from_library(value: u32) -> u32 { value + unsafe { SHARED_VALUE } }
        pub fn call_own(value: u32) -> u32 { from_library(unsafe { own(value) }) }
        pub trait Shape { fn area(&self) -> u32; fn name(&self) -> String { "shape".into() } }
        pub struct Square(pub u32);
        impl Shape for Square { fn area(&self) -> u32 { self.0 * self.0 } }
        impl Drop for Square { fn drop(&mut self) { COUNT.fetch_add(1, Ordering::Relaxed); } }
        pub fn shapes() -> Vec<Box<dyn Shape>> { vec![Box::new(Square(2)), Box::new(Square(3))] }
        #[track_caller]
        pub fn line() -> u32 { std::panic::Location::caller().line() }
        pub fn report(own: &dyn Any) -> String {
            let mut words = BTreeMap::new();
            for (index, word) in "the cat and the dog".split(' ').enumerate() {
                words.entry(word).or_insert_with(Vec::new).push(index);
            }
            let area: u32 = shapes().iter().map(|shape| shape.area()).sum();
            LOCAL.with(|local| local.set(local.get() + 1));
            let caught = std::panic::catch_unwind(|| -> () { panic!("caught {}", 1) });
            let caught = caught.unwrap_err().downcast::<String>().unwrap();
            format!("{words:?} {area} {} {} {caught} {}", COUNT.load(Ordering::Relaxed),
                LOCAL.with(Cell::get), own.type_id() == TypeId::of::<u32>())
        }
    "#;
    let program = |factor: u32, extra: &str, start: &str| {
        format!(
            r#"
            use shared::Shape;
            {extra}
            #[derive(Debug, Clone, PartialEq)]
            struct Own(u32);
            impl Shape for Own {{ fn area(&self) -> u32 {{ self.0 * {factor} }} }}
            impl Drop for Own {{ fn drop(&mut self) {{ println!("drop {factor}"); }} }}
            #[unsafe(no_mangle)]
            pub extern "C" fn own(value: u32) -> u32 {{ value * {factor} }}
            #[unsafe(no_mangle)]
            static TABLE: [&str; 2] = ["own", "{factor}"];
            fn main() {{
                {start}
                println!("{{}}", shared::report(&{factor}u32));
                let shape: Box<dyn Shape> = Box::new(Own(5));
                assert_eq!(Vec::<Own>::new().clone(), []);
                println!("{{}} {{}} {{}}", shape.area(), shape.name(), shared::call_own(3));
                println!("{{TABLE:?}} {{}}", shared::line());
                let thread = std::thread::spawn(|| shared::report(&"text"));
                println!("{{}}", thread.join().unwrap());
            }}
        "#
        )
    };
    let allocator = r#"
        struct Counting;
        static ALLOCATED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        unsafe impl std::alloc::GlobalAlloc for Counting {
            unsafe fn alloc(&self, layout: std::alloc::Layout) -> *mut u8 {
                ALLOCATED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                unsafe { std::alloc::System.alloc(layout) }
            }
            unsafe fn dealloc(&self, pointer: *mut u8, layout: std::alloc::Layout) {
                unsafe { std::alloc::System.dealloc(pointer, layout) }
            }
        }
        #[global_allocator]
        static GLOBAL: Counting = Counting;
    "#;
    let used = r#"
        let text = String::from("allocated");
        assert!(ALLOCATED.load(std::sync::atomic::Ordering::Relaxed) > 0, "{text}");
        println!("own allocator");
        assert!(1i32 == noisy::Value(1));
    "#;
    // Has more to compare an `i32` with, which matters to those who use it only.
    let noisy = r#"
        pub struct Value(pub i32);
        impl PartialEq<Value> for i32 { fn eq(&self, other: &Value) -> bool { *self == other.0 } }
    "#;
    let quiet = "assert!(0i32 == Default::default()); let key = &(5u128 << 33);
        assert!((key >> 32) & ((1 << 33) - 1) == 10);";
    // With libtest beside it.
    let test = r#"
        #[test] fn passes() { assert!(0i32 == Default::default()); assert_eq!(shared::shapes().len(), 2); }
        #[test] #[should_panic] fn panics() { let _ = shared::shapes().remove(5); }
    "#;
    let out = root.join("out");
    let programs = [
        ("first", program(2, "", quiet), vec![]),
        ("second", program(3, allocator, used), vec![]),
        ("third", program(4, "", ""), vec!["-C", "opt-level=3"]),
        (
            "fourth",
            program(5, "", ""),
            vec!["-C", "overflow-checks=off"],
        ),
        ("fifth", program(6, "", ""), vec![]),
        ("sixth", program(7, "", ""), vec!["-C", "opt-level=3"]),
    ];
    let mut units = Vec::new();
    let mut unit = |name: &str, source: &str, kind: &str, options: &[&str]| {
        let file = root.join(format!("{name}.rs"));
        std::fs::write(&file, source).unwrap();
        let mut arguments: Vec<String> = ["--edition=2021", "--crate-name", name]
            .map(Into::into)
            .into();
        arguments.extend([
            "--crate-type".into(),
            kind.into(),
            "--emit=metadata,link".into(),
        ]);
        arguments.extend(["--out-dir".into(), out.display().to_string()]);
        arguments.extend(["--sysroot".into(), sysroot.clone()]);
        arguments.extend(options.iter().map(|option| option.to_string()));
        if kind == "bin" {
            for library in ["shared", "noisy"] {
                let path = out.join(format!("lib{library}.rmeta"));
                arguments.extend(["--extern".into(), format!("{library}={}", path.display())]);
            }
        }
        arguments.push(file.display().to_string());
        success(
            Command::new(env!("CARGO_BIN_EXE_urc"))
                .env("RUSTC_BOOTSTRAP", "1")
                .arg("--urc-interface-only")
                .args(&arguments),
        );
        units.push(serde_json::json!({"cwd":root,"args":arguments,"env":{}}));
    };
    unit("shared", library, "lib", &[]);
    unit("noisy", noisy, "lib", &[]);
    for (name, source, options) in &programs {
        unit(name, source, "bin", options);
    }
    unit("test", test, "bin", &["--test"]);
    let manifest = root.join("manifest.json");
    let results = root.join("results.json");
    let staging = root.join("staging");
    let content =
        serde_json::json!({"units":units,"threads":4,"staging":staging,"results":results});
    std::fs::write(&manifest, serde_json::to_vec(&content).unwrap()).unwrap();
    let build = || {
        let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
        command.env("RUSTC_BOOTSTRAP", "1");
        command.arg("--urc-build-batch").arg(&manifest);
        command
    };
    // Without an image, libtest is still to be found, and it isn't the crate named `test`.
    success(build().env("URC_IMAGE", "0"));
    std::fs::remove_dir_all(&staging).unwrap();
    success(&mut build());
    for (index, (name, source, _)) in programs.iter().enumerate() {
        let output = success(&mut Command::new(
            staging.join(index.to_string()).join(name),
        ));
        let factor = [2, 3, 4, 5, 6, 7][index];
        let line = 1 + source[..source.find("shared::line").unwrap()]
            .matches('\n')
            .count();
        let words = r#"{"and": [2], "cat": [1], "dog": [4], "the": [0, 3]} 13"#;
        let start = if index == 1 { "own allocator\n" } else { "" };
        let expected = format!(
            "{start}{words} 42 2 caught 1 true\n{} shape {}\n[\"own\", \"{factor}\"] {line}\n\
             {words} 44 2 caught 1 false\ndrop {factor}\n",
            5 * factor,
            3 * factor + 7,
        );
        assert_eq!(String::from_utf8_lossy(&output.stdout), expected, "{name}");
    }
    let tested = success(&mut Command::new(staging.join("6/test")));
    let tested = String::from_utf8_lossy(&tested.stdout).into_owned();
    assert!(tested.contains("2 passed; 0 failed"), "{tested}");
    let _ = std::fs::remove_dir_all(root);
}
