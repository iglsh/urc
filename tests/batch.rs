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
