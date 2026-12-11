use std::process::Command;

#[test]
fn equivalent_cfg_sets_produce_identical_interfaces_and_archives() {
    let root = std::env::temp_dir().join(format!("urc-stable-metadata-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = root.join("input.rs");
    std::fs::write(&source, "pub fn value()->u32 {42}\n").unwrap();
    let compile = |cfgs: &[&str], provisional: bool| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_urc"));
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
