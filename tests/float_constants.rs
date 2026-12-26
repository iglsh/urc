#![cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(
        target_os = "macos",
        any(target_arch = "aarch64", target_arch = "x86_64")
    )
))]

mod support;
use std::process::Command;
use std::time::Duration;

#[test]
fn unsupported_literal_precisions_fail_without_an_object() {
    let root = std::env::temp_dir().join(format!("urc-float-precision-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    for (precision, spelling) in [("f16", "1.0"), ("f16", "1"), ("f128", "1.0"), ("f128", "1")] {
        let source = root.join(format!("literal_{precision}_{spelling}.rs"));
        let object = root.join(format!("literal_{precision}_{spelling}.o"));
        std::fs::write(&source, format!(
            "#![feature({precision})]\nfn main(){{let _=std::hint::black_box({spelling}{precision});}}\n"
        )).unwrap();
        let output = support::output(
            Command::new(env!("CARGO_BIN_EXE_urc"))
                .env("RUSTC_BOOTSTRAP", "1")
                .args(["--edition=2021", "--emit=obj"])
                .arg(&source)
                .arg("-o")
                .arg(&object),
            Duration::from_secs(30),
        )
        .unwrap();
        assert!(
            !output.status.success(),
            "accepted unsupported {precision} literal"
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("floating-point literal"),
            "{precision}: {stderr}"
        );
        assert!(
            !object.exists(),
            "emitted an object after rejecting {precision}"
        );
    }
    std::fs::remove_dir_all(root).unwrap();
}
