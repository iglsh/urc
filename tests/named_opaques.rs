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
fn named_opaque_hidden_types_survive_source_metadata() {
    let root = std::env::temp_dir().join(format!("urc-named-opaque-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(
        root.join("producer.rs"),
        r#"
#![feature(type_alias_impl_trait)]
pub type Action = impl FnOnce() -> u32;
#[define_opaque(Action)]
pub fn make(value:u32)->Action {move || value+1}
"#,
    )
    .unwrap();
    std::fs::write(
        root.join("consumer.rs"),
        r#"
fn send<T:Send>(value:T)->T {value}
fn invoke(action:producer::Action)->u32 {send(action)()}
fn main(){assert_eq!(invoke(producer::make(41)),42);println!("opaque dependency ok");}
"#,
    )
    .unwrap();
    let compiler = env!("CARGO_BIN_EXE_urc");
    for (name, dependency) in [("producer", false), ("consumer", true)] {
        let mut command = Command::new(compiler);
        command.env("RUSTC_BOOTSTRAP", "1");
        command
            .current_dir(&root)
            .args(["--edition=2021", "--out-dir", "."]);
        if dependency {
            command.args(["--extern", "producer=libproducer.rmeta"]);
        } else {
            command.args(["--crate-type=lib", "--emit=metadata,link"]);
        }
        command.arg(format!("{name}.rs"));
        if dependency {
            // Checking a consumer loads signatures only; auto-trait leakage
            // still needs the defining function's body to prove Send.
            let mut metadata = Command::new(compiler);
            metadata.env("RUSTC_BOOTSTRAP", "1");
            metadata.current_dir(&root).args([
                "--edition=2021",
                "--emit=metadata",
                "--extern",
                "producer=libproducer.rmeta",
                "consumer.rs",
            ]);
            let output = support::output(&mut metadata, Duration::from_secs(120)).unwrap();
            assert!(
                output.status.success(),
                "metadata consumer: {}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
        let output = support::output(&mut command, Duration::from_secs(120)).unwrap();
        assert!(
            output.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let output = support::output(
        &mut Command::new(root.join("consumer")),
        Duration::from_secs(15),
    )
    .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"opaque dependency ok\n");
    std::fs::remove_dir_all(root).unwrap();
}
