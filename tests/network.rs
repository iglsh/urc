//! Executable std networking comparisons require real loopback traffic. No
//! public network, DNS service or fixed port is required.
#![cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(
        target_os = "macos",
        any(target_arch = "aarch64", target_arch = "x86_64")
    )
))]
mod support;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

#[test]
fn unix_networking_matches_rustc_and_exchanges_data_with_a_host_peer() {
    let directory = std::env::temp_dir().join(format!("urc-network-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs/network.rs");
    for (name, compiler) in [("rustc", "rustc"), ("urc", env!("CARGO_BIN_EXE_urc"))] {
        for edition in ["2021", "2024"] {
            for opt in ["0", "2"] {
                let executable = directory.join(format!("{name}-{edition}-O{opt}"));
                let mut command = Command::new(compiler);
                command.env("RUSTC_BOOTSTRAP", "1");
                if name == "urc" {
                    command.args(["--cfg", "urc_network_test"]);
                }
                let output = support::output(
                    command
                        .arg(format!("--edition={edition}"))
                        .arg(format!("-Copt-level={opt}"))
                        .args(["-Cpanic=abort", "-Coverflow-checks=off"])
                        .arg(&source)
                        .arg("-o")
                        .arg(&executable),
                    Duration::from_secs(60),
                )
                .unwrap();
                assert!(
                    output.status.success(),
                    "{name}, {edition}, O{opt}: {}",
                    String::from_utf8_lossy(&output.stderr)
                );
                let output =
                    support::output(&mut Command::new(&executable), Duration::from_secs(20))
                        .unwrap();
                assert!(
                    output.status.success(),
                    "{name}, {edition}, O{opt}: {}",
                    String::from_utf8_lossy(&output.stderr)
                );
                assert_eq!(output.stdout, b"network ok\n");
                assert!(output.stderr.is_empty());

                // Interoperate with a rustc-built host rather than relying on
                // two endpoints that could share a compiler/runtime bug.
                let listener = TcpListener::bind("127.0.0.1:0").unwrap();
                listener.set_nonblocking(true).unwrap();
                let address = listener.local_addr().unwrap();
                let peer = std::thread::spawn(move || {
                    let deadline = std::time::Instant::now() + Duration::from_secs(10);
                    let mut stream = loop {
                        match listener.accept() {
                            Ok((stream, _)) => break stream,
                            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                                assert!(
                                    std::time::Instant::now() < deadline,
                                    "native client did not connect"
                                );
                                std::thread::sleep(Duration::from_millis(5));
                            }
                            Err(e) => panic!("accept: {e}"),
                        }
                    };
                    stream.set_nonblocking(false).unwrap();
                    stream
                        .set_read_timeout(Some(Duration::from_secs(5)))
                        .unwrap();
                    stream
                        .set_write_timeout(Some(Duration::from_secs(5)))
                        .unwrap();
                    let mut request = String::new();
                    stream.read_to_string(&mut request).unwrap();
                    assert_eq!(request, "native request");
                    stream.write_all(b"host response").unwrap();
                });
                let output = support::output(
                    Command::new(&executable).arg(address.to_string()),
                    Duration::from_secs(15),
                )
                .unwrap();
                peer.join().unwrap();
                assert!(
                    output.status.success(),
                    "{name}, host peer: {}",
                    String::from_utf8_lossy(&output.stderr)
                );
                assert_eq!(output.stdout, b"host peer ok\n");
            }
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}
