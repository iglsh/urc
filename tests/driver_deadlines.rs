#![cfg(unix)]
mod support;
use std::process::Command;
use std::time::{Duration, Instant};

#[test]
fn bounded_driver_drains_large_outputs_and_preserves_exit_status() {
    let output = support::output(
        Command::new("/bin/sh").args([
            "-c",
            "head -c 131072 /dev/zero; head -c 131072 /dev/zero >&2; exit 7",
        ]),
        Duration::from_secs(10),
    )
    .unwrap();
    assert_eq!(output.status.code(), Some(7));
    assert_eq!(output.stdout.len(), 131072);
    assert_eq!(output.stderr.len(), 131072);
}

#[test]
fn bounded_driver_kills_and_reaps_a_stuck_program() {
    let start = Instant::now();
    let error = support::output(
        Command::new("/bin/sleep").arg("30"),
        Duration::from_millis(100),
    )
    .unwrap_err();
    assert_eq!(error.kind(), std::io::ErrorKind::TimedOut);
    assert!(start.elapsed() < Duration::from_secs(5));
}

#[test]
fn bounded_driver_preserves_spawn_errors() {
    let error = support::output(
        &mut Command::new("/definitely/missing/urc-test-program"),
        Duration::from_secs(1),
    )
    .unwrap_err();
    assert_eq!(error.kind(), std::io::ErrorKind::NotFound);
}
