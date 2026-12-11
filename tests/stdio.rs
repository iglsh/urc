//! Exercises the bundled stdin code with host buffers and synchronization.
#![cfg(unix)]
extern crate alloc as alloc_crate;
mod io {
    pub use std::io::*;
}
mod sync {
    pub use std::sync::{Mutex, MutexGuard, OnceLock};
}
#[path = "../library/std/src/io/stdio.rs"]
mod bundled;

#[test]
fn stdin_pipeline() {
    use std::io::{BufRead, Write};
    if std::env::var("URC_STDIN_PROBE").as_deref() == Ok("child") {
        let input = bundled::stdin();
        let mut first = String::new();
        {
            let mut lock = input.lock();
            lock.read_line(&mut first).unwrap();
        }
        assert_eq!(first, "one\r\n");
        // Read-ahead must survive dropping the first guard.
        let rest: Vec<_> = input.lock().lines().collect::<Result<_, _>>().unwrap();
        assert_eq!(rest, ["two", "last"]);
        let mut eof = String::new();
        assert_eq!(input.read_line(&mut eof).unwrap(), 0);
        assert!(!input.is_terminal());
        assert!(!input.lock().is_terminal());
        return;
    }
    let mut child = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "stdin_pipeline", "--nocapture"])
        .env("URC_STDIN_PROBE", "child")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"one\r\ntwo\nlast")
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}
