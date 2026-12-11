//! Bound compiler and generated-program execution without blocking on full pipes.
use std::io;
use std::path::PathBuf;
use std::process::{Child, Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

struct Capture(PathBuf);
impl Drop for Capture {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
struct Running {
    child: Child,
    reaped: bool,
}
impl Drop for Running {
    fn drop(&mut self) {
        if !self.reaped {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}

pub fn output(command: &mut Command, timeout: Duration) -> io::Result<Output> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let directory = loop {
        let path = std::env::temp_dir().join(format!(
            "urc-bounded-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        match std::fs::create_dir(&path) {
            Ok(()) => break Capture(path),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error),
        }
    };
    let stdout = directory.0.join("stdout");
    let stderr = directory.0.join("stderr");
    let child = command
        .stdin(Stdio::null())
        .stdout(std::fs::File::create(&stdout)?)
        .stderr(std::fs::File::create(&stderr)?)
        .spawn();
    // Release the parent's capture handles before directory cleanup, including
    // on platforms that cannot unlink an open file.
    command.stdout(Stdio::inherit()).stderr(Stdio::inherit());
    let child = child?;
    let mut running = Running {
        child,
        reaped: false,
    };
    let start = Instant::now();
    let mut timed_out = false;
    let status = loop {
        if let Some(status) = running.child.try_wait()? {
            running.reaped = true;
            break status;
        }
        if start.elapsed() >= timeout {
            timed_out = true;
            let _ = running.child.kill();
            let status = running.child.wait()?;
            running.reaped = true;
            break status;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let output = Output {
        status,
        stdout: std::fs::read(stdout)?,
        stderr: std::fs::read(stderr)?,
    };
    if timed_out {
        let diagnostic: String = String::from_utf8_lossy(&output.stderr)
            .chars()
            .take(4096)
            .collect();
        return Err(io::Error::new(
            io::ErrorKind::TimedOut,
            format!(
                "{} exceeded {timeout:?}; child killed and reaped\n{diagnostic}",
                command.get_program().to_string_lossy()
            ),
        ));
    }
    Ok(output)
}
