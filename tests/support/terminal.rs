//! Real Unix pseudo-terminals for generated-program tests; no shell or Python dependency.
use std::ffi::{CStr, c_char, c_int};
use std::fs::{File, OpenOptions};
use std::io;
use std::os::fd::{AsRawFd, FromRawFd};
use std::path::PathBuf;
use std::process::{Child, Command, ExitStatus};
use std::time::{Duration, Instant};

unsafe extern "C" {
    fn posix_openpt(flags: c_int) -> c_int;
    fn grantpt(fd: c_int) -> c_int;
    fn unlockpt(fd: c_int) -> c_int;
    fn ptsname(fd: c_int) -> *mut c_char;
    fn fcntl(fd: c_int, command: c_int, ...) -> c_int;
}

pub struct Pty {
    _master: File,
    pub slave: File,
    pub path: PathBuf,
}

impl Pty {
    pub fn open() -> io::Result<Self> {
        // O_RDWR, F_SETFD and FD_CLOEXEC have these values on supported Unix hosts.
        let fd = unsafe { posix_openpt(2) };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        let master = unsafe { File::from_raw_fd(fd) };
        if unsafe { fcntl(master.as_raw_fd(), 2, 1) } < 0
            || unsafe { grantpt(fd) } < 0
            || unsafe { unlockpt(fd) } < 0
        {
            return Err(io::Error::last_os_error());
        }
        let name = unsafe { ptsname(fd) };
        if name.is_null() {
            return Err(io::Error::last_os_error());
        }
        use std::os::unix::ffi::OsStrExt;
        let path = PathBuf::from(std::ffi::OsStr::from_bytes(unsafe {
            CStr::from_ptr(name).to_bytes()
        }));
        let slave = OpenOptions::new().read(true).write(true).open(&path)?;
        Ok(Self {
            _master: master,
            slave,
            path,
        })
    }
}

struct Running(Child);
impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// Preserve caller-selected descriptors, and kill/reap a hung generated program.
pub fn status(command: &mut Command, timeout: Duration) -> io::Result<ExitStatus> {
    let mut child = Running(command.spawn()?);
    let start = Instant::now();
    loop {
        if let Some(status) = child.0.try_wait()? {
            return Ok(status);
        }
        if start.elapsed() >= timeout {
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                format!("{command:?} exceeded {timeout:?}"),
            ));
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}
