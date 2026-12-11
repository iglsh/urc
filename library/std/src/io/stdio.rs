//! Buffered standard input, shared across successive lock operations.
use crate::io::{BufRead, BufReader, Error, Read, Result};
use crate::sync::{Mutex, MutexGuard, OnceLock};
use alloc_crate::string::String;

pub struct Stdin;
pub struct StdinLock<'a>(MutexGuard<'a, BufReader<RawStdin>>);
struct RawStdin;

pub(super) fn is_terminal_fd(fd: i32) -> bool {
    #[cfg(unix)]
    {
        unsafe extern "C" {
            fn isatty(fd: core::ffi::c_int) -> core::ffi::c_int;
        }
        // A descriptor can be a pipe, file, or closed handle. Only the
        // operating system can determine whether it currently names a tty.
        unsafe { isatty(fd) == 1 }
    }
    #[cfg(not(unix))]
    {
        let _ = fd;
        false
    }
}

pub(super) fn write_fd(fd: i32, bytes: &[u8]) -> Result<usize> {
    #[cfg(unix)]
    {
        unsafe extern "C" {
            fn write(fd: core::ffi::c_int, buf: *const core::ffi::c_void, count: usize) -> isize;
        }
        let written = unsafe { write(fd, bytes.as_ptr().cast(), bytes.len()) };
        if written < 0 {
            Err(Error::last_os_error())
        } else {
            Ok(written as usize)
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (fd, bytes);
        Err(crate::io::ErrorKind::Unsupported.into())
    }
}

static STDIN: OnceLock<Mutex<BufReader<RawStdin>>> = OnceLock::new();

pub fn stdin() -> Stdin {
    Stdin
}

impl Stdin {
    pub fn lock(&self) -> StdinLock<'_> {
        let input = STDIN.get_or_init(|| Mutex::new(BufReader::new(RawStdin)));
        StdinLock(input.lock().unwrap())
    }
    pub fn read_line(&self, line: &mut String) -> Result<usize> {
        self.lock().read_line(line)
    }
    pub fn is_terminal(&self) -> bool {
        is_terminal_fd(0)
    }
}
impl StdinLock<'_> {
    pub fn is_terminal(&self) -> bool {
        is_terminal_fd(0)
    }
}
impl Read for Stdin {
    fn read(&mut self, buf: &mut [u8]) -> Result<usize> {
        self.lock().read(buf)
    }
}
impl Read for StdinLock<'_> {
    fn read(&mut self, buf: &mut [u8]) -> Result<usize> {
        self.0.read(buf)
    }
}
impl BufRead for StdinLock<'_> {
    fn fill_buf(&mut self) -> Result<&[u8]> {
        self.0.fill_buf()
    }
    fn consume(&mut self, amount: usize) {
        self.0.consume(amount);
    }
}
impl Read for RawStdin {
    fn read(&mut self, buf: &mut [u8]) -> Result<usize> {
        #[cfg(unix)]
        {
            unsafe extern "C" {
                fn read(fd: core::ffi::c_int, buf: *mut core::ffi::c_void, count: usize) -> isize;
            }
            let count = unsafe { read(0, buf.as_mut_ptr().cast(), buf.len()) };
            if count < 0 {
                Err(Error::last_os_error())
            } else {
                Ok(count as usize)
            }
        }
        #[cfg(not(unix))]
        {
            let _ = buf;
            Err(crate::io::ErrorKind::Unsupported.into())
        }
    }
}
