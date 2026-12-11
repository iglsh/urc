use super::{ExitStatus, Output, Stdio};
use crate::ffi::{CString, OsStr, OsString};
use crate::fs::File;
use crate::io::{self, Read, Write};
use crate::os::fd::{AsFd, AsRawFd, BorrowedFd, FromRawFd, IntoRawFd};
use crate::path::{Path, PathBuf};
use alloc_crate::boxed::Box;
use alloc_crate::collections::BTreeMap;
use alloc_crate::vec::Vec;
use core::ffi::{c_char, c_void};

unsafe extern "C" {
    fn __urc_spawn(
        program: *const c_char,
        argv: *const *const c_char,
        env: *const *const c_char,
        cwd: *const c_char,
        streams: *const i32,
        pipes: *mut i32,
        pid: *mut i32,
    ) -> i32;
    fn __urc_spawn_with_hooks(
        program: *const c_char,
        argv: *const *const c_char,
        env: *const *const c_char,
        cwd: *const c_char,
        streams: *const i32,
        pipes: *mut i32,
        pid: *mut i32,
        hook: unsafe extern "C" fn(*mut c_void) -> i32,
        context: *mut c_void,
    ) -> i32;
    fn __urc_exec(
        program: *const c_char,
        argv: *const *const c_char,
        env: *const *const c_char,
        cwd: *const c_char,
        streams: *const i32,
        hook: unsafe extern "C" fn(*mut c_void) -> i32,
        context: *mut c_void,
    ) -> i32;
    fn __urc_wait(pid: i32, status: *mut i32, nonblocking: i32) -> i32;
    fn __urc_capture(out: i32, err: i32, capture: *mut Capture) -> i32;
    fn free(data: *mut c_void);
    #[link_name = "kill"]
    fn libc_kill(pid: i32, signal: i32) -> i32;
    fn setpgid(pid: i32, group: i32) -> i32;
}
#[repr(C)]
struct Capture {
    out: *mut u8,
    out_len: usize,
    err: *mut u8,
    err_len: usize,
}

#[derive(Debug)]
pub struct ChildStdin {
    file: File,
}
#[derive(Debug)]
pub struct ChildStdout {
    file: File,
}
#[derive(Debug)]
pub struct ChildStderr {
    file: File,
}
impl Write for ChildStdin {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.file.write(bytes)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.file.flush()
    }
}
impl Read for ChildStdout {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        self.file.read(bytes)
    }
}
impl Read for ChildStderr {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        self.file.read(bytes)
    }
}
macro_rules! pipe_fd {
    ($ty:ty) => {
        impl AsRawFd for $ty {
            fn as_raw_fd(&self) -> i32 {
                self.file.as_raw_fd()
            }
        }
        impl IntoRawFd for $ty {
            fn into_raw_fd(self) -> i32 {
                self.file.into_raw_fd()
            }
        }
        impl AsFd for $ty {
            fn as_fd(&self) -> BorrowedFd<'_> {
                self.file.as_fd()
            }
        }
        impl From<$ty> for Stdio {
            fn from(pipe: $ty) -> Stdio {
                Stdio::File(pipe.file)
            }
        }
    };
}
pipe_fd!(ChildStdin);
pipe_fd!(ChildStdout);
pipe_fd!(ChildStderr);

pub struct Child {
    pub id: u32,
    pub stdin: Option<ChildStdin>,
    pub stdout: Option<ChildStdout>,
    pub stderr: Option<ChildStderr>,
    status: Option<ExitStatus>,
}
impl core::fmt::Debug for Child {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Child")
            .field("stdin", &self.stdin)
            .field("stdout", &self.stdout)
            .field("stderr", &self.stderr)
            .finish_non_exhaustive()
    }
}
impl Child {
    pub fn id(&self) -> u32 {
        self.id
    }
    pub fn wait(&mut self) -> io::Result<ExitStatus> {
        drop(self.stdin.take());
        if let Some(status) = self.status {
            return Ok(status);
        }
        let mut raw = 0;
        if unsafe { __urc_wait(self.id as i32, &mut raw, 0) } < 0 {
            return Err(io::Error::last_os_error());
        }
        let status = ExitStatus::from_raw_status(raw);
        self.status = Some(status);
        Ok(status)
    }
    pub fn try_wait(&mut self) -> io::Result<Option<ExitStatus>> {
        if let Some(status) = self.status {
            return Ok(Some(status));
        }
        let mut raw = 0;
        let result = unsafe { __urc_wait(self.id as i32, &mut raw, 1) };
        if result < 0 {
            return Err(io::Error::last_os_error());
        }
        if result == 0 {
            return Ok(None);
        }
        let status = ExitStatus::from_raw_status(raw);
        self.status = Some(status);
        Ok(Some(status))
    }
    pub fn wait_with_output(mut self) -> io::Result<Output> {
        drop(self.stdin.take());
        let mut capture = Capture {
            out: core::ptr::null_mut(),
            out_len: 0,
            err: core::ptr::null_mut(),
            err_len: 0,
        };
        let out = self.stdout.as_ref().map(|p| p.as_raw_fd()).unwrap_or(-1);
        let err = self.stderr.as_ref().map(|p| p.as_raw_fd()).unwrap_or(-1);
        if unsafe { __urc_capture(out, err, &mut capture) } < 0 {
            return Err(io::Error::last_os_error());
        }
        let stdout = if capture.out_len == 0 {
            Vec::new()
        } else {
            unsafe { core::slice::from_raw_parts(capture.out, capture.out_len) }.to_vec()
        };
        let stderr = if capture.err_len == 0 {
            Vec::new()
        } else {
            unsafe { core::slice::from_raw_parts(capture.err, capture.err_len) }.to_vec()
        };
        unsafe {
            free(capture.out.cast());
            free(capture.err.cast());
        }
        Ok(Output {
            status: self.wait()?,
            stdout,
            stderr,
        })
    }
    pub fn kill(&mut self) -> io::Result<()> {
        if self.status.is_some() {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        if unsafe { libc_kill(self.id as i32, 9) } == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }
}

pub struct Command {
    program: OsString,
    arg0: Option<OsString>,
    process_group: Option<i32>,
    args: Vec<OsString>,
    envs: Vec<(OsString, Option<OsString>)>,
    clear_env: bool,
    unsupported_setup: bool,
    pre_exec: Vec<Box<dyn FnMut() -> io::Result<()> + Send + Sync>>,
    dir: Option<PathBuf>,
    stdin: Option<Stdio>,
    stdout: Option<Stdio>,
    stderr: Option<Stdio>,
}

struct CommandArguments {
    program: CString,
    _argv_storage: Vec<CString>,
    _env_storage: Vec<CString>,
    argv: Vec<*const c_char>,
    env: Vec<*const c_char>,
    cwd: Option<CString>,
    streams: [i32; 3],
}

impl CommandArguments {
    fn cwd_ptr(&self) -> *const c_char {
        self.cwd.as_ref().map_or(core::ptr::null(), |s| s.as_ptr())
    }
}
impl core::fmt::Debug for Command {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(&self.program, f)?;
        for arg in &self.args {
            f.write_str(" ")?;
            core::fmt::Debug::fmt(arg, f)?;
        }
        Ok(())
    }
}
impl Command {
    pub fn new<S: AsRef<OsStr>>(program: S) -> Self {
        Self {
            program: program.as_ref().to_os_string(),
            arg0: None,
            process_group: None,
            args: Vec::new(),
            envs: Vec::new(),
            clear_env: false,
            unsupported_setup: false,
            pre_exec: Vec::new(),
            dir: None,
            stdin: None,
            stdout: None,
            stderr: None,
        }
    }
    pub fn arg<S: AsRef<OsStr>>(&mut self, value: S) -> &mut Self {
        self.args.push(value.as_ref().to_os_string());
        self
    }
    pub fn args<I, S>(&mut self, values: I) -> &mut Self
    where
        I: IntoIterator<Item = S>,
        S: AsRef<OsStr>,
    {
        for value in values {
            self.arg(value);
        }
        self
    }
    pub fn env<K: AsRef<OsStr>, V: AsRef<OsStr>>(&mut self, key: K, value: V) -> &mut Self {
        self.set_env(key.as_ref(), Some(value.as_ref().to_os_string()));
        self
    }
    fn set_env(&mut self, key: &OsStr, value: Option<OsString>) {
        self.envs.retain(|(k, _)| k.as_os_str() != key);
        self.envs.push((key.to_os_string(), value));
    }
    pub fn envs<I, K, V>(&mut self, values: I) -> &mut Self
    where
        I: IntoIterator<Item = (K, V)>,
        K: AsRef<OsStr>,
        V: AsRef<OsStr>,
    {
        for (key, value) in values {
            self.env(key, value);
        }
        self
    }
    pub fn env_remove<K: AsRef<OsStr>>(&mut self, key: K) -> &mut Self {
        self.set_env(key.as_ref(), None);
        self
    }
    pub fn env_clear(&mut self) -> &mut Self {
        self.clear_env = true;
        self.envs.clear();
        self
    }
    pub fn current_dir<P: AsRef<Path>>(&mut self, path: P) -> &mut Self {
        self.dir = Some(path.as_ref().to_path_buf());
        self
    }
    pub fn stdin<T: Into<Stdio>>(&mut self, stream: T) -> &mut Self {
        self.stdin = Some(stream.into());
        self
    }
    pub fn stdout<T: Into<Stdio>>(&mut self, stream: T) -> &mut Self {
        self.stdout = Some(stream.into());
        self
    }
    pub fn stderr<T: Into<Stdio>>(&mut self, stream: T) -> &mut Self {
        self.stderr = Some(stream.into());
        self
    }
    pub fn spawn(&mut self) -> io::Result<Child> {
        self.spawn_inner(false)
    }
    pub fn output(&mut self) -> io::Result<Output> {
        self.spawn_inner(true)?.wait_with_output()
    }
    pub fn status(&mut self) -> io::Result<ExitStatus> {
        self.spawn()?.wait()
    }
    pub(crate) fn unsupported_setup(&mut self) -> &mut Self {
        self.unsupported_setup = true;
        self
    }
    pub(crate) fn set_arg0(&mut self, arg: &OsStr) -> &mut Self {
        self.arg0 = Some(arg.to_os_string());
        self
    }

    pub(crate) fn set_process_group(&mut self, pgroup: i32) -> &mut Self {
        self.process_group = Some(pgroup);
        self
    }

    pub(crate) unsafe fn add_pre_exec<F>(&mut self, hook: F) -> &mut Self
    where
        F: FnMut() -> io::Result<()> + Send + Sync + 'static,
    {
        self.pre_exec.push(Box::new(hook));
        self
    }
    fn prepare_arguments(&self, capture: bool) -> io::Result<CommandArguments> {
        if self.unsupported_setup {
            return Err(io::ErrorKind::Unsupported.into());
        }
        fn cstr(value: &OsStr) -> io::Result<CString> {
            CString::new(value.as_encoded_bytes()).map_err(|_| io::ErrorKind::InvalidInput.into())
        }
        fn stream(value: &Option<Stdio>, default: i32) -> i32 {
            match value {
                None => default,
                Some(Stdio::Inherit) => -1,
                Some(Stdio::Piped) => -2,
                Some(Stdio::Null) => -3,
                Some(Stdio::File(file)) => file.as_raw_fd(),
            }
        }
        let program = cstr(&self.program)?;
        let mut strings = Vec::new();
        strings.push(cstr(self.arg0.as_deref().unwrap_or(self.program.as_os_str()))?);
        for arg in &self.args {
            strings.push(cstr(arg)?);
        }
        let mut argv = strings.iter().map(|s| s.as_ptr()).collect::<Vec<_>>();
        argv.push(core::ptr::null());
        let mut environment = BTreeMap::new();
        if !self.clear_env {
            for (key, value) in crate::env::vars_os() {
                environment.insert(key, value);
            }
        }
        for (key, value) in &self.envs {
            let bytes = key.as_encoded_bytes();
            if bytes.is_empty() || bytes.contains(&b'=') || bytes.contains(&0) {
                return Err(io::ErrorKind::InvalidInput.into());
            }
            match value {
                Some(value) => {
                    environment.insert(key.clone(), value.clone());
                }
                None => {
                    environment.remove(key);
                }
            }
        }
        let mut env_strings = Vec::new();
        for (key, value) in environment {
            let mut bytes = key.as_encoded_bytes().to_vec();
            bytes.push(b'=');
            bytes.extend_from_slice(value.as_encoded_bytes());
            env_strings.push(CString::new(bytes).map_err(|_| io::ErrorKind::InvalidInput)?);
        }
        let mut envp = env_strings.iter().map(|s| s.as_ptr()).collect::<Vec<_>>();
        envp.push(core::ptr::null());
        let cwd = self.dir.as_ref().map(|p| cstr(p.as_os_str())).transpose()?;
        let streams = [
            stream(&self.stdin, if capture { -3 } else { -1 }),
            stream(&self.stdout, if capture { -2 } else { -1 }),
            stream(&self.stderr, if capture { -2 } else { -1 }),
        ];
        Ok(CommandArguments {
            program,
            _argv_storage: strings,
            _env_storage: env_strings,
            argv,
            env: envp,
            cwd,
            streams,
        })
    }

    pub(crate) fn exec_inner(&mut self) -> io::Error {
        let args = match self.prepare_arguments(false) {
            Ok(args) => args,
            Err(error) => return error,
        };
        let error = unsafe {
            __urc_exec(
                args.program.as_ptr(),
                args.argv.as_ptr(),
                args.env.as_ptr(),
                args.cwd_ptr(),
                args.streams.as_ptr(),
                run_pre_exec,
                self as *mut Self as *mut c_void,
            )
        };
        io::Error::from_raw_os_error(error)
    }

    fn spawn_inner(&mut self, capture: bool) -> io::Result<Child> {
        let args = self.prepare_arguments(capture)?;
        let mut pipes = [-1i32; 3];
        let mut pid = 0;
        let result = unsafe {
            if self.pre_exec.is_empty() && self.process_group.is_none() {
                __urc_spawn(
                    args.program.as_ptr(),
                    args.argv.as_ptr(),
                    args.env.as_ptr(),
                    args.cwd_ptr(),
                    args.streams.as_ptr(),
                    pipes.as_mut_ptr(),
                    &mut pid,
                )
            } else {
                __urc_spawn_with_hooks(
                    args.program.as_ptr(),
                    args.argv.as_ptr(),
                    args.env.as_ptr(),
                    args.cwd_ptr(),
                    args.streams.as_ptr(),
                    pipes.as_mut_ptr(),
                    &mut pid,
                    run_pre_exec,
                    self as *mut Self as *mut c_void,
                )
            }
        };
        if result < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(Child {
            id: pid as u32,
            status: None,
            stdin: if pipes[0] < 0 {
                None
            } else {
                Some(ChildStdin {
                    file: unsafe { File::from_raw_fd(pipes[0]) },
                })
            },
            stdout: if pipes[1] < 0 {
                None
            } else {
                Some(ChildStdout {
                    file: unsafe { File::from_raw_fd(pipes[1]) },
                })
            },
            stderr: if pipes[2] < 0 {
                None
            } else {
                Some(ChildStderr {
                    file: unsafe { File::from_raw_fd(pipes[2]) },
                })
            },
        })
    }
    pub fn get_program(&self) -> &OsStr {
        &self.program
    }
    pub fn get_args(&self) -> CommandArgs<'_> {
        CommandArgs {
            iter: self.args.iter(),
        }
    }
    pub fn get_envs(&self) -> CommandEnvs<'_> {
        CommandEnvs {
            iter: self.envs.iter(),
        }
    }
    pub fn get_current_dir(&self) -> Option<&Path> {
        self.dir.as_ref().map(|p| p.as_path())
    }
}

// The parent still owns the Command and all captured values. Its forked copy
// runs the registered callbacks after cwd/stdio setup and before exec. As with
// std's CommandExt contract, the caller must use only async-signal-safe work.
unsafe extern "C" fn run_pre_exec(context: *mut c_void) -> i32 {
    let command = unsafe { &mut *(context as *mut Command) };
    if let Some(group) = command.process_group
        && unsafe { setpgid(0, group) } != 0
    {
        return io::Error::last_os_error().raw_os_error().unwrap_or(22);
    }
    for hook in &mut command.pre_exec {
        if let Err(error) = hook() {
            let code = error.raw_os_error().unwrap_or(22);
            return if code == 0 { 22 } else { code };
        }
    }
    0
}

pub struct CommandArgs<'a> {
    iter: core::slice::Iter<'a, OsString>,
}
impl<'a> Iterator for CommandArgs<'a> {
    type Item = &'a OsStr;
    fn next(&mut self) -> Option<Self::Item> {
        self.iter.next().map(|s| s.as_os_str())
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter.size_hint()
    }
}
impl ExactSizeIterator for CommandArgs<'_> {}
pub struct CommandEnvs<'a> {
    iter: core::slice::Iter<'a, (OsString, Option<OsString>)>,
}
impl<'a> Iterator for CommandEnvs<'a> {
    type Item = (&'a OsStr, Option<&'a OsStr>);
    fn next(&mut self) -> Option<Self::Item> {
        self.iter
            .next()
            .map(|(k, v)| (k.as_os_str(), v.as_ref().map(|s| s.as_os_str())))
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter.size_hint()
    }
}
impl ExactSizeIterator for CommandEnvs<'_> {}
