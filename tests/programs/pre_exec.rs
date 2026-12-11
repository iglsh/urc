use std::io::{self, ErrorKind};
use std::os::unix::process::CommandExt;
use std::process::{Command, Stdio};

unsafe extern "C" {
    fn getpid() -> i32;
    fn getpgrp() -> i32;
    fn write(fd: i32, bytes: *const u8, len: usize) -> isize;
    fn fcntl(fd: i32, command: i32, ...) -> i32;
}

fn descriptor_count() -> usize {
    (0..256).filter(|fd| unsafe { fcntl(*fd, 1) } >= 0).count()
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("--replace-child") {
        let mut command = Command::new("sh");
        command
            .arg0("exec-probe")
            .env_clear()
            .env("PATH", "/bin")
            .env("EXEC_ENV", "replacement")
            .current_dir("/")
            .args(["-c", r#"printf '%s %s %s %s' "$$" "$0" "$EXEC_ENV" "$PWD""#]);
        unsafe {
            command.pre_exec(|| {
                if write(1, b"hook ".as_ptr(), 5) != 5 {
                    return Err(io::Error::last_os_error());
                }
                Ok(())
            });
        }
        panic!("exec returned: {}", command.exec());
    }

    let replaced = Command::new(std::env::current_exe().unwrap())
        .arg("--replace-child")
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let replaced_pid = replaced.id();
    let output = replaced.wait_with_output().unwrap();
    assert!(output.status.success());
    assert_eq!(
        output.stdout,
        format!("hook {replaced_pid} exec-probe replacement /").as_bytes()
    );
    assert_eq!(
        Command::new("/does/not/exist/urc-exec").exec().kind(),
        ErrorKind::NotFound
    );

    if std::env::args().nth(1).as_deref() == Some("--process-group-child") {
        assert_eq!(std::env::args().next().as_deref(), Some("overridden-argv0"));
        assert_eq!(unsafe { getpgrp() }, unsafe { getpid() });
        return;
    }
    let status = Command::new(std::env::current_exe().unwrap())
        .arg0("overridden-argv0")
        .process_group(0)
        .arg("--process-group-child")
        .status()
        .unwrap();
    assert!(status.success());

    let parent = unsafe { getpid() };
    let mut command = Command::new("sh");
    command
        .env_clear()
        .env("PATH", "/bin")
        .env("HOOK_ENV", "child-env")
        .current_dir("/tmp")
        .args(["-c", "printf '%s' \"$HOOK_ENV\""]);
    unsafe {
        command.pre_exec(move || {
            if getpid() == parent {
                return Err(io::Error::from_raw_os_error(22));
            }
            if write(1, b"first ".as_ptr(), 6) != 6 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
        command.pre_exec(|| {
            if write(1, b"second ".as_ptr(), 7) != 7 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    // Callbacks run in registration order after stdout setup, and a Command
    // can spawn repeatedly without running its callbacks in the parent.
    for _ in 0..3 {
        let output = command.output().unwrap();
        assert!(output.status.success());
        assert_eq!(output.stdout, b"first second child-env");
    }
    let mut zero_error = Command::new("/bin/true");
    unsafe {
        zero_error.pre_exec(|| Err(io::Error::from_raw_os_error(0)));
    }
    assert!(zero_error.output().is_err());
    let descriptors = descriptor_count();
    for _ in 0..16 {
        let mut fail = Command::new("/bin/true");
        unsafe {
            fail.pre_exec(|| Err(io::Error::from_raw_os_error(13)));
        }
        assert_eq!(
            fail.output().unwrap_err().kind(),
            ErrorKind::PermissionDenied
        );
        let mut missing = Command::new("/does/not/exist/urc-test");
        unsafe {
            missing.pre_exec(|| Ok(()));
        }
        assert_eq!(missing.output().unwrap_err().kind(), ErrorKind::NotFound);
    }
    assert_eq!(descriptor_count(), descriptors);
    let mut invalid_directory = Command::new("/bin/true");
    invalid_directory.current_dir("/does/not/exist/urc-directory");
    unsafe {
        invalid_directory.pre_exec(|| Ok(()));
    }
    assert_eq!(
        invalid_directory.output().unwrap_err().kind(),
        ErrorKind::NotFound
    );
    println!("pre-exec ok");
}
