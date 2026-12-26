//! Generated commands must execute, preserve status and drain both pipes.
#![cfg(unix)]
use std::process::Command;
#[test]
fn commands_streams_environment_and_waiting() {
    let root = std::env::temp_dir().join(format!("urc-process-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = root.join("input.rs");
    std::fs::write(&source,r###"
use std::process::{Command,Stdio};
use std::io::Write;
fn main(){
 let exe=std::env::current_exe().unwrap(); assert!(exe.is_absolute()); assert!(exe.is_file());
 #[cfg(target_os="macos")] {assert_eq!(std::env::consts::OS,"macos");assert_eq!(std::env::consts::DLL_SUFFIX,".dylib");}
 let paths=std::env::split_paths("/bin::/usr/bin").collect::<Vec<_>>(); assert_eq!(paths.len(),3);
 assert_eq!(std::env::join_paths(&paths).unwrap(),"/bin::/usr/bin");
 let output=Command::new("/bin/sh").args(["-c","printf '%s' \"$PROBE\"; printf err >&2; exit 7"]).env_clear().env("PROBE","wrong").env("PROBE","hello there").output().unwrap();
 assert_eq!(output.status.code(),Some(7)); assert_eq!(output.stdout,b"hello there");assert_eq!(output.stderr,b"err");
 let output=Command::new("/bin/sh").args(["-c","head -c 131072 /dev/zero >&2; head -c 131072 /dev/zero"]).output().unwrap();
 assert!(output.status.success());assert_eq!(output.stdout.len(),131072);assert_eq!(output.stderr.len(),131072);
 let mut child=Command::new("/bin/cat").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
 child.stdin.take().unwrap().write_all(b"pipe input").unwrap(); let output=child.wait_with_output().unwrap();assert!(output.status.success());assert_eq!(output.stdout,b"pipe input");
 let selected=Command::new("sh").env_clear().env("PATH","/bin").args(["-c","printf selected"]).output().unwrap(); assert_eq!(selected.stdout,b"selected");
 assert_eq!(Command::new("sh").env("PATH","/definitely/missing/bin").output().err().unwrap().kind(),std::io::ErrorKind::NotFound);
 let status=Command::new("/bin/sh").args(["-c","exit 9"]).status().unwrap(); assert_eq!(status.code(),Some(9));
 let e=Command::new("/definitely/missing/urc-program").output().err().unwrap();assert_eq!(e.kind(),std::io::ErrorKind::NotFound);
 let mut child=Command::new("/bin/sleep").arg("10").spawn().unwrap();assert!(child.try_wait().unwrap().is_none());child.kill().unwrap(); let status=child.wait().unwrap();assert!(!status.success());assert_eq!(status.code(),None);assert_eq!(child.wait().unwrap(),status);
 let here=std::env::current_dir().unwrap();let output=Command::new("/bin/pwd").current_dir("/tmp").output().unwrap();assert!(output.status.success());assert_eq!(std::env::current_dir().unwrap(),here);
 use std::os::unix::process::CommandExt;
 let mut refused=Command::new("/bin/true");refused.uid(12345);
 assert_eq!(refused.status().err().unwrap().kind(),std::io::ErrorKind::PermissionDenied);
 println!("process ok");
}
"###).unwrap();
    for opt in ["0", "2"] {
        let exe = root.join(format!("process-{opt}"));
        let output = Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--edition=2021", "-C", &format!("opt-level={opt}")])
            .arg(&source)
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let output = Command::new(&exe).output().unwrap();
        assert!(
            output.status.success(),
            "{}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"process ok\n");
    }
    std::fs::remove_dir_all(root).unwrap();
}
