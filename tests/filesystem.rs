//! Exercise generated file IO against host-observed disk contents.
#![cfg(unix)]
use std::process::Command;
#[test]
fn real_files_directories_metadata_and_errors() {
    let root = std::env::temp_dir().join(format!("urc-fs-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = root.join("input.rs");
    std::fs::write(&source, r###"
use std::io::{Read,Write,Seek,SeekFrom};
use std::os::unix::fs::{FileExt,MetadataExt,PermissionsExt};
fn main() {
 let root=std::path::PathBuf::from(std::env::args_os().nth(1).unwrap());
 std::fs::create_dir_all(root.join("nested/inner")).unwrap();
 assert!(root.is_dir());
 let file=root.join("data");
 std::fs::write(&file,b"hello world").unwrap();
 assert!(file.is_file()); assert_eq!(std::fs::metadata(&file).unwrap().len(),11);
 assert_eq!(std::fs::read_to_string(&file).unwrap(),"hello world");
 let mut f=std::fs::OpenOptions::new().read(true).write(true).open(&file).unwrap();
 let mut bytes=[0;5]; f.read_exact(&mut bytes).unwrap(); assert_eq!(&bytes,b"hello");
 assert_eq!(f.seek(SeekFrom::End(-5)).unwrap(),6); f.write_all(b"there").unwrap();
 fn rewind_generic<S: Seek>(mut stream: S) { stream.rewind().unwrap(); }
 rewind_generic(&mut f); assert_eq!(f.stream_position().unwrap(),0);
 let clone=f.try_clone().unwrap(); drop(f); assert_eq!(clone.metadata().unwrap().len(),11);
 assert_eq!(clone.read_at(&mut bytes,6).unwrap(),5); assert_eq!(&bytes,b"there");
 assert!(clone.metadata().unwrap().ino()>0); drop(clone);
 std::fs::OpenOptions::new().append(true).open(&file).unwrap().write_all(b"!").unwrap();
 assert_eq!(std::fs::read(&file).unwrap(),b"hello there!");
 assert_eq!(std::fs::OpenOptions::new().write(true).create_new(true).open(&file).unwrap_err().kind(),std::io::ErrorKind::AlreadyExists);
 let copied=root.join("copied"); assert_eq!(std::fs::copy(&file,&copied).unwrap(),12);
 std::fs::set_permissions(&copied,std::fs::Permissions::from_mode(0o600)).unwrap();
 assert_eq!(std::fs::metadata(&copied).unwrap().mode()&0o777,0o600);
 std::os::unix::fs::symlink(&file,root.join("link")).unwrap();
 assert!(root.join("link").is_symlink()); assert_eq!(std::fs::read_link(root.join("link")).unwrap(),file);
 assert!(std::fs::canonicalize(root.join("nested/../data")).unwrap().is_absolute());
 let mut names=std::fs::read_dir(&root).unwrap().map(|e|e.unwrap().file_name()).collect::<Vec<_>>(); names.sort(); assert_eq!(names.len(),4);
 assert!(!root.join("missing").exists());
 let e=std::fs::read(root.join("missing")).unwrap_err(); assert_eq!(e.kind(),std::io::ErrorKind::NotFound); assert_eq!(e.raw_os_error(),Some(2));
 std::fs::write(root.join("invalid"),[255]).unwrap(); assert_eq!(std::fs::read_to_string(root.join("invalid")).unwrap_err().kind(),std::io::ErrorKind::InvalidData);
 {
 use std::os::fd::{AsFd,OwnedFd};
 let original=std::fs::File::open(&file).unwrap();
 let duplicate=original.as_fd().try_clone_to_owned().unwrap();
 drop(original);
 let mut restored=std::fs::File::from(duplicate);
 let mut first=[0u8;5];restored.read_exact(&mut first).unwrap();assert_eq!(&first,b"hello");
 let owned:OwnedFd=restored.into();let _restored=std::fs::File::from(owned);
 }
 #[cfg(target_vendor = "apple")]
 {
  use std::fs::FileTimes;
  use std::os::darwin::fs::FileTimesExt;
  use std::time::{Duration, UNIX_EPOCH};
  let f=std::fs::OpenOptions::new().write(true).open(&file).unwrap();
  let created=UNIX_EPOCH+Duration::new(1_600_000_000,123_456_789);
  let modified=UNIX_EPOCH+Duration::new(1_600_000_001,234_567_890);
  let accessed=UNIX_EPOCH+Duration::new(1_600_000_002,345_678_901);
  f.set_times(FileTimes::new().set_created(created).set_modified(modified).set_accessed(accessed)).unwrap();
  let meta=f.metadata().unwrap();
  assert_eq!(meta.created().unwrap(),created);
  assert_eq!(meta.modified().unwrap(),modified);
  assert_eq!(meta.accessed().unwrap(),accessed);
  f.set_times(FileTimes::new().set_created(created+Duration::from_secs(10))).unwrap();
  let meta=f.metadata().unwrap();
  assert_eq!(meta.created().unwrap(),created+Duration::from_secs(10));
  assert_eq!(meta.modified().unwrap(),modified);
  assert_eq!(meta.accessed().unwrap(),accessed);
 }
 std::fs::remove_dir_all(&root).unwrap(); assert!(!root.exists());
 println!("filesystem ok");
}
"###).unwrap();
    for opt in ["0", "2"] {
        let exe = root.join(format!("fs-{opt}"));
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
        let directory = root.join(format!("data-{opt}"));
        let output = Command::new(&exe).arg(&directory).output().unwrap();
        assert!(
            output.status.success(),
            "{}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"filesystem ok\n");
        assert!(
            !directory.exists(),
            "generated program must really remove its directory"
        );
    }
    std::fs::remove_dir_all(root).unwrap();
}
