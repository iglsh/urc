//! OS clocks and timestamps are observable outside the generated process.
#![cfg(unix)]
use std::process::Command;
use std::time::{Duration, Instant, UNIX_EPOCH};
#[test]
fn clocks_sleep_timeout_and_file_timestamps() {
    let root = std::env::temp_dir().join(format!("urc-time-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let source = root.join("input.rs");
    std::fs::write(&source, r#"
        use std::time::{Duration,Instant,SystemTime,UNIX_EPOCH};
        fn main() {
            assert!(SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs()>1_600_000_000);
            let before=UNIX_EPOCH-Duration::from_nanos(1);
            assert_eq!(before.duration_since(UNIX_EPOCH).unwrap_err().duration(),Duration::from_nanos(1));
            assert_eq!(before+Duration::from_nanos(1),UNIX_EPOCH);
            let start=Instant::now();
            std::thread::sleep(Duration::from_millis(20));
            assert!(start.elapsed()>=Duration::from_millis(20));
            let future=start+Duration::from_secs(1);
            assert_eq!(start.checked_duration_since(future),None);
            assert_eq!(start.duration_since(future),Duration::ZERO);
            let lock=std::sync::Mutex::new(());
            let cv=std::sync::Condvar::new();
            let start=Instant::now();
            let (guard,result)=cv.wait_timeout(lock.lock().unwrap(),Duration::from_millis(10)).unwrap();
            assert!(result.timed_out()); assert!(start.elapsed()>=Duration::from_millis(10)); drop(guard);
            let file=std::fs::File::create(std::env::args_os().nth(1).unwrap()).unwrap();
            let known=UNIX_EPOCH+Duration::new(1_234_567_890,123_456_789);
            file.set_modified(known).unwrap();
            assert_eq!(file.metadata().unwrap().modified().unwrap(),known);
            println!("time ok");
        }
    "#).unwrap();
    for opt in ["0", "2"] {
        let exe = root.join(format!("time-{opt}"));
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
        let file = root.join(format!("stamp-{opt}"));
        let start = Instant::now();
        let output = Command::new(&exe).arg(&file).output().unwrap();
        assert!(
            output.status.success(),
            "{}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"time ok\n");
        assert!(start.elapsed() >= Duration::from_millis(30));
        assert_eq!(
            std::fs::metadata(file)
                .unwrap()
                .modified()
                .unwrap()
                .duration_since(UNIX_EPOCH)
                .unwrap(),
            Duration::new(1_234_567_890, 123_456_789)
        );
    }
    std::fs::remove_dir_all(root).unwrap();
}
