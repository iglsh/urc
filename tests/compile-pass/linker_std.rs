use std::collections::HashMap;
use std::ffi::OsStr;
use std::io::{BufRead, BufReader, BufWriter, Cursor, Read, Seek, Write};
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};

struct Wakeup;
impl std::task::Wake for Wakeup {
    fn wake(self: std::sync::Arc<Self>) {}
}
fn task_waker() -> std::task::Waker {
    std::task::Waker::from(std::sync::Arc::new(Wakeup))
}

mod legacy_std_exports {
    use std::prelude::v1::*;
    const INIT: std::sync::Once = std::sync::ONCE_INIT;
    fn owned() -> String { "legacy".to_owned() }
}

struct OpaqueHasher;
#[derive(Debug)]
struct MapWithOpaqueHasher {
    values: HashMap<String, usize, OpaqueHasher>,
}
fn retain_values(map: &mut HashMap<String, Vec<u8>>) {
    map.retain(|key, values| {
        values.retain(|value| *value > 0);
        !key.is_empty() && !values.is_empty()
    });
}

fn paths(path: &Path, words: &[&str]) {
    let _ = path.to_path_buf().into_boxed_path().into_path_buf();
    let mut os = std::ffi::OsString::with_capacity(8);
    os.push("prefix");
    let _: Vec<std::ffi::OsString> = ["one", "two"].iter().map(Into::into).collect();
    let _: std::ffi::OsString = (&os).into();
    let _ = path.to_path_buf().is_symlink();
    let _ = path.metadata();
    let _ = path.symlink_metadata();
    let _: std::io::Result<std::ffi::CString> = std::ffi::CString::new("path").map_err(Into::into);
    let _: std::io::Result<PathBuf> = std::path::absolute(path);
    let _: Result<&Path, std::path::StripPrefixError> = path.strip_prefix("/");
    let _: Vec<PathBuf> = words.iter().map(PathBuf::from).collect();
    let _: bool = OsStr::new("LIB").eq_ignore_ascii_case("lib");
}
fn prefix_kind(prefix: std::path::PrefixComponent<'_>) -> Option<u8> {
    use std::path::Prefix;
    let _ = prefix.as_os_str();
    let _ = prefix.kind().is_verbatim();
    match prefix.kind() {
        Prefix::Disk(letter) | Prefix::VerbatimDisk(letter) => Some(letter),
        Prefix::UNC(server, share) | Prefix::VerbatimUNC(server, share) => {
            let _ = (server.to_str(), share.to_str());
            None
        }
        Prefix::Verbatim(_) | Prefix::DeviceNS(_) => None,
    }
}
fn boxed_io() {
    let _: std::io::Error = std::io::Error::other("codec failure");
    let sink: Box<dyn Write> = Box::new(Vec::<u8>::new());
    let mut writer = BufWriter::new(sink);
    writer.write_all(b"map").unwrap();
    writer.flush().unwrap();
    let mut input: Box<dyn Read> = Box::new(Cursor::new(b"data"));
    let _ = input.read(&mut [0u8; 4]);
    let mut reader: Box<dyn BufRead> = Box::new(BufReader::new(Cursor::new(b"data")));
    let _ = reader.fill_buf();
    let mut cursor: Box<dyn Seek> = Box::new(Cursor::new(b"data"));
    let _ = cursor.seek(std::io::SeekFrom::Start(0));
    let _ = cursor.stream_position();
}

fn condition_timeout(condition: &std::sync::Condvar, lock: &std::sync::Mutex<bool>) {
    let (_, result) = condition.wait_timeout_while(
        lock.lock().unwrap(), std::time::Duration::from_millis(1), |stopped| !*stopped,
    ).unwrap();
    let _ = result.timed_out();
}
fn indexing(map: &HashMap<Vec<u8>, usize>, key: &[u8]) -> usize {
    map[key]
}
fn positioned_io(file: &std::fs::File, data: &mut [u8]) {
    let _ = file.read_at(data, 0);
    let _ = file.write_at(data, 0);
    let _ = file.set_times(std::fs::FileTimes::new()
        .set_accessed(std::time::UNIX_EPOCH)
        .set_modified(std::time::UNIX_EPOCH));
}

fn os_string_interfaces(value: &OsStr) {
    let _ = "value" == value;
    let _ = value == "value";
    let _ = value.as_encoded_bytes();
    let _ = value.cmp(OsStr::new("other"));
    let _ = unsafe { OsStr::from_encoded_bytes_unchecked(b"value") };
}
fn time_errors(time: std::time::SystemTime) -> Result<std::time::Duration, std::time::SystemTimeError> {
    time.duration_since(std::time::UNIX_EPOCH)
}
fn time_error_duration(error: &std::time::SystemTimeError) -> std::time::Duration {
    error.duration()
}

fn environment_snapshot() -> Vec<(String, String)> {
    std::env::vars_os()
        .filter_map(|(key, value)| Some((key.into_string().ok()?, value.into_string().ok()?)))
        .collect()
}
fn environment_error(error: &std::env::VarError) -> &dyn std::error::Error { error }

fn buffered_lines() -> std::io::Result<()> {
    let _ = std::io::stdin().read_line(&mut String::new())?;
    let _: Vec<String> = std::io::stdin().lock().lines().map_while(Result::ok).collect();
    let mut reader = BufReader::with_capacity(2, Cursor::new(b"one\ntwo\n"));
    let mut line = String::new();
    let _ = reader.read_line(&mut line)?;
    let mut remaining = Vec::new();
    let _ = reader.read_until(b'\n', &mut remaining)?;
    let _ = reader.buffer();
    let _ = reader.capacity();
    let _: Vec<std::io::Result<String>> = reader.lines().collect();
    Ok(())
}

fn map_iterator(map: &HashMap<String, usize>) -> std::collections::hash_map::Iter<'_, String, usize> {
    let iter = map.iter();
    let _ = iter.clone().len();
    iter
}
fn set_lookup(set: &std::collections::HashSet<String>, key: &str) -> Option<usize> {
    set.get(key).map(|value| value.len())
}
fn raw_status(raw: i32) -> std::process::ExitStatus {
    use std::os::unix::process::ExitStatusExt;
    let status = std::process::ExitStatus::from_raw(raw);
    let _ = status.signal();
    let _ = status.into_raw();
    std::process::ExitStatus::from_raw(raw)
}

fn panic_hooks() {
    std::panic::set_hook(Box::new(|info: &std::panic::PanicHookInfo<'_>| {
        let _ = info.payload().downcast_ref::<String>();
        let _ = info.location().map(|location| location.file());
        let _ = format!("{info}");
    }));
    let _ = std::panic::take_hook();
}

fn channel_interfaces(file: std::fs::File) {
    let _ = std::process::Stdio::from(file);
    let (tx, rx) = std::sync::mpsc::channel::<u32>();
    let _ = tx.clone().send(1);
    let _ = rx.recv_timeout(std::time::Duration::from_millis(1));
    let _: &dyn std::error::Error = &std::sync::mpsc::RecvError;
    let _: &dyn std::error::Error = &std::sync::mpsc::RecvTimeoutError::Timeout;
}

struct OpaqueMessage;
#[derive(Debug)]
struct ChannelHandles {
    sender: std::sync::Mutex<std::sync::mpsc::Sender<OpaqueMessage>>,
    synchronous: std::sync::mpsc::SyncSender<OpaqueMessage>,
    receiver: std::sync::mpsc::Receiver<OpaqueMessage>,
}
fn normal_component(component: std::path::Component<'_>) -> Option<&str> {
    match component {
        std::path::Component::Normal(name) => name.to_str(),
        _ => None,
    }
}
fn owned_values(map: HashMap<String, usize>) -> Vec<usize> {
    let iter: std::collections::hash_map::IntoValues<String, usize> = map.into_values();
    let _ = iter.len();
    iter.collect()
}
fn set_from_array() -> std::collections::HashSet<String> {
    std::collections::HashSet::from([String::from("one"), String::from("two")])
}

fn stream_adapters() -> std::io::Result<()> {
    use std::{eprint, eprintln, print, println};
    print!("{}", 1);
    println!("{}", 2);
    eprint!("{}", 3);
    eprintln!("{}", 4);
    std::io::sink().write_all(b"discard")?;
    let mut reader = std::io::empty().chain(std::io::repeat(7).take(4));
    let mut buffer = [0; 4];
    reader.read_exact(&mut buffer)?;
    let _ = reader.get_ref();
    let _ = reader.get_mut();
    let (_, mut limited) = reader.into_inner();
    limited.set_limit(1);
    let _ = limited.limit();
    let _ = limited.get_ref();
    let _ = limited.get_mut();
    let _: std::io::Repeat = limited.into_inner();
    Ok(())
}

fn unix_file_types(kind: std::fs::FileType) -> bool {
    use std::os::unix::fs::FileTypeExt;
    kind.is_socket() || kind.is_fifo() || kind.is_char_device() || kind.is_block_device()
}
