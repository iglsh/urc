use std::error::Error as _;
use std::fmt;
use std::io::{Error, ErrorKind};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

#[derive(Debug)]
struct Root;
impl fmt::Display for Root {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("root cause")
    }
}
impl std::error::Error for Root {}
struct Payload {
    message: String,
    drops: Arc<AtomicUsize>,
    root: Root,
}
impl fmt::Debug for Payload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Payload").field(&self.message).finish()
    }
}
impl fmt::Display for Payload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "payload: {}", self.message)
    }
}
impl std::error::Error for Payload {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.root)
    }
}
impl Drop for Payload {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::SeqCst);
    }
}
fn payload(drops: &Arc<AtomicUsize>) -> Payload {
    Payload {
        message: "first".into(),
        drops: drops.clone(),
        root: Root,
    }
}
fn count(drops: &Arc<AtomicUsize>, expected: usize) {
    assert_eq!(drops.load(Ordering::SeqCst), expected);
}
fn send_sync<T: Send + Sync>() {}
fn main() {
    if std::env::args().nth(1).as_deref() == Some("os") {
        for code in [-1234567, -1, 0].into_iter().chain(1..=160) {
            let error = Error::from_raw_os_error(code);
            println!("{code}: {:?} | {error} | {error:?}", error.kind());
        }
        return;
    }
    send_sync::<Error>();
    let drops = Arc::new(AtomicUsize::new(0));
    let mut error = Error::new(ErrorKind::InvalidData, payload(&drops));
    count(&drops, 0);
    assert_eq!(error.kind(), ErrorKind::InvalidData);
    assert_eq!(error.raw_os_error(), None);
    assert_eq!(error.to_string(), "payload: first");
    assert_eq!(
        format!("{error:?}"),
        "Custom { kind: InvalidData, error: Payload(\"first\") }"
    );
    assert!(error.get_ref().unwrap().is::<Payload>());
    assert_eq!(error.source().unwrap().to_string(), "root cause");
    assert!(error.source().unwrap().is::<Root>());
    error
        .get_mut()
        .unwrap()
        .downcast_mut::<Payload>()
        .unwrap()
        .message = "changed".into();
    assert_eq!(error.to_string(), "payload: changed");
    let error = error.downcast::<Root>().unwrap_err();
    count(&drops, 0);
    assert_eq!(error.kind(), ErrorKind::InvalidData);
    let value = error.downcast::<Payload>().unwrap();
    count(&drops, 0);
    assert_eq!(value.message, "changed");
    drop(value);
    count(&drops, 1);

    let boxed = Error::other(payload(&drops)).into_inner().unwrap();
    count(&drops, 1);
    assert!(boxed.is::<Payload>());
    drop(boxed.downcast::<Payload>().unwrap());
    count(&drops, 2);
    let boxed: Box<dyn std::error::Error + Send + Sync> = Box::new(payload(&drops));
    let pointer = &*boxed as *const _ as *const ();
    let error = Error::new(ErrorKind::Other, boxed);
    assert_eq!(pointer, error.get_ref().unwrap() as *const _ as *const ());
    drop(error);
    count(&drops, 3);

    let shared = drops.clone();
    let error = std::thread::spawn(move || Error::other(payload(&shared)))
        .join()
        .unwrap();
    assert!(error.get_ref().unwrap().is::<Payload>());
    count(&drops, 3);
    drop(error);
    count(&drops, 4);
    let nested = Error::other(Error::new(ErrorKind::InvalidData, payload(&drops)));
    assert!(nested.get_ref().unwrap().is::<Error>());
    assert!(nested.source().unwrap().is::<Root>());
    let inner = nested.downcast::<Error>().unwrap();
    assert_eq!(inner.kind(), ErrorKind::InvalidData);
    drop(inner);
    count(&drops, 5);

    for error in [
        Error::other("borrowed message"),
        Error::other("owned message".to_string()),
    ] {
        assert!(error.get_ref().is_some());
        assert!(error.source().is_none());
        assert_eq!(error.kind(), ErrorKind::Other);
        assert_eq!(error.to_string(), error.get_ref().unwrap().to_string());
    }
    let mut simple = Error::from(ErrorKind::NotFound);
    assert!(simple.get_ref().is_none());
    assert!(simple.get_mut().is_none());
    assert!(simple.source().is_none());
    assert_eq!(simple.raw_os_error(), None);
    assert_eq!(format!("{simple:?}"), "Kind(NotFound)");
    assert!(simple
        .downcast::<Payload>()
        .unwrap_err()
        .into_inner()
        .is_none());
    let os = Error::from_raw_os_error(2)
        .downcast::<Payload>()
        .unwrap_err();
    assert_eq!(os.raw_os_error(), Some(2));
    assert_eq!(os.kind(), ErrorKind::NotFound);
    assert!(os.get_ref().is_none());
    assert!(os.into_inner().is_none());
    let error: Error = std::ffi::CString::new("a\0b").unwrap_err().into();
    assert_eq!(error.kind(), ErrorKind::InvalidInput);
    assert!(error.get_ref().is_none());
    assert_eq!(error.to_string(), "data provided contains a nul byte");
    let error: Error = Vec::<u8>::new().try_reserve(usize::MAX).unwrap_err().into();
    assert_eq!(error.kind(), ErrorKind::OutOfMemory);
    assert!(error.get_ref().is_none());
    println!("io error payloads ok");
}
