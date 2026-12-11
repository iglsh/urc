use std::fmt;
use std::io::{self, ErrorKind, Read, Write};
#[derive(Debug)]
struct Failure(&'static str);
impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}
impl std::error::Error for Failure {}
struct Reader {
    bytes: &'static [u8],
    position: usize,
    calls: usize,
    fail: bool,
}
impl Reader {
    fn new(bytes: &'static [u8], fail: bool) -> Self {
        Self {
            bytes,
            position: 0,
            calls: 0,
            fail,
        }
    }
}
impl Read for Reader {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        if buffer.is_empty() {
            return Ok(0);
        }
        self.calls += 1;
        if self.calls % 2 == 1 {
            return Err(io::Error::new(
                ErrorKind::Interrupted,
                Failure("retry read"),
            ));
        }
        if self.position == self.bytes.len() {
            return if self.fail {
                Err(io::Error::new(
                    ErrorKind::PermissionDenied,
                    Failure("read failed"),
                ))
            } else {
                Ok(0)
            };
        }
        buffer[0] = self.bytes[self.position];
        self.position += 1;
        Ok(1)
    }
}
struct Writer {
    bytes: Vec<u8>,
    calls: usize,
    fail: bool,
    zero: bool,
}
impl Writer {
    fn new(fail: bool, zero: bool) -> Self {
        Self {
            bytes: Vec::new(),
            calls: 0,
            fail,
            zero,
        }
    }
}
impl Write for Writer {
    fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
        if buffer.is_empty() {
            return Ok(0);
        }
        self.calls += 1;
        if self.calls % 2 == 1 {
            return Err(io::Error::new(
                ErrorKind::Interrupted,
                Failure("retry write"),
            ));
        }
        if self.fail && self.bytes.len() >= 2 {
            return Err(io::Error::new(
                ErrorKind::PermissionDenied,
                Failure("write failed"),
            ));
        }
        if self.zero {
            return Ok(0);
        }
        let count = buffer.len().min(2);
        self.bytes.extend_from_slice(&buffer[..count]);
        Ok(count)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
struct BadFormatter;
impl fmt::Display for BadFormatter {
    fn fmt(&self, _: &mut fmt::Formatter<'_>) -> fmt::Result {
        Err(fmt::Error)
    }
}
fn main() {
    if std::env::args().nth(1).as_deref() == Some("bad-formatter") {
        let _ = Writer::new(false, false).write_fmt(format_args!("{}", BadFormatter));
        println!("formatting error was swallowed");
        return;
    }
    let mut empty = Reader::new(b"", true);
    empty.read_exact(&mut []).unwrap();
    assert_eq!(empty.calls, 0);
    let mut buffer = [b'X'; 4];
    Reader::new(b"abcd", false).read_exact(&mut buffer).unwrap();
    assert_eq!(&buffer, b"abcd");
    let mut buffer = [b'X'; 4];
    let error = Reader::new(b"ab", false)
        .read_exact(&mut buffer)
        .unwrap_err();
    assert_eq!(&buffer, b"abXX");
    assert_eq!(error.kind(), ErrorKind::UnexpectedEof);
    assert!(error.get_ref().is_none());
    assert_eq!(error.to_string(), "failed to fill whole buffer");
    let mut buffer = [b'X'; 4];
    let error = Reader::new(b"ab", true)
        .read_exact(&mut buffer)
        .unwrap_err();
    assert_eq!(&buffer, b"abXX");
    assert_eq!(error.kind(), ErrorKind::PermissionDenied);
    assert_eq!(error.downcast::<Failure>().unwrap().0, "read failed");
    let mut bytes = b"pre".to_vec();
    assert_eq!(
        Reader::new(b"ab", false).read_to_end(&mut bytes).unwrap(),
        2
    );
    assert_eq!(&bytes, b"preab");
    let mut text = String::from("pre");
    let error = Reader::new(b"ab", true)
        .read_to_string(&mut text)
        .unwrap_err();
    assert_eq!(text, "preab");
    assert_eq!(error.to_string(), "read failed");
    let mut text = String::from("pre");
    let error = Reader::new(b"a\xff", true)
        .read_to_string(&mut text)
        .unwrap_err();
    assert_eq!(text, "pre");
    assert_eq!(error.kind(), ErrorKind::PermissionDenied);
    assert_eq!(error.to_string(), "read failed");
    let mut text = String::from("pre");
    let error = Reader::new(b"a\xff", false)
        .read_to_string(&mut text)
        .unwrap_err();
    assert_eq!(text, "pre");
    assert_eq!(error.kind(), ErrorKind::InvalidData);
    assert_eq!(error.to_string(), "stream did not contain valid UTF-8");
    let mut text = String::from("pre");
    assert_eq!(
        Reader::new(b"ab", false).read_to_string(&mut text).unwrap(),
        2
    );
    assert_eq!(text, "preab");
    assert_eq!(io::read_to_string(Reader::new(b"ab", false)).unwrap(), "ab");
    assert_eq!(
        io::read_to_string(Reader::new(b"\xff", false))
            .unwrap_err()
            .kind(),
        ErrorKind::InvalidData
    );
    assert_eq!(
        io::read_to_string(Reader::new(b"ab", true))
            .unwrap_err()
            .kind(),
        ErrorKind::PermissionDenied
    );
    let mut writer = Writer::new(false, false);
    writer.write_all(&[]).unwrap();
    assert_eq!(writer.calls, 0);
    writer.write_all(b"abcdef").unwrap();
    assert_eq!(&writer.bytes, b"abcdef");
    let mut writer = Writer::new(true, false);
    let error = writer.write_all(b"abcd").unwrap_err();
    assert_eq!(&writer.bytes, b"ab");
    assert_eq!(error.kind(), ErrorKind::PermissionDenied);
    assert_eq!(error.downcast::<Failure>().unwrap().0, "write failed");
    let error = Writer::new(false, true).write_all(b"a").unwrap_err();
    assert_eq!(error.kind(), ErrorKind::WriteZero);
    assert!(error.get_ref().is_none());
    assert_eq!(error.to_string(), "failed to write whole buffer");
    let mut writer = Writer::new(false, false);
    write!(writer, "value = {}", 42).unwrap();
    assert_eq!(&writer.bytes, b"value = 42");
    let error = write!(Writer::new(true, false), "abcdef").unwrap_err();
    assert_eq!(error.downcast::<Failure>().unwrap().0, "write failed");
    println!("io retry ok");
}
