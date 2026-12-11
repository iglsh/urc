use std::io::{self, BufWriter, ErrorKind, Write};

#[derive(Debug, Default)]
struct PartialWriter {
    written: Vec<u8>,
    calls: usize,
    fail: bool,
}

impl Write for PartialWriter {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        self.calls += 1;
        if self.calls == 1 {
            return Err(ErrorKind::Interrupted.into());
        }
        if self.fail && self.calls > 2 {
            return Err(ErrorKind::BrokenPipe.into());
        }
        let count = data.len().min(2);
        self.written.extend_from_slice(&data[..count]);
        Ok(count)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn main() {
    let mut writer = BufWriter::with_capacity(
        8,
        PartialWriter {
            fail: true,
            ..PartialWriter::default()
        },
    );
    writer.write_all(b"hello").unwrap();
    assert!(writer.get_ref().written.is_empty());

    let error = writer.into_inner().unwrap_err();
    assert_eq!(error.error().kind(), ErrorKind::BrokenPipe);
    let mut writer = error.into_inner();
    assert_eq!(&writer.get_ref().written, b"he");
    assert_eq!(writer.buffer(), b"llo");
    writer.get_mut().fail = false;
    assert_eq!(&writer.into_inner().unwrap().written, b"hello");

    let mut output = Vec::new();
    {
        let mut writer = BufWriter::new(&mut output);
        writer.write_all(b"drop flushes this").unwrap();
    }
    assert_eq!(&output, b"drop flushes this");
}
