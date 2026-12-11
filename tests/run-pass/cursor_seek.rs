use std::io::{BufRead, BufReader, BufWriter, Cursor, ErrorKind, Read, Seek, SeekFrom, Write};

fn main() {
    let mut cursor = Cursor::new(Vec::new());
    Write::by_ref(&mut cursor)
        .write_all(b"header body")
        .unwrap();
    cursor.rewind().unwrap();
    assert_eq!(cursor.seek(SeekFrom::End(-4)).unwrap(), 7);
    let mut data = [0; 4];
    Read::by_ref(&mut cursor).read_exact(&mut data).unwrap();
    assert_eq!(&data, b"body");

    assert_eq!(
        cursor.seek(SeekFrom::End(-12)).unwrap_err().kind(),
        ErrorKind::InvalidInput
    );
    assert_eq!(cursor.stream_position().unwrap(), 11);
    assert_eq!(
        cursor.seek(SeekFrom::Current(-12)).unwrap_err().kind(),
        ErrorKind::InvalidInput
    );
    assert_eq!(cursor.seek(SeekFrom::Start(u64::MAX)).unwrap(), u64::MAX);
    assert!(cursor.fill_buf().unwrap().is_empty());
    assert_eq!(
        cursor.seek(SeekFrom::Current(1)).unwrap_err().kind(),
        ErrorKind::InvalidInput
    );
    assert_eq!(cursor.stream_position().unwrap(), u64::MAX);

    let mut limited = Cursor::new(b"abc\ndef").take(2);
    assert_eq!(limited.fill_buf().unwrap(), b"ab");
    let mut bytes = Vec::new();
    assert_eq!(limited.read_until(b'\n', &mut bytes).unwrap(), 2);
    assert_eq!(bytes, b"ab");
    assert!(limited.fill_buf().unwrap().is_empty());
    assert_eq!(limited.into_inner().position(), 2);

    let mut reader = BufReader::with_capacity(4, Cursor::new(&b"abcdefgh"[..]));
    assert_eq!(reader.fill_buf().unwrap(), b"abcd");
    reader.consume(2);
    assert_eq!(reader.stream_position().unwrap(), 2);
    reader.seek_relative(-1).unwrap();
    assert_eq!(reader.buffer(), b"bcd");
    reader.seek_relative(5).unwrap();
    assert!(reader.buffer().is_empty());
    assert_eq!(reader.stream_position().unwrap(), 6);
    reader.read_exact(&mut data[..2]).unwrap();
    assert_eq!(&data[..2], b"gh");

    let mut writer = BufWriter::with_capacity(8, Cursor::new(Vec::new()));
    writer.write_all(b"hello").unwrap();
    writer.seek_relative(-2).unwrap();
    assert!(writer.buffer().is_empty());
    writer.write_all(b"!").unwrap();
    assert_eq!(writer.into_inner().unwrap().into_inner(), b"hel!o");
}
