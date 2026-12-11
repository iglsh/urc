#[inline(never)]
fn stack_work(depth: usize) -> usize {
    let mut bytes = std::hint::black_box([7u8; 8192]);
    let nested = if depth == 0 { 0 } else { stack_work(depth - 1) };
    std::hint::black_box(&mut bytes);
    nested + bytes[depth] as usize
}

fn main() {
    let answer = std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(|| stack_work(64))
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(answer, 65 * 7);
    // Small requests are rounded to the platform minimum instead of ignored.
    assert_eq!(
        std::thread::Builder::new()
            .stack_size(123)
            .spawn(|| 42)
            .unwrap()
            .join()
            .unwrap(),
        42
    );
    assert!(
        std::thread::Builder::new()
            .stack_size(usize::MAX)
            .spawn(|| ())
            .is_err()
    );
    println!("thread stack ok");
}
