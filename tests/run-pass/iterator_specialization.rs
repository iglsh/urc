unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
fn main() {
    let (small, large): (Vec<u32>, Vec<u64>) =
        (0usize..4).map(|x| (x as u32, x as u64 + 10)).unzip();
    assert!(small.len() == 4 && small[3] == 3 && large.len() == 4 && large[3] == 13);
    let (a, b): (Vec<u32>, Vec<u64>) = (0usize..8)
        .filter(|x| x % 2 == 0)
        .map(|x| (x as u32, x as u64 + 20))
        .unzip();
    assert!(a.len() == 4 && a[3] == 6 && b[3] == 26);
    unsafe {
        puts(b"iterator specialization passed\0".as_ptr());
    }
}
