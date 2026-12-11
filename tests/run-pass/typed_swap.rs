unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}

fn main() {
    let mut a = 7u8;
    let mut b = 9u8;
    core::mem::swap(&mut a, &mut b);
    assert!(a == 9 && b == 7);
    let mut first = (1u32, 2u64);
    let mut second = (3u32, 4u64);
    core::mem::swap(&mut first, &mut second);
    assert!(first.0 == 3 && first.1 == 4 && second.0 == 1 && second.1 == 2);
    let mut large = [5u64; 40];
    let mut other = [8u64; 40];
    core::mem::swap(&mut large, &mut other);
    assert!(large[0] == 8 && large[39] == 8 && other[0] == 5 && other[39] == 5);
    core::mem::swap(&mut (), &mut ());
    unsafe {
        puts(b"typed swaps passed\0".as_ptr());
    }
}
