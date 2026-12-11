unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}

const OTHER: usize = 19;
const fn other(_: usize) -> usize {
    OTHER
}
const fn cast(value: u32) -> u8 {
    (value + 4) as u8
}
const fn choose(a: usize, b: usize) -> usize {
    let combined: usize = a + b;
    if a > b { combined + 1 } else { combined - 1 }
}
const fn factorial(n: usize) -> usize {
    if n == 0 { 1 } else { n * factorial(n - 1) }
}
const fn safe_division(d: usize) -> bool {
    d == 0 || 10 / d > 0
}
const fn size_of() -> usize {
    123
}
const fn usize_from_u32(value: u32) -> usize {
    (value + 7) as usize
}
const fn capacity(size: usize) -> usize {
    if size == 1 {
        8
    } else if size <= 1024 {
        4
    } else {
        1
    }
}
struct Capacity<T>(core::marker::PhantomData<T>);
struct EventCounter(usize);
const DUMMY: EventCounter = EventCounter(usize::MAX);
impl<T> Capacity<T> {
    const MIN: usize = capacity(core::mem::size_of::<T>());
}
#[repr(C)]
struct Large {
    first: u64,
    bytes: [u8; 2048],
}

const RESULT: usize = choose(4, 1);
const CAST: u8 = cast(258);
const RETURNED: usize = other(3);
const FACTORIAL: usize = factorial(5);
const SAFE: bool = safe_division(0) && !safe_division(20);
const SHADOWED: usize = size_of() + usize_from_u32(3);

fn main() {
    assert!(DUMMY.0 == usize::MAX);
    let array = [0u8; choose(2, 3)];
    let fat_pointer: [u8; core::mem::size_of::<&str>()] = [0u8; 16];
    assert!(fat_pointer.len() == 16);
    assert!(array.len() == 4 && RESULT == 6);
    assert!(CAST == 6 && RETURNED == 19 && FACTORIAL == 120 && SAFE && SHADOWED == 133);
    assert!(Capacity::<u8>::MIN == 8 && Capacity::<u64>::MIN == 4);
    assert!(Capacity::<[u8; 2048]>::MIN == 1 && Capacity::<Large>::MIN == 1);
    unsafe {
        puts(b"const functions passed\0".as_ptr());
    }
}
