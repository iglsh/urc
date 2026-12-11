struct VTable {
    callback: fn(u64) -> u64,
    padding: [u64; 64],
}
trait Offset {
    const VALUE: u64;
}
impl Offset for u8 {
    const VALUE: u64 = 7;
}
impl Offset for u16 {
    const VALUE: u64 = 13;
}
fn callback<T: Offset>(n: u64) -> u64 {
    n + T::VALUE
}
#[inline(never)]
fn table<T: Offset>() -> &'static VTable {
    &VTable {
        callback: callback::<T>,
        padding: [91; 64],
    }
}
#[inline(never)]
fn clobber() {
    core::hint::black_box([1234u64; 1024]);
}
fn main() {
    let a = table::<u8>();
    let b = table::<u16>();
    clobber();
    assert_eq!((a.callback)(35), 42);
    assert_eq!((b.callback)(35), 48);
    assert_eq!(a.padding[63], 91);
    // Borrowed aggregates containing runtime values must stay on the stack.
    let number = core::hint::black_box(99);
    let local = &(number, 3);
    assert_eq!(local.0, 99);
    let function_item = &callback::<u8>;
    assert_eq!(function_item(35), 42);
    println!("vtable promotion ok");
}
