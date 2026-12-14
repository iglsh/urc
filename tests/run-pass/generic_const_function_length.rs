const fn length<T, const EXTRA: usize>() -> usize {
    let n = core::mem::size_of::<T>();
    assert!(n <= 16);
    n + EXTRA
}
const fn forwarded<T>() -> usize {
    length::<T, 2>()
}
fn main() {
    let data: [Option<u8>; forwarded::<u32>()] = Default::default();
    println!("{}", data.len());
}
