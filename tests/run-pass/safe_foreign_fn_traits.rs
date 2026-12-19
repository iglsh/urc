unsafe extern "C" { safe fn abs(x: i32) -> i32; }
fn main() {
    assert_eq!(Some(-2i32).map_or(0, abs), 2);
    let ptr: extern "C" fn(i32) -> i32 = abs;
    assert_eq!(Some(-3i32).map_or(0, ptr), 3);
}
