//! Variables far from the frame pointer, read while something is on the stack.
use std::hint::black_box as bb;
fn far(x: u8, y: u8, a: i64, b: i64) -> (u8, u8, i64, i32) {
    let room = bb([1u8; 3000]);
    let (x, y, a, b) = (bb(x), bb(y), bb(a), bb(b));
    let more = bb([2u16; 1500]);
    let c = i32::from(room[7]) * i32::from(more[9]) + a as i32;
    (
        x.saturating_add(y),
        x.saturating_sub(y),
        a.saturating_mul(b).saturating_sub(a),
        c / (b as i32 | 1),
    )
}
fn main() {
    println!("{:?}", far(200, 100, 1 << 40, -3));
    println!("{:?}", far(3, 100, i64::MIN, 7));
}
