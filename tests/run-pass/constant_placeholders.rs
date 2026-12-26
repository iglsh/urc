// A constant's type annotations may leave parts to inference.
struct State {
    n: u32,
}
static mut STATE: *mut State = 0 as *mut _;
const F: fn(u32) -> u32 = |x: _| x + 1;
static S: &[u8] = &[1u8, 2] as &[_];
fn main() {
    unsafe {
        assert!(STATE.is_null());
        STATE = &mut State { n: 3 };
        println!("{}", (*STATE).n);
    }
    println!("{} {}", F(1), S.len());
}
