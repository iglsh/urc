mod ctx {
    pub const R: [(&str, &str); 3] = [("a", "b"), ("c", "d"), ("e", "f")];
    pub const Q: [&str; R.len()] = ["", "", ""];
}
use ctx::R;
type F = extern "C" fn(&u8);
extern "C" fn a(_: &u8) {}
const RS: [F; R.len()] = [a, a, a];
#[derive(Clone, Copy, Default, Debug)]
struct C {
    t: Option<u32>,
    r: [Option<bool>; RS.len()],
    q: [u8; ctx::Q.len()],
}
fn main() {
    println!("{:?}", C::default());
    let digits = b"123";
    let octal = |val: u8, c| val.wrapping_mul(8).wrapping_add(c - b'0');
    println!("{}", digits.iter().fold(0, octal));
    let mut p: *const u8 = b"xy".as_ptr();
    let out: *mut *const u8 = &mut p;
    unsafe {
        println!("{}", **out.cast_mut().cast::<*const u8>());
        println!("{}", out.cast_mut() as usize == out as usize)
    }
}
