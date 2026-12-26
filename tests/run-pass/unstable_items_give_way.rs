// A trait's items are meant when the library's own of that name isn't stable yet.
trait Bits {
    const SIGN_MASK: u32;
    const MANTISSA_MASK: u32;
    const DIGITS: u32;
}
impl Bits for f32 {
    const SIGN_MASK: u32 = 1;
    const MANTISSA_MASK: u32 = 2;
    const DIGITS: u32 = 3;
}

const MASK: u32 = f32::SIGN_MASK;

fn main() {
    let array = [0; <f32 as Bits>::MANTISSA_MASK as usize];
    assert_eq!((MASK, array.len()), (1, 2));
    assert_eq!((f32::SIGN_MASK, <f32>::MANTISSA_MASK), (1, 2));
    // A stable one stays first.
    assert_eq!((f32::DIGITS, <f32 as Bits>::DIGITS), (6, 3));
}
