unsafe extern "C" {
    fn printf(fmt: *const u8, ...) -> i32;
}
trait Number {
    const BASE: u32;
    const ANSWER: u32 = Self::BASE + 1;
}
struct FortyOne;
impl Number for FortyOne {
    const BASE: u32 = 41;
}
const ANSWER: u32 = <FortyOne as Number>::ANSWER;
fn main() {
    unsafe {
        printf("%u\n\0" as *const str as *const u8, ANSWER);
    }
}
