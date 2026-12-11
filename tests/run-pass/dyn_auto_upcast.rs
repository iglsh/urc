unsafe extern "C" {
    fn printf(fmt: *const u8, ...) -> i32;
}
trait Answer {
    fn value(&self) -> u32;
}
impl Answer for u32 {
    fn value(&self) -> u32 {
        *self
    }
}
fn erase(x: &(dyn Answer + Send + Sync)) -> &dyn Answer {
    x
}
fn main() {
    let value = 42u32;
    let full: &(dyn Answer + Send + Sync) = &value;
    let shorter = erase(full);
    unsafe {
        printf("%u\n\0" as *const str as *const u8, shorter.value());
    }
}
