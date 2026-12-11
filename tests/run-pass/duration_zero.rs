unsafe extern "C" {
    fn printf(fmt: *const u8, ...) -> i32;
}
const ZERO: core::time::Duration = core::time::Duration::from_nanos(0);
fn main() {
    let z = core::time::Duration::ZERO;
    let direct = ZERO;
    let seconds = core::time::Duration::from_secs(7);
    unsafe {
        printf(
            "%llu %u %llu %u\n\0" as *const str as *const u8,
            z.as_secs(),
            z.subsec_nanos(),
            direct.as_secs(),
            direct.subsec_nanos(),
        );
        printf(
            "%llu %u\n\0" as *const str as *const u8,
            seconds.as_secs(),
            seconds.subsec_nanos(),
        );
    }
}
