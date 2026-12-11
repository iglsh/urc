unsafe extern "C" {
    fn printf(format: *const u8, ...) -> i32;
}

fn main() {
    let plus_one: fn(i32) -> i32 = |n| n + 1;
    let sum: fn(i32, i32) -> i32 = |a, b| a + b;
    unsafe {
        printf(
            "%d %d\n\0" as *const str as *const u8,
            plus_one(4),
            sum(3, 7),
        );
    }
}
