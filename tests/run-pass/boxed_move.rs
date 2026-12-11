unsafe extern "C" {
    fn printf(format: *const u8, ...) -> i32;
}

fn main() {
    let small = vec![3u64, 5, 7];
    let large = vec![
        1u64, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    ];
    unsafe {
        printf(
            "%llu %llu %llu %llu\n\0" as *const str as *const u8,
            small[0],
            small[2],
            large[0],
            large[19],
        );
    }
}
