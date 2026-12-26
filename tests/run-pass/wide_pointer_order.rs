// Wide pointers are ordered by address first, then by length.
fn order(a: *const [u8], b: *const [u8]) -> String {
    format!("{:?} {} {} {} {}", a.cmp(&b), a < b, a <= b, a > b, a >= b)
}

fn main() {
    let array = std::hint::black_box([0u8, 1, 2, 3, 4]);
    println!("{}", order(&array[..0], &array[..1]));
    println!("{}", order(&array[..], &array[1..2]));
    println!("{}", order(&array[2..], &array[1..]));
    println!("{}", order(&array[2..], &array[2..]));
    println!("{}", order(&array[2..], &array[2..3]));
    let (low, high) = (1u128 << 64, 3u128);
    println!("{} {}", std::hint::black_box(low) < high, (low as i128) > -(high as i128));
}
