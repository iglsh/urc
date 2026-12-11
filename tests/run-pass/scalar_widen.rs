#[derive(Copy, Clone)]
#[repr(i8)]
enum Signed {
    Negative = -17,
    Positive = 29,
}
#[derive(Copy, Clone)]
#[repr(u64)]
enum Unsigned {
    Large = u64::MAX,
}
fn main() {
    const NEGATIVE: Signed = Signed::Negative;
    assert!(NEGATIVE as i128 == -17);
    assert!(NEGATIVE as u128 == u128::MAX - 16);
    let negative = std::hint::black_box(Signed::Negative);
    let positive = std::hint::black_box(Signed::Positive);
    let large = std::hint::black_box(Unsigned::Large);
    println!(
        "{} {} {} {}",
        negative as i128, negative as u128, positive as u128, large as u128
    );
    println!(
        "{} {} {}",
        std::hint::black_box(true) as u128,
        std::hint::black_box(false) as i128,
        std::hint::black_box('🦀') as u128
    );
}
