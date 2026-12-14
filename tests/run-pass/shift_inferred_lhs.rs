fn select_limb(a: u128, i: usize) -> u128 {
    const HALF_BITS: usize = 64;
    let select = |limb, i| (limb >> (i * HALF_BITS)) & ((1 << HALF_BITS) - 1);
    select(a, i)
}
fn main() {
    println!("{}", select_limb((42u128 << 64) | 13, 1));
}
