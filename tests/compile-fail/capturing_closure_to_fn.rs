fn main() {
    let y = std::env::args().count();
    let f: fn(usize) -> usize = |x| x + y;
    f(1);
}
