trait Storage {
    fn iter(&self) -> impl Iterator<Item = &u32>;
}
impl Storage for [u32; 3] {
    fn iter(&self) -> impl Iterator<Item = &u32> {
        self.as_slice().iter()
    }
}
impl Storage for Vec<u32> {
    fn iter(&self) -> impl Iterator<Item = &u32> {
        self.as_slice().iter().rev()
    }
}
fn run<S: Storage>(storage: S) -> u32 {
    storage
        .iter()
        .copied()
        .filter(|value| *value > 6)
        .fold(0, |sum, value| sum * 10 + value)
}
fn main() {
    assert_eq!(run([7, 5, 8]), 78);
    assert_eq!(run(vec![9, 2, 8]), 89);
}
