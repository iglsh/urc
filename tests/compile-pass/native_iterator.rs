fn main() {
    let values: Vec<u32> = [1u32, 2, 3].into_iter().map(|value| value + 1).collect();
    let _ = values.len();
}
