const ORDER: [usize; 3] = [2, 0, 1];
fn reorder<T: Default + Copy>(input: &[T]) -> [i32; 3]
where
    i32: From<T>,
{
    let mut output = [0; 3];
    for i in 0..3 {
        output[ORDER[i]] = i32::from(input[i]);
    }
    output
}
fn main() {
    assert_eq!(reorder(&[1u8, 2, 3]), [2, 3, 1]);
}
