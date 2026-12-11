trait Block {
    type Item;
    type Results: AsRef<[Self::Item]>;
}
fn run<R: Block<Item = u32>>(results: &R::Results) -> usize {
    results.as_ref().len()
}
struct Example;
impl Block for Example {
    type Item = u32;
    type Results = [u32; 4];
}
fn main() {
    assert_eq!(run::<Example>(&[0; 4]), 4);
}
