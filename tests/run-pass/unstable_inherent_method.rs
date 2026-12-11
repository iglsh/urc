use std::alloc::Layout;
trait Padding {
    fn padding_needed_for(&self, alignment: usize) -> usize;
}
impl Padding for Layout {
    fn padding_needed_for(&self, alignment: usize) -> usize {
        self.size().next_multiple_of(alignment) - self.size()
    }
}
fn main() {
    let layout = Layout::from_size_align(5, 1).unwrap();
    assert_eq!(layout.padding_needed_for(4), 3);
}
