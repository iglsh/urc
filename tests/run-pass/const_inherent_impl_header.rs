struct Size;
impl Size {
    const WIDTH: usize = 3;
}

struct Buffer<const N: usize>([u8; N]);
impl Buffer<{ Size::WIDTH }> {
    fn new() -> Self {
        Self([42; Size::WIDTH])
    }
}

fn main() {
    assert_eq!(Buffer::new().0, [42; 3]);
}
