trait Width {
    const WIDTH: usize;
}

struct Byte;

impl Width for Byte {
    const WIDTH: usize = 3;
}

trait Marker {
    fn marker(&self) -> usize;
}

impl Marker for [u8; Byte::WIDTH] {
    fn marker(&self) -> usize {
        self.len()
    }
}

fn main() {
    assert_eq!([0u8; 3].marker(), 3);
}
