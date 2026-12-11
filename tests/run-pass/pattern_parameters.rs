unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
enum Bytes {
    Owned(Box<[u8]>),
    Static(&'static [u8]),
}
struct Interest(u8);
impl Interest {
    fn and(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }
}
impl Bytes {
    fn as_slice(&self) -> &[u8] {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Static(bytes) => bytes,
        }
    }
}
fn first<T: Copy>((value, _): &(T, u32)) -> T {
    *value
}
fn nested((a, (b, c)): &(u32, (u16, u8))) -> u32 {
    *a + *b as u32 + *c as u32
}
fn ends([first, .., last]: &[u32; 4]) -> u32 {
    *first + *last
}
fn mutate((value, _): &mut (u64, u64)) {
    *value += 7;
}
fn by_reference(ref value: u64) -> u64 {
    *value
}
fn main() {
    let mut interest = None;
    [Interest(3), Interest(6)].into_iter().for_each(|this| {
        interest = match interest.take() {
            None => Some(this),
            Some(that) => Some(that.and(this)),
        };
    });
    assert!(interest.unwrap().0 == 2);
    let bytes = Bytes::Owned(Box::new([1_u8, 2, 3]));
    assert!(bytes.as_slice()[1] == 2);
    let bytes = Bytes::Static(&[4, 5, 6]);
    assert!(bytes.as_slice()[1] == 5);
    assert!(first(&(17_u64, 9)) == 17);
    assert!(first(&(31_u8, 9)) == 31);
    assert!(nested(&(17, (23, 5))) == 45);
    assert!(ends(&[3, 5, 7, 11]) == 14);
    let mut pair = (17_u64, 23_u64);
    mutate(&mut pair);
    assert!(pair.0 == 24 && pair.1 == 23);
    assert!(by_reference(31) == 31);
    let closure = |(a, b): &(u32, u32)| *a + *b;
    assert!(closure(&(5, 7)) == 12);
    let values = [(2_u32, 17_u32), (1, 23), (1, 41)];
    let best = values.into_iter().min_by_key(|value| value.0).unwrap();
    assert!(best.1 == 23);
    unsafe {
        puts(b"pattern parameters passed\0".as_ptr());
    }
}
