trait Length {
    const LEN: usize;
}
struct Bit;
struct UInt<U, B>(U, B);
struct Zero;
impl Length for Zero {
    const LEN: usize = 0;
}
impl<U: Length> Length for UInt<U, Bit> {
    const LEN: usize = 2 * U::LEN + 1;
}
type One = UInt<Zero, Bit>;
type Three = UInt<One, Bit>;
trait ArraySize: Length {
    type Storage<T>;
}
impl ArraySize for Three {
    type Storage<T> = [T; 3];
}
struct Storage<T, U: ArraySize>(U::Storage<T>);
impl<T, U: ArraySize<Storage<T> = [T; N]>, const N: usize> From<[T; N]> for Storage<T, U> {
    fn from(a: [T; N]) -> Self {
        Self(a)
    }
}
trait Serialize {
    type Size: ArraySize;
    fn serialize(&self) -> Serialized<Self>;
}
type Serialized<T> = Storage<u8, <T as Serialize>::Size>;
impl Serialize for [u8; Three::LEN] {
    type Size = Three;
    fn serialize(&self) -> Serialized<Self> {
        (*self).into()
    }
}
fn main() {
    assert_eq!([1, 2, 3].serialize().0, [1, 2, 3]);
}
