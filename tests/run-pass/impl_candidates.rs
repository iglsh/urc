trait Choose<Rhs> {
    fn choose(&self, rhs: Rhs) -> u32;
}
struct Wrapper<T>(T);
impl Choose<Vec<u8>> for Wrapper<u32> {
    fn choose(&self, _: Vec<u8>) -> u32 {
        1
    }
}
impl Choose<Vec<u16>> for Wrapper<u32> {
    fn choose(&self, _: Vec<u16>) -> u32 {
        2
    }
}
impl<const N: usize> Choose<[u8; N]> for Wrapper<u32> {
    fn choose(&self, _: [u8; N]) -> u32 {
        N as u32
    }
}
impl<T> Choose<Option<T>> for Wrapper<u32> {
    fn choose(&self, _: Option<T>) -> u32 {
        3
    }
}
impl<T> Choose<&T> for Wrapper<T> {
    fn choose(&self, _: &T) -> u32 {
        4
    }
}
trait Element {
    type Item;
}
impl Element for u32 {
    type Item = u8;
}
struct Family<T>(T);
impl<T: Element> Choose<(T::Item, u32)> for Family<T> {
    fn choose(&self, _: (T::Item, u32)) -> u32 {
        5
    }
}
fn generic<T: Element>(family: Family<T>, value: T::Item) -> u32 {
    family.choose((value, 0))
}
fn main() {
    let value = Wrapper(0u32);
    assert_eq!(value.choose(vec![1u8]), 1);
    assert_eq!(value.choose(vec![1u16]), 2);
    assert_eq!(value.choose([0u8; 6]), 6);
    assert_eq!(value.choose(Some(false)), 3);
    assert_eq!(value.choose(&42u32), 4);
    assert_eq!(generic(Family(0u32), 1u8), 5);
    println!("impl candidates ok");
}
