fn main() {
    let (a, b): (Vec<u8>, String) = [(1u8, 'x'), (2, 'y')].into_iter().unzip();
    println!("{a:?} {b}");
    go(std::iter::once((1, 2)));
    go([(3, 4)].into_iter());
    let mut t = (vec![0u32], std::collections::BTreeSet::new());
    t.extend((0..4).map(|x| (x, x % 2)));
    println!("{t:?}");
    t.extend(std::iter::once((9, 9)).map(|(a, b)| (a + 1, b)));
    t.extend(vec![(1, 7)].into_iter().filter(|x| x.0 == 1));
    println!("{t:?}");
}
trait Array {
    type Item;
}
impl<T, const N: usize> Array for [T; N] {
    type Item = T;
}
struct Small<A: Array>(Vec<A::Item>);
impl<A: Array> Extend<A::Item> for Small<A> {
    fn extend<I: IntoIterator<Item = A::Item>>(&mut self, i: I) {
        for x in i {
            self.0.push(x)
        }
    }
}
impl<A: Array> Default for Small<A> {
    fn default() -> Self {
        Small(Vec::new())
    }
}
#[derive(Debug, Clone, Copy)]
struct Pu(u128);
#[test]
fn t() {}
pub fn go(i: impl Iterator<Item = (u128, u8)>) {
    let (a, b): (Small<[Pu; 1]>, Small<[u8; 2]>) = i.map(|(a, b)| (Pu(a), b)).unzip();
    println!("{:?} {:?}", a.0, b.0);
}
