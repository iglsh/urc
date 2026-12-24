use std::ops::Deref;
struct L<T>(Vec<T>);
impl<T> Deref for L<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.0
    }
}
impl<T> L<T> {
    fn iter(&self) -> <&'_ L<T> as IntoIterator>::IntoIter
    where
        T: Copy,
    {
        self.into_iter()
    }
}
impl<'a, T: Copy> IntoIterator for &'a L<T> {
    type Item = T;
    type IntoIter = std::iter::Copied<std::slice::Iter<'a, T>>;
    fn into_iter(self) -> Self::IntoIter {
        self[..].iter().copied()
    }
}
trait Vis {
    fn vis(&self) -> usize;
}
impl Vis for String {
    fn vis(&self) -> usize {
        self.len()
    }
}
impl Vis for u8 {
    fn vis(&self) -> usize {
        *self as usize
    }
}
impl<'t, T: Vis> Vis for &'t L<T> {
    fn vis(&self) -> usize {
        let mut n = 0;
        for e in self.iter() {
            n += Vis::vis(e)
        }
        n
    }
}
fn main() {
    println!("{}", (&L(vec!["a".to_string(), "bc".to_string()])).vis());
    let s: u8 = L(vec![1u8, 2]).iter().sum();
    println!("{s}");
}
