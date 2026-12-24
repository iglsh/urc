#![feature(impl_trait_in_assoc_type)]
struct M<T>(Vec<T>);
impl<T: Clone> IntoIterator for M<T> { type Item = (T, u8); type IntoIter = impl Iterator<Item = (T, u8)>; fn into_iter(self) -> Self::IntoIter { self.0.into_iter().map(|t| (t.clone(), 1)) } }
fn main(){ for (a, b) in M(vec!["x", "y"]) { println!("{a} {b}"); } let v: Vec<_> = M(vec![1, 2]).into_iter().collect(); println!("{v:?}"); }
