// `Iterator::intersperse` exists, but isn't stable.
trait Extra: Iterator + Sized {
    fn intersperse(self, with: Self::Item) -> Vec<Self::Item>
    where
        Self::Item: Clone,
    {
        self.flat_map(|x| [with.clone(), x]).collect()
    }
}
impl<I: Iterator> Extra for I {}
fn main() {
    println!("{:?}", [1, 2, 3].into_iter().intersperse(0));
}
