struct Word<const N: usize>;
impl<const N: usize> Word<N> {
    const WIDTH: usize = N;
}
type Wide = Word<4>;

trait Expand {
    type Output;
    fn expand(&self) -> Self::Output;
}
impl Expand for Word<{ Wide::WIDTH / 2 }> {
    type Output = Wide;

    fn expand(&self) -> Self::Output {
        Word
    }
}
impl Word<{ Wide::WIDTH / 2 }> {
    fn expand(&self) -> u8 {
        42
    }
}
fn generic<const N: usize>(word: &Word<N>) -> <Word<N> as Expand>::Output
where
    Word<N>: Expand,
{
    word.expand()
}
fn main() {
    let narrow = Word::<2>;
    assert_eq!(narrow.expand(), 42);
    let _: Wide = generic(&narrow);
}
