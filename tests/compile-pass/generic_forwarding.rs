fn inner<'a, 'b, A, B, X, Y>(a: &'a A, b: &'b B)
where
    &'a A: IntoIterator<Item = X>,
    &'b B: IntoIterator<Item = Y>,
    X: PartialEq<Y>,
{
}
fn outer<'a, 'b, A, B, X, Y>(a: &'a A, b: &'b B)
where
    &'a A: IntoIterator<Item = X>,
    &'b B: IntoIterator<Item = Y>,
    X: PartialEq<Y>,
{
    inner(a, b)
}
fn main() {}
