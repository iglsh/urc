trait Size {
    type Size;
}
trait First: Size {}
trait Second: Size {}
trait IsLess<T> {
    type Answer;
}
trait NonZero {}
type Answer<T, U> = <T as IsLess<U>>::Answer;
trait Output: First + Second
where
    Self::Size: IsLess<u8>,
    Answer<Self::Size, u8>: NonZero,
{
}
struct Number;
impl Size for Number {
    type Size = u16;
}
impl First for Number {}
impl Second for Number {}
impl IsLess<u8> for u16 {
    type Answer = ();
}
impl NonZero for () {}
impl Output for Number {}
fn requires_output<T: Output>()
where
    T::Size: IsLess<u8>,
    Answer<T::Size, u8>: NonZero,
{
}
fn main() {
    requires_output::<Number>();
}
