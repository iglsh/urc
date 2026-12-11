use std::ops::Mul;
trait BorrowedMul<T, Output = Self>: for<'a> Mul<&'a T, Output = Output> {}
trait Group: BorrowedMul<Self::Scalar> + Sized {
    type Scalar;
}
trait Curve {
    type Scalar;
    type Point: Group<Scalar = Self::Scalar>;
}
fn scale<C: Curve>(point: C::Point, scalar: &C::Scalar) -> C::Point {
    point * scalar
}
struct Point(u16);
impl Mul<&u8> for Point {
    type Output = Self;
    fn mul(self, scalar: &u8) -> Self {
        Point(self.0 * u16::from(*scalar))
    }
}
impl BorrowedMul<u8> for Point {}
impl Group for Point {
    type Scalar = u8;
}
struct Demo;
impl Curve for Demo {
    type Scalar = u8;
    type Point = Point;
}
fn main() {
    assert_eq!(scale::<Demo>(Point(3), &5).0, 15);
}
