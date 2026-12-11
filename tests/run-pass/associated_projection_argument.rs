trait Reduce<I> {
    type Bytes;
}

trait ReduceNonZero<I>: Reduce<I> {
    fn reduce_nonzero_bytes(bytes: &Self::Bytes) -> Self;
}

trait Curve {
    type Scalar: Reduce<u32, Bytes = u32>;
}

fn reduce<C: Curve, I>(bytes: &<C::Scalar as Reduce<I>>::Bytes) -> C::Scalar
where
    C::Scalar: Reduce<I> + ReduceNonZero<I>,
{
    C::Scalar::reduce_nonzero_bytes(bytes)
}

struct Scalar(u32);

impl Reduce<u32> for Scalar {
    type Bytes = u32;
}

impl Reduce<u16> for Scalar {
    type Bytes = [u8; 2];
}

impl ReduceNonZero<u16> for Scalar {
    fn reduce_nonzero_bytes(bytes: &Self::Bytes) -> Self {
        Scalar(u32::from(bytes[0]) + u32::from(bytes[1]))
    }
}

struct Demo;

impl Curve for Demo {
    type Scalar = Scalar;
}

fn main() {
    assert_eq!(reduce::<Demo, u16>(&[3, 5]).0, 8);
}
