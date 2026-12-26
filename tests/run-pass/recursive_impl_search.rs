// Impls that ask for the same trait again don't make the search endless.
use std::marker::PhantomData;
use std::num::Wrapping;
trait Dist<T> {
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> T;
}
struct Uni;
impl Dist<i32> for Uni {
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> i32 {
        r.next() as i32
    }
}
impl<T> Dist<Wrapping<T>> for Uni
where
    Uni: Dist<T>,
{
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> Wrapping<T> {
        Wrapping(self.sample(r))
    }
}
impl<A, B> Dist<(A, B)> for Uni
where
    Uni: Dist<A> + Dist<B>,
{
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> (A, B) {
        (self.sample(r), self.sample(r))
    }
}
impl<T, D: Dist<T> + ?Sized> Dist<T> for &D {
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> T {
        (*self).sample(r)
    }
}
trait Rng {
    fn next(&mut self) -> u32;
    fn sample_iter<T, D>(self, d: D) -> Iter<D, Self, T>
    where
        D: Dist<T>,
        Self: Sized,
    {
        Iter {
            d,
            r: self,
            p: PhantomData,
        }
    }
}
struct X(u32);
impl Rng for X {
    fn next(&mut self) -> u32 {
        self.0 += 1;
        self.0
    }
}
struct Iter<D, R, T> {
    d: D,
    r: R,
    p: PhantomData<T>,
}
impl<D: Dist<T>, R: Rng, T> Iterator for Iter<D, R, T> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        Some(self.d.sample(&mut self.r))
    }
}
fn main() {
    let rng = X(0);
    let a: Vec<i32> = rng.sample_iter(&Uni).take(4).collect();
    println!("{a:?}");
}
impl<T0> Dist<(T0,)> for Uni
where
    Uni: Dist<T0>,
{
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> (T0,) {
        (self.sample(r),)
    }
}
impl<T0, T1, T2> Dist<(T0, T1, T2)> for Uni
where
    Uni: Dist<T0>,
    Uni: Dist<T1>,
    Uni: Dist<T2>,
{
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> (T0, T1, T2) {
        (self.sample(r), self.sample(r), self.sample(r))
    }
}
impl<T0, T1, T2, T3> Dist<(T0, T1, T2, T3)> for Uni
where
    Uni: Dist<T0>,
    Uni: Dist<T1>,
    Uni: Dist<T2>,
    Uni: Dist<T3>,
{
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> (T0, T1, T2, T3) {
        (
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
        )
    }
}
impl<T0, T1, T2, T3, T4> Dist<(T0, T1, T2, T3, T4)> for Uni
where
    Uni: Dist<T0>,
    Uni: Dist<T1>,
    Uni: Dist<T2>,
    Uni: Dist<T3>,
    Uni: Dist<T4>,
{
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> (T0, T1, T2, T3, T4) {
        (
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
        )
    }
}
impl<T0, T1, T2, T3, T4, T5> Dist<(T0, T1, T2, T3, T4, T5)> for Uni
where
    Uni: Dist<T0>,
    Uni: Dist<T1>,
    Uni: Dist<T2>,
    Uni: Dist<T3>,
    Uni: Dist<T4>,
    Uni: Dist<T5>,
{
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> (T0, T1, T2, T3, T4, T5) {
        (
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
        )
    }
}
impl<T0, T1, T2, T3, T4, T5, T6> Dist<(T0, T1, T2, T3, T4, T5, T6)> for Uni
where
    Uni: Dist<T0>,
    Uni: Dist<T1>,
    Uni: Dist<T2>,
    Uni: Dist<T3>,
    Uni: Dist<T4>,
    Uni: Dist<T5>,
    Uni: Dist<T6>,
{
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> (T0, T1, T2, T3, T4, T5, T6) {
        (
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
        )
    }
}
impl<T0, T1, T2, T3, T4, T5, T6, T7> Dist<(T0, T1, T2, T3, T4, T5, T6, T7)> for Uni
where
    Uni: Dist<T0>,
    Uni: Dist<T1>,
    Uni: Dist<T2>,
    Uni: Dist<T3>,
    Uni: Dist<T4>,
    Uni: Dist<T5>,
    Uni: Dist<T6>,
    Uni: Dist<T7>,
{
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> (T0, T1, T2, T3, T4, T5, T6, T7) {
        (
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
        )
    }
}
impl<T0, T1, T2, T3, T4, T5, T6, T7, T8> Dist<(T0, T1, T2, T3, T4, T5, T6, T7, T8)> for Uni
where
    Uni: Dist<T0>,
    Uni: Dist<T1>,
    Uni: Dist<T2>,
    Uni: Dist<T3>,
    Uni: Dist<T4>,
    Uni: Dist<T5>,
    Uni: Dist<T6>,
    Uni: Dist<T7>,
    Uni: Dist<T8>,
{
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> (T0, T1, T2, T3, T4, T5, T6, T7, T8) {
        (
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
        )
    }
}
impl<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9> Dist<(T0, T1, T2, T3, T4, T5, T6, T7, T8, T9)> for Uni
where
    Uni: Dist<T0>,
    Uni: Dist<T1>,
    Uni: Dist<T2>,
    Uni: Dist<T3>,
    Uni: Dist<T4>,
    Uni: Dist<T5>,
    Uni: Dist<T6>,
    Uni: Dist<T7>,
    Uni: Dist<T8>,
    Uni: Dist<T9>,
{
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> (T0, T1, T2, T3, T4, T5, T6, T7, T8, T9) {
        (
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
        )
    }
}
impl<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10>
    Dist<(T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10)> for Uni
where
    Uni: Dist<T0>,
    Uni: Dist<T1>,
    Uni: Dist<T2>,
    Uni: Dist<T3>,
    Uni: Dist<T4>,
    Uni: Dist<T5>,
    Uni: Dist<T6>,
    Uni: Dist<T7>,
    Uni: Dist<T8>,
    Uni: Dist<T9>,
    Uni: Dist<T10>,
{
    fn sample<R: Rng + ?Sized>(&self, r: &mut R) -> (T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10) {
        (
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
        )
    }
}
impl<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11>
    Dist<(T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11)> for Uni
where
    Uni: Dist<T0>,
    Uni: Dist<T1>,
    Uni: Dist<T2>,
    Uni: Dist<T3>,
    Uni: Dist<T4>,
    Uni: Dist<T5>,
    Uni: Dist<T6>,
    Uni: Dist<T7>,
    Uni: Dist<T8>,
    Uni: Dist<T9>,
    Uni: Dist<T10>,
    Uni: Dist<T11>,
{
    fn sample<R: Rng + ?Sized>(
        &self,
        r: &mut R,
    ) -> (T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11) {
        (
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
            self.sample(r),
        )
    }
}
