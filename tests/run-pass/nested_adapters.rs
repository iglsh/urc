trait P<I, O, E> {
    fn go(&mut self, i: &mut I) -> Result<O, E>;
    fn cx(self, n: u8) -> C<Self, I, O, E>
    where
        Self: Sized,
    {
        C {
            p: self,
            n,
            m: std::marker::PhantomData,
        }
    }
}
impl<I, O, E, F: FnMut(&mut I) -> Result<O, E>> P<I, O, E> for F {
    fn go(&mut self, i: &mut I) -> Result<O, E> {
        self(i)
    }
}
struct C<F, I, O, E> {
    p: F,
    n: u8,
    m: std::marker::PhantomData<(I, O, E)>,
}
impl<F: P<I, O, E>, I: Clone, O, E: std::fmt::Debug> P<I, O, E> for C<F, I, O, E> {
    fn go(&mut self, i: &mut I) -> Result<O, E> {
        let _ = i.clone();
        print!("{} ", self.n);
        self.p.go(i)
    }
}
fn main() {
    let mut p = (|i: &mut u32| {
        *i += 1;
        Ok::<u32, String>(*i)
    })
    .cx(1)
    .cx(2)
    .cx(3)
    .cx(4)
    .cx(5)
    .cx(6)
    .cx(7)
    .cx(8)
    .cx(9)
    .cx(10)
    .cx(11)
    .cx(12)
    .cx(13)
    .cx(14)
    .cx(15)
    .cx(16)
    .cx(17)
    .cx(18)
    .cx(19)
    .cx(20)
    .cx(21)
    .cx(22)
    .cx(23)
    .cx(24)
    .cx(25)
    .cx(26)
    .cx(27)
    .cx(28)
    .cx(29)
    .cx(30);
    let mut n = 1;
    println!("{:?}", p.go(&mut n));
}
