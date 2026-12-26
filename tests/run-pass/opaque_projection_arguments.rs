// An opaque type's bound names a projection of what isn't inferred yet.
trait Stream {
    type Token;
}
impl Stream for &str {
    type Token = char;
}
trait Parser<I, O> {
    fn go(&mut self, i: &mut I) -> Option<O>;
    fn by(self) -> Self
    where
        Self: Sized,
    {
        self
    }
}
impl<I, O, F: FnMut(&mut I) -> Option<O>> Parser<I, O> for F {
    fn go(&mut self, i: &mut I) -> Option<O> {
        self(i)
    }
}
impl<I, A, B, P: Parser<I, A>, Q: Parser<I, B>> Parser<I, (A, B)> for (P, Q) {
    fn go(&mut self, i: &mut I) -> Option<(A, B)> {
        Some((self.0.go(i)?, self.1.go(i)?))
    }
}
trait First: Stream {
    fn first(&mut self) -> Option<Self::Token>;
}
impl First for &str {
    fn first(&mut self) -> Option<char> {
        let c = self.chars().next()?;
        *self = &self[c.len_utf8()..];
        Some(c)
    }
}
fn one_of<I: First, S>(_set: S) -> impl Parser<I, <I as Stream>::Token> {
    |i: &mut I| i.first()
}
struct Repeat<P, I, O> {
    p: P,
    m: std::marker::PhantomData<(I, O)>,
}
fn repeat<I, O, P: Parser<I, O>>(p: P) -> Repeat<P, I, O> {
    Repeat {
        p,
        m: std::marker::PhantomData,
    }
}
impl<P: Parser<I, O>, I, O> Repeat<P, I, O> {
    fn fold<R>(mut self, mut r: R, mut f: impl FnMut(R, O) -> R) -> impl Parser<I, R>
    where
        R: Clone,
    {
        move |i: &mut I| {
            while let Some(o) = self.p.go(i) {
                r = f(r.clone(), o);
            }
            Some(r.clone())
        }
    }
}
fn term(i: &mut &str) -> Option<i64> {
    i.first().and_then(|c| c.to_digit(10)).map(i64::from)
}
fn expr(i: &mut &str) -> Option<i64> {
    let init = term(i)?;
    repeat((one_of(['+', '-']), term))
        .fold(
            init,
            |acc, (op, val): (char, i64)| if op == '+' { acc + val } else { acc - val },
        )
        .go(i)
}
fn main() {
    println!("{:?}", expr(&mut "1+2-4+9"));
}
