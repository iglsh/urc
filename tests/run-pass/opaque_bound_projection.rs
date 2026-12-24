pub trait Stream {
    type Slice;
    type Tok;
    fn sl(&mut self, n: usize) -> Self::Slice;
}
impl<'a> Stream for &'a [u8] {
    type Slice = &'a [u8];
    type Tok = u8;
    fn sl(&mut self, n: usize) -> &'a [u8] {
        let (a, b) = self.split_at(n);
        *self = b;
        a
    }
}
pub trait Er<I> {
    fn mk() -> Self;
}
impl<I> Er<I> for String {
    fn mk() -> Self {
        "e".into()
    }
}
pub trait Parser<I, O, E> {
    fn parse_next(&mut self, i: &mut I) -> Result<O, E>;
    fn by<P>(self, p: P) -> (Self, P)
    where
        Self: Sized,
    {
        (self, p)
    }
}
impl<'a, I, O, E, F> Parser<I, O, E> for F
where
    F: FnMut(&mut I) -> Result<O, E> + 'a,
{
    fn parse_next(&mut self, i: &mut I) -> Result<O, E> {
        self(i)
    }
}
pub fn trace<I: Stream, O, E>(_: &str, p: impl Parser<I, O, E>) -> impl Parser<I, O, E> {
    p
}
pub fn take<I, E: Er<I>>(c: usize) -> impl Parser<I, <I as Stream>::Slice, E>
where
    I: Stream,
{
    trace("t", move |i: &mut I| Ok::<_, E>(i.sl(c)))
}
pub fn opt<I: Stream, O, E: Er<I>, F>(mut f: F) -> impl Parser<I, Option<O>, E>
where
    F: Parser<I, O, E>,
{
    trace("o", move |i: &mut I| f.parse_next(i).map(Some))
}
pub fn peek<I: Stream, O, E: Er<I>, F>(mut f: F) -> impl Parser<I, O, E>
where
    F: Parser<I, O, E>,
{
    trace("p", move |i: &mut I| f.parse_next(i))
}
fn integer(input: &mut &[u8]) -> Result<u32, String> {
    trace("integer", move |i: &mut _| {
        let initial = match peek(opt::<_, &[u8], _, _>(take(2usize))).parse_next(i) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        match initial {
            Some(b"0x") => Ok(1),
            _ => Ok(2),
        }
    })
    .parse_next(input)
}
fn main() {
    println!("{:?}", integer(&mut &b"0x12"[..]));
    println!("{:?}", integer(&mut &b"0012"[..]));
}
