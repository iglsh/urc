// Proving what a tower of adapters is takes work that grows with its height, not with its
// power: each asks for the output and the error of the ones inside.
trait Parser<I> {
    type Output;
    type Error;
    fn process(&mut self, input: I) -> Result<(I, Self::Output), Self::Error>;
}
struct Then<F, G>(F, G);
impl<I, E, F, G> Parser<I> for Then<F, G>
where
    F: Parser<I, Error = E>,
    G: Parser<I, Error = E>,
{
    type Output = (<F as Parser<I>>::Output, <G as Parser<I>>::Output);
    type Error = E;
    fn process(&mut self, input: I) -> Result<(I, Self::Output), E> {
        let (input, a) = self.0.process(input)?;
        let (input, b) = self.1.process(input)?;
        Ok((input, (a, b)))
    }
}
impl<I, O, E, F: FnMut(I) -> Result<(I, O), E>> Parser<I> for F {
    type Output = O;
    type Error = E;
    fn process(&mut self, input: I) -> Result<(I, O), E> {
        self(input)
    }
}
fn digit(input: &str) -> Result<(&str, u32), String> {
    let digit = input.chars().next().and_then(|c| c.to_digit(10));
    digit.map(|d| (&input[1..], d)).ok_or(input.to_string())
}
fn around<'a, O, E, F: Parser<&'a str, Output = O, Error = E>>(
    f: F,
) -> impl Parser<&'a str, Output = O, Error = E>
where
    fn(&'a str) -> Result<(&'a str, u32), String>: Parser<&'a str, Error = E>,
{
    f
}

fn main() {
    let mut parser = around(Then(
        around(Then(digit, around(Then(digit, around(Then(digit, digit)))))),
        around(Then(around(Then(around(Then(digit, digit)), digit)), digit)),
    ));
    let (rest, ((a, (b, (c, d))), (((e, f), g), h))) = parser.process("12345678x").unwrap();
    assert_eq!((rest, [a, b, c, d, e, f, g, h]), ("x", [1, 2, 3, 4, 5, 6, 7, 8]));
    assert_eq!(parser.process("12x").err().unwrap(), "x");
}
