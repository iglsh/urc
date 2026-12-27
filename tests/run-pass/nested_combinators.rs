// Parsers made of parsers: the types of what they return follow from their parts, many deep.
type Res<'a, O, E> = Result<(&'a str, O), E>;

trait FromInput {
    fn from_input(input: &str) -> Self;
}

impl FromInput for String {
    fn from_input(input: &str) -> Self {
        format!("at {input:?}")
    }
}

trait Parser<'a> {
    type Output;
    type Error: FromInput;
    fn parse(&mut self, input: &'a str) -> Res<'a, Self::Output, Self::Error>;
}

impl<'a, O, E: FromInput, F: FnMut(&'a str) -> Res<'a, O, E>> Parser<'a> for F {
    type Output = O;
    type Error = E;
    fn parse(&mut self, input: &'a str) -> Res<'a, O, E> {
        self(input)
    }
}

impl<'a, X, Y, E: FromInput, A, B> Parser<'a> for (A, B)
where
    A: Parser<'a, Output = X, Error = E>,
    B: Parser<'a, Output = Y, Error = E>,
{
    type Output = (X, Y);
    type Error = E;
    fn parse(&mut self, input: &'a str) -> Res<'a, (X, Y), E> {
        let (input, x) = self.0.parse(input)?;
        let (input, y) = self.1.parse(input)?;
        Ok((input, (x, y)))
    }
}

struct Either<A, B>(A, B);

impl<'a, O, E: FromInput, A, B> Parser<'a> for Either<A, B>
where
    A: Parser<'a, Output = O, Error = E>,
    B: Parser<'a, Output = O, Error = E>,
{
    type Output = O;
    type Error = E;
    fn parse(&mut self, input: &'a str) -> Res<'a, O, E> {
        self.0.parse(input).or_else(|_| self.1.parse(input))
    }
}

struct Opt<P>(P);

impl<'a, P: Parser<'a>> Parser<'a> for Opt<P> {
    type Output = Option<P::Output>;
    type Error = P::Error;
    fn parse(&mut self, input: &'a str) -> Res<'a, Self::Output, P::Error> {
        Ok(match self.0.parse(input) {
            Ok((rest, x)) => (rest, Some(x)),
            Err(_) => (input, None),
        })
    }
}

struct Map<P, F>(P, F);

impl<'a, P: Parser<'a>, O, F: FnMut(P::Output) -> O> Parser<'a> for Map<P, F> {
    type Output = O;
    type Error = P::Error;
    fn parse(&mut self, input: &'a str) -> Res<'a, O, P::Error> {
        self.0.parse(input).map(|(rest, x)| (rest, (self.1)(x)))
    }
}

fn char<'a, E: FromInput>(c: char) -> impl FnMut(&'a str) -> Res<'a, char, E> {
    move |input| match input.strip_prefix(c) {
        Some(rest) => Ok((rest, c)),
        None => Err(E::from_input(input)),
    }
}

fn digits<'a, E: FromInput>(input: &'a str) -> Res<'a, &'a str, E> {
    match input.find(|c: char| !c.is_ascii_digit()).unwrap_or(input.len()) {
        0 => Err(E::from_input(input)),
        n => Ok((&input[n..], &input[..n])),
    }
}

fn float<'a, E: FromInput>(input: &'a str) -> Res<'a, usize, E> {
    let sign = || Opt(Either(char('+'), char('-')));
    let (rest, _) = (
        sign(),
        (
            Either(
                Map((digits, Opt((char('.'), Opt(digits)))), |_| ()),
                Map((char('.'), digits), |_| ()),
            ),
            Opt((Either(char('e'), char('E')), (sign(), digits))),
        ),
    )
        .parse(input)?;
    Ok((rest, input.len() - rest.len()))
}

fn main() {
    for input in ["+1.5e3 x", "-.25", "7", "1.e-9", "e5"] {
        println!("{:?}", float::<String>(input));
    }
}
