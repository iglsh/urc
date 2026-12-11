struct Input(u32);
struct Failure(u32);

trait Config<const V: u8> {
    type Output: TryFrom<Input, Error: Into<Failure>>;
}

fn build<const V: u8>(input: Input) -> Result<<() as Config<V>>::Output, Failure>
where
    (): Config<V>,
{
    match <() as Config<V>>::Output::try_from(input) {
        Ok(value) => Ok(value),
        Err(error) => Err(error.into()),
    }
}

struct Accepted(u32);
struct Rejected(u32);

impl Into<Failure> for Rejected {
    fn into(self) -> Failure {
        Failure(self.0)
    }
}

impl TryFrom<Input> for Accepted {
    type Error = Rejected;

    fn try_from(input: Input) -> Result<Self, Self::Error> {
        if input.0 < 10 {
            Ok(Accepted(input.0))
        } else {
            Err(Rejected(input.0))
        }
    }
}

impl Config<1> for () {
    type Output = Accepted;
}

fn main() {
    assert!(matches!(build::<1>(Input(3)), Ok(Accepted(3))));
    assert!(matches!(build::<1>(Input(20)), Err(Failure(20))));
}
