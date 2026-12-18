enum Payload {
    Tuple(u32),
    Named { value: u32 },
}

macro_rules! extract {
    ($message:expr, $tuple:path, $named:path) => {
        match $message {
            Some($tuple(value)) => value,
            Some($named { value }) => value,
            None => 0,
        }
    };
}

fn main() {
    println!("{}", extract!(Some(Payload::Tuple(7)), Payload::Tuple, Payload::Named));
    println!("{}", extract!(Some(Payload::Named { value: 9 }), Payload::Tuple, Payload::Named));
}
