#![feature(macro_derive)]

trait Values {
    const COUNT: usize;
}

macro_rules! Generate {
    derive() ($(#[$attr:meta])* enum $name:ident { $($variant:ident),* $(,)? }) => {
        impl Values for $name { const COUNT: usize = [$($name::$variant),*].len(); }
    };
    () => { 7usize };
}
use Generate as Count;

#[derive(Count)]
enum Kind {
    One,
    Two,
    Three,
}

fn main() {
    println!("{} {}", Kind::COUNT, Generate!());
}
