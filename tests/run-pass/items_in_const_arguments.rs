// Constants in types can have items of their own.
struct Four([u8; { const HALF: usize = 2; HALF * 2 }]);

struct Wrap<const N: usize>;

impl<const N: usize> Wrap<N> {
    fn get(&self) -> usize {
        N
    }
}

fn two() -> [u8; { const N: usize = 2; N }] {
    [1; { const N: usize = 1 + 1; N }]
}

fn length(x: impl Into<[u8; { const N: usize = 3; N }]>) -> usize {
    x.into().len()
}

fn hidden<T>(t: T) -> impl Into<[T; { const N: usize = 1; N }]> {
    [t]
}

#[repr(u8)]
#[derive(Debug, Clone, Copy)]
enum Level {
    Low = { const BASE: u8 = 7; BASE },
    High = { fn high() -> u8 { 9 } const HIGH: u8 = 9; HIGH },
}

fn main() {
    println!("{}", Four([0; 4]).0.len());
    println!("{:?} {}", two(), length([1, 2, 3]));
    let one: [char; 1] = hidden('a').into();
    println!("{one:?}");
    println!("{}", Wrap::<{ const N: usize = 5; N }>.get());
    println!("{} {}", Level::Low as u8, Level::High as u8);
}
