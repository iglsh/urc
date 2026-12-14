#![feature(default_field_values)]
const BASE: u32 = 40;
#[derive(Default)]
enum Choice<T> {
    #[default]
    Named { count: u32 = BASE + 2, flag: bool = true },
    Other(T),
}
struct NoDefault;
fn main() {
    match Choice::<NoDefault>::default() {
        Choice::Named { count, flag } => println!("{count} {flag}"),
        Choice::Other(_) => unreachable!(),
    }
}
