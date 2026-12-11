macro_rules! literal {
    ($value:literal) => { $value };
}
macro_rules! expression {
    ($value:expr) => { literal!($value) };
}
macro_rules! nested {
    ($value:expr) => { expression!($value) };
}
const TEXT: &str = nested!("forwarded");
const NEGATIVE: i32 = nested!(-7);
const BOOLEAN: bool = nested!(true);
