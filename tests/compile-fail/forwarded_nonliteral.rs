macro_rules! literal {
    ($value:literal) => { $value };
}
macro_rules! expression {
    ($value:expr) => { literal!($value) };
}
const NOT_A_LITERAL: u32 = expression!(1 + 2);
