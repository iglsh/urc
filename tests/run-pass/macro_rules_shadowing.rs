macro_rules! value {
    () => {
        17
    };
}
const BEFORE: i32 = value!();
use value as original;

macro_rules! value {
    () => {
        31
    };
}
const AFTER: i32 = value!();

fn main() {
    assert_eq!(BEFORE, 17);
    assert_eq!(AFTER, 31);
    assert_eq!(original!(), 17);
    println!("textual macros shadow in source order");
}
