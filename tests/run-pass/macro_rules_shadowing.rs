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

mod nested {
    pub type Number = u32;
}

macro_rules! choose {
    ($choice:tt $a:tt $b:tt) => {
        $a
    };
}
macro_rules! forward {
    ($path:path, $ty:ty) => { choose!(true $path $ty) };
}

fn main() {
    assert_eq!(BEFORE, 17);
    assert_eq!(AFTER, 31);
    assert_eq!(original!(), 17);
    let number: forward!(nested::Number, u64) = 42u32;
    assert_eq!(number, 42);
    println!("textual macros shadow in source order");
}
