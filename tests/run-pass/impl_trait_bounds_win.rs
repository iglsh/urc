// What an `impl Trait` type promises is chosen over implementations for all types.
fn number() -> impl Into<u32> {
    1u8
}

fn text() -> impl AsRef<str> + ToString {
    "text"
}

fn array<T>(t: T) -> impl Into<[T; 1 + 1]>
where
    T: Copy,
{
    [t; 2]
}

fn both() -> impl Into<u64> + Copy {
    7u32
}

fn takes<T: Into<u32>>(t: T) -> u32 {
    t.into()
}

fn main() {
    let n: u32 = number().into();
    println!("{n} {}", takes(number()));
    println!("{} {}", text().as_ref().len(), text().to_string());
    let a: [char; 2] = array('a').into();
    println!("{a:?}");
    let b = both();
    let (x, y): (u64, u64) = (b.into(), Into::into(b));
    println!("{x} {y}");
}
