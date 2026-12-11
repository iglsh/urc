#[derive(PartialEq, Eq)]
struct Key {
    tag: u32,
    label: &'static str,
    values: [u16; 3],
}
const FIRST: Key = Key {
    tag: 7,
    label: "alpha",
    values: [1, 2, 3],
};
const SECOND: Key = Key {
    tag: 11,
    label: "beta",
    values: [4, 5, 6],
};
fn matches(value: Key) -> bool {
    matches!(value, FIRST | SECOND)
}
#[derive(PartialEq, Eq)]
enum Variant {
    Empty,
    Key(Key),
}
const FULL: Variant = Variant::Key(FIRST);
fn main() {
    let label = core::str::from_utf8(b"alpha").unwrap();
    println!(
        "{} {} {}",
        matches(Key {
            tag: 7,
            label,
            values: [1, 2, 3]
        }),
        matches(Key {
            tag: 11,
            label: "beta",
            values: [4, 5, 6]
        }),
        matches(Key {
            tag: 7,
            label: "alpha",
            values: [1, 2, 4]
        })
    );
    println!(
        "{} {}",
        matches!(Variant::Key(FIRST), FULL),
        matches!(Variant::Empty, FULL)
    );
}
