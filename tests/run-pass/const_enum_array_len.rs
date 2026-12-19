enum Kind { Atom, Components, Mapper, Signature, Type }

const KINDS: [Kind; 5] = [
    Kind::Atom, Kind::Components, Kind::Mapper, Kind::Signature, Kind::Type,
];
const ID_POOLS: usize = KINDS.len() + 6;

#[derive(Default)]
struct Pool([u64; ID_POOLS]);

fn main() {
    assert_eq!(Pool::default().0, [0; 11]);
}
