trait Storage {
    type Repr;
}

struct RawBits(u8);
impl RawBits {
    const fn new(bits: u8) -> Self {
        Self(bits)
    }
}

struct Bits(<Self as Storage>::Repr);
impl Storage for Bits {
    type Repr = RawBits;
}

impl Bits {
    const SET: Self = Self::from_bits(2);

    const fn from_bits(bits: u8) -> Self {
        Self(RawBits::new(bits))
    }
}

struct Entry {
    label: &'static [u8],
    bits: Bits,
}

impl Entry {
    const FIRST: Self = Self {
        label: b"first",
        bits: Bits::SET,
    };
    const SECOND: Self = Self {
        label: b"second",
        bits: Bits::SET,
    };
}

const ENTRIES: [Entry; 2] = [Entry::FIRST, Entry::SECOND];

#[derive(Default)]
struct Slots([u32; ENTRIES.len()]);

fn main() {
    assert_eq!(Slots::default().0, [0; 2]);
    assert_eq!(ENTRIES[0].label, b"first");
    assert_eq!((ENTRIES[1].bits.0).0, 2);
}
