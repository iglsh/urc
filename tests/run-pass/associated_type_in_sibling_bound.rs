trait Archive {
    type Archived;
}
trait Source
where
    Self: Archive,
{
}
trait Decode<Input> {
    fn decode(value: Input) -> u32;
}

struct Item;
impl Archive for Item {
    type Archived = u32;
}
impl Source for Item {}
impl Decode<u32> for Item {
    fn decode(value: u32) -> u32 {
        value + 1
    }
}

fn decode<W: Source + Decode<W::Archived>>(value: W::Archived) -> u32 {
    W::decode(value)
}

fn main() {
    assert_eq!(decode::<Item>(41), 42);
}
