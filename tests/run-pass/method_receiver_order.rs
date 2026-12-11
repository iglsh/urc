struct Reader;
trait Read {
    fn read(&mut self) -> u32;
    fn read_to_end(&mut self) -> u32 {
        self.read() + 1
    }
}
impl Read for &Reader {
    fn read(&mut self) -> u32 {
        41
    }
}
impl Reader {
    fn read_to_end(&self) -> u32 {
        let mut reader = self;
        // Select Read's default on &Reader before the inherent method on
        // Reader. Searching all inherent methods first recurses forever.
        (&mut reader).read_to_end()
    }
}
struct Counter;
impl Counter {
    fn value(&mut self) -> u32 {
        2
    }
}
trait Shared {
    fn value(&self) -> u32;
}
impl Shared for Counter {
    fn value(&self) -> u32 {
        1
    }
}
struct Item;
type Alias = Item;
impl Item {
    fn answer(&self) -> u32 {
        42
    }
}
trait ReferenceAnswer {
    fn answer(&self) -> u32;
}
impl ReferenceAnswer for &Item {
    fn answer(&self) -> u32 {
        7
    }
}
fn through_alias(item: &Alias) -> u32 {
    item.answer()
}

struct Shrink<'a, 'b> {
    values: &'a mut &'b mut [u32],
    len: usize,
}
impl Drop for Shrink<'_, '_> {
    fn drop(&mut self) {
        let values = std::mem::take(self.values);
        *self.values = unsafe { values.get_unchecked_mut(..self.len) };
    }
}
fn shrink(values: &mut &mut [u32]) {
    let mut guard = Shrink { values, len: 0 };
    let mut iter = guard.values.iter_mut();
    *iter.next().unwrap() = 42;
    guard.len = 1;
    // Borrowing a method's existing &mut receiver must retain guard's Drop.
}
trait Consume {
    fn consume(self) -> u32;
}
impl Consume for &mut u32 {
    fn consume(self) -> u32 {
        *self
    }
}

fn main() {
    assert_eq!(Reader.read_to_end(), 42);
    let mut counter = Counter;
    // Shared autoref precedes mutable autoref, including inherent methods.
    assert_eq!(counter.value(), 1);
    assert_eq!(Counter::value(&mut counter), 2);
    assert_eq!(through_alias(&Item), 42);
    assert_eq!(format!("{} {:?}", 42, Some(7)), "42 Some(7)");
    let mut values = [0; 16];
    let mut slice = &mut values[..];
    shrink(&mut slice);
    assert_eq!(slice, [42]);
    assert_eq!((&mut values[0]).consume(), 42);
}
