#[inline(never)]
fn words() -> impl Iterator<Item = &'static str> {
    ["true", "false"].iter().copied().map(|word| word)
}

#[inline(never)]
fn boxed_words() -> Box<dyn Iterator<Item = &'static str>> {
    Box::new(words())
}

#[inline(never)]
fn numbers() -> impl DoubleEndedIterator<Item = &'static u32> {
    [7, 11, 300].iter()
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Mode {
    First,
    Last,
}

#[inline(never)]
fn modes() -> impl Iterator<Item = Mode> {
    [Mode::First, Mode::Last].iter().copied()
}

#[inline(never)]
fn clobber() {
    std::hint::black_box([0x5555555555555555u64; 1024]);
}

fn main() {
    let mut words = words();
    let boxed = boxed_words();
    let mut numbers = numbers();
    let modes = modes();
    clobber();
    assert_eq!(words.next(), Some("true"));
    clobber();
    assert_eq!(words.next(), Some("false"));
    assert_eq!(words.next(), None);
    assert_eq!(boxed.collect::<Vec<_>>(), ["true", "false"]);
    assert_eq!(numbers.next().copied(), Some(7));
    assert_eq!(numbers.next_back().copied(), Some(300));
    assert_eq!(numbers.next().copied(), Some(11));
    assert_eq!(numbers.next(), None);
    assert_eq!(modes.collect::<Vec<_>>(), [Mode::First, Mode::Last]);
    let mut local = [1, 2];
    for item in local.iter_mut() {
        *item += 10;
    }
    assert_eq!(local, [11, 12]);
    println!("promoted receivers ok");
}
