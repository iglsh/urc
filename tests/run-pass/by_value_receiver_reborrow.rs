use std::iter;

trait Source {
    fn get(&mut self) -> u8;
}

struct Counter(u8);

impl Source for Counter {
    fn get(&mut self) -> u8 {
        self.0 += 1;
        self.0
    }
}

impl<S: Source + ?Sized> Source for &mut S {
    fn get(&mut self) -> u8 {
        (**self).get()
    }
}

struct Draw<S>(S);

impl<S: Source> Iterator for Draw<S> {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        Some(self.0.get())
    }
}

trait Draws {
    fn draws(self) -> Draw<Self>
    where
        Self: Sized,
    {
        Draw(self)
    }
}

impl<S: ?Sized> Draws for S {}

fn adder<'a>(base: &'a u32) -> impl Fn(u32) -> u32 + 'a {
    move |x| base.wrapping_add(x)
}

fn lent<'a>(words: &'a Vec<String>) -> impl Fn() -> usize + 'a {
    // Captures what `words` points to, not the parameter.
    || words.iter().map(|w| w.len()).sum()
}

fn main() {
    let counter = &mut Counter(0);
    let rows: Vec<Vec<char>> =
        iter::repeat_with(|| counter.draws().take(3).map(|b| (b'a' + b) as char).collect())
            .take(3)
            .collect();
    println!("{rows:?} {}", counter.get());

    let words = vec!["a".to_string(), "bcd".to_string()];
    let sum = lent(&words);
    println!("{} {}", adder(&40)(2), sum());

    println!("{}", 'z' <= 0x7F as char);
    println!("{:?} {:?}", 0xFFFF_FFFF_FFFF as *const u8, !0 as *const u8);
}
