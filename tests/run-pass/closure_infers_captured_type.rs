// What a closure does with a variable whose type only its caller tells.
struct Path(String);
impl Path {
    fn is<I: ?Sized>(&self, name: &I) -> bool where String: PartialEq<I> { self.0 == *name }
}
fn nested(mut f: impl FnMut(Path) -> Result<(), ()>) -> Result<(), ()> {
    f(Path("a".into()))?;
    f(Path("b".into()))
}
fn show<T: std::fmt::Debug>(value: T) -> String { format!("{value:?}") }

fn main() {
    let count = |numbers: &Vec<u8>, name| {
        let mut found = 0;
        numbers.iter().for_each(|number| {
            if *number == 0 { return; }
            let _ = nested(|path| { if path.is(name) { found += 1; } Ok(()) });
        });
        found
    };
    println!("{} {}", count(&vec![1, 0, 2], "a"), count(&vec![1], "c"));
    let pair = |value| { let again = || show(value); again() + &again() };
    println!("{} {}", pair(Some(1)), pair(None));
}
