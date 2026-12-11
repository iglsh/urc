#[derive(Clone, Debug)]
struct Wrapper<'a, #[cfg(any())] T, #[cfg(all())] T = u32>(&'a T);

fn main() {
    let value = Wrapper(&42u32).clone();
    assert_eq!(*value.0, 42);
    assert_eq!(format!("{value:?}"), "Wrapper(42)");
}
