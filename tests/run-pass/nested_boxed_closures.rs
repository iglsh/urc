fn wrap<F, G>(make: F) -> Box<dyn Fn(u32) -> Box<dyn Fn() -> u32 + Send> + Send + Sync>
where
    F: Fn(u32) -> G + Send + Sync + 'static,
    G: Fn() -> u32 + Send + 'static,
{
    Box::new(move |value| Box::new(make(value)))
}

fn main() {
    let offset = 40;
    let make = wrap(move |value| move || value + offset);
    assert_eq!(make(2)(), 42);
    let direct: Box<dyn Fn(u32) -> Box<dyn Fn() -> u32>> =
        Box::new(|value| Box::new(move || value * 3));
    assert_eq!(direct(7)(), 21);
    println!("nested closures ok");
}
