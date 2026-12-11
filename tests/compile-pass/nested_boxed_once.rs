fn wrap<F, G>(make: F) -> Box<dyn Fn(u32) -> Box<dyn FnOnce() -> u32 + Send> + Send + Sync>
where
    F: Fn(u32) -> G + Send + Sync + 'static,
    G: FnOnce() -> u32 + Send + 'static,
{
    Box::new(move |value| Box::new(make(value)))
}

fn main() {
    let _ = wrap(|value| move || value + 1);
}
