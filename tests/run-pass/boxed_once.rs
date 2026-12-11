fn plus(value: u32) -> u32 {
    value + 1
}

fn wrap<F, G>(make: F) -> Box<dyn Fn(u32) -> Box<dyn FnOnce() -> u32 + Send> + Send + Sync>
where
    F: Fn(u32) -> G + Send + Sync + 'static,
    G: FnOnce() -> u32 + Send + 'static,
{
    Box::new(move |value| Box::new(make(value)))
}

fn main() {
    let owned = Box::new(41u32);
    let once: Box<dyn FnOnce() -> u32> = Box::new(move || {
        let n = *owned;
        drop(owned);
        n + 1
    });
    assert_eq!(once(), 42);

    let item: Box<dyn FnOnce(u32) -> u32> = Box::new(plus);
    let pointer: Box<dyn FnOnce(u32) -> u32> = Box::new(plus as fn(u32) -> u32);
    let empty: Box<dyn FnOnce() -> u32> = Box::new(|| 9);
    assert_eq!(item(1), 2);
    assert_eq!(pointer(2), 3);
    assert_eq!(empty(), 9);

    let captured = [1u64, 2, 3, 4, 5, 6, 7, 8];
    let large: Box<dyn FnOnce(u64, u64, u64) -> [u64; 4]> =
        Box::new(move |a, b, c| [captured[0] + a, captured[3] + b, captured[7] + c, 99]);
    assert_eq!(large(10, 20, 30), [11, 24, 38, 99]);

    let bias = 2.5f64;
    let float: Box<dyn FnOnce(f64, f64) -> f64> = Box::new(move |a, b| a * b + bias);
    assert_eq!(float(2.0, 3.0), 8.5);

    let make = wrap(|value| {
        let value = Box::new(value);
        move || {
            let result = *value;
            drop(value);
            result + 40
        }
    });
    assert_eq!(make(2)(), 42);
    println!("boxed once ok");
}
