#[derive(Debug)]
struct Wrap<T>(T);
#[derive(Debug)]
enum Value<T> {
    Empty,
    Item(T, u32),
}
fn call<T, R>(f: fn(T) -> R, value: T) -> R {
    f(value)
}
fn main() {
    let wrap: fn(u32) -> Wrap<u32> = Wrap;
    println!("{:?} {:?}", wrap(7), call(Wrap, 11u64));
    let some: fn(u64) -> Option<u64> = Some;
    println!("{:?} {:?}", some(19), call(Some, 23u32));
    let make: fn(u64, u32) -> Value<u64> = Value::Item;
    println!("{:?} {:?}", make(29, 31), Value::<u64>::Empty);
    let total: u32 = [1u32, 2, 3].into_iter().map(Wrap).map(|v| v.0).sum();
    println!("sum {}", total);
}
