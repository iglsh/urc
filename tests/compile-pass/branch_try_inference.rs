trait Error {}
trait Access {
    type Error: Error;
}
fn missing<T, E: Error>(_: &str) -> Result<T, E> {
    loop {}
}
fn decode<A: Access>(_: A, value: Option<String>) -> Result<String, A::Error> {
    let value = match value {
        Some(value) => value,
        None => missing("field")?,
    };
    Ok(value)
}
fn main() {}
