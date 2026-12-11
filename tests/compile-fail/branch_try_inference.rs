struct SourceError;
struct TargetError;
fn missing() -> Result<String, SourceError> {
    loop {}
}
fn decode(value: Option<String>) -> Result<String, TargetError> {
    let value = match value {
        Some(value) => value,
        None => missing()?,
    };
    Ok(value)
}
fn main() {}
