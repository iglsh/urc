struct NoDefault;

#[derive(Default)]
enum OptionalValue<T> {
    #[default]
    Empty,
    Value(T),
}

fn main() {
    assert!(matches!(
        OptionalValue::<NoDefault>::default(),
        OptionalValue::Empty
    ));
    let value = OptionalValue::Value(NoDefault);
    assert!(matches!(value, OptionalValue::Value(_)));
}
