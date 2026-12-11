fn transform(values: Vec<String>) -> Result<String, ()> {
    let [first, second] = values.try_into().map_err(|_| ())?;
    Ok(String::from_iter([first, second]))
}
fn main() {
    assert_eq!(
        transform(vec![String::from("a"), String::from("b")]),
        Ok(String::from("ab"))
    );
}
