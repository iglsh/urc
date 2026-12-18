fn main() {
    let utf8 = String::from("a");
    let result = utf8
        .as_bytes()
        .iter()
        .map(|b: &u8| format!("\\x{:X}", *b))
        .fold(String::new(), |a, c| a + &c);
    assert_eq!(result, "\\x61");
    println!("{result}");
}
