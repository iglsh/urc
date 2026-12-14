#![feature(deref_patterns)]
struct Pair(String, String);
fn main() {
    let owned = Box::new(Pair("left".into(), "right".into()));
    let Pair(first, _) = &owned;
    let _: &String = first;
    println!("{first}");
    let Pair(_, second) = owned;
    let _: &String = &second;
    println!("{second}");
}
