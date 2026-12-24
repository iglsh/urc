extern "C-unwind" fn f(x: i32) -> i32 {
    if x > 2 {
        panic!("cu")
    }
    x
}
fn main() {
    std::panic::set_hook(Box::new(|_| ()));
    let g: extern "C-unwind" fn(i32) -> i32 = f;
    println!("{:?} {}", std::panic::catch_unwind(|| g(3)).is_err(), g(1));
    let r: Result<u8, String> = Err("bad".into());
    let n = std::panic::catch_unwind(move || r.unwrap());
    println!("{}", n.is_err());
}
