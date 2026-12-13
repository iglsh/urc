extern "C" fn callback() -> u32 {
    42
}
fn register(callback: Option<unsafe extern "C" fn() -> u32>) -> u32 {
    unsafe { callback.unwrap()() }
}
fn forward(callback: extern "C" fn() -> u32) -> u32 {
    register(Some(callback))
}
fn main() {
    println!("{}", forward(callback));
}
