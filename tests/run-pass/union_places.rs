union Value {
    number: u32,
    bytes: [u8; 4],
}
fn main() {
    let mut value = Value { number: 0 };
    value.number = 42;
    let address = &raw const value.number;
    assert_eq!(unsafe { *address }, 42);
    let address = &raw mut value.number;
    unsafe {
        *address = 17;
    }
    assert_eq!(unsafe { value.number }, 17);
    value.bytes = [1, 2, 3, 4];
    assert_eq!(unsafe { value.bytes[2] }, 3);
    println!("union places ok");
}
