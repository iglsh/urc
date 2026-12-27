//! Values that nothing takes, and operands and operators that don't fit.
fn main() {
    loop {
        true //~ E0308
    }
    for x in 0..3 {
        x //~ E0308
    }
    if x() {
        1 //~ E0308
    }
    match 3 {
        4 => 1, //~ E0308
        _ => {}
    }
    let _: &i32 = &{ Box::new(1i32) }; //~ E0308
    let _: &i32 = &Box::new(1i32);
    let _ = [0u8; 4] == b"----"; //~ E0277
    let _ = [0u8; 4] == *b"----";
    let five = -5; //~ E0277
    takes(five);
    takes(-5); //~ E0600
}
fn x() -> bool {
    true
}
fn takes(_: usize) {}
