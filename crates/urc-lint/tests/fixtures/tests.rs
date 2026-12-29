#![allow(dead_code)]

#[test]
#[ignore] //~ ignore_without_reason
fn ignored() {}

#[test]
#[should_panic] //~ should_panic_without_expect
fn panicking() {
    panic!();
}

#[test]
#[ignore = "takes a day"]
fn slow() {}

#[test]
#[should_panic(expected = "no")]
fn fails() {
    panic!("no");
}
