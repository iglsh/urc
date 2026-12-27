use std::sync::Mutex;
struct D(&'static str);
impl Drop for D {
    fn drop(&mut self) {
        println!("drop {}", self.0)
    }
}
impl D {
    fn v(&self) -> Vec<i32> {
        vec![1, 2]
    }
}
fn a() {
    let _x = D("local");
    for i in D("temp").v() {
        println!("{i}");
    }
}
fn b() {
    let _x = D("local");
    for i in D("temp").v() {
        println!("{i}");
        if i == 1 {
            return;
        }
    }
}
fn c() -> i32 {
    let _x = D("local");
    loop {
        for i in D("temp").v() {
            if i == 2 {
                println!("br");
                break;
            }
        }
        break 3;
    }
}
fn main() {
    a();
    b();
    c();
    let m = Mutex::new(vec![1]);
    {
        let _g = D("g");
        for x in m.lock().unwrap().iter() {
            println!("{x}")
        }
    }
}
