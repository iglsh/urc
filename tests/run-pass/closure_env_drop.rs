struct D(&'static str);
impl Drop for D {
    fn drop(&mut self) {
        println!("drop {}", self.0)
    }
}
fn main() {
    let d = D("fn");
    let f = move |x: u32| {
        let _ = &d;
        x
    };
    println!("{}", f(1));
    println!("{}", f(2));
    let d = D("mut");
    let mut n = 0;
    let mut f = move |x: u32| {
        let _ = &d;
        n += 1;
        x + n
    };
    println!("{}", f(1));
    println!("{}", f(2));
    let d = D("once");
    let f = move || {
        let e = d;
        println!("in {}", e.0)
    };
    f();
    println!("end");
    {
        let d = D("temp");
        println!(
            "{}",
            (move || {
                let _y = &d;
                1
            })()
        );
        println!("after temp");
    }
    let d = D("ref");
    let f = move || {
        let _y = &d;
        1
    };
    let r = &f;
    println!("{}", r());
    println!("done");
}
