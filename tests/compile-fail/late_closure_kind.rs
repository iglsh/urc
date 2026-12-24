fn call<T, F: Fn() -> T>(f: F, g: impl Fn(&T)) -> T {
    let t = f();
    g(&t);
    t
}

fn main() {
    let x = Default::default();
    // Known to be `FnOnce` only once `x` is.
    let c = || x;
    let _: String = call(c, |_| ());
}
