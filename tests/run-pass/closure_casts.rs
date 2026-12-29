//! The type a closure is cast to says what its arguments are.
struct V<'a>(*const &'a u8);
fn main() {
    let f = (|v| unsafe { **v.0 }) as fn(V<'_>) -> u8;
    let x = 3u8; let r = &x;
    println!("{}", f(V(&r)));
    let g = (|v| unsafe { let v = *(v.0 as *const &'_ u8); *v }) as for<'a> fn(V<'a>) -> u8;
    println!("{}", g(V(&r)));
    let h: [(u8, for<'a> fn(V<'a>) -> u8); 1] = [(1, (|v| unsafe { **v.0 }) as for<'a> fn(V<'a>) -> u8)];
    println!("{}", (h[0].1)(V(&r)));
}
