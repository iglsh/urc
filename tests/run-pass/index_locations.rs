// edition: 2021
// A panic in `a[b]` is located at the brackets.
use std::ops::Index;
use std::panic::{catch_unwind, set_hook, Location};

struct Where;
impl Index<u8> for Where {
    type Output = ();
    fn index(&self, n: u8) -> &() {
        println!("{n} {}", Location::caller().line());
        &()
    }
}

fn is_send<T: Send>(_: &T) {}
static mut NUMBERS: [u8; 2] = [1, 2];

fn main() {
    set_hook(Box::new(|info| {
        let location = info.location().unwrap();
        println!("{} {}", location.line(), location.column());
    }));
    let vector = vec![1];
    let _ = catch_unwind(|| {
        vector
            [std::hint::black_box(3)]
    });
    let _ = catch_unwind(|| std::collections::HashMap::<u8, u8>::new()[&1]);
    let _ = catch_unwind(|| "abc"[std::hint::black_box(5)..].len());
    let _ = catch_unwind(|| {
        let mut twice = vec![vec![1]];
        twice[0][std::hint::black_box(9)] = 2;
    });
    Where
        [1];
    // Nor does a future have what's static.
    is_send(&async {
        unsafe { NUMBERS[async { 1 }.await] }
    });
    println!("{}", match 1u8 { 1 => vec! { 1, 2 }, _ => vec![] }.len());
}
