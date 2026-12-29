// Borrows of elements, through destructors, of values that something still points at when a
// function is left, and variables that get at the same value.
use std::collections::HashMap;

struct Guard<'a>(&'a mut u32);

impl Drop for Guard<'_> {
    fn drop(&mut self) {
        *self.0 = 0;
    }
}

struct Plain<'a>(&'a mut u32);

union Either {
    a: std::mem::ManuallyDrop<String>,
    b: u64,
}

fn index() {
    let mut v = vec![1, 2, 3];
    v[v.len() - 1] = 4; //~ E0502
    let last = v.len() - 1;
    v[last] = v[0];
    let mut map: HashMap<u32, usize> = HashMap::new();
    map.insert(1, map.len());
    v[map[&1]] = 5;
}

fn elements(v: &mut [u32; 4]) {
    let [first, .., last] = v;
    std::mem::swap(first, last);
    let mut a = [1, 2, 3, 4];
    let [_, rest @ ..] = &a else { return };
    a[0] = 0; //~ E0506
    println!("{rest:?}");
    let [x, _, y, _] = &mut a;
    std::mem::swap(x, y);
}

fn guarded<'a>(guard: Guard<'a>) -> &'a mut u32 {
    &mut *guard.0 //~ E0713
}

fn plain<'a>(plain: Plain<'a>) -> &'a mut u32 {
    &mut *plain.0
}

fn panics(to: &mut Option<&'static u32>) {
    let local = 1;
    *to = Some(&local); //~ E0597
    panic!()
}

fn declared() {
    let _text = match std::env::args().next() {
        Some(arg) => match arg.get(1..) { //~ E0597
            Some(text) => text,
            None => return,
        },
        None => return,
    };
}

fn raw() {
    let mut x = 0;
    let r = &mut x;
    let p = &raw const x; //~ E0502
    *r = 1;
    println!("{p:?}");
}

fn looked_at() {
    let mut x = Some(1);
    let r = &mut x;
    match x { //~ E0503
        Some(_) => {}
        None => {}
    }
    *r = None;
}

fn both() {
    let whole @ part = String::new(); //~ E0382
    let ref all @ (ref a, ref b) = (String::new(), 1);
    println!("{all:?}{a}{b}");
    let copied @ (c, d) = (1, 2);
    println!("{copied:?}{c}{d}");
}

fn moved(mut either: Either) {
    unsafe {
        let _a = either.a;
        println!("{}", either.b); //~ E0382
        either.b = 1;
        println!("{}", either.b);
    }
}

const DANGLING: &u32 = {
    let local = 1;
    &local //~ E0597
};

fn main() {}

fn ranges_of_an_array(values: &mut [u32; 4]) {
    let [_, _, ref last @ ..] = *values;
    let [ref mut first @ .., _, _] = *values;
    first[0] = last[0];
}

fn temporaries_of_a_let() {
    // What `peek` borrows is gone after this, and `_first` isn't used.
    let _first = [1, 2, 3].into_iter().by_ref().peekable().peek();
}

fn never_run() {
    return;

    struct S;
    let _a @ (_b, _c) = (S, S);
}
