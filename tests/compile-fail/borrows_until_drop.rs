//! What a value borrows has to be there still when it's dropped, if its destructor can look at it.
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::sync::Mutex;
struct D<'a>(&'a i32);
impl<'a> Drop for D<'a> {
    fn drop(&mut self) {
        println!("{}", self.0);
    }
}
struct N<'a>(&'a i32);
struct P<T>(T);
impl<T> Drop for P<T> {
    fn drop(&mut self) {}
}
struct W<'a> {
    d: D<'a>,
    s: String,
}
fn a1() {
    let d;
    let x = 1;
    d = D(&x); //~ E0597
}
fn a2() {
    let d;
    let x = 1;
    d = N(&x);
}
fn a3() {
    let v;
    let x = 1;
    v = vec![&x];
}
fn a4() {
    let v;
    let x = 1;
    v = vec![D(&x)]; //~ E0597
}
fn a5() {
    let v;
    let x = 1;
    v = P(&x); //~ E0597
}
fn a6() {
    let v;
    let x = 1;
    v = P(2);
    let _ = (&x, &v);
}
fn a7() {
    let mut x = 1;
    let d = D(&x);
    x = 2; //~ E0506
}
fn a8() {
    let mut x = 1;
    let d = D(&x);
    drop(d);
    x = 2;
}
fn a9() {
    let mut x = 1;
    let d = Some(D(&x));
    if let Some(d) = d {
        drop(d);
    }
    x = 2; //~ E0506
}
fn b1() {
    let mut x = 1;
    let w = W {
        d: D(&x),
        s: String::new(),
    };
    let W { d, s } = w;
    drop(d);
    x = 2; //~ E0506
}
fn b2(c: bool) {
    let mut x = 1;
    let d = D(&x);
    if c {
        drop(d);
    }
    x = 2; //~ E0506
}
fn b3() {
    let m = Mutex::new(1);
    let g = m.lock().unwrap();
    drop(m); //~ E0505
}
fn b4() {
    let c = RefCell::new(1);
    let g = c.borrow_mut();
    let d = c; //~ E0505
}
fn b5() {
    let b: Box<dyn Fn() -> i32>;
    let x = 1;
    b = Box::new(|| x); //~ E0597
}
fn b6() {
    let b;
    let x = 1;
    b = Box::new(&x);
}
fn b7() {
    let m;
    let x = String::new();
    m = HashMap::from([(&x, D(&3))]);
}
fn b8() {
    let m;
    let x = String::new();
    m = HashMap::from([(1, x.as_str())]);
}
fn b9() {
    let c;
    let x = 1;
    c = move || {
        let _ = &x;
    };
    let e;
    let y = 2;
    let d = D(&y); //~ E0597
    e = move || {
        let _ = &d;
    };
}
fn c1() -> usize {
    let c = RefCell::new(vec![1]);
    let n = c.borrow().len();
    n
}
fn c2(v: &mut Vec<i32>) {
    let mut i = v.iter();
    let d = v.drain(..);
    drop(d);
    v.push(1);
}
fn c3(v: &mut Vec<i32>) {
    let d = v.drain(..);
    v.push(1); //~ E0499
}
fn c4() {
    let mut x = 1;
    let mut d = D(&2);
    d = D(&x);
    x = 3; //~ E0506
}
fn c5() {
    let mut x = 1;
    let mut d = D(&x);
    d = D(&2);
    x = 3;
}
fn c6() {
    let mut x = 1;
    let r: Result<D, i32> = Ok(D(&x));
    match r {
        Ok(d) => return,
        Err(e) => {}
    }
    x = 3; //~ E0506
}
fn c7() {
    let mut x = 1;
    for d in [D(&x)] {}
    x = 3;
    let t = (D(&x), 1);
    let (a, b) = t;
    drop(a);
    x = 4; //~ E0506
}
struct Node<'a> {
    next: Cell<Option<&'a Node<'a>>>,
}
fn c8() {
    let a = Node {
        next: Cell::new(None),
    };
    let b = Node {
        next: Cell::new(None),
    };
    a.next.set(Some(&b));
    b.next.set(Some(&a));
}
struct Nod2<'a> {
    next: Cell<Option<&'a Nod2<'a>>>,
}
impl Drop for Nod2<'_> {
    fn drop(&mut self) {}
}
fn c9() {
    let a = Nod2 {
        next: Cell::new(None),
    };
    a.next.set(Some(&a)); //~ E0597
}
fn d1() {
    let x: Option<D>;
    let y = 1;
    x = None;
    let z: Option<D> = Some(D(&y));
    match z {
        None => {}
        Some(_) => {}
    }
}
fn d2() {
    let mut s = String::new();
    let i = s.chars().map(|c| c);
    s.clear();
}
fn d3<T: Clone>(t: T) {
    let v;
    let x = t.clone();
    v = P(&x); //~ E0597
}
fn d4() {
    let mut x = 1;
    let d = std::mem::ManuallyDrop::new(D(&x));
    x = 2;
}
fn d5() {
    let mut x = 1;
    {
        let d = D(&x);
    }
    x = 2;
    loop {
        let d = D(&x);
        if x == 2 {
            break;
        }
    }
    x = 3;
}
fn d6() -> i32 {
    let mut x = 1;
    let d = D(&x);
    let r = std::panic::catch_unwind(|| 1);
    std::mem::forget(d);
    x = 2;
    x
}
fn main() {}
fn d7(c: bool) {
    let mut s = String::new();
    let d = P(&s);
    if c {
        std::mem::forget(d);
        let t = s;
        return;
    }
    let u = 1;
}
fn d8(c: bool) {
    let mut s = String::new();
    let d = P(&s);
    if c {
        drop(d);
    } else {
        drop(s); //~ E0505
    }
}
fn d9() {
    let mut s = String::new();
    let mut d = P(&s);
    loop {
        drop(d);
        s.push('a');
        d = P(&s);
        if s.len() > 3 {
            break;
        }
    }
}
fn e1() {
    let mut s = String::new();
    let mut d;
    loop {
        d = P(&s);
        s.push('a'); //~ E0502
    }
}
fn e2() {
    let s = String::new();
    let f = {
        let d = P(&s);
        move || {
            let _ = &d;
        }
    };
    drop(s); //~ E0505
}
fn e3() {
    let s = String::new();
    let r = &s;
    let f = move || r.len();
    drop(s);
}
fn e4() {
    let s = String::new();
    let r = &s;
    let d = P(1);
    let f = move || {
        let _ = &d;
        r.len()
    };
    drop(s);
}
