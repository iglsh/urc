//! Borrows that go on in what a function returned, or in what they were put into.
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap, VecDeque};
struct P<'a> {
    s: &'a str,
    at: usize,
}
impl<'a> P<'a> {
    fn new(s: &'a str) -> Self {
        P { s, at: 0 }
    }
    fn word(&mut self) -> &'a str {
        self.at += 1;
        self.s
    }
    fn peek(&mut self) -> &str {
        self.s
    }
}
fn first(v: &Vec<i32>) -> Option<&i32> {
    v.first()
}
fn longest<'a>(a: &'a str, _b: &str) -> &'a str {
    a
}
fn a1() {
    let mut v = vec![1];
    let r = v.first();
    v.push(1); //~ E0502
    println!("{:?}", r);
}
fn a2() {
    let mut v = vec![1];
    let r = first(&v);
    v.push(1); //~ E0502
    println!("{:?}", r);
}
fn a3() {
    let mut v = vec![1];
    for x in &v {
        v.push(*x); //~ E0502
    }
}
fn a4() {
    let mut v = vec![1];
    for x in v.iter() {
        v.push(*x); //~ E0502
    }
}
fn a5() {
    let mut m: HashMap<i32, String> = HashMap::new();
    let r = m.get(&1);
    m.insert(1, String::new()); //~ E0502
    println!("{:?}", r);
}
fn a6() {
    let mut m: HashMap<i32, String> = HashMap::new();
    let e = m.entry(1).or_default();
    m.clear(); //~ E0499
    e.push('a');
}
fn a7() {
    let mut s = String::from("a b");
    let mut p = P::new(&s);
    let w = p.word();
    s.push('a'); //~ E0502
    println!("{}", w);
}
fn a8() {
    let s = String::from("a b");
    let mut p = P::new(&s);
    let w = p.word();
    let x = p.word();
    println!("{} {}", w, x);
}
fn a9() {
    let s = String::from("a b");
    let mut p = P::new(&s);
    let w = p.peek();
    let x = p.peek(); //~ E0499
    println!("{} {}", w, x);
}
fn b1() -> &'static str {
    let s = String::new();
    s.as_str() //~ E0515
}
fn b2<'a>() -> &'a str {
    let s = String::new();
    s.trim() //~ E0515
}
fn b3() {
    let r;
    {
        let s = String::new();
        r = s.as_str(); //~ E0597
    }
    println!("{}", r);
}
fn b4() {
    let r = String::from("a").as_str(); //~ E0716
    println!("{}", r);
}
fn b5() {
    let a = String::new();
    let r;
    {
        let b = String::new();
        r = longest(&a, &b);
    }
    println!("{}", r);
}
fn b6() {
    let a = String::new();
    let r;
    {
        let b = String::new();
        r = longest(&b, &a); //~ E0597
    }
    println!("{}", r);
}
fn b7() {
    let mut v: Vec<&String> = Vec::new();
    {
        let s = String::new();
        v.push(&s); //~ E0597
    }
    println!("{:?}", v);
}
fn b8() {
    let s = String::new();
    std::thread::spawn(|| println!("{}", s)); //~ E0373
}
fn b9() {
    let mut v = vec![1, 2];
    let it = v.iter().map(|x| x + 1);
    v.clear(); //~ E0502
    println!("{:?}", it.collect::<Vec<_>>());
}
fn c1() {
    let mut v = vec![1, 2];
    let n = v.len();
    v.push(n);
    v.push(v.len());
    let l = v.last_mut().unwrap();
    *l = 1;
    v.clear();
}
fn c2(v: &mut Vec<i32>) -> &mut i32 {
    if let Some(x) = v.last_mut() {
        return x;
    }
    v.push(1); //~ E0499
    v.last_mut().unwrap() //~ E0499
}
fn c3(m: &mut HashMap<i32, String>) -> &mut String {
    match m.get_mut(&1) {
        Some(x) => x,
        None => {
            m.insert(1, String::new()); //~ E0499
            m.get_mut(&1).unwrap() //~ E0499
        }
    }
}
struct L {
    next: Option<Box<L>>,
    v: i32,
}
fn c4(mut l: &mut L) -> &mut i32 {
    while l.next.is_some() {
        l = l.next.as_mut().unwrap();
    }
    &mut l.v
}
fn c5(mut l: &mut Option<Box<L>>) {
    while let Some(n) = l {
        l = &mut n.next;
    }
    *l = None;
}
fn c6() {
    let mut v = vec![String::new()];
    let s = &mut v[0];
    let t = &mut v[0]; //~ E0499
    s.push('a');
    t.push('b');
}
fn c7() {
    let mut v = vec![1, 2, 3];
    let (a, b) = v.split_at_mut(1);
    a[0] = b[0];
    v.push(1); //~ E0499
    std::mem::swap(&mut a[0], &mut b[0]);
}
fn c8() {
    let mut s = String::new();
    let mut f = || s.push('a');
    s.len(); //~ E0502
    f();
}
fn c9() {
    let s = String::new();
    let b: Box<dyn Fn() -> usize + '_> = Box::new(|| s.len());
    drop(s); //~ E0505
    b();
}

struct W<'a> {
    r: &'a mut Vec<i32>,
}
impl<'a> W<'a> {
    fn get(&mut self) -> &mut i32 {
        &mut self.r[0]
    }
    fn all(self) -> &'a mut Vec<i32> {
        self.r
    }
}
struct It<'a> {
    v: &'a [i32],
}
impl<'a> Iterator for It<'a> {
    type Item = &'a i32;
    fn next(&mut self) -> Option<&'a i32> {
        self.v.first()
    }
}
trait Get {
    type Out<'x>
    where
        Self: 'x;
    fn get<'x>(&'x self) -> Self::Out<'x>;
}
impl Get for String {
    type Out<'x> = &'x str;
    fn get<'x>(&'x self) -> &'x str {
        self
    }
}
fn d1() {
    let mut v = vec![1];
    let x = It { v: &v }.next();
    v.clear(); //~ E0502
    println!("{:?}", x);
}
fn d2() {
    let mut v = vec![1];
    let x: Vec<&i32> = v.iter().collect();
    v.clear(); //~ E0502
    println!("{:?}", x);
}
fn d3() {
    let mut v = vec![1];
    let x = v.iter().max();
    v.clear(); //~ E0502
    println!("{:?}", x);
}
fn d4() {
    let mut v = vec![1];
    let x = v.iter().copied().max();
    v.clear();
    println!("{:?}", x);
}
fn d5() {
    let mut v = vec![1];
    let mut w = W { r: &mut v };
    let a = w.get();
    *a = 1;
    w.get();
    let b = w.all();
    b.push(1);
    v.push(1);
}
fn d6() {
    let mut v = vec![1];
    let mut w = W { r: &mut v };
    let a = w.get();
    let b = w.get(); //~ E0499
    *a = 1;
    *b = 1;
}
fn d7() {
    let mut s = String::new();
    let g = Get::get(&s);
    s.push('a'); //~ E0502
    println!("{}", g);
}
fn d8() {
    let c = RefCell::new(vec![1]);
    let b = c.borrow();
    drop(c); //~ E0505
    println!("{:?}", b);
}
fn e1() {
    let c = Cell::new(1);
    let r = &c;
    c.set(2);
    r.set(3);
}
fn e2() {
    let mut q: VecDeque<String> = VecDeque::new();
    while let Some(x) = q.pop_front() {
        q.push_back(x);
    }
    let f = q.front();
    q.pop_back(); //~ E0502
    println!("{:?}", f);
}
fn e3(m: &mut BTreeMap<String, Vec<String>>) {
    for (k, v) in m.iter_mut() {
        v.push(k.clone());
    }
    for k in m.keys() {
        m.remove(k); //~ E0502
    }
}
fn e4<'a>(m: &'a HashMap<String, String>, k: &str) -> Option<&'a str> {
    m.get(k).map(|x| x.as_str())
}
fn e5(m: &HashMap<String, String>) -> &str {
    let k = String::from("a");
    let r = e4(m, &k);
    drop(k);
    r.unwrap()
}
fn e7() {
    let mut a = [1, 2];
    let x = &mut a[0];
    let y = &mut a[1]; //~ E0499
    *x = 1;
    *y = 2;
}
fn e8() {
    let mut t = (vec![1], vec![2]);
    let x = t.0.first();
    t.1.push(1);
    println!("{:?}", x);
    t.0.push(1);
    let y = t.1.first();
    t = (vec![], vec![]); //~ E0506
    println!("{:?}", y);
}
fn e9() {
    let mut o = Some(String::new());
    if let Some(s) = o.as_mut() {
        o = None; //~ E0506
        s.push('a');
    }
}
fn f1(mut v: Vec<String>) {
    let first = &v[0];
    let l = first.len();
    v.push(String::new());
    let f = v.iter().find(|x| x.len() == l);
    v.push(String::new()); //~ E0502
    println!("{:?}", f);
}
fn f2() {
    let mut v = vec![3, 1];
    let m = v.iter_mut();
    v.sort(); //~ E0499
    for x in m {
        *x += 1;
    }
}
fn f3() {
    let mut v = vec![vec![1]];
    let l = v.len();
    v[l - 1].push(1);
    let i = &v[0];
    v[0][0] = i[0];
    let n = v[0].len();
    v[n - 1][0] = 5;
}
fn f4() {
    let mut s = String::from("abc");
    let t = s.trim();
    s = t.to_string();
    let u = s.trim();
    s.clear(); //~ E0502
    println!("{}", u);
}
fn f6<T: Clone>(v: &mut Vec<T>) {
    let a = v.first().cloned();
    v.extend(a);
    let b = v.last();
    v.clear(); //~ E0502
    b.map(|_| ());
}
fn f7(s: &str) -> Vec<&str> {
    let o = s.to_uppercase();
    o.split(' ').collect() //~ E0515
}
fn f8() {
    let mut buf = [0u8; 4];
    let (a, b) = buf.split_at_mut(2);
    buf[0] = 1; //~ E0506
    a.copy_from_slice(b);
}
fn f9() {
    let s = Some(String::new());
    let r = s.as_ref().unwrap_or(&String::new()).as_str(); //~ E0716
    println!("{}", r);
}
fn main() {}
