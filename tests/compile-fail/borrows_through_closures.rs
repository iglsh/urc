//! Borrows that go into closures and come out of them.
use std::collections::HashMap;
struct P {
    name: String,
    tags: Vec<String>,
}
fn a1() {
    let r: Vec<&i32>;
    {
        let v = vec![1];
        r = v.iter().map(|x| x).collect(); //~ E0597
    }
    println!("{:?}", r);
}
fn a2() {
    let r: Vec<&str>;
    {
        let v = vec![P {
            name: String::new(),
            tags: vec![],
        }];
        r = v.iter().map(|p| p.name.as_str()).collect(); //~ E0597
    }
    println!("{:?}", r);
}
fn a3() {
    let r: Vec<i32>;
    {
        let v = vec![1];
        r = v.iter().map(|x| *x).collect();
    }
    println!("{:?}", r);
}
fn a4() {
    let mut v = vec![String::new()];
    let f: Vec<&String> = v.iter().filter(|x| x.len() > 1).collect();
    v.push(String::new()); //~ E0502
    println!("{:?}", f);
}
fn a5() {
    let x;
    {
        let y = 5;
        let c = || &y; //~ E0597
        x = c();
    }
    println!("{}", x);
}
fn a6() {
    let mut s = String::from("a");
    let f = |x: usize| &s[x..];
    let r = f(0);
    s.push('a'); //~ E0502
    println!("{}", r);
}
fn a7() {
    let mut s = String::from("a");
    let r = Some(1).map(|x| &s[x..]);
    s.push('a'); //~ E0502
    println!("{:?}", r);
}
fn a8() {
    let mut s = String::from("a");
    let r = Some(1).map(|x| s.len() + x);
    s.push('a');
    println!("{:?}", r);
}
fn a9() {
    let mut out = vec![];
    {
        let v = vec![1];
        v.iter().for_each(|x| out.push(x)); //~ E0597
    }
    println!("{:?}", out);
}
fn b1() {
    let mut out = vec![];
    {
        let v = vec![1];
        v.iter().for_each(|x| out.push(*x));
    }
    println!("{:?}", out);
}
fn b2(m: &mut HashMap<String, Vec<String>>) -> Option<&String> {
    m.values().flat_map(|v| v.iter()).find(|s| s.len() > 1)
}
fn b3(ps: &[P]) -> Vec<&String> {
    ps.iter()
        .flat_map(|p| p.tags.iter())
        .filter(|t| !t.is_empty())
        .collect()
}
fn b4() {
    let mut ps = vec![P {
        name: String::new(),
        tags: vec![],
    }];
    let t: Vec<&String> = ps.iter().flat_map(|p| p.tags.iter()).collect();
    ps.clear(); //~ E0502
    println!("{:?}", t);
}
fn b5<'a>(ps: &'a [P], q: &'a str) -> impl Iterator<Item = &'a P> + 'a {
    ps.iter().filter(move |p| p.name == q)
}
fn b6<'a>(ps: &'a [P], q: &str) -> Vec<&'a str> {
    ps.iter()
        .map(|p| p.name.as_str())
        .filter(|n| *n == q)
        .collect()
}
fn b7<'a>(ps: &'a [P], q: &str) -> Vec<&'a str> {
    ps.iter().map(|p| q).collect() //~ E0621
}
fn b8() {
    let mut v = vec![3, 1];
    let m = v.iter().max_by_key(|x| **x);
    v.clear(); //~ E0502
    println!("{:?}", m);
}
fn b9() {
    let mut v = vec![3, 1];
    v.sort_by(|a, b| b.cmp(a));
    let k = v.iter().fold(0, |a, b| a + b);
    v.push(k);
}
fn c1() {
    let mut v = vec![3, 1];
    let k = v.iter().fold(&0, |a, b| if a > b { a } else { b });
    v.push(1); //~ E0502
    println!("{}", k);
}
fn c2() {
    let f = |x: &str| x.len();
    let n;
    {
        let s = String::new();
        n = f(&s);
    }
    println!("{}", n);
}
fn c3() {
    let mut last: Option<&str> = None;
    let mut f = |s| last = Some(s);
    {
        let s = String::new();
        f(&s); //~ E0597
    }
    println!("{:?}", last);
}
fn c4() {
    let r;
    {
        let s = String::from("a b");
        r = s.split(' ').map(|x| x.trim()).collect::<Vec<_>>(); //~ E0597
    }
    println!("{:?}", r);
}
fn c5() {
    let r;
    {
        let s = String::from("a b");
        r = s.split(' ').map(|x| x.to_string()).collect::<Vec<_>>();
    }
    println!("{:?}", r);
}
fn c6(o: &Option<String>) -> Option<&str> {
    o.as_ref().map(|s| s.as_str())
}
fn c7(o: &Option<String>) -> &str {
    let d = String::new();
    o.as_ref().map(|s| s.as_str()).unwrap_or_else(|| &d) //~ E0373
}
fn c8(o: &Option<String>) -> Result<&str, String> {
    o.as_deref().ok_or_else(|| "a".to_string())
}
fn c9() {
    let mut a = 1;
    let mut inc = || {
        a += 1;
        a
    };
    inc();
    let b = inc();
    a = 3;
    println!("{}", b);
}
fn d1<'a>(xs: &'a [String]) -> Vec<(usize, &'a str)> {
    let mut v: Vec<_> = xs
        .iter()
        .enumerate()
        .map(|(i, s)| (i, s.as_str()))
        .collect();
    v.sort_by_key(|&(_, s)| s);
    v.sort_by(|a, b| a.1.cmp(b.1));
    v
}
fn d2() {
    let t;
    {
        let s = String::new();
        t = std::thread::spawn(|| s.len()); //~ E0373
    }
}
fn d3() {
    let s = String::new();
    std::thread::scope(|sc| {
        sc.spawn(|| s.len());
    });
    drop(s);
}
fn d4() {
    let mut v = vec![1];
    let it = v.iter().map(|x| x + 1);
    v.push(1); //~ E0502
    it.count();
}
fn d5() {
    let mut m: HashMap<&str, i32> = HashMap::new();
    {
        let s = String::new();
        m.entry(&s).and_modify(|x| *x += 1).or_insert(1); //~ E0597
    }
    println!("{:?}", m);
}
fn d6() {
    let g;
    {
        let s = String::new();
        let f = move |x: &'static str| if x.len() > 1 { x } else { "a" };
        g = f("a");
    }
    println!("{}", g);
}
fn main() {}
