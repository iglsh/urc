//! Whether what a function does with its lifetimes is what it says of them.
use std::collections::HashMap;
fn a1<'a>(a: &'a str, b: &str) -> &'a str {
    if a.len() > 1 { a } else { b } //~ E0621
}
fn a2<'a, 'b>(a: &'a str, b: &'b str) -> &'a str {
    b //~ ERROR
}
fn a3<'a, 'b: 'a>(a: &'a str, b: &'b str) -> &'a str {
    b
}
fn a4(x: &str) -> &'static str {
    x //~ ERROR
}
fn a5(v: &mut Vec<&str>, s: &str) {
    v.push(s); //~ ERROR
}
fn a6<'a>(v: &mut Vec<&'a str>, s: &str) {
    v.push(s); //~ E0621
}
struct S<'a> {
    x: &'a str,
    m: HashMap<String, &'a str>,
}
impl<'a> S<'a> {
    fn b1(&self) -> &'a str {
        self.x
    }
    fn b2(&self) -> &str {
        self.x
    }
    fn b3(&mut self, x: &str) {
        self.x = x; //~ E0621
    }
    fn b4(&mut self, x: &str) {
        self.m.insert(String::new(), x); //~ E0621
    }
    fn b5(&'a self) -> &'a str {
        self.x
    }
    fn b6(&self, y: &str) -> &str {
        y //~ ERROR
    }
    fn b7(&mut self) -> &'a mut HashMap<String, &'a str> {
        &mut self.m //~ ERROR
    }
    fn b8(&self) -> S<'a> {
        S {
            x: self.x,
            m: self.m.clone(),
        }
    }
    fn b9<'b>(&'b self) -> S<'b> {
        S {
            x: self.x,
            m: self.m.clone(),
        }
    }
}
impl S<'_> {
    fn c1(&self) -> &str {
        self.x
    }
    fn c2(&mut self, o: &str) {
        self.x = o; //~ ERROR
    }
}
fn d1(x: &i32) {
    std::thread::spawn(move || println!("{}", x)); //~ E0521
}
fn d2(x: &i32) -> Box<dyn Fn() -> i32> {
    Box::new(move || *x) //~ ERROR
}
fn d3<'a>(x: &'a i32) -> Box<dyn Fn() -> i32 + 'a> {
    Box::new(move || *x)
}
fn d4<'a, 'b>(x: &'a &'b str) -> &'a str {
    *x
}
fn d5<'a, 'b>(x: &'a &'b str) -> &'b str {
    *x
}
fn d6<'a, 'b>(x: &'a mut &'b str) -> &'b mut str {
    todo!()
}
fn d7<'a, 'b>(x: &'a mut &'b str, y: &'a str) {
    *x = y; //~ ERROR
}
fn d8<'a>(x: &'a mut &'a str, y: &'a str) {
    *x = y;
}
struct R<'a, 'b> {
    r: &'a mut &'b str,
}
fn e1<'a, 'b>(r: R<'a, 'b>) -> &'a str {
    *r.r
}
fn e2<'a, 'b>(r: R<'a, 'b>) -> &'b str {
    *r.r
}
fn e3<'a, 'b>(r: &'b R<'a, 'b>) -> &'b str {
    *r.r
}
fn e4<'a>(m: &HashMap<&'a str, &'a str>, k: &str) -> Option<&'a str> {
    m.get(k).copied()
}
fn e5<'a>(m: &'a HashMap<String, String>, k: &str) -> Option<&'a String> {
    m.get(k)
}
fn e6(x: &str, y: &str) -> impl Iterator<Item = char> {
    x.chars() //~ E0700
}
fn e7<'a>(x: &'a str) -> impl Iterator<Item = &'a str> + 'a {
    x.split(' ')
}
fn e8<'a, 'b>(x: &'a str, y: &'b str) -> (&'b str, &'a str) {
    (x, y) //~ ERROR ERROR
}
trait T {
    fn t<'a>(&'a self, x: &'a str) -> &'a str;
    fn u(&self, x: &str) -> &str;
}
impl T for i32 {
    fn t<'a>(&'a self, x: &'a str) -> &'a str {
        x
    }
    fn u(&self, x: &str) -> &str {
        x //~ ERROR
    }
}
fn main() {}
struct H<'x>(&'x str);
trait Has {
    fn h<'m>(self, m: &'m str) -> Box<dyn std::fmt::Debug + 'm>
    where
        Self: 'm;
}
impl<'x> Has for &'x str {
    fn h<'m>(self, m: &'m str) -> Box<dyn std::fmt::Debug + 'm>
    where
        Self: 'm,
    {
        Box::new((self, m))
    }
}
impl<'x> Has for H<'x> {
    fn h<'m>(self, m: &'m str) -> Box<dyn std::fmt::Debug + 'm>
    where
        H<'x>: 'm,
    {
        Box::new((self.0, m))
    }
}
fn e9<'x: 'x, 'm>(a: H<'x>, m: &'m str) -> Box<dyn std::fmt::Debug + 'm> {
    a.h(m) //~ ERROR
}
fn e10<'a, 'b>(x: &'a str, y: &'b str) -> impl Iterator<Item = char> + 'a {
    y.chars() //~ ERROR
}
fn e11<'a, 'b: 'a>(x: &'a str, y: &'b str) -> impl Iterator<Item = char> + 'a {
    y.chars()
}
