//! References to what's gone.
use std::collections::HashMap;

struct Guard<'a>(&'a String);

fn local() -> &'static str {
    let text = String::new();
    &text //~ E0515
}
fn through_variable() -> &'static i32 {
    let x = 5;
    let y = &x;
    y //~ E0515
}
fn parameter(x: String) -> &'static String {
    &x //~ E0515
}
fn part(x: (String, u8)) -> Option<&'static u8> {
    Some(&x.1) //~ E0515
}
fn early(x: bool) -> Guard<'static> {
    let text = String::new();
    if x {
        return Guard(&text); //~ E0515
    }
    loop {}
}
fn temporary() -> &'static String {
    &String::new() //~ E0515
}
fn closure() -> impl Fn() -> i32 {
    let x = 5;
    || x + 1 //~ E0373
}
fn boxed_closure() -> Box<dyn Fn() -> i32> {
    let x = 5;
    Box::new(move || x + 1)
}
fn inner_block() {
    let r;
    {
        let x = 5;
        r = &x; //~ E0597
    }
    println!("{r}");
}
fn block_value() {
    let r = {
        let x = String::new();
        &x[..] //~ E0597
    };
    println!("{r}");
}
fn in_loop() {
    let mut last = &0;
    for i in 0..3 {
        println!("{last}");
        last = &i; //~ E0597
    }
}
fn temporary_in_statement() {
    let r;
    r = &String::new(); //~ E0716
    println!("{r}");
}

// All of these are fine.
struct List {
    items: Vec<String>,
    next: Option<Box<List>>,
}
impl List {
    fn first(&self) -> &str {
        let items = &self.items;
        &items[0]
    }
    fn last(&mut self) -> &mut List {
        let mut at = self;
        while at.next.is_some() {
            at = at.next.as_mut().unwrap();
        }
        &mut *at
    }
    fn name(self) -> &'static str {
        match self.items.len() {
            0 => "empty",
            _ => &"some",
        }
    }
}
fn constants() -> (&'static [i32], &'static Option<String>, &'static i32) {
    (&[1, 2, 3], &None, &(1 + 2))
}
fn sliced() -> (&'static [i32], &'static i32) {
    const SIZES: [i32; 3] = [1, 2, 3];
    (&[1, 2][..], &SIZES[1..][0])
}
fn empty() -> (&'static mut [u8], List) {
    let items = Vec::new();
    (&mut [], List { items, next: None })
}
fn reborrowed<'a>(x: &'a mut String, map: &'a HashMap<String, String>) -> &'a str {
    let y = &mut *x;
    let z = &*y;
    match map.get(z) {
        Some(found) => found,
        None => z,
    }
}
fn rebound() -> usize {
    let mut text = String::new();
    let mut r = &text;
    let mut n = r.len();
    {
        let inner = String::new();
        r = &inner;
        n += r.len();
    }
    r = &text;
    n += r.len();
    text = String::new();
    n + text.len()
}
fn captured<'a>(x: &'a [i32]) -> impl Fn(usize) -> &'a i32 {
    move |i| &x[i]
}
fn pattern<'a>(pair: (&'a str, &'a str)) -> &'a str {
    let (a, ref b) = pair;
    if a.is_empty() { *b } else { a }
}
fn extended() -> usize {
    let r = &String::new();
    let g = Guard(&String::from("a"));
    r.len()
}
fn main() {}
