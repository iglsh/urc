// Valid programs whose moves and borrows are easy to get wrong.
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

struct Node {
    value: u32,
    next: Option<Box<Node>>,
}

struct Pair {
    a: String,
    b: String,
}

struct View<'a> {
    text: &'a mut String,
}

impl View<'_> {
    fn text(&mut self) -> &mut String {
        self.text
    }
}

enum Color {
    Rgb(u8, u8, u8),
}

fn stop(why: &str) -> ! {
    panic!("{why}")
}

fn late_values(c: bool) -> String {
    let s;
    let n: usize;
    if c {
        s = String::from("yes");
        n = 1;
    } else if s_is_fine() {
        s = String::from("no");
        n = 2;
    } else {
        stop("never");
    }
    let found = loop {
        let one;
        one = n * 10;
        if one > 5 {
            break one;
        }
    };
    format!("{s}{found}")
}

fn s_is_fine() -> bool {
    true
}

fn moved_and_replaced() -> String {
    let mut s = String::from("a");
    let mut all = Vec::new();
    for i in 0..3 {
        all.push(s);
        s = format!("b{i}");
    }
    let mut pair = Pair { a: s, b: "x".into() };
    drop(pair.a);
    pair.a = String::from("again");
    let Pair { a, b } = pair;
    all.extend([a, b]);
    all.join(",")
}

fn moved_on_the_way_out(items: Vec<String>, wanted: &str) -> Option<Vec<String>> {
    let extra = String::from("extra");
    for item in &items {
        if item == wanted {
            drop(extra);
            return Some(items);
        }
    }
    drop((extra, items));
    None
}

fn moved_in_one_arm(o: Option<String>) -> usize {
    match o {
        Some(ref s) if s.is_empty() => o.map_or(0, |s| s.len() + 100),
        Some(s) => s.len(),
        None => 0,
    }
}

fn unboxed(node: Box<Node>) -> (u32, Option<Box<Node>>) {
    let Node { value, next } = *node;
    (value, next)
}

fn last(mut node: &mut Node) -> &mut u32 {
    while node.next.is_some() {
        let current = node;
        node = current.next.as_mut().unwrap();
    }
    &mut node.value
}

fn append(mut list: &mut Option<Box<Node>>, value: u32) {
    while let Some(node) = list {
        list = &mut node.next;
    }
    *list = Some(Box::new(Node { value, next: None }));
}

fn sum(mut list: &Option<Box<Node>>) -> u32 {
    let mut total = 0;
    while let Some(node) = list {
        total += node.value;
        list = &node.next;
    }
    total
}

fn two_phases() -> Vec<usize> {
    let mut v = vec![7];
    v.push(v.len());
    let first = v[0];
    v.push(first);
    let r = &mut v;
    r.push(1);
    let again = &mut *r;
    again.push(2);
    r.push(3);
    let i = v[1];
    v[i] = v[0] + v[i];
    v
}

fn parts() -> (String, u32) {
    let mut pair = (String::from("p"), 1);
    let (text, number) = (&mut pair.0, &mut pair.1);
    text.push('q');
    *number += 1;
    let mut array = [1, 2, 3];
    if let [first, .., last] = &mut array {
        std::mem::swap(first, last);
    }
    pair.1 += array[0];
    pair
}

fn borrowed_anew() -> String {
    let (mut a, mut b) = (1, 2);
    let mut r = &a;
    let mut out = format!("{r}");
    a_little(&mut b);
    r = &b;
    a = 5;
    out += &format!("{r}{a}");
    r = &a;
    b = 9;
    out + &format!("{r}{b}")
}

fn a_little(n: &mut i32) {
    *n += 1;
}

fn closures() -> String {
    let mut pair = Pair { a: "a".into(), b: "b".into() };
    let mut change = || pair.a.push('!');
    let b = &pair.b;
    change();
    let mut out = b.clone();
    let mut color = Color::Rgb(0, 0, 0);
    let mut red = |v| {
        let Color::Rgb(ref mut r, _, _) = color;
        *r = v;
    };
    let mut green = |v| {
        let Color::Rgb(_, ref mut g, _) = color;
        *g = v;
    };
    red(1);
    green(2);
    let Color::Rgb(r, g, b) = color;
    out += &format!("{}{r}{g}{b}", pair.a);
    let taken = move || pair.b;
    out + &taken()
}

fn counted(words: &[&str]) -> usize {
    let mut counts: HashMap<String, usize> = HashMap::new();
    for word in words {
        *counts.entry(word.to_string()).or_default() += 1;
    }
    let size = {
        let shared = &counts;
        shared.len()
    };
    counts.insert(String::from("size"), size);
    counts["size"]
}

fn guarded(mut o: Option<Option<String>>) -> String {
    match o {
        Some(ref mut inner) if let Some(ref text) = *inner => {
            let text: &String = text;
            text.clone()
        }
        _ => String::new(),
    }
}

fn read_before_moving(pair: Pair) -> (usize, String) {
    struct Sized {
        pair: Pair,
        name: String,
        size: usize,
    }
    let whole = Sized { size: pair.a.len(), name: "n".into(), pair };
    struct Outer {
        inner: Sized,
        size: usize,
    }
    let outer = Outer { size: whole.size, inner: whole };
    let Outer { inner: Sized { pair, name, .. }, size } = outer;
    (size, pair.b + &name)
}

fn shared() -> usize {
    let cell = Rc::new(RefCell::new(vec![1]));
    let other = Rc::clone(&cell);
    cell.borrow_mut().push(2);
    other.borrow_mut()[0] = 3;
    drop(cell);
    let sum: i32 = other.borrow().iter().sum();
    sum as usize
}

fn main() {
    println!("{} {}", late_values(true), late_values(false));
    println!("{}", moved_and_replaced());
    println!("{:?}", moved_on_the_way_out(vec!["x".into()], "x"));
    println!("{:?}", moved_on_the_way_out(vec!["x".into()], "y"));
    println!("{}", moved_in_one_arm(Some("four".into())));
    println!("{}", moved_in_one_arm(Some(String::new())));
    let mut list = None;
    for value in 1..4 {
        append(&mut list, value);
    }
    let mut node = list.take().unwrap();
    *last(&mut node) += 10;
    let (value, next) = unboxed(node);
    println!("{value} {}", sum(&next));
    println!("{:?} {:?} {}", two_phases(), parts(), borrowed_anew());
    println!("{}", guarded(Some(Some("guarded".into()))));
    println!("{:?}", read_before_moving(Pair { a: "abc".into(), b: "b".into() }));
    let mut text = String::from("t");
    View { text: &mut text }.text().push('u');
    println!("{text} {} {} {}", closures(), counted(&["a", "b", "a"]), shared());
}
