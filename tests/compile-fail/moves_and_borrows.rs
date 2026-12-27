// Each line with an error of the move and borrow checker names its code.
use std::collections::HashMap;
use std::rc::Rc;

struct Pair {
    a: String,
    b: Vec<u8>,
}

struct Guard {
    name: String,
}

impl Drop for Guard {
    fn drop(&mut self) {}
}

static NAME: String = String::new();
static COUNT: u32 = 1;

fn used_after_move() {
    let s = String::new();
    drop(s);
    println!("{}", s.len()); //~ E0382
}

fn moved_in_a_loop(s: String) {
    for _ in 0..3 {
        drop(s); //~ E0382
    }
}

fn moved_in_part(pair: Pair) {
    drop(pair.a);
    drop(pair.b);
    drop(pair.a); //~ E0382
}

fn whole_after_part(pair: Pair) {
    drop(pair.a);
    drop(pair); //~ E0382
}

struct Sized {
    size: usize,
    pair: Vec<u8>,
}

struct Whole {
    size: usize,
    inner: Sized,
}

fn moved_before_reading(s: Sized) -> Whole {
    Whole {
        inner: s,
        size: s.size, //~ E0382
    }
}

fn moved_into_a_closure() {
    let s = String::new();
    let length = move || s.len();
    length();
    s.len(); //~ E0382
}

fn moved_in_a_closure() {
    let s = String::new();
    let twice = || {
        drop(s);
        drop(s); //~ E0382
    };
    twice();
}

async fn moved_before_waiting(s: String) {
    drop(s);
    async {}.await;
    drop(s); //~ E0382
}

fn moved_by_a_pattern(o: Option<String>) {
    if let Some(s) = o {
        drop(s);
    }
    drop(o); //~ E0382
}

fn moved_generic<T>(value: T) -> (T, T) {
    (value, value) //~ E0382
}

fn without_value(c: bool) -> i32 {
    let x: i32;
    if c {
        x = 1;
    }
    x //~ E0381
}

fn assigned_twice() -> i32 {
    let x = 1;
    println!("{x}");
    x = 2; //~ E0384
    x
}

fn assigned_argument(x: i32) -> i32 {
    x += 1; //~ E0384
    x
}

fn out_of_a_reference(pair: &Pair) -> String {
    pair.a //~ E0507
}

fn out_of_a_count(r: Rc<String>) -> String {
    *r //~ E0507
}

fn out_of_a_static() -> String {
    NAME //~ E0507
}

fn out_of_a_slice(v: &[String]) -> String {
    v[0] //~ E0508
}

fn out_of_a_guard(g: Guard) -> String {
    g.name //~ E0509
}

fn borrowed_without_mut() {
    let s = String::new();
    s.push('a'); //~ E0596
}

fn borrowed_behind_a_reference(pair: &Pair) {
    pair.b.push(1); //~ E0596
}

fn called_without_mut() {
    let mut n = 1;
    let count = || n += 1;
    count(); //~ E0596
}

fn assigned_part(pair: Pair) {
    pair.a = String::new(); //~ E0594
}

fn assigned_behind_a_reference(r: &u32) {
    *r = 1; //~ E0594
}

fn assigned_static() {
    COUNT = 2; //~ E0594
}

fn assigned_in_a_map(m: HashMap<u8, u8>) {
    m[&1] = 2; //~ E0594
}

fn assigned_in_a_closure() {
    let x = 1;
    let mut set = || x = 2; //~ E0594
    set();
}

fn borrowed_twice() {
    let mut s = String::new();
    let a = &mut s;
    let b = &mut s; //~ E0499
    a.push('a');
    b.push('b');
}

fn changed_while_borrowed() {
    let mut v = vec![1];
    let first = &v[0];
    v.push(2); //~ E0502
    println!("{first}");
}

fn read_while_a_closure_changes_it() {
    let mut x = 1;
    let mut more = || x += 1;
    println!("{x}"); //~ E0502
    more();
}

fn copied_while_borrowed() {
    let mut x = 1;
    let r = &mut x;
    let y = x; //~ E0503
    *r = y;
}

fn moved_while_borrowed() {
    let s = String::new();
    let r = &s;
    drop(s); //~ E0505
    println!("{r}");
}

fn assigned_while_borrowed() {
    let mut x = 1;
    let r = &x;
    x = 2; //~ E0506
    println!("{r}");
}

fn main() {}
