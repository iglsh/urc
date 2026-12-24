// edition: 2024
#![allow(
    irrefutable_let_patterns,
    unused_variables,
    path_statements,
    unused_must_use
)]
// When temporaries and variables are dropped. `drop_scopes_2024.rs` is the same program in
// the 2024 edition, which has other rules for `if let` and tail expressions.
use std::fmt::Debug;

struct D(&'static str);
impl Drop for D {
    fn drop(&mut self) {
        println!("  drop {}", self.0);
    }
}
impl D {
    fn some(&self, x: u8) -> Option<u8> {
        (x > 0).then_some(x)
    }
    fn me(&self) -> &D {
        self
    }
    fn wrap(self, name: &'static str) -> (D, D) {
        (self, D(name))
    }
}
fn d(name: &'static str) -> D {
    println!("  new {name}");
    D(name)
}
fn two(a: &D, b: &D) -> u8 {
    println!("  two {} {}", a.0, b.0);
    2
}
fn holds(d: &D, inner: &D) -> D {
    println!("  holds {} {}", d.0, inner.0);
    D("held")
}

fn if_let(x: u8) -> u8 {
    if let Some(v) = d("scrutinee").some(x) {
        println!("  then");
        v
    } else if let (a, _) = d("second").wrap("rest") {
        println!("  else if");
        5
    } else {
        6
    }
}
fn chain(x: u8) {
    if let Some(v) = d("a").some(1)
        && d("b").some(x).is_some()
        && let Some(w) = d("c").some(v)
    {
        println!("  chain {w}");
    } else {
        println!("  no chain");
    }
}
fn tail(x: u8) -> u8 {
    let local = d("local");
    two(&d("tail1"), &d("tail2"))
}
fn nested_tail() {
    println!("  {}", {
        let inner = d("inner");
        d("temp").me().some(3).unwrap()
    });
}
fn extended() {
    let a = &d("extended");
    let (b, ref c) = d("pair").wrap("ref");
    let e = Some(&d("some"));
    let f = &d("field").wrap("dropped").0;
    let g = { &d("block") };
    let h = two(&d("not1"), &d("not2"));
    let _ = d("wild");
    let _ = &d("wild ref");
    let _x = d("named");
    println!("  end {} {} {} {} {}", a.0, c.0, e.unwrap().0, f.0, g.0);
}
fn let_else(x: u8) -> u8 {
    let before = d("before");
    let Some(v) = d("init").some(x) else {
        println!("  else");
        return 0;
    };
    println!("  got {v}");
    v
}
fn matches(x: u8) {
    match d("m").some(x) {
        Some(v) if d("guard").some(v - 1).is_some() => println!("  guarded"),
        Some(v) if let Some(w) = d("let guard").some(v) => println!("  let guarded {w}"),
        Some(_) => println!("  some"),
        None => drop(two(&d("arm1"), &d("arm2"))),
    }
    println!("  after match");
}
fn loops() {
    let mut n = 2;
    while let Some(k) = d("while").some(n) {
        println!("  body {k}");
        n -= 1;
        let l = d("in loop");
        if n == 1 {
            continue;
        }
        let m = d("late");
        println!("  {}", 'a: {
            let z = d("labelled");
            if two(&d("l1"), &z) == 2 {
                break 'a 1;
            }
            2
        });
        break;
    }
    for i in [d("i1"), d("i2")] {
        println!("  item {}", i.0);
    }
}
fn early(x: u8) -> Option<u8> {
    let a = d("early a");
    let b = two(&d("early t"), &D("early u")) + d("q").some(x)?;
    let c = d("early c");
    Some(b)
}
fn order() {
    holds(&d("outer"), &holds(&d("x"), &d("y")));
    d("lhs").some(1) == d("rhs").some(1);
    let v = d("moved");
    v;
    println!("  after move");
    d("and1").some(1).is_some() && d("and2").some(0).is_some() || d("or").some(1).is_some();
    let s = [d("arr1"), d("arr2")];
    let [p, _] = s;
    println!("  p {}", p.0);
}
fn closure() {
    let f = |x: u8| two(&d("c1"), &d("c2")) + x;
    println!("  {}", f(1));
}
fn run<T: Debug>(name: &str, f: impl FnOnce() -> T) {
    println!("{name}");
    println!("= {:?}", f());
}
fn main() {
    for x in [0, 1, 2] {
        run("if let", || if_let(x));
        run("chain", || chain(x));
        run("let else", || let_else(x));
        run("match", || matches(x));
        run("early", || early(x));
    }
    run("tail", || tail(1));
    run("nested tail", nested_tail);
    run("extended", extended);
    run("loops", loops);
    run("order", order);
    run("closure", closure);
}
