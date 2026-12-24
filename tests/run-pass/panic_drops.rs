use std::panic::*;
struct D(&'static str);
impl Drop for D {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}
struct B(&'static str);
impl Drop for B {
    fn drop(&mut self) {
        println!("boom {}", self.0);
        panic!("in drop {}", self.0)
    }
}
fn mk(s: &'static str) -> D {
    D(s)
}
fn die(m: &str) -> D {
    panic!("die {m}")
}
fn two(_: D, _: D) {}
struct S {
    a: D,
    b: Option<D>,
    c: Box<D>,
    v: Vec<D>,
}
fn run(n: &str, f: impl FnOnce()) {
    println!("== {n}");
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(()) => println!("ok"),
        Err(e) => println!(
            "caught {:?}",
            e.downcast_ref::<String>()
                .map(|s| s.as_str())
                .or(e.downcast_ref::<&str>().copied())
        ),
    }
}
fn ret_early(b: bool) -> D {
    let _x = D("x");
    let y = D("y");
    if b {
        return y;
    }
    let _z = D("z");
    die("early")
}
trait T {
    fn go(&self) -> D;
}
impl T for D {
    fn go(&self) -> D {
        let _l = D("l");
        die(self.0)
    }
}
fn main() {
    set_hook(Box::new(|i| {
        println!(
            "hook: {} at {}",
            i.payload_as_str().unwrap_or("?"),
            i.location().unwrap().line()
        )
    }));
    run("plain", || {
        let _a = D("a");
        let _b = D("b");
        panic!("p")
    });
    run("operands", || two(mk("1"), die("2")));
    run("aggregate", || {
        let _ = S {
            a: mk("a"),
            b: Some(mk("b")),
            c: Box::new(mk("c")),
            v: vec![mk("v"), die("w")],
        };
    });
    run("vec elements", || {
        let _ = [mk("e1"), mk("e2"), die("e3")];
    });
    run("partial move", || {
        let s = S {
            a: D("a"),
            b: Some(D("b")),
            c: Box::new(D("c")),
            v: vec![D("v1"), D("v2")],
        };
        let _m = s.c;
        drop(s.a);
        die("pm");
    });
    run("moved box", || {
        let b = Box::new((D("b0"), D("b1")));
        let x = b.0;
        drop(x);
        die("mb");
    });
    run("loop", || {
        for i in 0..5 {
            let _i = D(["l0", "l1", "l2", "l3", "l4"][i]);
            if i == 2 {
                die("loop");
            }
        }
    });
    run("early", || {
        let _r = ret_early(false);
    });
    run("early ok", || {
        let _r = ret_early(true);
    });
    run("dyn", || {
        let t: Box<dyn T> = Box::new(D("t"));
        t.go();
    });
    run("match", || {
        let o = Some(D("some"));
        match o {
            Some(ref d) if d.0 == "x" => {}
            Some(d) => {
                die(d.0);
            }
            None => {}
        }
    });
    run("drop panics, fields go on", || {
        let _s = (D("f0"), B("f1"), D("f2"), D("f3"));
    });
    run("vec with panicking drop", || {
        let _v = vec![D("v0"), D("v1")];
        let _b = B("vb");
        let _c = D("vc");
    });
    run("struct drop+fields", || {
        struct W(D, D);
        impl Drop for W {
            fn drop(&mut self) {
                println!("W");
                panic!("w")
            }
        }
        let _w = W(D("w0"), D("w1"));
    });
    run("box panicking drop", || {
        let _b = Box::new(B("bb"));
    });
    run("nested", || {
        let _o = D("outer");
        let r = catch_unwind(|| {
            let _i = D("inner");
            die("n");
        });
        println!("inner {}", r.is_err());
        die("n2");
    });
    run("closure env", || {
        let d = D("env");
        let f = move || {
            let _ = &d;
            die("cl");
        };
        f();
    });
    run("assign", || {
        let mut a = D("old");
        println!("have {}", a.0);
        a = die("asg");
        println!("{}", a.0);
    });
    run("overflow", || {
        let _d = D("ov");
        let x = std::hint::black_box(255u8);
        println!("{}", x + std::hint::black_box(1));
    });
    run("bounds", || {
        let _d = D("bd");
        let v = vec![1];
        println!("{}", v[std::hint::black_box(3)]);
    });
    run("unwrap", || {
        let _d = D("uw");
        None::<u8>.unwrap();
    });
    run("iter", || {
        let v: Vec<D> = (0..4)
            .map(|i| {
                if i == 3 {
                    die("it")
                } else {
                    D(["i0", "i1", "i2"][i])
                }
            })
            .collect();
        println!("{}", v.len());
    });
    run("resume", || resume_unwind(Box::new("payload")));
    let r = std::thread::spawn(|| {
        let _t = D("thread");
        if true {
            panic!("in thread")
        }
        5
    })
    .join();
    println!("thread {:?}", r.is_err());
    let m = std::sync::Arc::new(std::sync::Mutex::new(1));
    let m2 = m.clone();
    let _ = std::thread::spawn(move || {
        let _g = m2.lock().unwrap();
        panic!("poison")
    })
    .join();
    println!("poisoned {}", m.is_poisoned());
    println!("panicking {}", std::thread::panicking());
}
