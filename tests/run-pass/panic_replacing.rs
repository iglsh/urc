use std::panic::*;
struct T(u32);
impl Drop for T {
    fn drop(&mut self) {
        println!("d{}", self.0);
        if self.0 == 7 {
            panic!("x")
        }
    }
}
struct Bucket {
    key: String,
    value: T,
    links: Option<u8>,
}
fn main() {
    set_hook(Box::new(|_| ()));
    more();
    let mut v: Vec<Bucket> = (5..10)
        .map(|i| Bucket {
            key: i.to_string(),
            value: T(i),
            links: None,
        })
        .collect();
    let r = catch_unwind(AssertUnwindSafe(|| v.retain(|b| b.value.0 != 7)));
    println!(
        "{} {:?}",
        r.is_err(),
        v.iter().map(|b| b.value.0).collect::<Vec<_>>()
    );
    let mut v: Vec<T> = (5..10).map(T).collect();
    let r = catch_unwind(AssertUnwindSafe(|| {
        v.swap_remove(2);
    }));
    println!("{} {}", r.is_err(), v.len());
    let mut o = Some(T(7));
    let r = catch_unwind(AssertUnwindSafe(|| {
        o = None;
    }));
    println!("{} {}", r.is_err(), o.is_none());
    std::mem::forget(o);
    let mut o = T(7);
    let r = catch_unwind(AssertUnwindSafe(|| {
        o = T(8);
    }));
    println!("{} {}", r.is_err(), o.0);
}
struct Pair {
    a: T,
    b: T,
}
#[allow(unused_assignments)]
pub fn more() {
    let mut p = Pair { a: T(7), b: T(1) };
    let r = catch_unwind(AssertUnwindSafe(|| {
        p = Pair { a: T(2), b: T(3) };
    }));
    println!("{} {} {}", r.is_err(), p.a.0, p.b.0);
    let mut p = Pair { a: T(7), b: T(1) };
    let r = catch_unwind(AssertUnwindSafe(|| {
        p.a = T(2);
    }));
    println!("{} {} {}", r.is_err(), p.a.0, p.b.0);
    fn inner(q: &mut Pair) {
        let mut l = T(7);
        let k = T(20);
        l = T(21);
        drop(k);
        q.a = l;
    }
    let r = catch_unwind(AssertUnwindSafe(|| inner(&mut p)));
    println!("{}", r.is_err());
    fn parts() {
        let mut l = (T(1), T(7), T(2));
        let _k = T(20);
        drop(l.0);
        l = (T(30), T(31), T(32));
        drop(l)
    }
    println!("{}", catch_unwind(parts).is_err());
    fn arg(mut x: Box<T>, y: T) {
        let z = T(9);
        x = Box::new(y);
        drop(z);
        drop(x)
    }
    println!("{}", catch_unwind(|| arg(Box::new(T(7)), T(40))).is_err());
    async fn poll(q: &mut T) {
        std::future::ready(()).await;
        *q = T(50);
    }
    let mut q = T(7);
    {
        let mut f = Box::pin(poll(&mut q));
        let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
        println!(
            "{}",
            catch_unwind(AssertUnwindSafe(|| {
                let _ = std::future::Future::poll(f.as_mut(), &mut cx);
            }))
            .is_err()
        );
    }
    println!("{}", q.0);
    for i in 0..3 {
        let mut s = Some(T(60 + i));
        if i == 1 {
            s = Some(T(7));
        }
        println!("{}", catch_unwind(AssertUnwindSafe(|| s = None)).is_err());
    }
}
