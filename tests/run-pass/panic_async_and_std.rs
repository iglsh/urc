use std::future::Future;
use std::panic::*;
use std::pin::*;
use std::task::*;
struct D(&'static str);
impl Drop for D {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}
struct Y(bool);
impl Future for Y {
    type Output = ();
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            Poll::Ready(())
        } else {
            self.0 = true;
            cx.waker().wake_by_ref();
            Poll::Pending
        }
    }
}
async fn inner(d: D, die: bool) -> u32 {
    let _l = D("local");
    Y(false).await;
    if die {
        panic!("async {}", d.0)
    }
    7
}
async fn outer(die: bool) -> u32 {
    let _o = D("outer");
    let v = vec![D("v")];
    let x = inner(D("arg"), die).await;
    drop(v);
    x + 1
}
fn poll_all<F: Future>(f: F) -> Option<F::Output>
where
    F::Output: std::fmt::Debug,
{
    let mut f = Box::pin(f);
    let mut cx = Context::from_waker(Waker::noop());
    for i in 0..5 {
        match catch_unwind(AssertUnwindSafe(|| f.as_mut().poll(&mut cx))) {
            Ok(Poll::Pending) => println!("{i} pending"),
            Ok(Poll::Ready(v)) => {
                println!("{i} ready {v:?}");
                if i > 2 {
                    return Some(v);
                }
            }
            Err(e) => println!(
                "{i} panicked {:?}",
                e.downcast_ref::<String>()
                    .cloned()
                    .or(e.downcast_ref::<&str>().map(|s| s.to_string()))
            ),
        }
    }
    None
}
fn main() {
    set_hook(Box::new(|_| ()));
    poll_all(outer(false));
    println!("--");
    poll_all(outer(true));
    println!("--");
    let c = async {
        let _a = D("a");
        let _t = (
            D("t0"),
            {
                Y(true).await;
                D("t1")
            },
            {
                if true {
                    panic!("x")
                }
                D("t2")
            },
        );
    };
    poll_all(c);
    let mut it = [1, 2, 3].iter().map(|x| {
        if *x == 2 {
            panic!("it")
        }
        *x
    });
    println!("{:?}", it.next());
    println!("{}", catch_unwind(AssertUnwindSafe(|| it.next())).is_err());
    println!("{:?}", it.next());
    let r = std::thread::scope(|s| {
        s.spawn(|| {
            let _d = D("scoped");
            panic!("s");
        })
        .join()
        .is_err()
    });
    println!("{r}");
    let mut v = vec![
        3, 1, 2, 5, 4, 9, 8, 7, 6, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    ];
    let mut n = 0;
    println!(
        "{}",
        catch_unwind(AssertUnwindSafe(|| v.sort_by(|a, b| {
            n += 1;
            if n == 9 {
                panic!()
            }
            a.cmp(b)
        })))
        .is_err()
    );
    v.sort();
    println!("{v:?}");
}
