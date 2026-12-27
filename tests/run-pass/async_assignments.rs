// edition: 2021
// Assigning to what a future keeps across `.await` drops the old value, once.
use std::cell::RefCell;
use std::future::Future;
use std::panic::{catch_unwind, set_hook, AssertUnwindSafe};
use std::pin::{pin, Pin};
use std::rc::Rc;
use std::task::{Context, Poll, Waker};

thread_local!(static LOG: RefCell<Vec<i32>> = const { RefCell::new(Vec::new()) });

struct Loud(i32);
impl Drop for Loud {
    fn drop(&mut self) {
        LOG.with(|log| log.borrow_mut().push(self.0));
        if self.0 < 0 {
            panic!("dropping {}", self.0);
        }
    }
}

struct Wait(bool);
impl Future for Wait {
    type Output = ();
    fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> {
        if std::mem::replace(&mut self.0, true) { Poll::Ready(()) } else { Poll::Pending }
    }
}
fn wait() -> Wait {
    Wait(false)
}

struct Pair(Loud, Loud);
enum Kind {
    One(Loud),
    Two(Loud, Loud),
}

async fn whole(first: i32) {
    let mut value = Loud(first);
    wait().await;
    value = Loud(2);
    wait().await;
    value = Loud(3);
    let _ = &value;
    wait().await;
}
async fn field(first: i32) {
    let mut pair = (Pair(Loud(1), Loud(first)), Loud(3));
    wait().await;
    pair.1 = Loud(4);
    (pair.0).1 = Loud(5);
    wait().await;
    pair.0 = Pair(Loud(6), Loud(7));
    wait().await;
}
async fn moved(first: i32) {
    let mut pair = Pair(Loud(1), Loud(first));
    wait().await;
    drop(pair.0);
    wait().await;
    pair.0 = Loud(3);
    pair.1 = Loud(4);
    wait().await;
    let Pair(a, _) = pair;
    wait().await;
    pair = Pair(Loud(5), a);
    let _ = &pair;
    wait().await;
}
async fn late(first: i32) {
    let mut value;
    for n in 0..3 {
        wait().await;
        value = Loud(n * 10 + first);
        wait().await;
        if n == 1 {
            drop(value);
            value = Loud(100);
        }
        let _ = &value;
    }
}
async fn elements(first: i32) {
    let mut array = [Loud(1), Loud(first), Loud(3)];
    let mut vector = vec![Loud(4), Loud(5)];
    for i in 0..3 {
        wait().await;
        array[i] = Loud(10 + i as i32);
        vector[i % 2] = Loud(20 + i as i32);
    }
    wait().await;
}
async fn variants(first: i32) {
    let mut kind = Kind::One(Loud(first));
    wait().await;
    kind = Kind::Two(Loud(2), Loud(3));
    wait().await;
    if let Kind::Two(a, _) = &mut kind {
        *a = Loud(4);
    }
    wait().await;
    match kind {
        Kind::One(a) | Kind::Two(a, _) => drop(a),
    }
    wait().await;
    kind = Kind::One(Loud(5));
    let _ = &kind;
}
async fn argument(mut value: Loud, first: i32) {
    value = Loud(first);
    wait().await;
    value = Loud(2);
    let _ = &value;
    let mut captured = Loud(3);
    let block = async move {
        wait().await;
        captured = Loud(4);
        wait().await;
        let _ = &captured;
    };
    block.await;
}
async fn borrowed(first: i32) {
    let mut whole = Loud(1);
    let mut pair = Pair(Loud(first), Loud(2));
    let block = async {
        wait().await;
        whole = Loud(3);
        pair.0 = Loud(4);
        let inner = &mut pair;
        wait().await;
        inner.1 = Loud(5);
        *inner = Pair(Loud(6), Loud(7));
        wait().await;
    };
    block.await;
    let closure = async |n: i32| {
        wait().await;
        whole = Loud(n);
    };
    drop(closure);
    wait().await;
}
async fn boxed(first: i32) {
    let mut value = Box::new(Pair(Loud(1), Loud(first)));
    wait().await;
    value.1 = Loud(3);
    drop(value.0);
    wait().await;
    value.0 = Loud(4);
    wait().await;
    *value = Pair(Loud(5), Loud(6));
    wait().await;
}

fn test<F: Future<Output = ()>>(name: &str, make: impl Fn(i32) -> F) {
    for first in [0, -1] {
        // Cancelled after each number of polls, and run to the end.
        for polls in 0..12 {
            let mut done = false;
            let result = catch_unwind(AssertUnwindSafe(|| {
                let mut future = pin!(make(first));
                let context = &mut Context::from_waker(Waker::noop());
                for _ in 0..polls {
                    if future.as_mut().poll(context).is_ready() {
                        done = true;
                        break;
                    }
                }
            }));
            let log = LOG.with(|log| std::mem::take(&mut *log.borrow_mut()));
            println!("{name} {first} {polls} {} {log:?}", result.is_ok());
            if done || result.is_err() && polls > 3 {
                break;
            }
        }
    }
}

fn main() {
    set_hook(Box::new(|_| {}));
    test("whole", whole);
    test("field", field);
    test("moved", moved);
    test("late", late);
    test("elements", elements);
    test("variants", variants);
    test("argument", |first| argument(Loud(1), first));
    test("boxed", boxed);
    test("borrowed", borrowed);
    let shared = Rc::new(1);
    let held = shared.clone();
    test("rc", move |_| {
        let held = held.clone();
        async move {
            let mut value = held.clone();
            wait().await;
            value = Rc::new(2);
            wait().await;
            drop(value);
        }
    });
    println!("{}", Rc::strong_count(&shared));
}
