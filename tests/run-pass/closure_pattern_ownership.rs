use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);
struct Guard(Vec<Box<Option<String>>>);
impl Drop for Guard {
    fn drop(&mut self) {
        assert_eq!(self.0[0].as_ref().as_ref().unwrap(), "owned");
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}
fn guard() -> Guard {
    Guard(vec![Box::new(Some(String::from("owned")))])
}
fn once(f: impl FnOnce()) {
    f();
}
fn twice(f: impl Fn()) {
    f();
    f();
}
fn twice_mut(mut f: impl FnMut()) {
    f();
    f();
}
fn count(expected: usize) {
    assert_eq!(DROPS.load(Ordering::SeqCst), expected);
}

enum Choice {
    First(Guard),
    Second(Guard),
    Empty,
}
struct Wrapped {
    value: Guard,
}

fn main() {
    let value = Some(guard());
    once(|| {
        if let Some(value) = value {
            once(move || drop(value));
        }
    });
    count(1);

    let value = Some(guard());
    once(|| match value {
        Some(value) if value.0.len() == 1 => drop(value),
        Some(value) => drop(value),
        None => (),
    });
    count(2);

    let value = (guard(), 42);
    once(|| {
        let (value, number) = value;
        assert_eq!(number, 42);
        drop(value);
    });
    count(3);

    let value = Wrapped { value: guard() };
    once(|| {
        let Wrapped { value } = value;
        drop(value);
    });
    count(4);

    let values = [guard()];
    once(|| {
        let [value] = values;
        drop(value);
    });
    count(5);

    for value in [
        Choice::First(guard()),
        Choice::Second(guard()),
        Choice::Empty,
    ] {
        once(|| match value {
            Choice::First(value) | Choice::Second(value) => drop(value),
            Choice::Empty => (),
        });
    }
    count(7);

    {
        let value = Some(guard());
        twice(|| {
            if let Some(ref value) = value {
                assert_eq!(value.0.len(), 1);
            }
        });
        twice(|| {
            if let Some(value) = &value {
                assert_eq!(value.0.len(), 1);
            }
        });
        twice(|| if let Some(_) = value {});
        twice(|| {
            let _ = value;
        });
        assert!(value.is_some());
        count(7);
    }
    count(8);

    let value = Box::new(guard());
    once(|| drop(*value));
    count(9);
    let value = Box::new((guard(), 42));
    once(|| {
        let (value, number) = *value;
        assert_eq!(number, 42);
        drop(value);
    });
    count(10);
    {
        let value = Box::new(guard());
        twice(|| {
            let ref value = *value;
            assert_eq!(value.0.len(), 1);
        });
        assert_eq!(value.0.len(), 1);
    }
    count(11);
    let value = Box::new(42);
    twice(|| {
        let value = *value;
        assert_eq!(value, 42);
    });
    assert_eq!(*value, 42);

    let mut value = Some(10);
    twice_mut(|| {
        if let Some(ref mut value) = value {
            *value += 1;
        }
    });
    assert_eq!(value, Some(12));
    let value = Some(42);
    twice(|| {
        if let Some(value) = value {
            assert_eq!(value, 42);
        }
    });
    assert_eq!(value, Some(42));
    println!("closure pattern ownership ok");
}
