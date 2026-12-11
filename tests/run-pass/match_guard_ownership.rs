use std::sync::atomic::{AtomicUsize, Ordering};
static DROPS: AtomicUsize = AtomicUsize::new(0);
struct Guard(String);
impl Drop for Guard {
    fn drop(&mut self) {
        assert_eq!(self.0, "owned");
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}
fn guard() -> Guard {
    Guard(String::from("owned"))
}
fn count(expected: usize) {
    assert_eq!(DROPS.load(Ordering::SeqCst), expected);
}
enum Value {
    First(Guard),
    Second(Guard),
    Empty,
}
fn main() {
    for accept in [false, true] {
        let before = DROPS.load(Ordering::SeqCst);
        let value = Some(guard());
        match value {
            Some(value)
                if {
                    count(before);
                    assert_eq!(value.0, "owned");
                    accept
                } =>
            {
                drop(value)
            }
            Some(value) => {
                count(before);
                assert_eq!(value.0, "owned");
                drop(value);
            }
            None => unreachable!(),
        }
        count(before + 1);
    }
    count(2);
    // The guard can borrow the binding, and a failed guard leaves ownership
    // with a wildcard arm's original scrutinee until the enclosing scope ends.
    {
        let value = Some(guard());
        match value {
            Some(value) if value.0.is_empty() => drop(value),
            _ => count(2),
        }
        count(2);
    }
    count(3);
    for value in [Value::First(guard()), Value::Second(guard()), Value::Empty] {
        match value {
            Value::First(value) | Value::Second(value) if value.0.is_empty() => drop(value),
            Value::First(value) | Value::Second(value) => drop(value),
            Value::Empty => (),
        }
    }
    count(5);
    let mut value = Some(10);
    match value {
        Some(ref mut number) if *number == 0 => *number = 20,
        Some(ref mut number) => *number += 1,
        None => (),
    }
    assert_eq!(value, Some(11));
    let value = Some(String::from("borrowed"));
    match &value {
        Some(text) if text.is_empty() => unreachable!(),
        Some(text) => assert_eq!(text, "borrowed"),
        None => (),
    }
    assert_eq!(value.as_deref(), Some("borrowed"));
    // A failed alternative and a failing guard must preserve the vector that
    // the next arm moves into a consumer (the normalizer's original shape).
    let value: Result<(usize, Vec<Guard>), ()> = Ok((42, vec![guard(), guard()]));
    match value {
        Ok((number, values)) if number == 0 => drop(values),
        Ok((number, values)) => {
            assert_eq!(number, 42);
            count(5);
            drop(values);
        }
        Err(()) => (),
    }
    count(7);
    println!("match guard ownership ok");
}
