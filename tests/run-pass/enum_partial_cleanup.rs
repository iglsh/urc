use std::sync::atomic::{AtomicUsize, Ordering};
static MASK: AtomicUsize = AtomicUsize::new(0);
static ORDER: AtomicUsize = AtomicUsize::new(0);
static OWN_DROPS: AtomicUsize = AtomicUsize::new(0);
struct Guard {
    id: usize,
    message: String,
}
impl Drop for Guard {
    fn drop(&mut self) {
        assert_eq!(self.message, "owned");
        let bit = 1 << self.id;
        assert_eq!(
            MASK.fetch_or(bit, Ordering::SeqCst) & bit,
            0,
            "duplicate drop"
        );
        let previous = ORDER.load(Ordering::SeqCst);
        ORDER.store(previous * 10 + self.id + 1, Ordering::SeqCst);
    }
}
fn guard(id: usize) -> Guard {
    Guard {
        id,
        message: "owned".into(),
    }
}
fn mask(expected: usize) {
    assert_eq!(MASK.load(Ordering::SeqCst), expected);
}
fn reset() {
    MASK.store(0, Ordering::SeqCst);
    ORDER.store(0, Ordering::SeqCst);
}
enum Value {
    Pair(Guard, Guard),
    Single(Guard),
    Empty,
}
#[repr(i8)]
enum Signed {
    Pair(Guard, Guard) = -7,
    Single(Guard) = 100,
    Empty = 127,
}
enum Generic<T> {
    Pair(T, T),
    Single(T),
    Empty,
}
struct Holder {
    boxed: Box<Value>,
    other: Guard,
}
enum OwnDrop {
    Pair(Guard, Guard),
}
impl Drop for OwnDrop {
    fn drop(&mut self) {
        mask(0);
        OWN_DROPS.fetch_add(1, Ordering::SeqCst);
    }
}
fn partial() {
    let value = Value::Pair(guard(0), guard(1));
    if let Value::Pair(first, _) = value {
        drop(first);
    }
    mask(1);
}
fn argument<T>(value: Generic<T>, take: bool) {
    match value {
        Generic::Pair(first, _) if take => drop(first),
        _ => (),
    }
}
fn early(value: Value) {
    if let Value::Pair(first, _) = value {
        drop(first);
        return;
    }
}
fn main() {
    reset();
    partial();
    mask(3);
    assert_eq!(ORDER.load(Ordering::SeqCst), 12);
    reset();
    early(Value::Pair(guard(0), guard(1)));
    mask(3);
    for variant in 0..3 {
        reset();
        {
            let value = match variant {
                0 => Value::Pair(guard(0), guard(1)),
                1 => Value::Single(guard(0)),
                _ => Value::Empty,
            };
            if let Value::Pair(first, _) = value {
                drop(first);
            }
        }
        mask(match variant {
            0 => 3,
            1 => 1,
            _ => 0,
        });
        reset();
        {
            let value = match variant {
                0 => Signed::Pair(guard(0), guard(1)),
                1 => Signed::Single(guard(0)),
                _ => Signed::Empty,
            };
            if let Signed::Pair(first, _) = value {
                drop(first);
            }
        }
        mask(match variant {
            0 => 3,
            1 => 1,
            _ => 0,
        });
    }
    for variant in 0..4 {
        reset();
        {
            let value = match variant {
                0 => Some(Value::Pair(guard(0), guard(1))),
                1 => Some(Value::Single(guard(0))),
                2 => Some(Value::Empty),
                _ => None,
            };
            if let Some(Value::Pair(first, _)) = value {
                drop(first);
            }
        }
        mask(match variant {
            0 => 3,
            1 => 1,
            _ => 0,
        });
    }
    reset();
    {
        let value = Some((Box::new(guard(0)), guard(1)));
        if let Some((first, _)) = value {
            drop(first);
        }
        mask(1);
    }
    mask(3);
    for variant in 0..3 {
        reset();
        {
            let holder = Holder {
                boxed: Box::new(match variant {
                    0 => Value::Pair(guard(0), guard(1)),
                    1 => Value::Single(guard(0)),
                    _ => Value::Empty,
                }),
                other: guard(2),
            };
            if let Value::Pair(first, _) = *holder.boxed {
                drop(first);
            }
            assert_eq!(holder.other.id, 2);
        }
        mask(match variant {
            0 => 7,
            1 => 5,
            _ => 4,
        });
    }
    for take in [false, true] {
        reset();
        argument(Generic::Pair(guard(0), guard(1)), take);
        mask(3);
        reset();
        argument(Generic::Single(guard(0)), take);
        mask(1);
        reset();
        argument::<Guard>(Generic::Empty, take);
        mask(0);
    }
    reset();
    {
        let mut value = Value::Pair(guard(0), guard(1));
        if let Value::Pair(first, _) = value {
            drop(first);
        }
        value = Value::Single(guard(2));
        mask(3);
        drop(value);
        mask(7);
    }
    reset();
    {
        let value = Value::Pair(guard(0), guard(1));
        let once = || {
            if let Value::Pair(first, _) = value {
                drop(first);
            }
            mask(1);
        };
        once();
        mask(3);
    }
    reset();
    {
        let value = Some(Value::Pair(guard(0), guard(1)));
        let once: Box<dyn FnOnce()> = Box::new(move || {
            if let Some(Value::Pair(first, _)) = value {
                drop(first);
            }
        });
        once();
        mask(3);
    }
    reset();
    match Value::Pair(guard(0), guard(1)) {
        Value::Pair(first, _) => drop(first),
        _ => (),
    }
    mask(3);
    reset();
    {
        let value = OwnDrop::Pair(guard(0), guard(1));
        match value {
            OwnDrop::Pair(ref first, _) => assert_eq!(first.id, 0),
        }
    }
    mask(3);
    assert_eq!(OWN_DROPS.load(Ordering::SeqCst), 1);
    // Scope exit, return cleanup and the next loop iteration may all revisit
    // the same flags. Inactive fields must stay cleared after boxed storage dies.
    for _ in 0..16 {
        reset();
        {
            let boxed = Box::new(Value::Pair(guard(0), guard(1)));
            if let Value::Pair(first, _) = *boxed {
                drop(first);
            }
        }
        mask(3);
    }
    println!("enum partial cleanup ok");
}
