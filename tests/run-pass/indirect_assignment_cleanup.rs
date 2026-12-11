use std::mem::{self, ManuallyDrop, MaybeUninit};
use std::sync::atomic::{AtomicUsize, Ordering};
static MASK: AtomicUsize = AtomicUsize::new(0);
static ORDER: AtomicUsize = AtomicUsize::new(0);
fn record(id: usize) {
    let bit = 1 << id;
    assert_eq!(
        MASK.fetch_or(bit, Ordering::SeqCst) & bit,
        0,
        "duplicate destruction"
    );
    ORDER.store(ORDER.load(Ordering::SeqCst) * 10 + id + 1, Ordering::SeqCst);
}
struct Guard {
    id: usize,
    text: String,
}
impl Drop for Guard {
    fn drop(&mut self) {
        assert_eq!(self.text, "alive");
        record(self.id);
    }
}
fn guard(id: usize) -> Guard {
    Guard {
        id,
        text: "alive".into(),
    }
}
fn reset() {
    MASK.store(0, Ordering::SeqCst);
    ORDER.store(0, Ordering::SeqCst);
}
fn mask(value: usize) {
    assert_eq!(MASK.load(Ordering::SeqCst), value);
}
fn replace<T>(slot: &mut T, value: T) {
    *slot = value;
}
fn from_old(old: &Guard) -> Guard {
    mask(0);
    assert_eq!(old.id, 0);
    assert_eq!(old.text, "alive");
    guard(1)
}
fn replace_from_old(slot: &mut Guard) {
    *slot = from_old(slot);
}
struct ConstantGuard(usize);
impl Drop for ConstantGuard {
    fn drop(&mut self) {
        record(self.0);
    }
}
const CONSTANT: ConstantGuard = ConstantGuard(1);
fn replace_constant(slot: &mut ConstantGuard) {
    *slot = CONSTANT;
}
enum Value {
    Pair(Guard, Guard),
    Single(Guard),
    Empty,
}
struct Pinned {
    id: usize,
    address: usize,
    _pin: std::marker::PhantomPinned,
}
impl Drop for Pinned {
    fn drop(&mut self) {
        assert_eq!(self as *const Self as usize, self.address);
        record(self.id);
    }
}
fn main() {
    reset();
    {
        let mut value = guard(0);
        replace(&mut value, guard(1));
        mask(1);
        assert_eq!(value.id, 1);
    }
    mask(3);
    assert_eq!(ORDER.load(Ordering::SeqCst), 12);
    reset();
    {
        let mut value = guard(0);
        replace_from_old(&mut value);
        mask(1);
    }
    mask(3);
    reset();
    {
        let mut value = ConstantGuard(0);
        replace_constant(&mut value);
        mask(1);
    }
    mask(3);
    reset();
    {
        let mut boxed = Box::new(guard(0));
        *boxed = guard(1);
        mask(1);
    }
    mask(3);
    reset();
    {
        let mut boxed = Box::new(guard(0));
        let old = *boxed;
        *boxed = guard(1);
        mask(0);
        drop(old);
        mask(1);
        let old = *boxed;
        *boxed = guard(2);
        mask(1);
        drop(old);
        mask(3);
    }
    mask(7);
    reset();
    {
        let mut boxed = Box::new((guard(0), guard(1)));
        let first = boxed.0;
        boxed.0 = guard(2);
        mask(0);
        drop(first);
        mask(1);
    }
    mask(7);
    assert_eq!(ORDER.load(Ordering::SeqCst), 132);
    reset();
    {
        let mut boxed = Box::new(Value::Pair(guard(0), guard(1)));
        if let Value::Pair(first, _) = *boxed {
            drop(first);
        }
        mask(1);
        *boxed = Value::Single(guard(2));
        mask(3);
    }
    mask(7);
    reset();
    {
        let mut boxed = Box::new(Box::new(guard(0)));
        let first = **boxed;
        **boxed = guard(1);
        mask(0);
        drop(first);
        mask(1);
        *boxed = Box::new(guard(2));
        mask(3);
    }
    mask(7);
    reset();
    {
        let pointer = Box::into_raw(Box::new(guard(0)));
        unsafe {
            *pointer = guard(1);
        }
        mask(1);
        unsafe {
            drop(Box::from_raw(pointer));
        }
    }
    mask(3);
    reset();
    {
        let pointer = Box::into_raw(Box::new(guard(0)));
        let old = unsafe { std::ptr::read(pointer) };
        unsafe {
            std::ptr::write(pointer, guard(1));
        }
        mask(0);
        drop(old);
        mask(1);
        unsafe {
            drop(Box::from_raw(pointer));
        }
    }
    mask(3);
    reset();
    {
        let mut value = MaybeUninit::<Guard>::uninit();
        value.write(guard(0));
        mask(0);
        let value = unsafe { value.assume_init() };
        assert_eq!(value.id, 0);
        drop(value);
    }
    mask(1);
    reset();
    {
        let mut a = guard(0);
        let mut b = guard(1);
        let old = mem::replace(&mut a, guard(2));
        mask(0);
        mem::swap(&mut a, &mut b);
        mask(0);
        drop(old);
        mask(1);
        drop(a);
        mask(3);
        drop(b);
        mask(7);
    }
    reset();
    {
        let mut value = ManuallyDrop::new(guard(0));
        *value = guard(1);
        mask(1);
        unsafe {
            ManuallyDrop::drop(&mut value);
        }
        mask(3);
    }
    mask(3);
    reset();
    {
        let mut values = [guard(0), guard(1)];
        replace(&mut values[0], guard(2));
        mask(1);
    }
    mask(7);
    reset();
    {
        let mut value = Value::Pair(guard(0), guard(1));
        if let Value::Pair(first, ref mut second) = value {
            drop(first);
            *second = guard(2);
            mask(3);
        }
    }
    mask(7);
    reset();
    {
        let mut value = ConstantGuard(0);
        let mut change = || {
            value = CONSTANT;
        };
        change();
        mask(1);
    }
    mask(3);
    reset();
    {
        let mut boxed = Box::new(guard(0));
        let once = move || {
            let old = *boxed;
            *boxed = guard(1);
            mask(0);
            drop(old);
            boxed
        };
        let result = once();
        mask(1);
        drop(result);
        mask(3);
    }
    reset();
    {
        let mut pinned = Box::pin(Pinned {
            id: 0,
            address: 0,
            _pin: std::marker::PhantomPinned,
        });
        let address = &*pinned as *const Pinned as usize;
        unsafe {
            pinned.as_mut().get_unchecked_mut().address = address;
        }
        pinned.as_mut().set(Pinned {
            id: 1,
            address,
            _pin: std::marker::PhantomPinned,
        });
        mask(1);
    }
    mask(3);
    println!("indirect assignment cleanup ok");
}
