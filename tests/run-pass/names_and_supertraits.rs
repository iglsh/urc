// Items of a block hide what is around it, traits can have a supertrait twice, objects can lose
// their main trait, and the largest `repr(align)` counts.
use std::any::Any;
use std::fmt::Debug;

struct Wrapper<X>(X);
impl<Hidden: Debug> Wrapper<Hidden> {
    fn hides(&self) -> (i32, usize) {
        type Hidden = i32;
        let value: Hidden = 42;
        let count = 1;
        let inner = {
            fn count() -> usize {
                7
            }
            count()
        };
        (value + count, inner)
    }
}
struct Unit(usize);
impl Unit {
    #[allow(self_constructor_from_outer_item)]
    fn make() -> usize {
        const FIRST: Unit = Self(3);
        fn second() -> Unit {
            Self(4)
        }
        FIRST.0 + second().0
    }
}

trait Says<T> {
    fn says(&self) -> String {
        std::any::type_name::<T>().to_string()
    }
}
impl<T> Says<T> for () {}
trait Same {
    type Same;
}
impl<T> Same for T {
    type Same = T;
}
trait Both<T>: Says<u8> + Says<T> {
    fn both(&self) -> (String, String) {
        (Says::<u8>::says(self), Says::<T>::says(self))
    }
}
impl<T> Both<T> for () {}
trait Outer: Both<<i8 as Same>::Same> {}
impl Outer for () {}
fn twice(object: &dyn Both<i8>) -> (String, String) {
    (Says::<u8>::says(object), Says::<i8>::says(object))
}

trait Failing {
    type Error;
}
trait Named: Debug {}
impl Named for () {}
trait Shown: Failing<Error: Named> {
    fn shown(&self) -> u8 {
        5
    }
}
struct NotDebug;
impl Failing for NotDebug {
    type Error = ();
}
impl Shown for NotDebug {}

struct Bye(&'static str);
impl Drop for Bye {
    fn drop(&mut self) {
        println!("bye {}", self.0);
    }
}
fn without_principal(value: Box<dyn Any + Send>) -> Box<dyn Send> {
    value
}

#[repr(align(1), align(16))]
#[repr(align(32))]
#[repr(align(4))]
struct Aligned(#[allow(dead_code)] u8);

fn main() {
    println!("{:?} {}", Wrapper("x").hides(), Unit::make());
    let object: &dyn Outer = &();
    println!("{:?}", object.both());
    println!("{:?}", twice(object));
    let object: Box<dyn Shown<Error = ()>> = Box::new(NotDebug);
    println!("{}", object.shown());
    let value = without_principal(Box::new(Bye("now")));
    println!("{}", size_of_val(&*value));
    drop(value);
    println!("{} {}", align_of::<Aligned>(), size_of::<Aligned>());
    let pointer = std::ptr::null::<i32>();
    println!("{:?}", &raw const *pointer);
}
