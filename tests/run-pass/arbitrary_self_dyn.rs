#![feature(arbitrary_self_types, derive_coerce_pointee)]

use std::marker::{CoercePointee, PhantomData};
use std::ops::Deref;

#[derive(CoercePointee)]
#[repr(transparent)]
struct Ptr<'a, T: ?Sized>(*const T, PhantomData<&'a T>);

impl<T: ?Sized> Deref for Ptr<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        unsafe { &*self.0 }
    }
}

mod traits {
    pub trait Read {
        fn read(self: super::Ptr<'_, Self>) -> u32;
    }

    impl Read for u32 {
        fn read(self: super::Ptr<'_, Self>) -> u32 {
            *self
        }
    }
}

fn main() {
    let value = 42u32;
    let ptr: Ptr<'_, dyn traits::Read> = Ptr(&value, PhantomData);
    assert_eq!(ptr.read(), 42);
}
