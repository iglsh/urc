#![feature(derive_coerce_pointee)]
use std::marker::{CoercePointee, PhantomData};
use std::ptr::NonNull;

#[derive(CoercePointee)]
#[repr(transparent)]
struct Pointer<T: ?Sized>(NonNull<T>, PhantomData<*mut T>);

#[derive(CoercePointee)]
#[repr(transparent)]
struct Borrowed<'a, T: ?Sized>(Pointer<T>, PhantomData<&'a T>);

trait Read {
    fn read(&self) -> u32;
}

impl Read for u32 {
    fn read(&self) -> u32 {
        *self
    }
}

fn main() {
    let v = [1u32, 2, 3];
    let pointer = Borrowed(Pointer(NonNull::from(&v), PhantomData), PhantomData);
    let slice: Borrowed<'_, [u32]> = pointer;
    assert_eq!(unsafe { slice.0.0.as_ref() }, &[1, 2, 3]);
    let scalar = 42u32;
    let pointer = Pointer(NonNull::from(&scalar), PhantomData);
    let erased: Pointer<dyn Read> = pointer;
    assert_eq!(unsafe { erased.0.as_ref() }.read(), 42);
    println!("coercion passed");
}
