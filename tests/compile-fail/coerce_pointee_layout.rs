#![feature(derive_coerce_pointee)]

use std::marker::CoercePointee;

#[derive(CoercePointee)]
struct NotTransparent<T: ?Sized>(*const T);

#[derive(CoercePointee)]
#[repr(transparent)]
struct TwoPointers<T: ?Sized>(*const T, *const T);

fn main() {}
