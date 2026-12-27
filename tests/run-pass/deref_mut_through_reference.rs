//! Writing through a mutable reference that an overloaded operator leads to takes the
//! mutable operator.

use std::ops::{Deref, DerefMut, Index, IndexMut};

struct Loud<T>(T);

impl<T> Deref for Loud<T> {
    type Target = T;
    fn deref(&self) -> &T {
        println!("deref");
        &self.0
    }
}

impl<T> DerefMut for Loud<T> {
    fn deref_mut(&mut self) -> &mut T {
        println!("deref_mut");
        &mut self.0
    }
}

impl<T> Index<u8> for Loud<T> {
    type Output = T;
    fn index(&self, _: u8) -> &T {
        println!("index");
        &self.0
    }
}

impl<T> IndexMut<u8> for Loud<T> {
    fn index_mut(&mut self, _: u8) -> &mut T {
        println!("index_mut");
        &mut self.0
    }
}

fn main() {
    let (mut a, mut b) = (1, String::from("b"));
    let mut x = Loud(&mut a);
    **x = 2;
    **x += 1;
    let copy = **x;
    *x[0] = copy + 1;
    println!("{}", *x[0]);
    let mut y = Loud(&mut b);
    (**y).push('c');
    let inner: &mut String = &mut **y;
    inner.push('d');
    println!("{}", y.len());
    println!("{a} {b}");
}
