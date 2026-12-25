extern crate proc_macro;
use std::mem::size_of;
use proc_macro::*;
fn main() {
    println!("{} {} {} {} {} {} {}", size_of::<Span>(), size_of::<Option<Span>>(), size_of::<Group>(), size_of::<Ident>(), size_of::<Punct>(), size_of::<Literal>(), size_of::<TokenStream>());
    println!("{}", is_available());
    println!("{:?}", TokenStream::new().is_empty());
}
