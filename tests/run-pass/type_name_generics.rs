use std::any::type_name;
struct A<'a>(&'a u8);
struct B<'a, 'b, T>(&'a T, &'b T);
trait Tr<'a, T> {
    type X;
}
struct C<const N: usize, T>(T);
struct D<'a, const N: usize>(&'a u8);
mod m {
    pub enum E<'x> {
        V(&'x u8),
    }
}
fn main() {
    println!("{}", type_name::<A>());
    println!("{}", type_name::<B<u8>>());
    println!("{}", type_name::<dyn Tr<'static, u8, X = i32>>());
    println!("{}", type_name::<C<3, &str>>());
    println!("{}", type_name::<D<3>>());
    println!("{}", type_name::<Option<m::E>>());
    println!("{}", type_name::<fn(&u8, A) -> m::E<'static>>());
    println!("{}", type_name::<std::slice::Iter<u8>>());
    println!("{}", type_name::<dyn for<'a> Fn(&'a u8) -> &'a u8>());
    println!("{}", type_name::<std::borrow::Cow<str>>());
    println!("{}", type_name::<Box<dyn Fn(A) + Send + 'static>>());
    println!("{}", type_name::<[A; 2]>());
    println!("{}", type_name::<(A,)>());
    println!("{}", type_name::<*const dyn std::fmt::Debug>());
    println!("{}", type_name::<dyn Iterator<Item = A> + Send>());
}
