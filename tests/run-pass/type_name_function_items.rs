fn name<T>(_: T) -> &'static str {
    std::any::type_name::<T>()
}
struct S<T>(T);
impl<T> S<T> {
    fn method<U>() {}
}
trait Tr<T> {
    fn method<U>() {}
}
impl<T> Tr<T> for S<T> {}
fn main() {
    println!("{}", name(S::<u8>::method::<u16>));
    println!("{}", name(<S<u8> as Tr<u8>>::method::<u16>));
    let foo = || {};
    println!("{}", name(Some(foo)));
}
