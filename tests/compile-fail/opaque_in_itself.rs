//! A type that is hidden in itself.
fn foo() -> impl Fn() { //~ E0720
    wrap(wrap(foo()))
}
fn wrap(f: impl Fn()) -> impl Fn() {
    move || f()
}
fn main() {
    foo()()
}
