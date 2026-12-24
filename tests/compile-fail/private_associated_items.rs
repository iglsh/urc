mod a {
    pub struct S;
    impl S {
        fn m(&self) {}
        fn f() {}
        const C: u8 = 1;
        pub(super) fn ok(&self) {}
        pub(crate) fn ok2() {}
    }
}
mod b {
    use super::T;
    fn g() {
        super::a::S.m();
        super::a::S::f();
        let _ = super::a::S::C;
        super::a::S.ok();
        super::a::S::ok2();
        super::a::S.t();
    }
}
trait T {
    fn t(&self) {}
}
impl T for a::S {}
fn main() {}
