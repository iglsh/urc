// `impl Trait` in the bounds of a declared parameter is a parameter too.
#![allow(warnings)]
mod impl3 {
    fn f<I: Iterator<Item = impl AsRef<[u8]>>>(i: I) -> usize {
        i.fold(0, |n, b| n + b.as_ref().len())
    }
    pub fn main() {
        let r: Option<&[u8]> = Some(b"abc");
        println!("{}", f(r.into_iter()));
        println!("{}", f(std::iter::once("xy")));
    }
}
mod impl5 {
    fn f<I: Iterator<Item = impl AsRef<[u8]>>>(mut i: I) -> usize {
        let x = i.next().unwrap();
        x.as_ref().len()
    }
    pub fn main() {
        println!("{}", f(std::iter::once("xy")));
    }
}
mod impl8 {
    struct S<T>(T);
    impl<T: Copy + Into<u64>> S<T> {
        fn m<'a, const N: usize, I: Iterator<Item = impl Into<u64>>>(
            &self,
            a: [u8; N],
            i: I,
            z: impl Fn(u64) -> u64,
        ) -> u64 {
            z(self.0.into() + N as u64 + i.map(|x| x.into()).sum::<u64>() + a[0] as u64)
        }
    }
    pub fn main() {
        println!(
            "{}",
            S(5u32).m([1, 2], vec![1u8, 2].into_iter(), |x| x * 10)
        );
    }
}
fn main() {
    impl3::main();
    impl5::main();
    impl8::main();
}
