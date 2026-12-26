// A projection that is known no further is no other type.
#![allow(warnings)]
mod asmut {
    trait Size {
        type Arr<T>: AsMut<[T]>;
    }
    struct S2;
    impl Size for S2 {
        type Arr<T> = [T; 2];
    }
    struct Array<T, U: Size>(U::Arr<T>);
    impl<T, U: Size> AsMut<[T]> for Array<T, U> {
        fn as_mut(&mut self) -> &mut [T] {
            self.0.as_mut()
        }
    }
    impl<T, U, const N: usize> AsMut<[T; N]> for Array<T, U>
    where
        U: Size<Arr<T> = [T; N]>,
    {
        fn as_mut(&mut self) -> &mut [T; N] {
            &mut self.0
        }
    }
    impl<T, U: Size> Array<T, U> {
        fn iter_mut(&mut self) -> std::slice::IterMut<'_, T> {
            self.as_mut().iter_mut()
        }
    }
    pub fn main() {
        let mut a: Array<u8, S2> = Array([1, 2]);
        for x in a.iter_mut() {
            *x += 1;
        }
        println!("{:?}", a.0);
    }
}
mod asmut4 {
    trait Size {
        type Arr: AsMut<[u8]>;
    }
    struct Array<U: Size>(U::Arr);
    trait Get<T: ?Sized> {
        fn get(&mut self) -> &mut T;
    }
    impl<U: Size> Get<[u8]> for Array<U> {
        fn get(&mut self) -> &mut [u8] {
            self.0.as_mut()
        }
    }
    impl<U> Get<[u8; 3]> for Array<U>
    where
        U: Size<Arr = u32>,
    {
        fn get(&mut self) -> &mut [u8; 3] {
            panic!()
        }
    }
    fn f<U: Size>(a: &mut Array<U>) -> usize {
        a.get().len()
    }
    struct S2;
    impl Size for S2 {
        type Arr = [u8; 2];
    }
    pub fn main() {
        println!("{}", f(&mut Array::<S2>([1, 2])));
    }
}
mod rigid {
    trait Size {
        type Arr;
        type Other;
    }
    trait Get<T: ?Sized> {
        fn get(&self) -> &'static str;
    }
    struct A<U: Size>(U);
    impl<U: Size> Get<u8> for A<U> {
        fn get(&self) -> &'static str {
            "u8"
        }
    }
    impl<U: Size<Arr = <U as Size>::Other>> Get<u16> for A<U> {
        fn get(&self) -> &'static str {
            "u16"
        }
    }
    fn f<U: Size>(a: &A<U>) -> &'static str {
        a.get()
    }
    struct S;
    impl Size for S {
        type Arr = u8;
        type Other = u32;
    }
    pub fn main() {
        println!("{}", f(&A(S)));
    }
}
fn main() {
    asmut::main();
    asmut4::main();
    rigid::main();
}
