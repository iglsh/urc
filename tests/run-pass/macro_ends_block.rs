// A macro call that ends a block is its value, also with a `;` in the macro.
#![allow(warnings, semicolon_in_expressions_from_macros)]
mod semi {
    macro_rules! inner {
        ($e:expr) => {
            inner!($e,);
        };
        ($e:expr,) => {
            $e
        };
    }
    macro_rules! outer {
        ($e:expr) => {{
            let v = $e;
            inner!(v)
        }};
    }
    pub fn main() {
        let x = outer!(5);
        println!("{:?}", x);
        let y = { inner!(6) };
        println!("{:?}", y);
    }
}
mod semi2 {
    macro_rules! one {
        ($e:expr) => {
            $e;
        };
    }
    fn f() -> i32 {
        one!(7)
    }
    pub fn main() {
        let a = one!(1);
        let b = { one!(2) };
        let c = (|| one!(3))();
        println!("{:?} {:?} {:?} {:?}", a, b, c, f());
    }
}
mod semi6 {
    macro_rules! trace { ($($a:tt)+) => { #[cfg(any())] { nothing::trace!($($a)+); } } }
    macro_rules! on {
        ($e:expr) => {
            #[cfg(all())]
            {
                $e
            }
        };
    }
    fn f(x: Option<i32>) {
        match x {
            Some(_) => {
                trace!("a")
            }
            None => {
                println!("none");
                trace!("b")
            }
        }
    }
    fn g() -> i32 {
        on!(4)
    }
    pub fn main() {
        f(None);
        f(Some(1));
        println!("{}", g());
    }
}
fn main() {
    semi::main();
    semi2::main();
    semi6::main();
}
