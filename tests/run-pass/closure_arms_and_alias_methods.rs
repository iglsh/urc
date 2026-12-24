#![feature(trait_alias)]
//! Match arms that are different closures, and methods of traits that are only in scope
//! through a trait alias.

use shapes::Both;

mod shapes {
    pub trait Named {
        fn name(&self) -> String;
    }
    pub trait Area: Named {
        fn area(&self) -> u32;
    }
    impl<T: Into<u32> + Copy> Named for T {
        fn name(&self) -> String {
            format!("square of {}", (*self).into())
        }
    }
    impl<T: Into<u32> + Copy> Area for T {
        fn area(&self) -> u32 {
            let side: u32 = (*self).into();
            side * side
        }
    }
    pub trait Both = Area + Named;
    pub trait Family {
        type Shape: Both;
        fn shape(&self) -> Self::Shape;
    }
    impl Family for u8 {
        type Shape = u16;
        fn shape(&self) -> u16 {
            *self as u16 + 1
        }
    }
    pub fn hidden() -> impl Area {
        9u8
    }
}

fn describe<F: shapes::Family>(family: &F) -> String {
    let shape = family.shape();
    format!("{} {}", shape.name(), shape.area())
}

fn plain(name: String, _: bool) -> String {
    format!("plain {name}")
}

fn pick(kind: u32) -> fn(String, bool) -> String {
    let chosen = match kind {
        0 => |name: String, _: bool| format!("_{name}"),
        1 => {
            |name: String, upper: bool| match upper {
                true => name.to_uppercase(),
                false => name,
            }
        }
        2 => plain,
        _ => |name: String, _: bool| name,
    };
    chosen
}

fn main() {
    for kind in 0..4 {
        println!("{}", pick(kind)("name".to_string(), true));
    }
    let f = if std::env::args().count() > 5 { |x: u32| x } else { |x: u32| x + 1 };
    println!("{}", f(1));
    println!("{} {}", describe(&3u8), shapes::hidden().area());
}
