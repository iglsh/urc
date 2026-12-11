#![feature(decl_macro)]
mod origin {
    pub trait Base {
        fn value() -> u32;
    }
    impl Base for u8 {
        fn value() -> u32 {
            42
        }
    }
    pub macro qualified($name:ident) {
        pub fn $name() -> u32 {
            <u8 as Base>::value()
        }
    }
    const SECRET: u32 = 7;
    pub macro access($name:ident) {
        pub fn $name() -> u32 {
            SECRET
        }
    }
    pub macro weak($name:ident,$n:expr) {
        static DLSYM: u32 = $n;
        pub fn $name() -> u32 {
            DLSYM
        }
    }
    pub macro option($name:ident) {
        use core::option::Option as Hidden;
        pub fn $name() -> Hidden<u32> {
            Hidden::Some(42)
        }
    }
    pub macro export($name:ident) {
        mod hidden {
            pub fn value() -> u32 {
                3
            }
        }
        pub use hidden::value as $name;
    }
}
mod consumer {
    const SECRET: bool = false;
    use crate::origin::{access, export, option, qualified, weak};
    qualified!(associated);
    access!(from_definition);
    weak!(first, 17);
    weak!(second, 25);
    option!(a);
    option!(b);
    export!(one);
    export!(two);
    pub fn check() {
        assert_eq!(associated(), 42);
        assert!(!SECRET);
        assert_eq!(from_definition(), 7);
        assert_eq!(first() + second(), 42);
        assert_eq!(a(), b());
        assert_eq!(one() + two(), 6);
    }
}
fn local_items() {
    trait Number {
        fn number() -> u32;
    }
    macro implement($ty:ty,$value:expr) {
        impl Number for $ty {
            fn number() -> u32 {
                $value
            }
        }
    }
    implement!(u8, 17);
    implement!(u16, 25);
    assert_eq!(<u8 as Number>::number() + <u16 as Number>::number(), 42);
}
fn main() {
    local_items();
    consumer::check();
    println!("opaque hygiene ok");
}
