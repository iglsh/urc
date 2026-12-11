#![feature(type_alias_impl_trait)]

mod delayed {
    pub type Action = impl FnOnce() -> u32 + Send;

    #[define_opaque(Action)]
    pub fn make(value: u32) -> Action {
        move || value + 1
    }
}

type Numbers = std::iter::Map<std::ops::Range<u32>, impl FnMut(u32) -> u32>;

#[define_opaque(Numbers)]
fn numbers() -> Numbers {
    fn double(value: u32) -> u32 {
        value * 2
    }
    (1..4).map(double)
}

type First = impl FnOnce() -> u32;
type Second = impl FnOnce() -> bool;

#[define_opaque(First, Second)]
fn pair() -> (First, Second) {
    (|| 7, || true)
}

fn invoke(action: delayed::Action) -> u32 {
    action()
}

type Reused = impl Fn() -> u32;
fn concrete() -> u32 {
    42
}
#[define_opaque(Reused)]
fn first_use() -> Reused {
    concrete
}
#[define_opaque(Reused)]
fn second_use() -> Reused {
    concrete
}

type Named = impl Fn() -> u32;
#[define_opaque(Named)]
fn mixed() -> (Named, impl Fn() -> bool) {
    (|| 11, || false)
}

type Forwarded = impl FnOnce() -> u32;
#[define_opaque(Forwarded)]
fn forwarded() -> Forwarded {
    delayed::make(41)
}

fn main() {
    assert_eq!(invoke(delayed::make(41)), 42);
    assert_eq!(numbers().sum::<u32>(), 12);
    let (first, second) = pair();
    assert_eq!(first(), 7);
    assert!(second());
    assert_eq!(first_use()(), 42);
    assert_eq!(second_use()(), 42);
    let (named, anonymous) = mixed();
    assert_eq!(named(), 11);
    assert!(!anonymous());
    assert_eq!(forwarded()(), 42);
    println!("named opaques ok");
}
