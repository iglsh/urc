mod first {
    pub trait Label {
        fn label(&self) -> u32;
    }
    impl Label for u32 {
        fn label(&self) -> u32 {
            *self
        }
    }
}
mod second {
    pub trait Label {
        fn label(&self) -> bool;
    }
    impl Label for u32 {
        fn label(&self) -> bool {
            *self != 0
        }
    }
}
mod hidden {
    pub trait Number {
        fn answer(&self) -> u32;
    }
    pub trait Truth {
        fn answer(&self) -> bool;
    }
}
fn scoped_methods() {
    {
        use first::Label;
        let _: u32 = 7_u32.label();
        let _: u32 = 8_u32.label();
    }
    {
        use second::Label;
        let _: bool = 7_u32.label();
        let _: bool = 8_u32.label();
    }
}
fn object_methods(number: &dyn hidden::Number, truth: &dyn hidden::Truth) {
    let _: u32 = number.answer();
    let _: bool = truth.answer();
    let _: u32 = number.answer();
}
fn generic_methods<T: first::Label>(value: &T) {
    let _: u32 = value.label();
    let _: u32 = value.label();
}
