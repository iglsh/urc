mod shapes {
    pub trait Named {
        fn name(&self) -> u32;
    }
    impl Named for u8 {
        fn name(&self) -> u32 {
            1
        }
    }
    pub trait Family {
        type Shape: Named;
        fn shape(&self) -> Self::Shape;
    }
    pub fn hidden() -> impl Named {
        9u8
    }
}

fn assoc<F: shapes::Family>(family: &F) -> u32 {
    family.shape().name()
}

fn main() {
    shapes::hidden().name();
}
