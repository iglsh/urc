mod unimported {
    pub trait Run {
        fn run(&self) -> u8;
    }

    impl Run for super::Component {
        fn run(&self) -> u8 {
            1
        }
    }
}

struct Component;
trait Run {
    fn run(&self) -> u8;
}
impl Run for Component {
    fn run(&self) -> u8 {
        2
    }
}

fn calls<T: unimported::Run>(value: T) -> (u8, u8) {
    (value.run(), Component.run())
}

fn main() {
    assert_eq!(calls(Component), (1, 2));
}
