#[macro_export]
macro_rules! callback {
    () => {
        fn example() -> u32 {
            42
        }
    };
}

macro_rules! invoke {
    ($path:path) => {
        $path! {}
    };
}

macro_rules! forward {
    () => {
        invoke!($crate::callback);
    };
}
forward!();

fn main() {
    println!("{}", example());
}
