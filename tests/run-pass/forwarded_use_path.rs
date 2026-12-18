macro_rules! reexport {
    ($module:path) => {
        use $module::{Add, Sub};
    };
}
reexport!(std::ops);

fn main() {
    println!("{}", 3i32.add(4).sub(2));
}
