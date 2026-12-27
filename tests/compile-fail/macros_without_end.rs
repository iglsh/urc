//! Macros that call themselves.
macro_rules! m {
    () => {
        m!(); //~ ERROR
    };
}
m!();
fn main() {}
