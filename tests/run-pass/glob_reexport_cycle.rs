pub mod defining {
    pub struct Value;
}
pub mod reexport {
    pub use crate::Value;
}
pub use defining::*;
pub use reexport::Value;
fn main() {
    let _: reexport::Value = Value;
}
