mod hir { pub struct Prop { pub token: bool } }
mod types { pub struct Prop { pub flag: bool } }
mod check {
    mod shape {
        use super::*;
        pub(super) fn flag(prop: Prop) -> bool { prop.flag }
    }
    use crate::hir::*;
    use crate::types::Prop;
    use crate::types::*;
    pub fn run() -> bool { shape::flag(Prop { flag: true }) }
}
fn main() { assert!(check::run()); }
