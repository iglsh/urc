#![feature(type_alias_impl_trait)]
struct Forest<T> {
    value: T,
    ids: Ids,
}
use helper::Ids;
mod helper {
    use super::*;
    pub(super) type Ids = impl Iterator<Item = u32>;
    fn add_three(id: u32) -> u32 {
        id + 3
    }
    impl<T> Forest<T> {
        #[define_opaque(Ids)]
        pub fn new(value: T) -> Self {
            Self {
                value,
                ids: (0..).map(add_three),
            }
        }
    }
}
fn main() {
    let mut forest = Forest::new(47);
    assert_eq!(forest.value, 47);
    assert_eq!(forest.ids.next(), Some(3));
    println!("opaque field initialized");
}
