use std::collections::HashMap;

#[derive(PartialEq, Eq, Hash)]
struct Key(u8);

struct ByStr;
impl std::ops::Index<&str> for ByStr {
    type Output = u8;
    fn index(&self, index: &str) -> &u8 {
        assert_eq!(index, "key");
        &7
    }
}

fn main() {
    let owned = "key".to_string();
    let mut map = HashMap::new();
    map.insert(Key(1), 42);
    assert_eq!(map[&&Key(1)], 42);
    assert_eq!(ByStr[&owned], 7);
    let mut borrowed = owned.as_str();
    assert_eq!(ByStr[&mut borrowed], 7);
}
