#![allow(deprecated)]

use std::ascii::AsciiExt;

fn main() {
    assert_eq!(AsciiExt::to_ascii_uppercase(&b'a'), b'A');
    assert_eq!(AsciiExt::to_ascii_lowercase(&'Ü'), 'Ü');
    assert_eq!(AsciiExt::to_ascii_uppercase("aé"), "Aé");
    let mut bytes = *b"ABC\xFF";
    AsciiExt::make_ascii_lowercase(bytes.as_mut_slice());
    assert_eq!(&bytes, b"abc\xFF");
    assert!(!AsciiExt::is_ascii(bytes.as_slice()));
    assert!(AsciiExt::eq_ignore_ascii_case("MiMe", "mime"));

    let mut map = std::collections::hash_map::HashMap::with_capacity_and_hasher(
        4,
        std::collections::hash_map::RandomState::new(),
    );
    map.insert("key", 42);
    assert_eq!(map.get("key"), Some(&42));

    let set = std::collections::HashSet::<_>::from_iter([1, 2]);
    let mut iter: std::collections::hash_set::Iter<'_, i32> = set.iter();
    assert_eq!(iter.len(), 2);
    let mut cloned = iter.clone();
    assert_eq!(iter.next(), cloned.next());
    assert_eq!(iter.len(), 1);
    let other = std::collections::HashSet::<_>::from_iter([2, 3]);
    let mut difference: std::collections::hash_set::Difference<'_, i32, _> =
        set.difference(&other);
    assert_eq!(difference.clone().next(), Some(&1));
    assert_eq!(difference.next(), Some(&1));
    assert_eq!(difference.next(), None);
    let mut intersection: std::collections::hash_set::Intersection<'_, i32, _> =
        set.intersection(&other);
    assert_eq!(intersection.clone().next(), Some(&2));
    assert_eq!(intersection.next(), Some(&2));
    assert_eq!(intersection.next(), None);
    struct Key(u32, u32);
    impl PartialEq for Key {
        fn eq(&self, other: &Self) -> bool {
            self.0 == other.0
        }
    }
    impl Eq for Key {}
    impl std::hash::Hash for Key {
        fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
            std::hash::Hash::hash(&self.0, state);
        }
    }
    let mut keys = std::collections::HashSet::<Key>::new();
    assert!(keys.replace(Key(1, 23)).is_none());
    assert_eq!(keys.replace(Key(1, 42)).unwrap().1, 23);
    assert_eq!(keys.len(), 1);
    assert_eq!(keys.get(&Key(1, 0)).unwrap().1, 42);
    let parsed = "value".parse::<std::ffi::OsString>().unwrap();
    assert_eq!(parsed, "value");
    assert_eq!(std::ffi::OsStr::new("ÄBC").to_ascii_lowercase(), "Äbc");
    assert_eq!(std::ffi::OsString::from("äbc").to_ascii_uppercase(), "äBC");

    let name = "URC_TEST_LEGACY_STD_APIS";
    unsafe {
        std::env::set_var(name, "present");
        assert_eq!(std::env::var(name).unwrap(), "present");
        std::env::remove_var(name);
        std::env::remove_var(name);
    }
    assert!(std::env::var_os(name).is_none());
    #[cfg(unix)]
    {
        let err = std::env::join_paths(["has:a:separator"]).unwrap_err();
        let err: &dyn std::error::Error = &err;
        assert!(!err.to_string().is_empty());
    }
}
