use std::path::{Path, PathBuf};

fn main() {
    let mut path = PathBuf::with_capacity(64);
    assert!(path.as_os_str().is_empty());
    path.push("old");
    path.clear();
    assert!(path.as_os_str().is_empty());
    path.push("new");
    path.push("file");
    assert_eq!(path, Path::new("new/file"));
    println!("{}", path.display());
}
