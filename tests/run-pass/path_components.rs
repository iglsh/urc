use std::path::{Component, Path};
fn main() {
    let owned = std::ffi::OsString::from(".git");
    let borrowed = std::ffi::OsStr::new(".git");
    assert!(owned == borrowed);
    assert!(borrowed == owned);
    assert!(owned != std::ffi::OsStr::new(".jj"));
    for (path, expected) in [
        ("", vec![]),
        ("/", vec!["/"]),
        ("///", vec!["/"]),
        ("./a//./b/.", vec![".", "a", "b"]),
        (
            "/tmp/./build//out/../x64/",
            vec!["/", "tmp", "build", "out", "..", "x64"],
        ),
        ("a/../../b", vec!["a", "..", "..", "b"]),
    ] {
        assert_eq!(Path::new(path).has_root(), path.starts_with('/'));
        let got: Vec<_> = Path::new(path)
            .iter()
            .map(|s| s.to_str().unwrap())
            .collect();
        assert_eq!(got, expected);
    }
    let mut rest = Path::new("/tmp/copy/project/.igel/target/build/out/x64").components();
    for want in Path::new("/tmp/copy/project/.igel/target/build/out").components() {
        assert_eq!(rest.next(), Some(want));
    }
    assert_eq!(rest.as_path(), Path::new("x64"));
    assert_eq!(
        rest.next(),
        Some(Component::Normal(std::ffi::OsStr::new("x64")))
    );
    assert_eq!(rest.next(), None);
    assert_eq!(rest.as_path(), Path::new(""));
    let mut rest = Path::new("./a//./b/.").components();
    assert_eq!(rest.next(), Some(Component::CurDir));
    assert_eq!(rest.as_path(), Path::new("a//./b"));
    rest.next();
    assert_eq!(rest.as_path(), Path::new("b"));
    for path in [
        "",
        "/",
        "///",
        "./a//./b/.",
        "/tmp/./build//out/../x64/",
        "a/../../b",
    ] {
        let forward: Vec<_> = Path::new(path).components().collect();
        let mut backward: Vec<_> = Path::new(path).components().rev().collect();
        backward.reverse();
        assert_eq!(forward, backward);
    }
    let mut both = Path::new("/a/b/./c/..").components();
    assert_eq!(both.next_back(), Some(Component::ParentDir));
    assert_eq!(both.next(), Some(Component::RootDir));
    assert_eq!(both.next_back().unwrap().as_os_str(), "c");
    assert_eq!(both.next().unwrap().as_os_str(), "a");
    assert_eq!(both.as_path(), Path::new("b"));
    assert_eq!(both.next_back().unwrap().as_os_str(), "b");
    assert_eq!(both.next_back(), None);
    assert_eq!(both.next(), None);
    println!("path components ok");
}
