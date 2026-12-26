//! Compiler images may only change how long a compilation takes.
#![cfg(target_os = "macos")]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const PROGRAM: &str = r#"
    use std::collections::HashMap;
    use std::fmt::Write;
    #[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
    enum Token { Word(String), Number(i64) }
    trait Describe { fn describe(&self) -> String; }
    impl Describe for Token {
        fn describe(&self) -> String { format!("{self:?}") }
    }
    impl Drop for Token { fn drop(&mut self) {} }
    fn tokens(text: &str) -> Vec<Token> {
        let word = |word: &str| match word.parse() {
            Ok(number) => Token::Number(number),
            Err(_) => Token::Word(word.to_owned()),
        };
        text.split_whitespace().map(word).collect()
    }
    fn main() {
        let mut counts: HashMap<Token, usize> = HashMap::new();
        for token in tokens("one 2 three 2 one 2") { *counts.entry(token).or_default() += 1; }
        let mut counts: Vec<_> = counts.into_iter().collect();
        counts.sort();
        let mut out = String::new();
        for (token, count) in &counts {
            let token: &dyn Describe = token;
            write!(out, "{}={count} ", token.describe()).unwrap();
        }
        println!("{out}");
        let sum = std::thread::spawn(|| (1..=10u64).map(|n| n * n).sum::<u64>());
        println!("{} {:?}", sum.join().unwrap(), 0.1 + 0.2);
        println!("{}", USED());
    }
    #[test]
    fn counts() { assert_eq!(tokens("a 1").len(), 2); }
"#;

const PLAIN: &str = "#[allow(non_snake_case)] fn USED() -> bool { cfg!(debug_assertions) }";

const ALLOCATOR: &str = r#"
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::sync::atomic::{AtomicUsize, Ordering};
    struct Counting(AtomicUsize);
    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            self.0.fetch_add(1, Ordering::Relaxed);
            unsafe { System.alloc(layout) }
        }
        unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
            unsafe { System.dealloc(block, layout) }
        }
    }
    #[global_allocator]
    static GLOBAL: Counting = Counting(AtomicUsize::new(0));
    #[allow(non_snake_case)] fn USED() -> bool { GLOBAL.0.load(Ordering::Relaxed) > 10 }
"#;

struct Place(PathBuf);

impl Place {
    fn compile(&self, mode: &str, source: &Path, output: &str, args: &[&str]) -> Output {
        let mut path = self.0.join("tools:").into_os_string();
        path.push(std::env::var_os("PATH").unwrap());
        Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .env("URC_CACHE_DIR", self.0.join("cache"))
            .env("URC_IMAGE", mode)
            .env("PATH", path)
            .env_remove("URC_BASE")
            .args(["--edition=2021", "-o"])
            .arg(self.0.join(output))
            .args(args)
            .arg(source)
            .output()
            .unwrap()
    }

    fn run(&self, program: &str) -> (Option<i32>, String) {
        let output = Command::new(self.0.join(program)).output().unwrap();
        let text = String::from_utf8(output.stdout).unwrap();
        // How long tests took.
        let text = text.lines().map(|line| line.split("; finished in").next());
        let text = text.map(Option::unwrap).collect::<Vec<_>>().join("\n");
        (output.status.code(), text)
    }

    fn images(&self) -> Vec<PathBuf> {
        let files = std::fs::read_dir(self.0.join("cache/images"));
        let files = files
            .into_iter()
            .flatten()
            .flatten()
            .map(|file| file.path());
        let mut files: Vec<_> = files.collect();
        files.sort();
        files
    }
}

fn check(output: &Output) {
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{errors}");
}

#[test]
fn programs_are_the_same_with_an_image() {
    let root = std::env::temp_dir().join(format!("urc-images-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let place = Place(root);
    let plain = place.0.join("plain.rs");
    std::fs::write(&plain, format!("{PROGRAM}{PLAIN}")).unwrap();
    let allocator = place.0.join("allocator.rs");
    std::fs::write(&allocator, format!("{PROGRAM}{ALLOCATOR}")).unwrap();
    let cases: [(&Path, &[&str]); 4] = [
        (&plain, &[]),
        (&allocator, &[]),
        (&plain, &["--test"]),
        (&plain, &["-C", "opt-level=3", "-C", "debug-assertions=on"]),
    ];
    let compare = |source: &Path, args: &[&str]| {
        check(&place.compile("0", source, "without", args));
        check(&place.compile("wait", source, "with", args));
        let expected = place.run("without");
        assert_eq!(expected.0, Some(0));
        assert_eq!(expected, place.run("with"), "{args:?}");
    };
    for (source, args) in cases {
        compare(source, args);
    }
    let images = place.images();
    assert_eq!(images.len(), 1, "one for all of them: {images:?}");
    assert!(
        place
            .run("without")
            .1
            .contains("385 0.30000000000000004\ntrue")
    );

    // Errors in a program don't depend on it either.
    let wrong = place.0.join("wrong.rs");
    std::fs::write(&wrong, "fn main() { let x: u32 = \"text\"; missing(); }").unwrap();
    let errors = ["0", "wait"].map(|mode| {
        let output = place.compile(mode, &wrong, "wrong", &[]);
        assert!(!output.status.success());
        String::from_utf8(output.stderr).unwrap()
    });
    assert!(errors[0].contains("E0425"), "{}", errors[0]);
    assert_eq!(errors[0], errors[1]);

    // One that's damaged is as good as none.
    let image = std::fs::OpenOptions::new()
        .write(true)
        .open(&images[0])
        .unwrap();
    image.set_len(1 << 20).unwrap();
    compare(&plain, &[]);
    std::fs::write(&images[0], "something else").unwrap();
    compare(&plain, &[]);

    // No image can be made: a claim says that somebody tries.
    std::fs::remove_file(&images[0]).unwrap();
    std::fs::write(images[0].with_extension("claim"), "").unwrap();
    compare(&plain, &[]);
    assert_eq!(place.images(), [images[0].with_extension("claim")]);
    let _ = std::fs::remove_dir_all(&place.0);
}

/// What the C compiler would tell the linker is remembered, but not for longer than it's right.
#[test]
fn links_follow_the_c_compiler() {
    use std::os::unix::fs::PermissionsExt;
    let root = std::env::temp_dir().join(format!("urc-links-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let place = Place(root);
    let source = place.0.join("with space.rs");
    std::fs::write(&source, "fn main() { println!(\"linked\"); }").unwrap();
    let driver = place.0.join("tools/cc");
    std::fs::create_dir_all(place.0.join("tools")).unwrap();
    let calls = place.0.join("calls");
    let write_driver = |extra: &str| {
        let calls = calls.display();
        let script =
            format!("#!/bin/sh\necho \"$1\" >> '{calls}'\nexec /usr/bin/cc {extra} \"$@\"\n");
        std::fs::write(&driver, script).unwrap();
        std::fs::set_permissions(&driver, std::fs::Permissions::from_mode(0o755)).unwrap();
    };
    let linker = format!("linker={}", driver.display());
    let compile = |output: &str, args: &[&str]| {
        let _ = std::fs::remove_file(&calls);
        check(&place.compile("0", &source, output, args));
        assert_eq!(place.run(output), (Some(0), "linked".to_owned()));
        std::fs::read_to_string(&calls).unwrap_or_default()
    };
    write_driver("");
    assert_eq!(compile("first program", &[]), "-###\n");
    assert_eq!(compile("second", &[]), "");
    write_driver("-Wl,-dead_strip");
    assert_eq!(compile("third", &[]), "-###\n", "the C compiler changed");
    // One that was asked for may do something of its own.
    assert_eq!(compile("custom", &["-C", &linker]), "-arch\n");
    // A linker that fails is reported.
    let output = place.compile("0", &source, "fourth", &["-l", "missing_library"]);
    assert!(!output.status.success());
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(errors.contains("missing_library"), "{errors}");
    let _ = std::fs::remove_dir_all(&place.0);
}

const PACKAGE: &str = r#"
    //! A published package.
    use std::collections::BTreeMap;
    pub mod shapes {
        #[derive(Debug, Clone, PartialEq)]
        pub struct Shape<T> { pub sides: Vec<T>, pub name: &'static str }
        impl<T: Copy + std::iter::Sum> Shape<T> {
            pub fn around(&self) -> T { self.sides.iter().copied().sum() }
        }
        impl<T> Drop for Shape<T> { fn drop(&mut self) { super::count(); } }
        pub fn square() -> Shape<u32> { Shape { sides: vec![2; 4], name: NAME } }
        const NAME: &str = if cfg!(feature = "round") { "circle" } else { "square" };
    }
    static COUNT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
    fn count() { COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed); }
    pub fn dropped() -> u32 { COUNT.load(std::sync::atomic::Ordering::Relaxed) }
    pub trait Visit { fn visit(&mut self, word: &str); }
    pub fn each(text: &str, visitor: &mut dyn Visit) { text.split(' ').for_each(|w| visitor.visit(w)) }
    #[derive(Default)]
    pub struct Tally(pub BTreeMap<String, usize>);
    impl Visit for Tally {
        fn visit(&mut self, word: &str) { *self.0.entry(word.to_owned()).or_default() += 1; }
    }
    #[macro_export]
    macro_rules! tally { ($text:expr) => {{
        let mut tally = $crate::Tally::default();
        $crate::each($text, &mut tally);
        tally.0
    }}; }
    #[inline] pub fn checked(a: u8, b: u8) -> u8 { a + b }
    thread_local!(pub static LAST: std::cell::Cell<u8> = const { std::cell::Cell::new(9) });
"#;

const MEMBER: &str = r#"
    pub fn sum() -> u32 { package::shapes::square().around() }
"#;

const USER: &str = r#"
    use package::{shapes::Shape, Visit};
    struct Longest(String);
    impl Visit for Longest {
        fn visit(&mut self, word: &str) { if word.len() > self.0.len() { self.0 = word.into(); } }
    }
    fn main() {
        {
            let mine = Shape { sides: vec![1.5, 2.5], name: "mine" };
            println!("{:?} {} {:?}", mine.clone(), mine.around(), package::shapes::square());
        }
        println!("{} {}", member::sum(), package::dropped());
        println!("{:?}", package::tally!("a b a VERSION"));
        let mut longest = Longest(String::new());
        package::each("one three two", &mut longest);
        println!("{} {}", longest.0, package::LAST.get());
        println!("{}", std::panic::catch_unwind(|| package::checked(200, 100)).is_err());
    }
"#;

/// A crate that is compiled again and again gets an image of the packages it depends on.
#[test]
fn programs_are_the_same_with_an_image_of_dependencies() {
    let root = std::env::temp_dir().join(format!("urc-dependencies-{}", std::process::id()));
    let place = Place(root.canonicalize().unwrap_or(root));
    let source = place.0.join("registry/src/package-1.0.0");
    let out = place.0.join("deps");
    std::fs::create_dir_all(&source).unwrap();
    std::fs::create_dir_all(&out).unwrap();
    let write = |path: &Path, text: &str| std::fs::write(path, text).unwrap();
    let (package, member, user) = (
        source.join("lib.rs"),
        place.0.join("member.rs"),
        place.0.join("user.rs"),
    );
    write(&package, PACKAGE);
    write(&member, MEMBER);
    let directory = format!("dependency={}", out.display());
    let external = |name: &str| format!("{name}={}", out.join(format!("lib{name}.rlib")).display());
    let (of_package, of_member) = (external("package"), external("member"));
    let library = |source: &Path, name: &str, more: &[&str]| {
        let mut args = vec!["--crate-type=lib", "--crate-name", name, "-L", &directory];
        args.extend(more);
        check(&place.compile("0", source, &format!("deps/lib{name}.rlib"), &args));
    };
    let count = |ending: &str| {
        let images = place.images();
        let names = images.iter().map(|image| image.to_string_lossy());
        names.filter(|name| name.ends_with(ending)).count()
    };
    for (round, feature) in ["square", "round"].into_iter().enumerate() {
        let cfg = format!("feature=\"{feature}\"");
        library(&package, "package", &["--cfg", &cfg]);
        library(&member, "member", &["--extern", &of_package]);
        for optimize in [&["-Copt-level=0"][..], &["-Copt-level=3"]] {
            let args = [
                "-L",
                &directory,
                "--extern",
                &of_package,
                "--extern",
                &of_member,
            ];
            let args = [&args[..], optimize].concat();
            for version in 0..3 {
                write(&user, &USER.replace("VERSION", &version.to_string()));
                check(&place.compile("0", &user, "without", &args));
                check(&place.compile("wait-all", &user, "with", &args));
                let output = place.run("without");
                assert_eq!(place.run("with"), output);
                assert_eq!(output.0, Some(0));
                assert_eq!(output.1.contains("circle"), round == 1, "{}", output.1);
            }
        }
        // The same package with other features: the images are made again.
        assert_eq!(count(".dependencies.image"), 2);
    }
    assert_eq!(count(".failed"), 0);
    // Mistakes are found all the same.
    write(&user, &USER.replace("Longest(String::new())", "Longest(1)"));
    let args = [
        "-L",
        &directory,
        "--extern",
        &of_package,
        "--extern",
        &of_member,
    ];
    let output = place.compile("wait-all", &user, "with", &args);
    assert!(String::from_utf8_lossy(&output.stderr).contains("E0308"));
    std::fs::remove_dir_all(&place.0).unwrap();
}
