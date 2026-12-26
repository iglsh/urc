//! Procedural macros in libraries of rustc's and of URC's own.
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn sysroot() -> PathBuf {
    let toolchain = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .unwrap();
    assert!(toolchain.status.success());
    String::from_utf8(toolchain.stdout).unwrap().trim().into()
}

/// Whether URC can run macros it compiled for this toolchain.
fn runs_own_macros(sysroot: &Path) -> bool {
    let capabilities = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .arg("--sysroot")
        .arg(sysroot)
        .args(["--print", "urc-capabilities"])
        .output()
        .unwrap();
    let runs = String::from_utf8_lossy(&capabilities.stdout).contains("proc-macro-v1");
    if !runs {
        eprintln!("skipping: the toolchain's macro bridge isn't supported");
    }
    runs
}

#[test]
fn host_macros_generate_items_and_report_panics() {
    let sysroot = &*sysroot();
    let server = sysroot.join("libexec").join(format!(
        "rust-analyzer-proc-macro-srv{}",
        std::env::consts::EXE_SUFFIX
    ));
    if !server.is_file() {
        eprintln!("skipping host macro test: toolchain has no macro server");
        return;
    }
    let mut probe = Command::new(&server)
        .args(["--format", "json-legacy"])
        .env("RUST_ANALYZER_INTERNALS_DO_NOT_USE", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    probe
        .stdin
        .take()
        .unwrap()
        .write_all(b"{\"ApiVersionCheck\":{}}\n")
        .unwrap();
    let version = probe.wait_with_output().unwrap();
    if !matches!(
        String::from_utf8_lossy(&version.stdout).trim(),
        "{\"ApiVersionCheck\":5}" | "{\"ApiVersionCheck\":6}"
    ) {
        eprintln!("skipping host macro test: toolchain does not implement protocol 5 or 6");
        return;
    }
    generate_items_and_report_panics("rustc", sysroot);
}

#[test]
fn own_macros_generate_items_and_report_panics() {
    let sysroot = &*sysroot();
    if runs_own_macros(sysroot) {
        generate_items_and_report_panics(env!("CARGO_BIN_EXE_urc"), sysroot);
    }
}

#[test]
fn own_macros_see_text_positions_and_what_they_track() {
    let sysroot = &*sysroot();
    if !runs_own_macros(sysroot) {
        return;
    }
    let dir = std::env::temp_dir().join(format!("urc-macro-server-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("macros.rs"), MACROS).unwrap();
    std::fs::write(dir.join("program.rs"), PROGRAM).unwrap();
    let library = dir.join(format!(
        "{}macros{}",
        std::env::consts::DLL_PREFIX,
        std::env::consts::DLL_SUFFIX
    ));
    let run = |command: &mut Command| {
        let output = command.current_dir(&dir).output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    };
    let mut results = Vec::new();
    for compiler in ["rustc", env!("CARGO_BIN_EXE_urc")] {
        let compiler = || {
            let mut command = Command::new(compiler);
            command.env("RUSTC_BOOTSTRAP", "1");
            command.arg("--sysroot").arg(sysroot).arg("--edition=2021");
            command
        };
        run(compiler()
            .args(["--crate-type=proc-macro", "macros.rs", "-o"])
            .arg(&library));
        run(compiler()
            .args(["program.rs", "--emit=link=program,dep-info=program.d"])
            .arg("--extern")
            .arg(format!("macros={}", library.display())));
        results.push(run(&mut Command::new(dir.join("program"))));
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(results[1], results[0]);
}

const MACROS: &str = r#"
    #![feature(allow_internal_unstable)]
    extern crate proc_macro;
    use proc_macro::*;
    #[proc_macro_derive(Text, attributes(helper))]
    pub fn text(input: TokenStream) -> TokenStream {
        let parsed: TokenStream = input.to_string().parse().unwrap();
        let rebuilt: TokenStream = input.clone().into_iter().collect();
        format!(
            "pub const TEXT: &str = {:?}; pub const PARSED: usize = {}; pub const REBUILT: &str = {:?};",
            input.to_string(), parsed.into_iter().count(), rebuilt.to_string(),
        ).parse().unwrap()
    }
    #[proc_macro_attribute]
    pub fn position(arguments: TokenStream, item: TokenStream) -> TokenStream {
        let call = Span::call_site();
        let first = item.clone().into_iter().next().unwrap().span();
        let text = format!(
            "{arguments} {}:{}:{} {}:{} {:?}",
            call.file(), call.line(), call.column(), first.line(), first.column(), first.source_text(),
        );
        let mut output = item;
        output.extend(format!("pub const POSITION: &str = {text:?};").parse::<TokenStream>().unwrap());
        output
    }
    #[proc_macro]
    pub fn sum(input: TokenStream) -> TokenStream {
        let mut output = TokenStream::new();
        for (index, tree) in input.into_iter().enumerate() {
            if index > 0 { output.extend([TokenTree::Punct(Punct::new('+', Spacing::Alone))]); }
            output.extend([tree]);
        }
        TokenTree::Group(Group::new(Delimiter::Parenthesis, output)).into()
    }
    #[proc_macro]
    pub fn literals(_: TokenStream) -> TokenStream {
        let all = [
            Literal::string("a\"b\\\n"), Literal::character('\''), Literal::byte_string(b"x\0\xff"),
            Literal::f64_suffixed(1.5), Literal::i32_unsuffixed(-3), Literal::u8_suffixed(7),
        ];
        let errors = ["1 2", " 1", "x", "-x", ""].map(|text| text.parse::<Literal>().is_err());
        let text = format!("{} {errors:?}", all.map(|literal| literal.to_string()).join(" "));
        TokenTree::Literal(Literal::string(&text)).into()
    }
    #[proc_macro]
    #[allow_internal_unstable(variant_count)]
    pub fn variants(_: TokenStream) -> TokenStream {
        "::std::mem::variant_count::<Option<u8>>()".parse().unwrap()
    }
    #[proc_macro]
    pub fn spacing(input: TokenStream) -> TokenStream {
        let text: String = input.into_iter().map(|tree| match tree {
            TokenTree::Punct(punct) => format!("{}{}", punct.as_char(), (punct.spacing() == Spacing::Joint) as u8),
            tree => tree.to_string(),
        }).collect();
        TokenTree::Literal(Literal::string(&text)).into()
    }
"#;

const PROGRAM: &str = r#"
    /// Documentation.
    #[derive(macros::Text)]
    #[helper(a="b",c)]
    pub(crate) struct Generic<'a, T: Clone + 'a> where T: Copy {
        /// Of a field.
        #[helper] pub a: Vec<Vec<u8>>,
        r#type: &'a mut T, f: fn(&u8)->u32, g: [u8; 1+2],
    }
    #[macros::position(a, b = 3, x::y(1..2), c=-1)]
    pub fn item() {}
    fn main() {
        println!("{TEXT}\n{PARSED}\n{REBUILT}\n{POSITION}");
        println!("{} {}", macros::sum!(1 2 (3 * 4)), macros::literals!());
        println!("{}", macros::variants!());
        println!("{}", macros::spacing!(a+=b & 'c :: <-d> .. -1 &(x) #[y] $ z));
    }
"#;

fn generate_items_and_report_panics(compiler: &str, sysroot: &Path) {
    let name = Path::new(compiler).file_stem().unwrap().to_str().unwrap();
    let dir = std::env::temp_dir().join(format!("urc-{name}-macros-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("macros.rs"), r##"
        extern crate proc_macro;
        use proc_macro::{TokenStream, TokenTree};
        #[proc_macro_attribute]
        pub fn create(args: TokenStream, mut input: TokenStream) -> TokenStream {
            // cfg_attr must be expanded before the host sees this input.
            let text = input.to_string();
            assert!(text.contains("allow"));
            assert!(!text.contains("cfg"));
            input.extend(format!("pub struct {args}; pub fn generated() -> u32 {{ 42 }}")
                .parse::<TokenStream>().unwrap());
            input
        }
        #[proc_macro_attribute]
        pub fn configured(_: TokenStream, input: TokenStream) -> TokenStream {
            assert!(!input.to_string().contains("Disabled"));
            input
        }
        #[proc_macro_attribute]
        pub fn with_body(value: TokenStream, input: TokenStream) -> TokenStream {
            let source = input.to_string();
            let signature = source.trim_end().strip_suffix(';').expect("no body yet");
            format!("{signature} {{ {value} }}").parse().unwrap()
        }
        #[proc_macro]
        pub fn echo(input: TokenStream) -> TokenStream { input }
        #[proc_macro]
        pub fn grouped_item(input: TokenStream) -> TokenStream {
            use proc_macro::{Delimiter, Group};
            let mut output = TokenStream::new();
            for attr in ["#[doc = \"First.\"]", "#[doc = \"Second.\"]"] {
                output.extend([TokenTree::Group(Group::new(Delimiter::None, attr.parse().unwrap()))]);
            }
            output.extend([TokenTree::Group(Group::new(Delimiter::None, input))]);
            output
        }
        #[proc_macro]
        pub fn times_three(mut input: TokenStream) -> TokenStream {
            input.extend("* 3".parse::<TokenStream>().unwrap());
            input
        }
        #[proc_macro]
        pub fn grouped(input: TokenStream) -> TokenStream {
            use proc_macro::{Delimiter, Group, Punct, Spacing, Literal};
            TokenStream::from_iter([
                TokenTree::Group(Group::new(Delimiter::None, input)),
                TokenTree::Punct(Punct::new('*', Spacing::Alone)),
                TokenTree::Literal(Literal::usize_unsuffixed(3)),
            ])
        }
        #[proc_macro_attribute]
        pub fn fail(_: TokenStream, _: TokenStream) -> TokenStream { panic!("macro failure detail") }
        #[proc_macro_attribute]
        pub fn stable(_: TokenStream, mut input: TokenStream) -> TokenStream {
            input.extend("pub fn from_stable_macro() -> u32 { 9 }".parse::<TokenStream>().unwrap());
            input
        }
        #[proc_macro_attribute]
        pub fn test(_: TokenStream, mut input: TokenStream) -> TokenStream {
            input.extend("pub fn generated_by_test() {}".parse::<TokenStream>().unwrap());
            input
        }
        #[proc_macro_attribute]
        pub fn include_here(_: TokenStream, mut input: TokenStream) -> TokenStream {
            input.extend("pub const INCLUDED: &str = include_str!(\"note.txt\");".parse::<TokenStream>().unwrap());
            input
        }
        /// `name!(name "{name}")`: the name and the string are where they were written, also
        /// with the position of something else; the macro's own variable isn't seen outside.
        #[proc_macro]
        pub fn show(input: TokenStream) -> TokenStream {
            use proc_macro::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span};
            let mut input = input.into_iter();
            let name = input.next().unwrap();
            let text = input.next().unwrap();
            let ident = |name: &str, span: Span| TokenTree::from(Ident::new(name, span));
            let punct = |c, spacing| TokenTree::from(Punct::new(c, spacing));
            let again = ident(&name.to_string(), Span::call_site().resolved_at(name.span()));
            let mut format = Literal::string(text.to_string().trim_matches('"'));
            format.set_span(Span::mixed_site().resolved_at(text.span()));
            let own = ident("hidden", Span::mixed_site());
            let arguments: TokenStream =
                [TokenTree::from(format), punct(',', Spacing::Alone), again, punct(',', Spacing::Alone), own.clone()]
                    .into_iter().collect();
            let block: TokenStream = [
                ident("let", Span::call_site()), own, punct('=', Spacing::Alone),
                Literal::u8_suffixed(1).into(), punct(';', Spacing::Alone),
                ident("format", Span::call_site()), punct('!', Spacing::Alone),
                Group::new(Delimiter::Parenthesis, arguments).into(),
            ].into_iter().collect();
            TokenTree::from(Group::new(Delimiter::Brace, block)).into()
        }
        /// The kinds of trees a documented item starts with.
        #[proc_macro]
        pub fn documented(input: TokenStream) -> TokenStream {
            let trees: Vec<_> = input.into_iter().take(2).collect();
            assert!(matches!(&trees[0], TokenTree::Punct(p) if p.as_char() == '#'));
            assert!(matches!(&trees[1], TokenTree::Group(g) if g.delimiter() == proc_macro::Delimiter::Bracket));
            TokenStream::new()
        }
        #[proc_macro_derive(GeneratedTrait)]
        pub fn derive(input: TokenStream) -> TokenStream {
            let source = input.to_string();
            assert!(!source.contains("missing_type"));
            assert!(!source.contains("GeneratedTrait"));
            assert!(!source.contains("Serialize)"));
            if source.contains("WithLaterDerive") {
                assert!(!source.contains("Copy"));
                assert!(source.contains("Clone"));
            }
            if source.contains("BlockDerived") {
                assert!(source.contains("u32"));
                assert!(!source.contains('$'));
            }
            let mut tokens = input.into_iter();
            let name = loop {
                if matches!(tokens.next(), Some(TokenTree::Ident(id)) if id.to_string() == "struct" || id.to_string() == "enum") {
                    break tokens.next().unwrap().to_string();
                }
            };
            format!("impl {name} {{ pub fn derived() -> u32 {{ 7 }} }}").parse().unwrap()
        }
        #[proc_macro_derive(Helper, attributes(configured, vec))]
        pub fn helper(_: TokenStream) -> TokenStream {
            "macro_rules! helper { () => { $crate::Origin }; }".parse().unwrap()
        }
        // Familiar derive names must still execute the registered host macro.
        #[proc_macro_derive(Serialize)]
        pub fn serialize(input: TokenStream) -> TokenStream { derive(input) }
    "##).unwrap();
    let library = dir.join(format!(
        "{}host_macros{}",
        std::env::consts::DLL_PREFIX,
        std::env::consts::DLL_SUFFIX
    ));
    let output = Command::new(compiler)
        .env("RUSTC_BOOTSTRAP", "1")
        .arg("--sysroot")
        .arg(sysroot)
        .args([
            "--edition=2021",
            "--crate-type=proc-macro",
            "--crate-name=host_macros",
        ])
        .arg(dir.join("macros.rs"))
        .arg(format!(
            "--emit=dep-info={},link={}",
            dir.join("host_macros.d").display(),
            library.display()
        ))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    std::fs::write(
        dir.join("consumer.rs"),
        r##"
        #[cfg(all())]
        #[host_macros::create(Generated)]
        #[cfg_attr(all(), allow(dead_code))]
        /// Original documentation includes `punctuation`.
        pub struct Original;
        #[host_macros::configured]
        pub struct ConfiguredGenerics<#[cfg(any())] Disabled, T>(T);
        #[host_macros::stable]
        #[::host_macros::test]
        pub struct WithQualifiedStability;
        #[doc(hidden)]
        pub use host_macros::echo;
        pub use host_macros::Helper;
        #[macro_export]
        macro_rules! origin_from_derive {
            () => {{
                #[derive($crate::Helper)]
                #[configured]
                #[vec]
                struct Marker(#[vec] u8);
                helper!()
            }};
        }
        pub struct Origin;
        #[macro_export]
        macro_rules! define_from_origin {
            () => {
                $crate::echo! {
                    pub fn from_origin() -> $crate::Origin { $crate::Origin }
                }
            }
        }
        #[derive(host_macros::GeneratedTrait)]
        pub struct Derived(#[cfg(any())] missing_type);
        #[derive(host_macros::Serialize)]
        pub struct HostSerialize;
        #[derive(Copy)]
        #[derive(host_macros::GeneratedTrait)]
        #[derive(Clone)]
        pub struct WithLaterDerive;
        #[derive(host_macros::GeneratedTrait)]
        pub enum Configured {
            Kept,
            #[cfg(any())] Missing(missing_type),
        }
        macro_rules! documented {
            ($doc:literal, $($item:tt)*) => { #[doc = $doc] $($item)* };
        }
        macro_rules! make_derived {
            ($name:ident) => {
                documented! {
                    "This declaration is assembled from different token sources.",
                    #[derive(host_macros::GeneratedTrait)]
                    pub struct $name(#[cfg(any())] missing_type);
                }
            };
        }
        make_derived!(FromDeclarativeMacro);
        host_macros::echo! {
            pub fn literal(r#type: u32) -> (&'static str, &'static [u8], u32, char) {
                (r#"payload"#, b"bytes", r#type + 1u32, 'x')
            }
        }
        macro_rules! relay_locals {
            ($binding:ident) => {
                let input = 42u32;
                host_macros::echo!(let $binding = input;);
            };
        }
        pub fn relay() -> u32 {
            relay_locals!(forwarded);
            forwarded
        }
        macro_rules! shown {
            ($($text:tt)*) => {{
                let value = 1;
                let hidden = 2;
                (host_macros::show!($($text)*), host_macros::show!(value "{value} {} {}"), hidden)
            }};
        }
        pub fn shows() {
            let value = 7;
            let (outer, inner, hidden) = shown!(value "{value} {} {}");
            assert_eq!((&*outer, &*inner, hidden), ("7 7 1", "1 1 1", 2));
        }
        host_macros::documented! {
            /// Text.
            struct Documented;
        }
        const GROUPED: [u8; host_macros::grouped!(1 + 2)] = [0; 7];
        macro_rules! passed_on {
            ($number:expr) => { host_macros::times_three!($number) };
        }
        const PASSED_ON: [u8; passed_on!(1 + 2)] = [0; 9];
        pub trait GroupedItem {
            host_macros::grouped_item!(#[doc = "A method."] fn answer(&self) -> u32;);
        }
        impl GroupedItem for Original {
            host_macros::grouped_item!(fn answer(&self) -> u32 { 42 });
        }
        // Attribute macros on associated and foreign items, also in macro output.
        pub trait AttributedItems {
            #[host_macros::with_body(40)]
            fn provided(&self) -> u32;
            const REQUIRED: u32;
        }
        impl AttributedItems for Original {
            const REQUIRED: u32 = 1;
        }
        macro_rules! attributed_impl {
            ($name:ident) => {
                impl Original {
                    #[host_macros::with_body(self.provided() + Self::REQUIRED)]
                    #[allow(dead_code)]
                    pub fn $name(&self) -> u32;
                }
            };
        }
        attributed_impl!(attributed);
        unsafe extern "C" {
            #[host_macros::configured]
            pub fn abs(value: i32) -> i32;
        }
        macro_rules! body_derived {
            ($field:ty) => {{
                #[derive(host_macros::GeneratedTrait)]
                struct BlockDerived($field);
                BlockDerived::derived()
            }};
        }
        pub fn check() -> (Original, Generated, u32, u32) {
            let _ = literal(1);
            let _ = Configured::derived();
            let _ = HostSerialize::derived();
            let _ = from_stable_macro();
            generated_by_test();
            let _ = FromDeclarativeMacro::derived();
            let _ = body_derived!(u32);
            let _: u32 = Original.attributed();
            let _ = unsafe { abs(-1) };
            (Original, Generated, generated(), Derived::derived())
        }
    "##,
    )
    .unwrap();
    let compile = |file: &str| {
        Command::new(env!("CARGO_BIN_EXE_urc"))
            .env("RUSTC_BOOTSTRAP", "1")
            .current_dir(&dir)
            .args([
                "--edition=2021",
                "--crate-type=lib",
                "--emit=metadata",
                "--sysroot",
            ])
            .arg(sysroot)
            .arg("--extern")
            .arg(format!("host_macros={}", library.display()))
            .arg(file)
            .output()
            .unwrap()
    };
    let output = compile("consumer.rs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    std::fs::create_dir(dir.join("nested")).unwrap();
    std::fs::write(dir.join("nested/note.txt"), "nested source\n").unwrap();
    std::fs::write(
        dir.join("nested/include.rs"),
        "#[host_macros::include_here] pub struct Item;",
    )
    .unwrap();
    let included = compile("nested/include.rs");
    assert!(
        included.status.success(),
        "{}",
        String::from_utf8_lossy(&included.stderr)
    );
    std::fs::write(
        dir.join("harness.rs"),
        r#"
        #[test]
        fn hygiene() {
            consumer::shows();
        }
        #[test]
        fn builtin() {
            shadow::generated_by_test();
        }
        #[::core::prelude::v1::test]
        fn qualified_builtin() {}
        mod shadow {
            use host_macros::test;
            #[test]
            fn attribute_macro() {}
        }
        mod passed_on {
            use super::first::test;
            #[test]
            fn attribute_macro_too() {}
        }
        mod first { pub use super::second::test; }
        mod second { pub use super::third::test; }
        mod third { pub use host_macros::test; }
    "#,
    )
    .unwrap();
    let harness = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .current_dir(&dir)
        .args(["--edition=2021", "--test", "--sysroot"])
        .arg(sysroot)
        .arg("--extern")
        .arg(format!("host_macros={}", library.display()))
        .arg("--extern")
        .arg(format!(
            "consumer={}",
            dir.join("libconsumer.rmeta").display()
        ))
        .args(["harness.rs", "-o", "harness"])
        .output()
        .unwrap();
    assert!(
        harness.status.success(),
        "{}",
        String::from_utf8_lossy(&harness.stderr)
    );
    let listed = Command::new(dir.join("harness"))
        .args(["--list", "--format", "terse"])
        .output()
        .unwrap();
    assert!(listed.status.success());
    assert_eq!(
        String::from_utf8_lossy(&listed.stdout)
            .lines()
            .collect::<Vec<_>>(),
        ["builtin: test", "hygiene: test", "qualified_builtin: test"],
    );
    let run = Command::new(dir.join("harness")).output().unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stdout)
    );
    std::fs::write(
        dir.join("dependent.rs"),
        r#"
        pub struct Origin;
        consumer::define_from_origin!();
        pub fn generated() -> consumer::Generated { consumer::Generated }
        pub fn verify_origin() -> consumer::Origin { from_origin() }
        pub fn verify_derive_origin() -> consumer::Origin { consumer::origin_from_derive!() }
        "#,
    )
    .unwrap();
    let dependent = Command::new(env!("CARGO_BIN_EXE_urc"))
        .env("RUSTC_BOOTSTRAP", "1")
        .current_dir(&dir)
        .args([
            "--edition=2021",
            "--crate-type=lib",
            "--emit=metadata",
            "--sysroot",
        ])
        .arg(sysroot)
        .arg("--extern")
        .arg(format!(
            "consumer={}",
            dir.join("libconsumer.rmeta").display()
        ))
        .arg("dependent.rs")
        .output()
        .unwrap();
    assert!(
        dependent.status.success(),
        "{}",
        String::from_utf8_lossy(&dependent.stderr)
    );
    std::fs::write(
        dir.join("failure.rs"),
        "#[host_macros::fail] pub struct Failed;",
    )
    .unwrap();
    let failure = compile("failure.rs");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!failure.status.success());
    assert!(
        String::from_utf8_lossy(&failure.stderr).contains("macro failure detail"),
        "{}",
        String::from_utf8_lossy(&failure.stderr)
    );
}
