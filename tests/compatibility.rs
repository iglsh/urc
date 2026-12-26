mod support;
use std::process::Command;
use std::time::Duration;

#[test]
fn invalid_hygiene_generics_and_opaque_types_are_rejected_like_rustc() {
    let root = std::env::temp_dir().join(format!("urc-rejections-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let cases = [
        (
            "union_read_on_rhs",
            r#"
union Value { number:u32 }
fn main(){let mut v=Value{number:1};v.number=v.number;}
"#,
            "E0133",
        ),
        (
            "union_compound_assignment",
            r#"
union Value { number:u32 }
fn main(){let mut v=Value{number:1};v.number+=1;}
"#,
            "E0133",
        ),
        (
            "union_borrow",
            r#"
union Value { number:u32 }
fn main(){let v=Value{number:1};let _reference=&v.number;}
"#,
            "E0133",
        ),
        (
            "opaque_private",
            r#"#![feature(decl_macro)]
macro make($name:ident){const SECRET:u32=42;pub fn $name()->u32{SECRET}}
make!(read); fn main(){let _=SECRET;}
"#,
            "SECRET",
        ),
        (
            "opaque_module",
            r#"#![feature(decl_macro)]
macro make($name:ident){pub mod $name{pub const VALUE:u32=42;}}
make!(visible);fn main(){let _=visible::VALUE;}
"#,
            "VALUE",
        ),
        (
            "same_expansion",
            r#"#![feature(decl_macro)]
macro make(){static DUPLICATE:u32=1;static DUPLICATE:u32=2;}
make!();fn main(){}
"#,
            "E0428",
        ),
        (
            "semi_transparent",
            r#"
macro_rules! make {()=>{static DUPLICATE:u32=1;}}
make!();make!();fn main(){}
"#,
            "E0428",
        ),
        (
            "required_type",
            r#"
trait Required<T>{fn choose(_:T);}
impl Required<u8> for u32{fn choose(_:u8){}}
fn main(){<u32 as Required>::choose(1u8);}
"#,
            "E0107",
        ),
        (
            "required_const",
            r#"
trait Required<const N:usize>{fn choose(_: [u8;N]);}
impl Required<1> for u32{fn choose(_: [u8;1]){}}
fn main(){<u32 as Required>::choose([1u8]);}
"#,
            "E0107",
        ),
        (
            "outside",
            r#"#![feature(type_alias_impl_trait)]
type A=impl Copy;
#[define_opaque(A)] fn make()->A {1u32}
fn other()->A {2u32}
fn main(){}"#,
            "E0308",
        ),
        (
            "conflict",
            r#"#![feature(type_alias_impl_trait)]
type A=impl Copy;
#[define_opaque(A)] fn first()->A {1u32}
#[define_opaque(A)] fn second()->A {2u64}
fn main(){}"#,
            "concrete type differs",
        ),
        (
            "bound",
            r#"#![feature(type_alias_impl_trait)]
type A=impl FnOnce()->u32;
#[define_opaque(A)] fn make()->A {|| true}
fn main(){}"#,
            "E0308",
        ),
        (
            "capture",
            r#"#![feature(type_alias_impl_trait)]
type A=impl Copy;
#[define_opaque(A)] fn make<T:Copy>(t:T)->A {t}
fn main(){}"#,
            "parameter",
        ),
        (
            "nested_bad",
            r#"fn main(){let _:Box<dyn Fn(u32)->Box<dyn FnOnce()->bool>>=Box::new(|x| Box::new(move || x+1));}"#,
            "E0308",
        ),
        (
            "opaque_cycle",
            r#"#![feature(type_alias_impl_trait)]
type A=impl Copy;
type B=impl Copy;
#[define_opaque(A)] fn a()->A {b()}
#[define_opaque(B)] fn b()->B {a()}
fn main(){let _=a();}
"#,
            "E0720",
        ),
    ];
    for (name, source, diagnostic) in cases {
        let input = root.join(format!("{name}.rs"));
        std::fs::write(&input, source).unwrap();
        for compiler in ["rustc", env!("CARGO_BIN_EXE_urc")] {
            let output = support::output(
                Command::new(compiler)
                    .env("RUSTC_BOOTSTRAP", "1")
                    .env("RUSTC_BOOTSTRAP", "1")
                    .args(["--edition=2021", "--emit=metadata", "--out-dir"])
                    .arg(&root)
                    .arg(&input),
                Duration::from_secs(30),
            )
            .unwrap();
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(!output.status.success(), "{compiler} accepted {name}");
            assert!(stderr.contains(diagnostic), "{compiler}, {name}: {stderr}");
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}
