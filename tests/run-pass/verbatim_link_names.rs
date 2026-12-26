// A name that starts with `\u{1}` is the symbol as it is.
extern "C" {
    #[cfg_attr(target_os = "macos", link_name = "\u{1}_abs")]
    #[cfg_attr(not(target_os = "macos"), link_name = "\u{1}abs")]
    fn verbatim(x: i32) -> i32;
    #[link_name = "\x61bs"]
    fn escaped(x: i32) -> i32;
}
#[export_name = "\u{1}my_own"]
pub extern "C" fn own() -> i32 {
    5
}
fn main() {
    println!(
        "{} {} {}",
        unsafe { verbatim(-3) },
        unsafe { escaped(-4) },
        own()
    );
}
