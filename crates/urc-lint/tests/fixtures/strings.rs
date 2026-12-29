#![allow(dead_code)]
use std::io::Write;

fn printed(name: &str, path: &std::path::Path, out: &mut Vec<u8>) -> std::io::Result<()> {
    println!("{}", name); //~ uninlined_format_args
    print!("a\n"); //~ print_with_newline
    writeln!(out, "")?; //~ writeln_empty_string
    write!(out, "a\n")?; //~ write_with_newline
    writeln!(out, "{}", "a")?; //~ write_literal
    println!("{:?}", name); //~ use_debug uninlined_format_args
    println!("{:?}", path); //~ unnecessary_debug_formatting use_debug uninlined_format_args
    println!("{}", format!("a {name}")); //~ format_in_format_args
    println!("{}", 1.to_string()); //~ to_string_in_format_args
    writeln!(std::io::stderr(), "a").unwrap(); //~ explicit_write unwrap_used
    println!("a {name}");
    writeln!(out, "a")?;
    print!("a");
    Ok(())
}

fn made(s: &str, mut t: String) {
    t.push_str("a"); //~ single_char_add_str
    let _ = s.split("a"); //~ single_char_pattern
    let _ = s.replace('a', "x").replace('b', "x"); //~ collapsible_str_replace
    let _ = s.splitn(1, 'a'); //~ suspicious_splitn
    let _ = s.splitn(2, '=').nth(1).unwrap(); //~ manual_split_once unwrap_used
    let _ = s.trim().split('\n'); //~ str_split_at_newline
    let _ = "abc".chars().any(|c| c == 'a'); //~ string_lit_chars_any
    let _ = s.as_bytes().len(); //~ needless_as_bytes
    let _ = t.as_str().as_bytes(); //~ redundant_as_str
    let _ = ["a"].iter().map(|s| s.to_string()).count();
    let _ = i32::from_str_radix("10", 10); //~ from_str_radix_10
    let _ = 'a'.to_digit(8).is_some(); //~ to_digit_is_some
    let _ = std::path::Path::new(s).ends_with(".rs"); //~ path_ends_with_ext
    let _ = std::path::Path::new(s).join("/a"); //~ join_absolute_paths
    let _ = std::borrow::Cow::Borrowed("a").to_owned(); //~ suspicious_to_owned
    let _ = s.split("ab");
    let _ = s.splitn(2, 'a');
    let _ = s.replace('a', "x").replace('b', "y");
    let _ = i32::from_str_radix("10", 16);
    let _ = std::path::Path::new(s).join("a");
    t.push_str("ab");
}

fn c_strings(s: &std::ffi::CStr) {
    let _ = std::ffi::CStr::from_bytes_with_nul(b"a\0").unwrap(); //~ manual_c_str_literals unwrap_used
    let _ = s.to_bytes().len();
}

fn files() {
    let _ = std::fs::OpenOptions::new().read(true).truncate(true).open("a"); //~ nonsensical_open_options
    let _ = std::fs::OpenOptions::new().create(true).write(true).open("a"); //~ suspicious_open_options
    let _ = std::fs::OpenOptions::new().append(true).write(true).open("a"); //~ ineffective_open_options
    let _ = std::fs::OpenOptions::new().read(true).open("a");
}

fn sought(mut f: std::fs::File) {
    use std::io::{Seek, SeekFrom};
    f.seek(SeekFrom::Start(0)); //~ seek_to_start_instead_of_rewind
    let _ = f.seek(SeekFrom::Start(1));
}

fn timed(d: std::time::Duration) {
    let _ = d.subsec_nanos() / 1_000; //~ duration_subsec integer_division
    let _ = d.subsec_micros();
}

fn main() {}

fn trimmed(text: &str) -> &str {
    text.trim_matches(|c| c == 'a' || c == 'b')
}

fn last_line(text: &str) -> Option<&str> {
    text.lines().last()
}
