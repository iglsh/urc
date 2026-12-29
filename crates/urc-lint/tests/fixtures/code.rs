#![allow(clippy::all)]

use std::fmt::{Debug}; //~ unused_import_braces unused_imports
use std::collections::HashMap; //~ unused_imports
use std::rc::Rc;

#[deprecated]
fn old() {}
fn never() {} //~ dead_code
macro_rules! empty { () => {} } //~ unused_macros

#[must_use]
fn wanted() -> u8 {
    1
}

fn statements(a: u8, unused: u8) { //~ unused_variables
    let mut fixed = a; //~ unused_mut
    let mut set = 1; //~ unused_assignments
    set = 2;
    println!("{fixed} {set}");
    a; //~ path_statements
    wanted(); //~ unused_must_use
    old(); //~ deprecated
    println!();; //~ redundant_semicolons
    if (a == 1) {} //~ unused_parens
    if { true } {} //~ unused_braces
    'outer: loop { //~ unused_labels
        break;
    }
    unsafe {} //~ unused_unsafe unsafe_code
    //~v unused_doc_comments
    /// About nothing.
    let _ = 1;
    let _ = (&a).clone();
    let x: &&str = &"a";
    let _: &str = x.clone(); //~ suspicious_double_ref_op
    return;
    println!(); //~ unreachable_code
}

#[allow(nothing_like_this)] //~ unknown_lints
fn unknown() {}

unsafe fn raw() {} //~ unsafe_code dead_code

fn fine(a: u8, _b: u8) -> u8 {
    let mut set = a;
    set += 1;
    let _ = Rc::new(1);
    let _ = wanted();
    'outer: loop {
        loop {
            break 'outer;
        }
    }
    (set)
        .wrapping_add(1)
}

fn tried(o: Option<u8>) -> Option<u8> {
    let a = o?; //~ question_mark_used
    Some(a + 1)
}

fn main() {
    tried(None);
    statements(1, 2);
    unknown();
    fine(1, 2);
}

pub fn on_windows() -> u32 {
    let found = std::process::id();
    #[cfg(windows)]
    {
        println!("{found}");
    }
    found
}

pub fn item_last() -> bool {
    return inner();

    fn inner() -> bool {
        true
    }
}
