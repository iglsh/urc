//! What's said about whole items.
#![allow(unused)]

pub struct List(Vec<u8>);

impl List {
    pub fn new() -> List { //~ new_without_default must_use_candidate
        List(Vec::new())
    }

    pub fn len(&self) -> usize { //~ len_without_is_empty must_use_candidate
        self.0.len()
    }

    pub fn next(&mut self) -> Option<u8> { //~ should_implement_trait
        None
    }

    fn to_byte(self) -> u8 { //~ wrong_self_convention
        1
    }

    pub fn changed(&self) -> &mut u8 { //~ mut_from_ref must_use_candidate
        unsafe { &mut *(&raw const self.0 as *const u8 as *mut u8) }
    }

    #[inline(always)] //~ inline_always
    fn first(&self) -> u8 {
        self.0[0]
    }
}

pub struct Other;

impl Other {
    pub fn new() -> u8 { //~ new_ret_no_self must_use_candidate
        1
    }
}

/// Fine: it has both.
#[derive(Default)]
pub struct Whole(Vec<u8>);

impl Whole {
    #[must_use]
    pub fn new() -> Whole {
        Whole::default()
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// May fail.
pub fn fails() -> Result<u8, String> { //~ missing_errors_doc
    Err(String::new())
}

/// May panic.
pub fn panics() { //~ missing_panics_doc
    panic!();
}

/// Isn't safe.
pub unsafe fn danger() {} //~ missing_safety_doc

/// Is safe.
///
/// # Safety
///
/// None.
pub fn no_danger() {} //~ unnecessary_safety_doc

pub fn units() -> Result<u8, ()> { //~ result_unit_err missing_errors_doc
    Err(())
}

#[must_use]
pub fn points(p: *const u8) -> u8 {
    unsafe { *p } //~ not_unsafe_ptr_arg_deref
}

fn many(a: u8, b: u8, c: u8, d: u8, e: u8, f: u8, g: u8, h: u8) {} //~ too_many_arguments

/// - one
///   - two
///      far //~ doc_overindented_list_items
fn documented() {}

/// First  
/// second. //~^ doc_comment_double_space_linebreaks
fn broken() {}

/// ```
/// fn main() {
///     println!();
/// }
/// ```
fn doctest() {}

#[cfg(not(feature = "cargo-clippy"))] //~ deprecated_clippy_cfg_attr
fn old() {}

static NAME: &'static str = "a"; //~ redundant_static_lifetimes
const lower: u8 = 1; //~ non_upper_case_globals

struct snake; //~ non_camel_case_types
fn Camel() {} //~ non_snake_case

type Bounded<T: Copy> = Vec<T>; //~ type_alias_bounds
fn droppable<T: Drop>(_: T) {} //~ drop_bounds
fn dynamic(_: Box<dyn Drop>) {} //~ dyn_drop
fn shadows<u32>(_: u32) {} //~ builtin_type_shadow non_camel_case_types

pub trait Asks {
    async fn ask(&self); //~ async_fn_in_trait
}

struct Private;
pub trait Shown {}
pub fn shows<T: Shown>(_: T) {}


fn main() {}

pub async fn length(list: &List) -> usize {
    list.0.len()
}
