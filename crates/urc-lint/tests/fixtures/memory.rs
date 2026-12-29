#![allow(dead_code)]
use std::cell::{Cell, UnsafeCell};
use std::mem::{self, ManuallyDrop, MaybeUninit};
use std::rc::Rc;
use std::sync::{Arc, Mutex};

fn swapped(mut a: u32, mut b: u32) {
    a = b; //~ almost_swapped
    b = a;
    println!("{a} {b}");
}

fn cleared() {
    let mut v = vec![1];
    println!("{v:?}");
    v = Vec::new(); //~ new_instead_of_clear
    v.push(1);
    println!("{v:?}");
}

fn vectors(n: usize) {
    let mut zeros = Vec::with_capacity(n); //~ slow_vector_initialization
    zeros.resize(n, 0);
    let mut raw: Vec<u8> = Vec::with_capacity(n); //~ uninit_vec
    unsafe { raw.set_len(n) }
    let _ = vec![Vec::<u8>::with_capacity(n); 3]; //~ repeat_vec_with_capacity
    let mut ready: Vec<MaybeUninit<u8>> = Vec::with_capacity(n);
    unsafe { ready.set_len(n) }
    println!("{zeros:?} {raw:?} {}", ready.len());
}

fn borrowed(x: &String) { //~ ptr_arg
    fn takes(_: &[String]) {}
    takes(&[x.clone()]); //~ cloned_ref_to_slice_refs
    takes(&[x.clone(), x.clone()]);
}

fn memory(x: &u32, p: *mut u32) {
    let _: &mut u32 = unsafe { &mut *(x as *const u32 as *mut u32) }; //~ invalid_reference_casting as_conversions
    let _: u32 = unsafe { mem::zeroed() };
    let _: &u32 = unsafe { mem::zeroed() }; //~ invalid_value
    let _: &u32 = unsafe { mem::transmute(p) }; //~ transmute_ptr_to_ref
    let _: *const u32 = unsafe { mem::transmute(x) }; //~ useless_transmute
    let _: i32 = unsafe { mem::transmute(1u32) }; //~ unnecessary_transmutes
    let _: &mut u32 = unsafe { mem::transmute(x) }; //~ mutable_transmutes
    let _: *const u8 = unsafe { mem::transmute(5usize) }; //~ integer_to_ptr_transmutes
    let _: *const u16 = unsafe { mem::transmute::<*mut u32, *const u16>(p) }; //~ transmute_ptr_to_ptr
    let _: std::num::NonZeroU32 = unsafe { mem::transmute(1u32) }; //~ transmute_int_to_non_zero
    let _: usize = unsafe { mem::transmute(p) }; //~ transmutes_expressible_as_ptr_casts
    let _: u32 = unsafe { *std::ptr::null::<u32>() }; //~ deref_nullptr
    let _: u32 = unsafe { std::ptr::read(std::ptr::null()) }; //~ invalid_null_arguments
    if p == std::ptr::null_mut() {} //~ cmp_null
    if (x as *const u32).is_null() {} //~ useless_ptr_null_checks as_conversions
    unsafe { std::ptr::copy_nonoverlapping(p, p, mem::size_of::<u32>()) } //~ size_of_in_element_count
    unsafe { drop(Box::from_raw(p as *mut std::ffi::c_void)) } //~ from_raw_with_void_ptr as_conversions
    unsafe { p.write(1) }
}

fn slices(p: *const [u32]) {
    let _ = p as *const [u8]; //~ cast_slice_different_sizes as_conversions
    let _ = unsafe { std::slice::from_raw_parts(p as *const u32, 1) as *const [u32] }; //~ cast_slice_from_raw_parts as_conversions
}

fn dropped(x: &u32, s: String) {
    drop(x); //~ dropping_references
    drop(1); //~ dropping_copy_types
    mem::forget(x); //~ forgetting_references
    mem::forget(1); //~ forgetting_copy_types
    drop(ManuallyDrop::new(s)); //~ undropped_manually_drops
    let _ = Mutex::new(1).lock(); //~ let_underscore_lock
    drop(String::new());
}

fn dangling() -> *const u8 {
    String::from("a").as_ptr() //~ dangling_pointers_from_temporaries
}

const COUNTER: Cell<u32> = Cell::new(0);
const LIST: [u32; 2] = [1, 2];
static mut STATE: u32 = 0;

fn constants() {
    COUNTER.set(1); //~ const_item_interior_mutations
    LIST[0] = 5; //~ const_item_mutation
    let _ = unsafe { &STATE }; //~ static_mut_refs
    let _ = std::sync::atomic::AtomicU8::new(1).load(std::sync::atomic::Ordering::Release); //~ invalid_atomic_ordering
}

struct Types {
    list: Rc<Vec<u8>>, //~ rc_buffer
    lock: Rc<Mutex<u8>>, //~ rc_mutex
    boxes: Box<Vec<u8>>, //~ box_collection
    twice: Rc<Box<u8>>, //~ redundant_allocation
    many: std::collections::LinkedList<u8>, //~ linkedlist
    fine: Rc<[u8]>,
    shared: Arc<Mutex<u8>>,
    complex: Vec<Vec<Box<(u32, u32, u32, Vec<Option<Box<dyn Fn(u32, Vec<u32>) -> Result<(), Vec<u8>>>>>)>>>, //~ type_complexity
    cell: UnsafeCell<u8>,
}

fn pointers(a: &Box<u8>, list: &Vec<u8>, m: &mut u32) { //~ borrowed_box ptr_arg
    println!("{a} {}", list.len());
    *m = *&1; //~ deref_addrof
}

fn cloned(x: Rc<u8>) {
    let _ = x.clone(); //~ clone_on_ref_ptr
    let _ = Rc::clone(&x);
}

fn woken(w: &std::task::Waker) {
    w.clone().wake(); //~ waker_clone_wake
    w.wake_by_ref();
}

async fn pinned() {
    let _ = Box::pin(async {}).await; //~ unnecessary_box_pin
}

unsafe fn made(s: &mut String) -> String {
    mem::replace(s, unsafe { mem::zeroed() }) //~ mem_replace_with_uninit invalid_value
}

fn function(f: fn(), g: fn(), a: *const dyn Fn(), b: *const dyn Fn()) {
    let _ = f == g; //~ unpredictable_function_pointer_comparisons
    let _ = a == b; //~ ambiguous_wide_pointer_comparisons
    let _ = function as usize; //~ function_casts_as_integer as_conversions
}

fn main() {}

fn summed() -> u32 {
    let all = vec![1, 2, 3];
    let mut sum = 0;
    for n in &all {
        sum += n;
    }
    sum
}

fn borrowed_vec() -> usize {
    let all = vec![1, 2, 3];
    takes_slice(&all)
}

fn takes_slice(all: &[u32]) -> usize {
    all.len()
}

fn same_value<Q: Eq + ?Sized>(a: &Q, b: &Q) -> bool {
    a == b
}

fn same_place(a: *const dyn std::fmt::Debug, b: *const dyn std::fmt::Debug) -> bool {
    a == b //~ ambiguous_wide_pointer_comparisons
}

struct List([u32; 2]);

impl std::ops::Deref for List {
    type Target = [u32];
    fn deref(&self) -> &[u32] {
        &self.0
    }
}

fn copied(list: &List, vec: Vec<u32>) -> usize {
    let a: Vec<u32> = list.iter().copied().collect();
    let b: Vec<u32> = vec.iter().copied().collect(); //~ iter_cloned_collect
    a.len() + b.len()
}
