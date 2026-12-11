use core::marker::PhantomData;
use core::mem::MaybeUninit;

unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}

const TABLE: &[&str] = &["CARGO_TARGET_DIR", "", "héllo", "RUSTFLAGS"];
const EMPTY: &[&str] = &[];
const NONZERO: Option<core::num::NonZeroUsize> = core::num::NonZeroUsize::new(1);
const ZERO: Option<core::num::NonZeroUsize> = core::num::NonZeroUsize::new(0);
const fn names() -> &'static [&'static str] {
    let array: &[&str; 2] = &["borrow", "unsize"];
    array
}
const NAMES: &[&str] = names();
const WORDS: [(&str, u32); 2] = [("first", 17), ("second", 29)];
const REPEATED: [&str; 3] = ["repeat"; 3];
const NULL: *const u8 = 0usize as *const u8;
const MAP_FAILED: *mut u8 = -1isize as *mut u8;
const SIGN_EXTENDED: *const u8 = -1i8 as *const u8;
const ADDRESS: *const u8 = 0x1234usize as *const u8;
const RAW_NULL: *const u32 = core::ptr::null();
const RAW_VALUES: [u16; 3] = [17, 29, 41];
const RAW_SLICE: *const [u16] = core::ptr::slice_from_raw_parts(RAW_VALUES.as_ptr(), 3);
const RAW_EMPTY: *const [u8] = core::ptr::slice_from_raw_parts(core::ptr::null(), 0);

struct Pair<T> {
    value: T,
    count: usize,
}
const fn pair<T>(value: T, count: usize) -> Pair<T> {
    Pair { value, count }
}
const PAIR: Pair<&str> = pair("generic", 23);
const UPDATED: Pair<&str> = Pair {
    value: "updated",
    ..PAIR
};

struct Buffer<T>(T);
impl<T> Buffer<T> {
    const LAYOUT: std::alloc::Layout = {
        let layout = std::alloc::Layout::new::<Self>();
        assert!(layout.size() != 0, "buffer must have storage");
        layout
    };
}

struct Deferred {
    call: unsafe fn(*mut u8),
    data: MaybeUninit<[usize; 3]>,
    _marker: PhantomData<*mut ()>,
}
impl Deferred {
    const INITIAL: Self = {
        unsafe fn initialize(raw: *mut u8) {
            unsafe {
                *raw = 41;
            }
        }
        Self {
            call: initialize,
            data: MaybeUninit::uninit(),
            _marker: PhantomData,
        }
    };
}

fn add_one(value: u32) -> u32 {
    value + 1
}
fn add_two(value: u32) -> u32 {
    value + 2
}
const CALLBACKS: [fn(u32) -> u32; 2] = [add_one, add_two];
// Its initializer is the only reference to this function.
fn static_callback(value: u32) -> u32 {
    value * 3
}
static CALLBACK: fn(u32) -> u32 = static_callback;
static STATIC_TABLE: &[&str] = &["static", "table"];
#[repr(align(64))]
struct Aligned(u64);
static ALIGNED: Aligned = Aligned(123);
const ALIGNED_REF: &Aligned = &ALIGNED;

const fn symbol_name() -> &'static core::ffi::CStr {
    match core::ffi::CStr::from_bytes_with_nul(b"constant symbol\0") {
        Ok(name) => name,
        Err(_) => panic!("invalid symbol"),
    }
}
struct SymbolName(*const core::ffi::c_char);
unsafe impl Sync for SymbolName {}
// as_ptr borrows the unsized [c_char] tail inside CStr. Const evaluation
// must retain the incoming slice metadata through that field projection.
static SYMBOL_NAME: SymbolName = SymbolName(symbol_name().as_ptr());

fn main() {
    assert!(unsafe { core::ffi::CStr::from_ptr(SYMBOL_NAME.0) }.to_bytes() == b"constant symbol");
    assert!(RAW_NULL.is_null() && RAW_EMPTY.is_null());
    assert!(RAW_EMPTY.len() == 0 && RAW_SLICE.len() == 3);
    unsafe {
        assert!((*RAW_SLICE)[0] == 17 && (*RAW_SLICE)[2] == 41);
    }
    assert!(NULL.is_null());
    assert!(MAP_FAILED as usize == usize::MAX);
    assert!(SIGN_EXTENDED as usize == usize::MAX);
    assert!(ADDRESS as usize == 0x1234);
    assert!(NAMES.len() == 2 && NAMES[0].len() == 6 && NAMES[1].as_bytes()[0] == b'u');
    assert!(NONZERO.unwrap().get() == 1 && ZERO.is_none());
    assert!(TABLE.len() == 4 && TABLE[0].len() == 16 && TABLE[1].is_empty());
    assert!(TABLE[2].len() == 6 && TABLE[2].as_bytes()[1] == 0xc3);
    assert!(TABLE[3].as_bytes()[0] == b'R' && EMPTY.is_empty());
    assert!(WORDS[0].0.as_bytes()[0] == b'f' && WORDS[0].1 == 17);
    assert!(WORDS[1].0.len() == 6 && WORDS[1].1 == 29 && REPEATED[2].len() == 6);
    assert!(PAIR.value.len() == 7 && PAIR.count == 23);
    assert!(UPDATED.value.as_bytes()[0] == b'u' && UPDATED.count == 23);
    assert!(Buffer::<[u64; 19]>::LAYOUT.size() == 152);
    assert!(Buffer::<[u64; 19]>::LAYOUT.align() == 8);
    let mut value = 0;
    let deferred = Deferred::INITIAL;
    unsafe {
        (deferred.call)(&mut value);
    }
    assert!(value == 41);
    assert!(CALLBACKS[0](9) == 10 && CALLBACKS[1](9) == 11 && CALLBACK(7) == 21);
    assert!(STATIC_TABLE[0].as_bytes()[0] == b's' && STATIC_TABLE[1].len() == 5);
    assert!(ALIGNED_REF.0 == 123 && ALIGNED_REF as *const Aligned as usize % 64 == 0);
    unsafe {
        puts(b"constant relocations passed\0".as_ptr());
    }
}
