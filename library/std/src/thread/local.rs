//! Thread-local values owned by a pthread TLS registry. The registry remains
//! available while user destructors run, including for keys without Drop.
use crate::sync::OnceLock;
use alloc_crate::boxed::Box;
use alloc_crate::vec::Vec;
use core::ffi::c_void;
use core::mem::ManuallyDrop;

unsafe extern "C" {
    fn __urc_tls_key_new(destroy: unsafe extern "C" fn(*mut c_void), key: *mut usize) -> i32;
    fn __urc_tls_get(key: usize) -> *mut c_void;
    fn __urc_tls_set(key: usize, value: *mut c_void) -> i32;
}

pub struct LocalKey<T: 'static> {
    init: fn() -> T,
}
// T is only created, accessed and destroyed on its owning thread. Rc and
// RefCell are valid TLS values, even though they cannot be shared by threads.
unsafe impl<T: 'static> Sync for LocalKey<T> {}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Initializing,
    Alive,
    Destroyed,
}
#[derive(Clone, Copy)]
struct Record {
    identity: usize,
    state: State,
    value: *mut c_void,
    needs_drop: bool,
    drop_value: unsafe fn(*mut c_void),
    free: unsafe fn(*mut c_void),
}
struct Registry {
    entries: Vec<Record>,
}
struct Entry<T>(ManuallyDrop<T>);
static REGISTRY_KEY: OnceLock<usize> = OnceLock::new();

fn registry_key() -> usize {
    *REGISTRY_KEY.get_or_init(|| {
        let mut key = 0;
        if unsafe { __urc_tls_key_new(destroy_registry, &mut key) } != 0 {
            crate::process::abort();
        }
        key
    })
}
fn set_registry(key: usize, pointer: *mut Registry) {
    if unsafe { __urc_tls_set(key, pointer.cast()) } != 0 {
        crate::process::abort();
    }
}
fn registry() -> *mut Registry {
    let key = registry_key();
    let mut pointer = unsafe { __urc_tls_get(key) }.cast::<Registry>();
    if pointer.is_null() {
        pointer = Box::into_raw(Box::new(Registry {
            entries: Vec::new(),
        }));
        set_registry(key, pointer);
    }
    pointer
}
unsafe fn drop_value<T>(pointer: *mut c_void) {
    unsafe {
        ManuallyDrop::drop(&mut (*pointer.cast::<Entry<T>>()).0);
    }
}
unsafe fn free_value<T>(pointer: *mut c_void) {
    unsafe {
        drop(Box::from_raw(pointer.cast::<Entry<T>>()));
    }
}
unsafe extern "C" fn destroy_registry(pointer: *mut c_void) {
    let registry = pointer.cast::<Registry>();
    // pthread clears the slot before invoking us. Keep it available until all
    // user destructors finish; those may access or initialize other keys.
    set_registry(registry_key(), registry);
    loop {
        let next = unsafe { &(*registry).entries }
            .iter()
            .rposition(|entry| entry.state == State::Alive && entry.needs_drop);
        let Some(index) = next else {
            break;
        };
        let record = unsafe { &(*registry).entries }[index];
        (unsafe { &mut (*registry).entries })[index].state = State::Destroyed;
        // No reference to the registry or vector survives the user callback:
        // a destructor can initialize more keys and grow that vector.
        unsafe {
            (record.drop_value)(record.value);
        }
    }
    set_registry(registry_key(), core::ptr::null_mut());
    let registry = unsafe { Box::from_raw(registry) };
    for record in &registry.entries {
        if !record.value.is_null() {
            // All Drop values were already destroyed. Keep no-Drop values
            // alive until now so they remain usable by every TLS destructor.
            unsafe {
                (record.free)(record.value);
            }
        }
    }
}

pub(super) fn cleanup_current() {
    // Normal return from Rust main does not call pthread_exit. Its startup
    // wrapper must run the same cleanup explicitly, without creating TLS.
    if let Some(&key) = REGISTRY_KEY.get() {
        let pointer = unsafe { __urc_tls_get(key) };
        if !pointer.is_null() {
            unsafe {
                destroy_registry(pointer);
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AccessError;
impl core::fmt::Display for AccessError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("already destroyed")
    }
}
impl core::error::Error for AccessError {}

impl<T: 'static> LocalKey<T> {
    pub const fn new(init: fn() -> T) -> Self {
        Self { init }
    }

    fn try_initialize_with<F, R>(
        &'static self,
        mut initial: Option<T>,
        f: F,
    ) -> Result<R, AccessError>
    where
        F: FnOnce(Option<T>, &T) -> R,
    {
        let registry = registry();
        let identity = self as *const Self as usize;
        let existing = unsafe { &(*registry).entries }
            .iter()
            .position(|entry| entry.identity == identity);
        let pointer = if let Some(index) = existing {
            let entry = unsafe { &(*registry).entries }[index];
            if entry.state != State::Alive {
                return Err(AccessError);
            }
            entry.value
        } else {
            let index = unsafe { &(*registry).entries }.len();
            unsafe { &mut (*registry).entries }.push(Record {
                identity,
                state: State::Initializing,
                value: core::ptr::null_mut(),
                needs_drop: core::mem::needs_drop::<T>(),
                drop_value: drop_value::<T>,
                free: free_value::<T>,
            });
            let value = match initial.take() {
                Some(value) => value,
                None => (self.init)(),
            };
            let pointer = Box::into_raw(Box::new(Entry(ManuallyDrop::new(value)))).cast();
            let entry = &mut (unsafe { &mut (*registry).entries })[index];
            entry.value = pointer;
            entry.state = State::Alive;
            pointer
        };
        let entry = unsafe { &*pointer.cast::<Entry<T>>() };
        Ok(f(initial, &entry.0))
    }

    pub(super) fn initialize_with<F, R>(&'static self, initial: T, f: F) -> R
    where
        F: FnOnce(Option<T>, &T) -> R,
    {
        self.try_initialize_with(Some(initial), f)
            .expect("cannot access thread local during destruction")
    }
    pub fn with<F, R>(&'static self, f: F) -> R
    where
        F: FnOnce(&T) -> R,
    {
        self.try_with(f)
            .expect("cannot access thread local during destruction")
    }
    pub fn try_with<F, R>(&'static self, f: F) -> Result<R, AccessError>
    where
        F: FnOnce(&T) -> R,
    {
        self.try_initialize_with(None, |_, value| f(value))
    }
}
