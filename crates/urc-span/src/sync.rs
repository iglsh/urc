//! Shared state that can be part of a compiler image (see [`crate::image`]).

use std::sync::atomic::{AtomicPtr, Ordering};
use std::sync::{LockResult, RwLock, RwLockWriteGuard};

/// A mutex whose state is plain words. The standard one refers to a system object on macOS,
/// which doesn't survive being written to a file.
#[derive(Default)]
pub struct Mutex<T>(RwLock<T>);

impl<T> Mutex<T> {
    pub const fn new(value: T) -> Self {
        Mutex(RwLock::new(value))
    }

    pub fn lock(&self) -> LockResult<RwLockWriteGuard<'_, T>> {
        self.0.write()
    }

    pub fn into_inner(self) -> LockResult<T> {
        self.0.into_inner()
    }
}

/// A table of the whole process, made on first use. It lives on the heap, so that an image
/// can hold it.
pub struct Global<T: 'static> {
    value: AtomicPtr<T>,
    make: fn() -> T,
}

impl<T: Send + Sync> Global<T> {
    pub const fn new(make: fn() -> T) -> Self {
        Global {
            value: AtomicPtr::new(std::ptr::null_mut()),
            make,
        }
    }

    #[inline]
    pub fn get(&self) -> &'static T {
        let value = self.value.load(Ordering::Acquire);
        if value.is_null() {
            return self.init();
        }
        // SAFETY: only `init` and an image set the pointer, to a value that is never freed.
        unsafe { &*value }
    }

    #[cold]
    fn init(&self) -> &'static T {
        let fresh = Box::into_raw(Box::new((self.make)()));
        let old = std::ptr::null_mut();
        match (self.value).compare_exchange(old, fresh, Ordering::AcqRel, Ordering::Acquire) {
            // SAFETY: `fresh` is a leaked box.
            Ok(_) => unsafe { &*fresh },
            Err(first) => {
                // SAFETY: `fresh` wasn't shared; `first` is another thread's leaked box.
                unsafe {
                    drop(Box::from_raw(fresh));
                    &*first
                }
            }
        }
    }
}

/// A [`Global`] of any type, as an image sees it.
pub trait Root: Sync {
    fn is_used(&self) -> bool;
    /// Where the table is; makes it if it has to.
    fn address(&self) -> usize;
    /// # Safety
    /// `address` came from the same root in a process running this very executable, and what
    /// it refers to is in memory again. Nothing has used the table in this process.
    unsafe fn restore(&self, address: usize);
}

impl<T: Send + Sync> Root for Global<T> {
    fn is_used(&self) -> bool {
        !self.value.load(Ordering::Acquire).is_null()
    }

    fn address(&self) -> usize {
        std::ptr::from_ref(self.get()) as usize
    }

    unsafe fn restore(&self, address: usize) {
        self.value.store(address as *mut T, Ordering::Release);
    }
}
