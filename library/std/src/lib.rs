//! URC Standard Library
//!
//! Clean, fast, and self-contained standard library layer for urc.
//! Re-exports core and alloc, and provides standard OS, I/O, path, and sync abstractions.

#![feature(allocator_api)]
#![no_std]
#![allow(unused_imports, dead_code, non_camel_case_types)]

extern crate alloc as alloc_crate;
extern crate self as std;

pub use core::*;
pub use alloc_crate::*;

// Native urc currently uses aborting panics. Core's panic entry points call
// this symbol through their `panic_impl` declaration.
#[panic_handler]
fn panic_impl(info: &core::panic::PanicInfo<'_>) -> ! {
    if panic::begin() && !panic::run_hook(info) {
        #[cfg(unix)]
        if __urc_test::record_panic(Some(format_args!("{}", info.message()))) {
            __urc_test::finish_panic();
        }
        use io::Write;
        let _ = io::stderr().write_fmt(format_args!("{info}\n"));
    }
    panic::finish()
}

#[rustc_builtin_macro]
#[macro_export]
macro_rules! print { ($($arg:tt)*) => {}; }
#[rustc_builtin_macro]
#[macro_export]
macro_rules! println { ($($arg:tt)*) => {}; }
#[rustc_builtin_macro]
#[macro_export]
macro_rules! eprint { ($($arg:tt)*) => {}; }
#[rustc_builtin_macro]
#[macro_export]
macro_rules! eprintln { ($($arg:tt)*) => {}; }

#[macro_export]
macro_rules! dbg {
    () => {
        $crate::eprintln!("[{}:{}:{}]", ::core::file!(), ::core::line!(), ::core::column!())
    };
    ($value:expr $(,)?) => {
        match $value {
            value => {
                $crate::eprintln!(
                    "[{}:{}:{}] {} = {:#?}",
                    ::core::file!(),
                    ::core::line!(),
                    ::core::column!(),
                    ::core::stringify!($value),
                    &value,
                );
                value
            }
        }
    };
    ($($value:expr),+ $(,)?) => {
        ($($crate::dbg!($value)),+,)
    };
}

pub mod borrow {
    pub use alloc_crate::borrow::*;
}

pub mod alloc {
    pub use core::alloc::*;
    pub use alloc_crate::alloc::*;
    #[derive(Copy, Clone, Default, Debug)]
    pub struct System;
    unsafe impl GlobalAlloc for System {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            unsafe extern "C" {
                fn malloc(size: usize) -> *mut u8;
                fn posix_memalign(out: *mut *mut u8, align: usize, size: usize) -> i32;
            }
            let pointer_align = core::mem::size_of::<*mut u8>();
            if layout.align() <= pointer_align {
                return unsafe { malloc(layout.size()) };
            }
            let align = if layout.align() < pointer_align { pointer_align } else { layout.align() };
            let mut pointer = core::ptr::null_mut();
            if unsafe { posix_memalign(&mut pointer, align, layout.size()) } == 0 {
                pointer
            } else {
                core::ptr::null_mut()
            }
        }
        unsafe fn dealloc(&self, ptr: *mut u8, _layout: Layout) {
            unsafe extern "C" { fn free(ptr: *mut u8); }
            unsafe { free(ptr) }
        }
    }
}

pub mod string {
    pub use alloc_crate::string::*;
}

pub mod vec {
    pub use alloc_crate::vec::*;
}

pub mod boxed {
    pub use alloc_crate::boxed::*;
}

pub mod rc {
    pub use alloc_crate::rc::*;
}

pub mod sync {
    pub use core::sync::*;

    pub mod atomic {
        pub use core::sync::atomic::*;
    }

    use core::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering};

    pub type LockResult<T> = Result<T, PoisonError<T>>;
    pub type TryLockResult<T> = Result<T, TryLockError<T>>;

    pub struct PoisonError<T> {
        data: T,
    }

    impl<T> PoisonError<T> {
        pub fn new(data: T) -> Self {
            Self { data }
        }
        pub fn into_inner(self) -> T {
            self.data
        }
        pub fn get_ref(&self) -> &T {
            &self.data
        }
        pub fn get_mut(&mut self) -> &mut T {
            &mut self.data
        }
    }

    impl<T> core::fmt::Debug for PoisonError<T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str("PoisonError { .. }")
        }
    }
    impl<T> core::fmt::Display for PoisonError<T> {
        fn fmt(&self,f:&mut core::fmt::Formatter<'_>)->core::fmt::Result {
            f.write_str("poisoned lock: another task failed inside")
        }
    }
    impl<T> core::error::Error for PoisonError<T> {}

    pub enum TryLockError<T> {
        Poisoned(PoisonError<T>),
        WouldBlock,
    }

    impl<T> core::fmt::Debug for TryLockError<T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match self {
                Self::Poisoned(_) => f.write_str("Poisoned(..)"),
                Self::WouldBlock => f.write_str("WouldBlock"),
            }
        }
    }
    impl<T> core::fmt::Display for TryLockError<T> {
        fn fmt(&self,f:&mut core::fmt::Formatter<'_>)->core::fmt::Result {
            f.write_str(match self {
                Self::Poisoned(_)=>"poisoned lock: another task failed inside",
                Self::WouldBlock=>"try_lock failed because the operation would block",
            })
        }
    }
    impl<T> core::error::Error for TryLockError<T> {
        #[allow(deprecated)]
        fn cause(&self)->Option<&dyn core::error::Error> {
            match self {Self::Poisoned(error)=>Some(error),Self::WouldBlock=>None}
        }
    }

    pub struct Mutex<T: ?Sized> {
        locked: AtomicBool,
        data: core::cell::UnsafeCell<T>,
    }

    unsafe impl<T: ?Sized + Send> Send for Mutex<T> {}
    unsafe impl<T: ?Sized + Send> Sync for Mutex<T> {}

    impl<T> Mutex<T> {
        pub const fn new(data: T) -> Self {
            Self {
                locked: AtomicBool::new(false),
                data: core::cell::UnsafeCell::new(data),
            }
        }

        pub fn into_inner(self) -> LockResult<T> {
            Ok(self.data.into_inner())
        }
    }

    impl<T: Default> Default for Mutex<T> {
        fn default() -> Self {
            Self::new(T::default())
        }
    }

    impl<T: ?Sized> Mutex<T> {
        pub fn lock(&self) -> LockResult<MutexGuard<'_, T>> {
            while self
                .locked
                .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_err()
            {
                while self.locked.load(Ordering::Relaxed) {
                    core::hint::spin_loop();
                }
            }
            Ok(MutexGuard {
                lock: self,
                _not_send: core::marker::PhantomData,
            })
        }

        pub fn try_lock(&self) -> TryLockResult<MutexGuard<'_, T>> {
            if self
                .locked
                .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
            {
                Ok(MutexGuard {
                    lock: self,
                    _not_send: core::marker::PhantomData,
                })
            } else {
                Err(TryLockError::WouldBlock)
            }
        }

        pub fn get_mut(&mut self) -> LockResult<&mut T> {
            Ok(self.data.get_mut())
        }

        pub fn is_poisoned(&self) -> bool {
            false
        }
    }

    impl<T: ?Sized + core::fmt::Debug> core::fmt::Debug for Mutex<T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match self.try_lock() {
                Ok(guard) => f.debug_struct("Mutex").field("data", &&*guard).finish(),
                Err(TryLockError::Poisoned(err)) => {
                    f.debug_struct("Mutex").field("data", &&**err.get_ref()).finish()
                }
                Err(TryLockError::WouldBlock) => {
                    struct LockedPlaceholder;
                    impl core::fmt::Debug for LockedPlaceholder {
                        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                            f.write_str("<locked>")
                        }
                    }
                    f.debug_struct("Mutex").field("data", &LockedPlaceholder).finish()
                }
            }
        }
    }

    pub struct MutexGuard<'a, T: ?Sized> {
        lock: &'a Mutex<T>,
        _not_send: core::marker::PhantomData<*mut ()>,
    }

    impl<T: ?Sized + core::fmt::Debug> core::fmt::Debug for MutexGuard<'_, T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            core::fmt::Debug::fmt(&**self, f)
        }
    }

    impl<T: ?Sized> core::ops::Deref for MutexGuard<'_, T> {
        type Target = T;
        fn deref(&self) -> &T {
            unsafe { &*self.lock.data.get() }
        }
    }

    impl<T: ?Sized> core::ops::DerefMut for MutexGuard<'_, T> {
        fn deref_mut(&mut self) -> &mut T {
            unsafe { &mut *self.lock.data.get() }
        }
    }

    impl<T: ?Sized> Drop for MutexGuard<'_, T> {
        fn drop(&mut self) {
            self.lock.locked.store(false, Ordering::Release);
        }
    }

    const WRITE_LOCKED: usize = 1usize << (usize::BITS - 1);

    pub struct RwLock<T: ?Sized> {
        state: AtomicUsize,
        data: core::cell::UnsafeCell<T>,
    }

    unsafe impl<T: ?Sized + Send> Send for RwLock<T> {}
    unsafe impl<T: ?Sized + Send + Sync> Sync for RwLock<T> {}

    impl<T> RwLock<T> {
        pub const fn new(data: T) -> Self {
            Self {
                state: AtomicUsize::new(0),
                data: core::cell::UnsafeCell::new(data),
            }
        }

        pub fn into_inner(self) -> LockResult<T> {
            Ok(self.data.into_inner())
        }
    }

    impl<T: Default> Default for RwLock<T> {
        fn default() -> Self {
            Self::new(T::default())
        }
    }

    impl<T: ?Sized> RwLock<T> {
        pub fn read(&self) -> LockResult<RwLockReadGuard<'_, T>> {
            loop {
                let state = self.state.load(Ordering::Relaxed);
                if state & WRITE_LOCKED != 0 {
                    core::hint::spin_loop();
                    continue;
                }
                if self
                    .state
                    .compare_exchange_weak(
                        state,
                        state + 1,
                        Ordering::Acquire,
                        Ordering::Relaxed,
                    )
                    .is_ok()
                {
                    return Ok(RwLockReadGuard { lock: self });
                }
            }
        }

        pub fn try_read(&self) -> TryLockResult<RwLockReadGuard<'_, T>> {
            let state = self.state.load(Ordering::Relaxed);
            if state & WRITE_LOCKED == 0
                && self
                    .state
                    .compare_exchange(state, state + 1, Ordering::Acquire, Ordering::Relaxed)
                    .is_ok()
            {
                Ok(RwLockReadGuard { lock: self })
            } else {
                Err(TryLockError::WouldBlock)
            }
        }

        pub fn write(&self) -> LockResult<RwLockWriteGuard<'_, T>> {
            while self
                .state
                .compare_exchange_weak(0, WRITE_LOCKED, Ordering::Acquire, Ordering::Relaxed)
                .is_err()
            {
                core::hint::spin_loop();
            }
            Ok(RwLockWriteGuard {
                lock: self,
                _not_send: core::marker::PhantomData,
            })
        }

        pub fn try_write(&self) -> TryLockResult<RwLockWriteGuard<'_, T>> {
            if self
                .state
                .compare_exchange(0, WRITE_LOCKED, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
            {
                Ok(RwLockWriteGuard {
                    lock: self,
                    _not_send: core::marker::PhantomData,
                })
            } else {
                Err(TryLockError::WouldBlock)
            }
        }

        pub fn get_mut(&mut self) -> LockResult<&mut T> {
            Ok(self.data.get_mut())
        }

        pub fn is_poisoned(&self) -> bool {
            false
        }
    }

    impl<T: ?Sized + core::fmt::Debug> core::fmt::Debug for RwLock<T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match self.try_read() {
                Ok(guard) => f.debug_struct("RwLock").field("data", &&*guard).finish(),
                Err(TryLockError::Poisoned(err)) => {
                    f.debug_struct("RwLock").field("data", &&**err.get_ref()).finish()
                }
                Err(TryLockError::WouldBlock) => {
                    struct LockedPlaceholder;
                    impl core::fmt::Debug for LockedPlaceholder {
                        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                            f.write_str("<locked>")
                        }
                    }
                    f.debug_struct("RwLock").field("data", &LockedPlaceholder).finish()
                }
            }
        }
    }

    pub struct RwLockReadGuard<'a, T: ?Sized> {
        lock: &'a RwLock<T>,
    }

    impl<T: ?Sized + core::fmt::Debug> core::fmt::Debug for RwLockReadGuard<'_, T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            core::fmt::Debug::fmt(&**self, f)
        }
    }

    impl<T: ?Sized> core::ops::Deref for RwLockReadGuard<'_, T> {
        type Target = T;
        fn deref(&self) -> &T {
            unsafe { &*self.lock.data.get() }
        }
    }

    impl<T: ?Sized> Drop for RwLockReadGuard<'_, T> {
        fn drop(&mut self) {
            self.lock.state.fetch_sub(1, Ordering::Release);
        }
    }

    pub struct RwLockWriteGuard<'a, T: ?Sized> {
        lock: &'a RwLock<T>,
        _not_send: core::marker::PhantomData<*mut ()>,
    }

    impl<T: ?Sized + core::fmt::Debug> core::fmt::Debug for RwLockWriteGuard<'_, T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            core::fmt::Debug::fmt(&**self, f)
        }
    }

    impl<T: ?Sized> core::ops::Deref for RwLockWriteGuard<'_, T> {
        type Target = T;
        fn deref(&self) -> &T {
            unsafe { &*self.lock.data.get() }
        }
    }

    impl<T: ?Sized> core::ops::DerefMut for RwLockWriteGuard<'_, T> {
        fn deref_mut(&mut self) -> &mut T {
            unsafe { &mut *self.lock.data.get() }
        }
    }

    impl<T: ?Sized> Drop for RwLockWriteGuard<'_, T> {
        fn drop(&mut self) {
            self.lock.state.store(0, Ordering::Release);
        }
    }

    pub struct Condvar {
        generation: AtomicUsize,
    }

    impl Default for Condvar {
        fn default() -> Self {
            Self::new()
        }
    }

    impl core::fmt::Debug for Condvar {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.pad("Condvar { .. }")
        }
    }

    impl Condvar {
        pub const fn new() -> Self {
            Self {
                generation: AtomicUsize::new(0),
            }
        }

        pub fn wait<'a, T: ?Sized>(
            &self,
            guard: MutexGuard<'a, T>,
        ) -> LockResult<MutexGuard<'a, T>> {
            let lock = guard.lock;
            let generation = self.generation.load(Ordering::Acquire);
            drop(guard);
            while self.generation.load(Ordering::Acquire) == generation {
                core::hint::spin_loop();
            }
            lock.lock()
        }

        pub fn wait_timeout<'a, T: ?Sized>(
            &self,
            guard: MutexGuard<'a, T>,
            timeout: core::time::Duration,
        ) -> LockResult<(MutexGuard<'a, T>, WaitTimeoutResult)> {
            let lock = guard.lock;
            let generation = self.generation.load(Ordering::Acquire);
            drop(guard);
            let start = crate::time::Instant::now();
            while start.elapsed() < timeout {
                if self.generation.load(Ordering::Acquire) != generation {
                    let guard = lock.lock().map_err(|e| PoisonError::new((e.into_inner(), WaitTimeoutResult(false))))?;
                    return Ok((guard, WaitTimeoutResult(false)));
                }
                crate::thread::yield_now();
            }
            let guard = lock.lock().map_err(|e| PoisonError::new((e.into_inner(), WaitTimeoutResult(true))))?;
            Ok((guard, WaitTimeoutResult(true)))
        }

        pub fn wait_timeout_while<'a, T, F>(
            &self,
            mut guard: MutexGuard<'a, T>,
            timeout: core::time::Duration,
            mut condition: F,
        ) -> LockResult<(MutexGuard<'a, T>, WaitTimeoutResult)>
        where F: FnMut(&mut T) -> bool,
        {
            let start = crate::time::Instant::now();
            loop {
                if !condition(&mut *guard) {
                    return Ok((guard, WaitTimeoutResult(false)));
                }
                let Some(remaining) = timeout.checked_sub(start.elapsed()) else {
                    return Ok((guard, WaitTimeoutResult(true)));
                };
                let (next, result) = self.wait_timeout(guard, remaining)?;
                guard = next;
                if result.timed_out() {
                    let timed_out = condition(&mut *guard);
                    return Ok((guard, WaitTimeoutResult(timed_out)));
                }
            }
        }

        pub fn notify_one(&self) {
            self.generation.fetch_add(1, Ordering::Release);
        }

        pub fn notify_all(&self) {
            self.generation.fetch_add(1, Ordering::Release);
        }
    }

    pub struct WaitTimeoutResult(bool);

    impl WaitTimeoutResult {
        pub fn timed_out(&self) -> bool {
            self.0
        }
    }

    pub use alloc_crate::sync::Weak;

    pub use alloc_crate::sync::Arc;

    impl From<&crate::ffi::OsStr> for Arc<crate::ffi::OsStr> {
        fn from(s: &crate::ffi::OsStr) -> Self {
            let arc_str = alloc_crate::sync::Arc::<str>::from(s.to_str().unwrap_or(""));
            let raw = alloc_crate::sync::Arc::into_raw(arc_str);
            unsafe { alloc_crate::sync::Arc::from_raw(raw as *const crate::ffi::OsStr) }
        }
    }
    impl From<crate::ffi::OsString> for Arc<crate::ffi::OsStr> {
        fn from(s: crate::ffi::OsString) -> Self {
            Self::from(s.as_os_str())
        }
    }
    impl<'a> From<alloc_crate::borrow::Cow<'a, crate::ffi::OsStr>> for Arc<crate::ffi::OsStr> {
        fn from(s: alloc_crate::borrow::Cow<'a, crate::ffi::OsStr>) -> Self {
            Self::from(s.as_ref())
        }
    }
    impl From<&crate::path::Path> for Arc<crate::path::Path> {
        fn from(s: &crate::path::Path) -> Self {
            let arc_str = alloc_crate::sync::Arc::<str>::from(s.to_str().unwrap_or(""));
            let raw = alloc_crate::sync::Arc::into_raw(arc_str);
            unsafe { alloc_crate::sync::Arc::from_raw(raw as *const crate::path::Path) }
        }
    }
    impl From<crate::path::PathBuf> for Arc<crate::path::Path> {
        fn from(s: crate::path::PathBuf) -> Self {
            Self::from(s.as_path())
        }
    }
    impl<'a> From<alloc_crate::borrow::Cow<'a, crate::path::Path>> for Arc<crate::path::Path> {
        fn from(s: alloc_crate::borrow::Cow<'a, crate::path::Path>) -> Self {
            Self::from(s.as_ref())
        }
    }

    pub struct Once {
        state: AtomicU8,
    }

    pub const ONCE_INIT: Once = Once::new();

    impl Once {
        pub const fn new() -> Self {
            Self {
                state: AtomicU8::new(0),
            }
        }

        pub fn call_once<F: FnOnce()>(&self, f: F) {
            if self
                .state
                .compare_exchange(0, 1, Ordering::Acquire, Ordering::Acquire)
                .is_ok()
            {
                f();
                self.state.store(2, Ordering::Release);
            } else {
                while self.state.load(Ordering::Acquire) != 2 {
                    core::hint::spin_loop();
                }
            }
        }

        pub fn is_completed(&self) -> bool {
            self.state.load(Ordering::Acquire) == 2
        }
    }

    pub struct OnceLock<T> {
        once: Once,
        value: core::cell::UnsafeCell<Option<T>>,
    }

    unsafe impl<T: Send + Sync> Sync for OnceLock<T> {}
    unsafe impl<T: Send> Send for OnceLock<T> {}

    impl<T> OnceLock<T> {
        pub const fn new() -> Self {
            Self {
                once: Once::new(),
                value: core::cell::UnsafeCell::new(None),
            }
        }

        pub fn get(&self) -> Option<&T> {
            if self.once.is_completed() {
                unsafe { (*self.value.get()).as_ref() }
            } else {
                None
            }
        }

        pub fn get_mut(&mut self) -> Option<&mut T> {
            if self.once.is_completed() {
                unsafe { (*self.value.get()).as_mut() }
            } else {
                None
            }
        }

        pub fn set(&self, value: T) -> Result<(), T> {
            let mut res = Err(value);
            self.once.call_once(|| {
                if let Err(val) = core::mem::replace(&mut res, Ok(())) {
                    unsafe { *self.value.get() = Some(val); }
                }
            });
            res
        }

        pub fn get_or_init<F: FnOnce() -> T>(&self, f: F) -> &T {
            self.once.call_once(|| {
                unsafe { *self.value.get() = Some(f()); }
            });
            self.get().unwrap()
        }

        pub fn get_or_try_init<F: FnOnce() -> Result<T, E>, E>(&self, f: F) -> Result<&T, E> {
            if let Some(val) = self.get() {
                return Ok(val);
            }
            let mut res = Ok(());
            self.once.call_once(|| {
                match f() {
                    Ok(val) => unsafe { *self.value.get() = Some(val); },
                    Err(e) => {
                        res = Err(e);
                    }
                }
            });
            match res {
                Ok(()) => Ok(self.get().unwrap()),
                Err(e) => Err(e),
            }
        }

        pub fn take(&mut self) -> Option<T> {
            if self.once.is_completed() {
                self.once = Once::new();
                unsafe { (*self.value.get()).take() }
            } else {
                None
            }
        }

        pub fn into_inner(mut self) -> Option<T> {
            self.take()
        }
    }

    impl<T> Default for OnceLock<T> {
        fn default() -> Self {
            Self::new()
        }
    }

    impl<T: core::fmt::Debug> core::fmt::Debug for OnceLock<T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            let mut d = f.debug_tuple("OnceLock");
            match self.get() {
                Some(v) => d.field(v).finish(),
                None => d.field(&format_args!("<uninit>")).finish(),
            }
        }
    }

    impl<T: Clone> Clone for OnceLock<T> {
        fn clone(&self) -> Self {
            let lock = Self::new();
            if let Some(val) = self.get() {
                let _ = lock.set(val.clone());
            }
            lock
        }
    }

    impl<T: PartialEq> PartialEq for OnceLock<T> {
        fn eq(&self, other: &Self) -> bool {
            self.get() == other.get()
        }
    }

    impl<T: Eq> Eq for OnceLock<T> {}

    mod lazy_lock;
    pub use lazy_lock::LazyLock;
    pub mod mpsc;
}

pub mod panic {
    pub use core::panic::*;
    use core::any::Any;
    use alloc_crate::boxed::Box;

    pub struct PanicHookInfo<'a> {
        payload: &'a (dyn Any + Send),
        location: Option<&'a core::panic::Location<'a>>,
    }

    impl PanicHookInfo<'_> {
        pub fn payload(&self) -> &(dyn Any + Send) { self.payload }
        pub fn payload_as_str(&self) -> Option<&str> {
            if let Some(message) = self.payload.downcast_ref::<&str>() {
                Some(message)
            } else {
                self.payload
                    .downcast_ref::<alloc_crate::string::String>()
                    .map(|message| message.as_str())
            }
        }

        pub fn location(&self) -> Option<&core::panic::Location<'_>> { self.location }
    }

    impl core::fmt::Display for PanicHookInfo<'_> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str("panicked")?;
            if let Some(location) = self.location { write!(f, " at {location}")?; }
            let message = self.payload_as_str().unwrap_or("Box<dyn Any>");
            write!(f, ": {message}")
        }
    }
    impl core::fmt::Debug for PanicHookInfo<'_> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            core::fmt::Display::fmt(self, f)
        }
    }

    type Hook = Box<dyn Fn(&PanicHookInfo<'_>) + Send + Sync + 'static>;
    static HOOK: crate::sync::RwLock<Option<Hook>> = crate::sync::RwLock::new(None);

    #[cfg(unix)]
    unsafe extern "C" {
        fn __urc_panic_begin() -> bool;
        fn __urc_panic_active() -> bool;
    }

    #[cfg(not(unix))]
    static PANICKING: core::sync::atomic::AtomicBool =
        core::sync::atomic::AtomicBool::new(false);

    pub(crate) fn begin() -> bool {
        #[cfg(unix)]
        { unsafe { __urc_panic_begin() } }
        #[cfg(not(unix))]
        { !PANICKING.swap(true, core::sync::atomic::Ordering::Relaxed) }
    }

    pub(crate) fn active() -> bool {
        #[cfg(unix)]
        { unsafe { __urc_panic_active() } }
        #[cfg(not(unix))]
        { PANICKING.load(core::sync::atomic::Ordering::Relaxed) }
    }

    pub(crate) fn finish() -> ! {
        #[cfg(unix)]
        crate::__urc_test::finish_panic();
        crate::process::abort()
    }

    pub(crate) fn run_hook(info: &core::panic::PanicInfo<'_>) -> bool {
        let hook = HOOK.read().unwrap();
        let Some(hook) = hook.as_ref() else { return false };
        let location = info.location();
        let message = info.message();
        if let Some(message) = message.as_str() {
            invoke_hook(hook, PanicHookInfo { payload: &message, location });
        } else {
            let message = alloc_crate::format!("{message}");
            invoke_hook(hook, PanicHookInfo { payload: &message, location });
        }
        true
    }

    fn invoke_hook(hook: &Hook, info: PanicHookInfo<'_>) {
        record_payload(info.payload_as_str());
        hook(&info);
    }

    fn record_payload(message: Option<&str>) -> bool {
        #[cfg(unix)]
        {
            match message {
                Some(message) => crate::__urc_test::record_panic(Some(format_args!("{message}"))),
                None => crate::__urc_test::record_panic(None),
            }
        }
        #[cfg(not(unix))]
        { let _ = message; false }
    }

    #[track_caller]
    pub fn panic_any<M: Any + Send + 'static>(message: M) -> ! {
        if begin() {
            let info = PanicHookInfo {
                payload: &message,
                location: Some(core::panic::Location::caller()),
            };
            let hook = HOOK.read().unwrap();
            if let Some(hook) = hook.as_ref() {
                invoke_hook(hook, info);
            } else if !record_payload(info.payload_as_str()) {
                crate::eprintln!("{info}");
            }
        }
        finish()
    }

    pub fn set_hook(hook: Hook) {
        assert!(!active(), "cannot modify the panic hook from a panicking thread");
        let previous = HOOK.write().unwrap().replace(hook);
        drop(previous);
    }

    pub fn take_hook() -> Hook {
        assert!(!active(), "cannot modify the panic hook from a panicking thread");
        let previous = HOOK.write().unwrap().take();
        previous.unwrap_or_else(|| Box::new(|info| crate::eprintln!("{info}")))
    }

    // These are the same core auto traits and wrapper that Rust std exports.
    // Independent blanket traits both reject valid `dyn Error + UnwindSafe`
    // objects and lose the negative impls for &mut T and UnsafeCell<T>.
    pub use core::panic::{AssertUnwindSafe, RefUnwindSafe, UnwindSafe};

    pub fn catch_unwind<F: FnOnce() -> R + UnwindSafe, R>(f: F) -> Result<R, Box<dyn Any + Send + 'static>> {
        Ok(f())
    }

    pub fn resume_unwind(payload: Box<dyn Any + Send + 'static>) -> ! {
        // In abort mode the payload is never unwound or destroyed.
        let payload = core::mem::ManuallyDrop::new(payload);
        if begin() {
            let info = PanicHookInfo { payload: &**payload, location: None };
            record_payload(info.payload_as_str());
        }
        finish()
    }
}

pub mod error {
    pub use core::error::*;
    pub use core::str::{ParseBoolError, Utf8Error};
    pub use core::num::{IntErrorKind, ParseFloatError, ParseIntError, TryFromIntError};
    pub use core::char::{DecodeUtf16Error, ParseCharError};
    pub use alloc_crate::string::{FromUtf16Error, FromUtf8Error};
}

pub mod backtrace {
    use core::fmt;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum BacktraceStatus {
        Unsupported,
        Disabled,
        Captured,
    }

    pub struct Backtrace {
        _inner: (),
    }

    impl Backtrace {
        pub fn capture() -> Backtrace {
            Backtrace { _inner: () }
        }

        pub fn force_capture() -> Backtrace {
            Backtrace { _inner: () }
        }

        pub fn disabled() -> Backtrace {
            Backtrace { _inner: () }
        }

        pub fn status(&self) -> BacktraceStatus {
            BacktraceStatus::Unsupported
        }
    }

    impl Default for Backtrace {
        fn default() -> Self {
            Self::capture()
        }
    }

    impl fmt::Debug for Backtrace {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.pad("<backtrace disabled>")
        }
    }

    impl fmt::Display for Backtrace {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.pad("<backtrace disabled>")
        }
    }
}

pub mod io {
    use alloc_crate::string::String;
    use alloc_crate::vec::Vec;

    mod error;
    pub use error::Error;

    #[derive(Copy, Clone, Debug, PartialEq, Eq)]
    pub enum ErrorKind {
        NotFound,
        PermissionDenied,
        ConnectionRefused,
        ConnectionReset,
        ConnectionAborted,
        NotConnected,
        AddrInUse,
        AddrNotAvailable,
        BrokenPipe,
        AlreadyExists,
        WouldBlock,
        InvalidInput,
        InvalidData,
        TimedOut,
        WriteZero,
        Interrupted,
        UnexpectedEof,
        Unsupported,
        OutOfMemory,
        DirectoryNotEmpty,
        ReadOnlyFilesystem,
        FilesystemLoop,
        StaleNetworkFileHandle,
        InvalidFilename,
        ArgumentListTooLong,
        NetworkDown,
        NetworkUnreachable,
        HostUnreachable,
        StorageFull,
        NotADirectory,
        IsADirectory,
        NotSeekable,
        QuotaExceeded,
        FileTooLarge,
        ResourceBusy,
        ExecutableFileBusy,
        Deadlock,
        CrossesDevices,
        TooManyLinks,
        InProgress,
        TooManyOpenFiles,
        Uncategorized,
        Other,
    }

    impl ErrorKind {
        pub fn as_str(&self) -> &'static str {
            match self {
                ErrorKind::NotFound => "entity not found",
                ErrorKind::PermissionDenied => "permission denied",
                ErrorKind::ConnectionRefused => "connection refused",
                ErrorKind::ConnectionReset => "connection reset",
                ErrorKind::ConnectionAborted => "connection aborted",
                ErrorKind::NotConnected => "not connected",
                ErrorKind::AddrInUse => "address in use",
                ErrorKind::AddrNotAvailable => "address not available",
                ErrorKind::BrokenPipe => "broken pipe",
                ErrorKind::AlreadyExists => "entity already exists",
                ErrorKind::WouldBlock => "operation would block",
                ErrorKind::InvalidInput => "invalid input parameter",
                ErrorKind::InvalidData => "invalid data",
                ErrorKind::TimedOut => "timed out",
                ErrorKind::WriteZero => "write zero",
                ErrorKind::Interrupted => "operation interrupted",
                ErrorKind::UnexpectedEof => "unexpected end of file",
                ErrorKind::Unsupported => "unsupported",
                ErrorKind::OutOfMemory => "out of memory",
                ErrorKind::DirectoryNotEmpty => "directory not empty",
                ErrorKind::ReadOnlyFilesystem => "read-only filesystem or storage medium",
                ErrorKind::FilesystemLoop => "filesystem loop or indirection limit (e.g. symlink loop)",
                ErrorKind::StaleNetworkFileHandle => "stale network file handle",
                ErrorKind::InvalidFilename => "invalid filename",
                ErrorKind::ArgumentListTooLong => "argument list too long",
                ErrorKind::NetworkDown => "network down",
                ErrorKind::NetworkUnreachable => "network unreachable",
                ErrorKind::HostUnreachable => "host unreachable",
                ErrorKind::StorageFull => "no storage space",
                ErrorKind::NotADirectory => "not a directory",
                ErrorKind::IsADirectory => "is a directory",
                ErrorKind::NotSeekable => "seek on unseekable file",
                ErrorKind::QuotaExceeded => "quota exceeded",
                ErrorKind::FileTooLarge => "file too large",
                ErrorKind::ResourceBusy => "resource busy",
                ErrorKind::ExecutableFileBusy => "executable file busy",
                ErrorKind::Deadlock => "deadlock",
                ErrorKind::CrossesDevices => "cross-device link or rename",
                ErrorKind::TooManyLinks => "too many links",
                ErrorKind::InProgress => "in progress",
                ErrorKind::TooManyOpenFiles => "too many open files",
                ErrorKind::Uncategorized => "uncategorized error",
                ErrorKind::Other => "other error",
            }
        }
    }

    pub mod prelude {
        pub use super::{BufRead, Read, Seek, Write};
    }

    pub type Result<T> = core::result::Result<T, Error>;

    pub fn read_to_string<R: Read>(mut reader: R) -> Result<String> {
        let mut text = String::new();
        reader.read_to_string(&mut text)?;
        Ok(text)
    }

    pub trait Read {
        fn read(&mut self, buf: &mut [u8]) -> Result<usize>;
        fn read_to_end(&mut self, buf: &mut Vec<u8>) -> Result<usize> {
            let start = buf.len();
            let mut scratch = [0u8; 8192];
            loop {
                match self.read(&mut scratch) {
                    Ok(0) => return Ok(buf.len() - start),
                    Ok(n) => buf.extend_from_slice(&scratch[..n]),
                    Err(e) if e.kind() == ErrorKind::Interrupted => {},
                    Err(e) => return Err(e),
                }
            }
        }
        fn read_to_string(&mut self, buf: &mut String) -> Result<usize> {
            let mut bytes = Vec::new();
            let result = self.read_to_end(&mut bytes);
            match String::from_utf8(bytes) {
                Ok(text) => { buf.push_str(&text); result }
                Err(_) => result.and_then(|_| Err(Error::message(ErrorKind::InvalidData, "stream did not contain valid UTF-8"))),
            }
        }
        fn read_vectored(&mut self, bufs: &mut [IoSliceMut<'_>]) -> Result<usize> {
            for b in bufs {
                if !b.is_empty() {
                    return self.read(b);
                }
            }
            Ok(0)
        }
        fn read_exact(&mut self, mut buf: &mut [u8]) -> Result<()> {
            while !buf.is_empty() {
                match self.read(buf) {
                    Ok(0) => break,
                    Ok(n) => {
                        let tmp = buf;
                        buf = &mut tmp[n..];
                    }
                    Err(e) if e.kind() == ErrorKind::Interrupted => {},
                    Err(e) => return Err(e),
                }
            }
            if !buf.is_empty() {
                Err(Error::message(ErrorKind::UnexpectedEof, "failed to fill whole buffer"))
            } else {
                Ok(())
            }
        }
        fn bytes(self) -> Bytes<Self>
        where
            Self: Sized,
        {
            Bytes { inner: self }
        }
        fn by_ref(&mut self) -> &mut Self
        where
            Self: Sized,
        {
            self
        }
        fn take(self, limit: u64) -> Take<Self>
        where
            Self: Sized,
        {
            Take { inner: self, limit }
        }
        fn chain<R: Read>(self, next: R) -> Chain<Self, R>
        where Self: Sized,
        {
            Chain { first: self, second: next, done_first: false }
        }
    }

    #[derive(Clone, Copy, Debug, Default)]
    pub struct Empty;
    pub const fn empty() -> Empty { Empty }
    impl Read for Empty {
        fn read(&mut self, _: &mut [u8]) -> Result<usize> { Ok(0) }
    }
    impl BufRead for Empty {
        fn fill_buf(&mut self) -> Result<&[u8]> { Ok(&[]) }
        fn consume(&mut self, _: usize) {}
    }
    impl Seek for Empty {
        fn seek(&mut self, _: SeekFrom) -> Result<u64> { Ok(0) }
    }

    #[derive(Clone, Copy, Debug)]
    pub struct Repeat { byte: u8 }
    pub const fn repeat(byte: u8) -> Repeat { Repeat { byte } }
    impl Read for Repeat {
        fn read(&mut self, buf: &mut [u8]) -> Result<usize> {
            buf.fill(self.byte);
            Ok(buf.len())
        }
    }

    #[derive(Clone, Copy, Debug, Default)]
    pub struct Sink;
    pub const fn sink() -> Sink { Sink }
    impl Write for Sink {
        fn write(&mut self, buf: &[u8]) -> Result<usize> { Ok(buf.len()) }
        fn flush(&mut self) -> Result<()> { Ok(()) }
    }

    #[derive(Clone, Debug)]
    pub struct Chain<A, B> { first: A, second: B, done_first: bool }
    impl<A, B> Chain<A, B> {
        pub fn get_ref(&self) -> (&A, &B) { (&self.first, &self.second) }
        pub fn get_mut(&mut self) -> (&mut A, &mut B) { (&mut self.first, &mut self.second) }
        pub fn into_inner(self) -> (A, B) { (self.first, self.second) }
    }
    impl<A: Read, B: Read> Read for Chain<A, B> {
        fn read(&mut self, buf: &mut [u8]) -> Result<usize> {
            if !self.done_first {
                let n = self.first.read(buf)?;
                if n != 0 || buf.is_empty() { return Ok(n); }
                self.done_first = true;
            }
            self.second.read(buf)
        }
    }

    pub struct Bytes<R> {
        inner: R,
    }

    impl<R: Read> Iterator for Bytes<R> {
        type Item = Result<u8>;
        fn next(&mut self) -> Option<Result<u8>> {
            let mut byte = 0;
            loop {
                return match self.inner.read(core::slice::from_mut(&mut byte)) {
                    Ok(0) => None,
                    Ok(..) => Some(Ok(byte)),
                    Err(ref e) if e.kind() == ErrorKind::Interrupted => continue,
                    Err(e) => Some(Err(e)),
                };
            }
        }
    }

    #[derive(Debug)]
    pub struct Take<R> {
        inner: R,
        limit: u64,
    }

    impl<R> Take<R> {
        pub fn limit(&self) -> u64 { self.limit }
        pub fn set_limit(&mut self, limit: u64) { self.limit = limit; }
        pub fn get_ref(&self) -> &R { &self.inner }
        pub fn get_mut(&mut self) -> &mut R { &mut self.inner }
        pub fn into_inner(self) -> R { self.inner }
    }

    impl<R: Read> Read for Take<R> {
        fn read(&mut self, buf: &mut [u8]) -> Result<usize> {
            if self.limit == 0 {
                return Ok(0);
            }
            let max = core::cmp::min(buf.len() as u64, self.limit) as usize;
            let n = self.inner.read(&mut buf[..max])?;
            self.limit -= n as u64;
            Ok(n)
        }
    }

    pub trait BufRead: Read {
        fn fill_buf(&mut self) -> Result<&[u8]>;
        fn consume(&mut self, amount: usize);
        fn read_until(&mut self, delimiter: u8, buf: &mut Vec<u8>) -> Result<usize> {
            let mut total = 0;
            loop {
                let available = match self.fill_buf() {
                    Ok(bytes) => bytes,
                    Err(error) if error.kind() == ErrorKind::Interrupted => continue,
                    Err(error) => return Err(error),
                };
                let end = available.iter().position(|&byte| byte == delimiter);
                let len = end.map_or(available.len(), |index| index + 1);
                buf.extend_from_slice(&available[..len]);
                self.consume(len);
                total += len;
                if end.is_some() || len == 0 { return Ok(total); }
            }
        }
        fn read_line(&mut self, buf: &mut String) -> Result<usize> {
            let mut bytes = Vec::new();
            let result = self.read_until(b'\n', &mut bytes);
            match core::str::from_utf8(&bytes) {
                Ok(text) => { buf.push_str(text); result }
                Err(_) => match result {
                    Err(error) => Err(error),
                    Ok(_) => Err(Error::new(ErrorKind::InvalidData, "stream did not contain valid UTF-8")),
                },
            }
        }
        fn lines(self) -> Lines<Self> where Self: Sized {
            Lines { inner: self }
        }
    }

    impl<R: BufRead> BufRead for Take<R> {
        fn fill_buf(&mut self) -> Result<&[u8]> {
            if self.limit == 0 {
                return Ok(&[]);
            }
            let bytes = self.inner.fill_buf()?;
            Ok(&bytes[..core::cmp::min(bytes.len() as u64, self.limit) as usize])
        }

        fn consume(&mut self, amount: usize) {
            let amount = core::cmp::min(amount as u64, self.limit);
            self.limit -= amount;
            self.inner.consume(amount as usize);
        }
    }

    #[derive(Debug)]
    pub struct Lines<R> { inner: R }
    impl<R: BufRead> Iterator for Lines<R> {
        type Item = Result<String>;
        fn next(&mut self) -> Option<Self::Item> {
            let mut line = String::new();
            match self.inner.read_line(&mut line) {
                Ok(0) => None,
                Ok(_) => {
                    if line.ends_with('\n') {
                        line.pop();
                        if line.ends_with('\r') { line.pop(); }
                    }
                    Some(Ok(line))
                }
                Err(error) => Some(Err(error)),
            }
        }
    }

    pub trait Write {
        fn write(&mut self, buf: &[u8]) -> Result<usize>;
        fn flush(&mut self) -> Result<()>;
        fn by_ref(&mut self) -> &mut Self
        where
            Self: Sized,
        {
            self
        }
        fn write_vectored(&mut self, bufs: &[IoSlice<'_>]) -> Result<usize> {
            for b in bufs {
                if !b.is_empty() {
                    return self.write(b);
                }
            }
            Ok(0)
        }
        fn write_all(&mut self, mut buf: &[u8]) -> Result<()> {
            while !buf.is_empty() {
                match self.write(buf) {
                    Ok(0) => return Err(Error::message(ErrorKind::WriteZero, "failed to write whole buffer")),
                    Ok(n) => buf = &buf[n..],
                    Err(e) if e.kind() == ErrorKind::Interrupted => {},
                    Err(e) => return Err(e),
                }
            }
            Ok(())
        }
        fn write_fmt(&mut self, fmt: core::fmt::Arguments<'_>) -> Result<()> {
            struct Adapter<'a,W: Write+?Sized> {writer:&'a mut W,error:Option<Error>}
            impl<W: Write+?Sized> core::fmt::Write for Adapter<'_,W> {
                fn write_str(&mut self,text:&str)->core::fmt::Result {
                    match self.writer.write_all(text.as_bytes()) {
                        Ok(())=>Ok(()),
                        Err(error)=>{self.error=Some(error);Err(core::fmt::Error)}
                    }
                }
            }
            let mut adapter=Adapter {writer:self,error:None};
            match core::fmt::write(&mut adapter,fmt) {
                Ok(())=>Ok(()),
                Err(_)=>match adapter.error {
                    Some(error)=>Err(error),
                    None=>panic!("a formatting trait implementation returned an error when the underlying stream did not"),
                },
            }
        }
    }

    pub trait Seek {
        fn seek(&mut self, pos: SeekFrom) -> Result<u64>;
        fn seek_relative(&mut self, offset: i64) -> Result<()> {
            self.seek(SeekFrom::Current(offset)).map(|_| ())
        }
        fn rewind(&mut self) -> Result<()> {
            self.seek(SeekFrom::Start(0)).map(|_| ())
        }
        fn stream_position(&mut self) -> Result<u64> {
            self.seek(SeekFrom::Current(0))
        }
    }

    impl Read for &[u8] {
        fn read(&mut self, buf: &mut [u8]) -> Result<usize> {
            let n = core::cmp::min(self.len(), buf.len());
            buf[..n].copy_from_slice(&self[..n]);
            *self = &self[n..];
            Ok(n)
        }
    }

    impl BufRead for &[u8] {
        fn fill_buf(&mut self) -> Result<&[u8]> { Ok(*self) }
        fn consume(&mut self, amount: usize) {
            *self = &self[core::cmp::min(amount, self.len())..];
        }
    }

    impl Write for Vec<u8> {
        fn write(&mut self, buf: &[u8]) -> Result<usize> {
            self.extend_from_slice(buf);
            Ok(buf.len())
        }
        fn flush(&mut self) -> Result<()> { Ok(()) }
    }

    pub struct BufReader<R> {
        inner: R,
        buf: Vec<u8>,
        pos: usize,
        filled: usize,
    }

    impl<R> BufReader<R> {
        pub fn new(inner: R) -> Self { Self::with_capacity(8192, inner) }
        pub fn with_capacity(cap: usize, inner: R) -> Self {
            Self { inner, buf: alloc_crate::vec![0; cap], pos: 0, filled: 0 }
        }
        pub fn get_ref(&self) -> &R { &self.inner }
        pub fn get_mut(&mut self) -> &mut R { &mut self.inner }
        pub fn into_inner(self) -> R { self.inner }
        pub fn buffer(&self) -> &[u8] { &self.buf[self.pos..self.filled] }
        pub fn capacity(&self) -> usize { self.buf.len() }
    }

    pub fn copy<R: ?Sized + Read, W: ?Sized + Write>(reader: &mut R, writer: &mut W) -> Result<u64> {
        let mut buf = [0u8; 8192];
        let mut written = 0;
        loop {
            let len = match reader.read(&mut buf) {
                Ok(0) => return Ok(written),
                Ok(len) => len,
                Err(ref e) if e.kind() == ErrorKind::Interrupted => continue,
                Err(e) => return Err(e),
            };
            writer.write_all(&buf[..len])?;
            written += len as u64;
        }
    }

    impl<R: Read> Read for BufReader<R> {
        fn read(&mut self, buf: &mut [u8]) -> Result<usize> {
            if self.pos == self.filled && buf.len() >= self.buf.len() {
                self.pos = 0;
                self.filled = 0;
                return self.inner.read(buf);
            }
            let available = self.fill_buf()?;
            let len = available.len().min(buf.len());
            buf[..len].copy_from_slice(&available[..len]);
            self.consume(len);
            Ok(len)
        }
    }

    impl<R: Read> BufRead for BufReader<R> {
        fn fill_buf(&mut self) -> Result<&[u8]> {
            if self.pos == self.filled {
                self.filled = self.inner.read(&mut self.buf)?;
                self.pos = 0;
            }
            Ok(self.buffer())
        }
        fn consume(&mut self, amount: usize) {
            self.pos += amount.min(self.filled - self.pos);
        }
    }

    impl<R: Seek> BufReader<R> {
        pub fn seek_relative(&mut self, offset: i64) -> Result<()> {
            let position = self.pos as i128 + offset as i128;
            if position >= 0 && position <= self.filled as i128 {
                self.pos = position as usize;
                Ok(())
            } else {
                self.seek(SeekFrom::Current(offset)).map(|_| ())
            }
        }
    }

    impl<R: Seek> Seek for BufReader<R> {
        fn seek(&mut self, pos: SeekFrom) -> Result<u64> {
            let result = if let SeekFrom::Current(offset) = pos {
                let unread = (self.filled - self.pos) as i64;
                if let Some(adjusted) = offset.checked_sub(unread) {
                    self.inner.seek(SeekFrom::Current(adjusted))?
                } else {
                    self.inner.seek(SeekFrom::Current(-unread))?;
                    self.pos = 0;
                    self.filled = 0;
                    self.inner.seek(pos)?
                }
            } else {
                self.inner.seek(pos)?
            };
            self.pos = 0;
            self.filled = 0;
            Ok(result)
        }

        fn seek_relative(&mut self, offset: i64) -> Result<()> {
            BufReader::seek_relative(self, offset)
        }

        fn stream_position(&mut self) -> Result<u64> {
            let unread = (self.filled - self.pos) as u64;
            Ok(self.inner.stream_position()?.checked_sub(unread)
                .expect("overflow when subtracting remaining buffer size from inner stream position"))
        }
    }

    impl<R: Read + ?Sized> Read for &mut R {
        fn read(&mut self, buf: &mut [u8]) -> Result<usize> { (**self).read(buf) }
    }
    impl<W: Write + ?Sized> Write for &mut W {
        fn write(&mut self, buf: &[u8]) -> Result<usize> { (**self).write(buf) }
        fn flush(&mut self) -> Result<()> { (**self).flush() }
    }
    impl Write for &mut [u8] {
        fn write(&mut self, buf: &[u8]) -> Result<usize> {
            let len = self.len().min(buf.len());
            let (head, tail) = core::mem::take(self).split_at_mut(len);
            head.copy_from_slice(&buf[..len]);
            *self = tail;
            Ok(len)
        }
        fn flush(&mut self) -> Result<()> { Ok(()) }
    }
    impl<B: BufRead + ?Sized> BufRead for &mut B {
        fn fill_buf(&mut self) -> Result<&[u8]> { (**self).fill_buf() }
        fn consume(&mut self, amount: usize) { (**self).consume(amount); }
    }

    impl<R: Read + ?Sized> Read for alloc_crate::boxed::Box<R> {
        fn read(&mut self, buf: &mut [u8]) -> Result<usize> { (**self).read(buf) }
    }
    impl<W: Write + ?Sized> Write for alloc_crate::boxed::Box<W> {
        fn write(&mut self, buf: &[u8]) -> Result<usize> { (**self).write(buf) }
        fn flush(&mut self) -> Result<()> { (**self).flush() }
    }
    impl<B: BufRead + ?Sized> BufRead for alloc_crate::boxed::Box<B> {
        fn fill_buf(&mut self) -> Result<&[u8]> { (**self).fill_buf() }
        fn consume(&mut self, amount: usize) { (**self).consume(amount); }
    }
    impl<S: Seek + ?Sized> Seek for &mut S {
        fn seek(&mut self, pos: SeekFrom) -> Result<u64> { (**self).seek(pos) }
        fn seek_relative(&mut self, offset: i64) -> Result<()> { (**self).seek_relative(offset) }
        fn rewind(&mut self) -> Result<()> { (**self).rewind() }
        fn stream_position(&mut self) -> Result<u64> { (**self).stream_position() }
    }
    impl<S: Seek + ?Sized> Seek for alloc_crate::boxed::Box<S> {
        fn seek(&mut self, pos: SeekFrom) -> Result<u64> { (**self).seek(pos) }
        fn seek_relative(&mut self, offset: i64) -> Result<()> { (**self).seek_relative(offset) }
        fn rewind(&mut self) -> Result<()> { (**self).rewind() }
        fn stream_position(&mut self) -> Result<u64> { (**self).stream_position() }
    }

    #[derive(Copy, Clone, PartialEq, Eq, Debug)]
    pub enum SeekFrom {
        Start(u64),
        End(i64),
        Current(i64),
    }

    pub struct Cursor<T> {
        inner: T,
        pos: u64,
    }

    impl<T: Clone> Clone for Cursor<T> {
        fn clone(&self) -> Self {
            Self { inner: self.inner.clone(), pos: self.pos }
        }
    }
    impl<T: Default> Default for Cursor<T> {
        fn default() -> Self {
            Self { inner: T::default(), pos: 0 }
        }
    }
    impl<T: core::fmt::Debug> core::fmt::Debug for Cursor<T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.debug_struct("Cursor").field("inner", &self.inner).field("pos", &self.pos).finish()
        }
    }

    impl<T> Cursor<T> {
        pub const fn new(inner: T) -> Self {
            Self { inner, pos: 0 }
        }
        pub fn get_ref(&self) -> &T {
            &self.inner
        }
        pub fn get_mut(&mut self) -> &mut T {
            &mut self.inner
        }
        pub fn into_inner(self) -> T {
            self.inner
        }
        pub fn position(&self) -> u64 {
            self.pos
        }
        pub fn set_position(&mut self, pos: u64) {
            self.pos = pos;
        }
    }

    impl<T: AsRef<[u8]>> Read for Cursor<T> {
        fn read(&mut self, buf: &mut [u8]) -> Result<usize> {
            let slice = self.inner.as_ref();
            if self.pos >= slice.len() as u64 {
                return Ok(0);
            }
            let avail = &slice[self.pos as usize..];
            let n = core::cmp::min(avail.len(), buf.len());
            buf[..n].copy_from_slice(&avail[..n]);
            self.pos += n as u64;
            Ok(n)
        }
    }

    impl<T: AsRef<[u8]>> BufRead for Cursor<T> {
        fn fill_buf(&mut self) -> Result<&[u8]> {
            let slice = self.inner.as_ref();
            let pos = core::cmp::min(self.pos, slice.len() as u64) as usize;
            Ok(&slice[pos..])
        }
        fn consume(&mut self, amount: usize) {
            self.pos += amount as u64;
        }
    }

    impl<T: AsRef<[u8]>> Seek for Cursor<T> {
        fn seek(&mut self, pos: SeekFrom) -> Result<u64> {
            let next = match pos {
                SeekFrom::Start(n) => Some(n),
                SeekFrom::Current(n) => self.pos.checked_add_signed(n),
                SeekFrom::End(n) => (self.inner.as_ref().len() as u64).checked_add_signed(n),
            };
            self.pos = next.ok_or_else(|| {
                Error::new(ErrorKind::InvalidInput, "invalid seek to a negative or overflowing position")
            })?;
            Ok(self.pos)
        }

        fn stream_position(&mut self) -> Result<u64> {
            Ok(self.pos)
        }
    }

    impl Write for Cursor<&mut [u8]> {
        fn write(&mut self, buf: &[u8]) -> Result<usize> {
            let slice = &mut self.inner[..];
            if self.pos >= slice.len() as u64 {
                return Ok(0);
            }
            let pos = self.pos as usize;
            let amt = core::cmp::min(slice.len() - pos, buf.len());
            slice[pos..pos + amt].copy_from_slice(&buf[..amt]);
            self.pos += amt as u64;
            Ok(amt)
        }
        fn flush(&mut self) -> Result<()> {
            Ok(())
        }
    }

    impl<A: alloc_crate::alloc::Allocator> Write for Cursor<alloc_crate::vec::Vec<u8, A>> {
        fn write(&mut self, buf: &[u8]) -> Result<usize> {
            let pos = self.pos as usize;
            if pos < self.inner.len() {
                let amt = core::cmp::min(self.inner.len() - pos, buf.len());
                self.inner[pos..pos + amt].copy_from_slice(&buf[..amt]);
                self.pos += amt as u64;
                if amt < buf.len() {
                    self.inner.extend_from_slice(&buf[amt..]);
                    self.pos += (buf.len() - amt) as u64;
                }
            } else {
                self.inner.resize(pos, 0);
                self.inner.extend_from_slice(buf);
                self.pos += buf.len() as u64;
            }
            Ok(buf.len())
        }
        fn flush(&mut self) -> Result<()> {
            Ok(())
        }
    }

    impl<A: alloc_crate::alloc::Allocator> Write for Cursor<&mut alloc_crate::vec::Vec<u8, A>> {
        fn write(&mut self, buf: &[u8]) -> Result<usize> {
            let pos = self.pos as usize;
            if pos < self.inner.len() {
                let amt = core::cmp::min(self.inner.len() - pos, buf.len());
                self.inner[pos..pos + amt].copy_from_slice(&buf[..amt]);
                self.pos += amt as u64;
                if amt < buf.len() {
                    self.inner.extend_from_slice(&buf[amt..]);
                    self.pos += (buf.len() - amt) as u64;
                }
            } else {
                self.inner.resize(pos, 0);
                self.inner.extend_from_slice(buf);
                self.pos += buf.len() as u64;
            }
            Ok(buf.len())
        }
        fn flush(&mut self) -> Result<()> {
            Ok(())
        }
    }

    impl Write for Cursor<alloc_crate::boxed::Box<[u8]>> {
        fn write(&mut self, buf: &[u8]) -> Result<usize> {
            let pos = self.pos as usize;
            if pos >= self.inner.len() {
                return Ok(0);
            }
            let amt = core::cmp::min(self.inner.len() - pos, buf.len());
            self.inner[pos..pos + amt].copy_from_slice(&buf[..amt]);
            self.pos += amt as u64;
            Ok(amt)
        }
        fn flush(&mut self) -> Result<()> {
            Ok(())
        }
    }

    pub fn _print(args: core::fmt::Arguments<'_>) {
        if stdout().write_fmt(args).is_err() {crate::process::abort();}
    }

    pub fn _eprint(args: core::fmt::Arguments<'_>) {
        if stderr().write_fmt(args).is_err() {crate::process::abort();}
    }

    mod stdio;
    pub use stdio::{stdin, Stdin, StdinLock};
    pub struct Stdout;
    pub struct StdoutLock<'a>(&'a Stdout);
    pub struct Stderr;
    pub struct StderrLock<'a>(&'a Stderr);

    macro_rules! debug_stream {
        ($ty:ty, $name:literal) => {
            impl core::fmt::Debug for $ty {
                fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                    f.debug_struct($name).finish_non_exhaustive()
                }
            }
        };
    }
    debug_stream!(Stdout, "Stdout");
    debug_stream!(StdoutLock<'_>, "StdoutLock");
    debug_stream!(Stderr, "Stderr");
    debug_stream!(StderrLock<'_>, "StderrLock");
    debug_stream!(Stdin, "Stdin");
    debug_stream!(StdinLock<'_>, "StdinLock");

    pub fn stdout() -> Stdout { Stdout }
    pub fn stderr() -> Stderr { Stderr }

    impl Stdout {
        pub fn lock(&self) -> StdoutLock<'_> { StdoutLock(self) }
        pub fn is_terminal(&self) -> bool { stdio::is_terminal_fd(1) }
    }
    impl Stderr {
        pub fn lock(&self) -> StderrLock<'_> { StderrLock(self) }
        pub fn is_terminal(&self) -> bool { stdio::is_terminal_fd(2) }
    }
    impl StdoutLock<'_> {
        pub fn is_terminal(&self) -> bool { stdio::is_terminal_fd(1) }
    }
    impl StderrLock<'_> {
        pub fn is_terminal(&self) -> bool { stdio::is_terminal_fd(2) }
    }

    pub trait IsTerminal {
        fn is_terminal(&self) -> bool;
    }
    impl IsTerminal for Stdin { fn is_terminal(&self) -> bool { Stdin::is_terminal(self) } }
    impl IsTerminal for Stdout { fn is_terminal(&self) -> bool { Stdout::is_terminal(self) } }
    impl IsTerminal for Stderr { fn is_terminal(&self) -> bool { Stderr::is_terminal(self) } }
    impl IsTerminal for StdinLock<'_> { fn is_terminal(&self) -> bool { StdinLock::is_terminal(self) } }
    impl IsTerminal for StdoutLock<'_> { fn is_terminal(&self) -> bool { StdoutLock::is_terminal(self) } }
    impl IsTerminal for StderrLock<'_> { fn is_terminal(&self) -> bool { StderrLock::is_terminal(self) } }
    impl IsTerminal for super::fs::File {
        fn is_terminal(&self) -> bool { stdio::is_terminal_fd(crate::os::fd::AsRawFd::as_raw_fd(self)) }
    }
    impl IsTerminal for crate::os::fd::BorrowedFd<'_> {
        fn is_terminal(&self) -> bool { stdio::is_terminal_fd(crate::os::fd::AsRawFd::as_raw_fd(self)) }
    }
    impl IsTerminal for crate::os::fd::OwnedFd {
        fn is_terminal(&self) -> bool { stdio::is_terminal_fd(crate::os::fd::AsRawFd::as_raw_fd(self)) }
    }

    impl Write for Stdout {
        fn write(&mut self, buf: &[u8]) -> Result<usize> { stdio::write_fd(1,buf) }
        fn flush(&mut self) -> Result<()> { Ok(()) }
    }
    impl Write for StdoutLock<'_> {
        fn write(&mut self, buf: &[u8]) -> Result<usize> { stdio::write_fd(1,buf) }
        fn flush(&mut self) -> Result<()> { Ok(()) }
    }
    impl Write for Stderr {
        fn write(&mut self, buf: &[u8]) -> Result<usize> { stdio::write_fd(2,buf) }
        fn flush(&mut self) -> Result<()> { Ok(()) }
    }
    impl Write for StderrLock<'_> {
        fn write(&mut self, buf: &[u8]) -> Result<usize> { stdio::write_fd(2,buf) }
        fn flush(&mut self) -> Result<()> { Ok(()) }
    }

    #[derive(Debug)]
    pub struct IntoInnerError<W>(W, Error);

    impl<W> IntoInnerError<W> {
        pub fn error(&self) -> &Error { &self.1 }
        pub fn into_error(self) -> Error { self.1 }
        pub fn into_inner(self) -> W { self.0 }
        pub fn into_parts(self) -> (Error, W) { (self.1, self.0) }
    }

    impl<W> From<IntoInnerError<W>> for Error {
        fn from(error: IntoInnerError<W>) -> Self { error.into_error() }
    }

    impl<W> core::fmt::Display for IntoInnerError<W> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            core::fmt::Display::fmt(&self.1, f)
        }
    }

    impl<W: core::fmt::Debug> core::error::Error for IntoInnerError<W> {}

    pub struct BufWriter<W: Write> {
        inner: Option<W>,
        buf: Vec<u8>,
        panicked: bool,
    }

    impl<W: Write + core::fmt::Debug> core::fmt::Debug for BufWriter<W> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.debug_struct("BufWriter")
                .field("writer", self.get_ref())
                .field("buffer", &format_args!("{}/{}", self.buf.len(), self.buf.capacity()))
                .finish()
        }
    }

    impl<W: Write> BufWriter<W> {
        pub fn new(inner: W) -> Self {
            Self::with_capacity(8192, inner)
        }
        pub fn with_capacity(cap: usize, inner: W) -> Self {
            Self { inner: Some(inner), buf: Vec::with_capacity(cap), panicked: false }
        }
        pub fn get_ref(&self) -> &W { self.inner.as_ref().unwrap() }
        pub fn get_mut(&mut self) -> &mut W { self.inner.as_mut().unwrap() }
        pub fn buffer(&self) -> &[u8] { &self.buf }
        pub fn capacity(&self) -> usize { self.buf.capacity() }

        pub fn into_inner(mut self) -> core::result::Result<W, IntoInnerError<Self>> {
            match self.flush_buf() {
                Ok(()) => Ok(self.inner.take().unwrap()),
                Err(error) => Err(IntoInnerError(self, error)),
            }
        }

        fn flush_buf(&mut self) -> Result<()> {
            let mut written = 0;
            let result = loop {
                if written == self.buf.len() {
                    break Ok(());
                }
                self.panicked = true;
                let result = self.inner.as_mut().unwrap().write(&self.buf[written..]);
                self.panicked = false;
                match result {
                    Ok(0) => break Err(ErrorKind::WriteZero.into()),
                    Ok(n) => written += n,
                    Err(error) if error.kind() == ErrorKind::Interrupted => {}
                    Err(error) => break Err(error),
                }
            };
            self.buf.drain(..written);
            result
        }
    }

    impl<W: Write> Write for BufWriter<W> {
        fn write(&mut self, buf: &[u8]) -> Result<usize> {
            if buf.len() > self.capacity() - self.buf.len() {
                self.flush_buf()?;
            }
            if buf.len() >= self.capacity() {
                self.panicked = true;
                let result = self.get_mut().write(buf);
                self.panicked = false;
                result
            } else {
                self.buf.extend_from_slice(buf);
                Ok(buf.len())
            }
        }

        fn flush(&mut self) -> Result<()> {
            self.flush_buf()?;
            self.get_mut().flush()
        }
    }

    impl<W: Write + Seek> Seek for BufWriter<W> {
        fn seek(&mut self, pos: SeekFrom) -> Result<u64> {
            self.flush_buf()?;
            self.get_mut().seek(pos)
        }
    }

    impl<W: Write> Drop for BufWriter<W> {
        fn drop(&mut self) {
            if self.inner.is_some() && !self.panicked {
                let _ = self.flush_buf();
            }
        }
    }

    #[derive(Copy, Clone, Debug)]
    #[repr(transparent)]
    pub struct IoSlice<'a> {
        inner: &'a [u8],
    }
    impl<'a> IoSlice<'a> {
        pub fn new(slice: &'a [u8]) -> Self {
            Self { inner: slice }
        }
    }
    impl<'a> core::ops::Deref for IoSlice<'a> {
        type Target = [u8];
        fn deref(&self) -> &[u8] {
            self.inner
        }
    }

    #[derive(Debug)]
    #[repr(transparent)]
    pub struct IoSliceMut<'a> {
        inner: &'a mut [u8],
    }
    impl<'a> IoSliceMut<'a> {
        pub fn new(slice: &'a mut [u8]) -> Self {
            Self { inner: slice }
        }
    }
    impl<'a> core::ops::Deref for IoSliceMut<'a> {
        type Target = [u8];
        fn deref(&self) -> &[u8] {
            self.inner
        }
    }
    impl<'a> core::ops::DerefMut for IoSliceMut<'a> {
        fn deref_mut(&mut self) -> &mut [u8] {
            self.inner
        }
    }
}

pub mod path {
    use alloc_crate::string::String;
    use alloc_crate::borrow::Cow;

    pub const MAIN_SEPARATOR: char = '/';
    pub const MAIN_SEPARATOR_STR: &str = "/";

    pub fn is_separator(c: char) -> bool {
        c == '/' || (cfg!(windows) && c == '\\')
    }

    pub fn absolute<P: AsRef<Path>>(path: P) -> crate::io::Result<PathBuf> {
        let path = path.as_ref();
        if path.as_os_str().is_empty() {
            return Err(crate::io::Error::new(
                crate::io::ErrorKind::InvalidInput,
                "cannot make an empty path absolute",
            ));
        }
        if path.is_absolute() {
            Ok(path.to_path_buf())
        } else {
            Ok(crate::env::current_dir()?.join(path))
        }
    }

    #[repr(transparent)]
    pub struct Path {
        inner: str,
    }

    impl Path {
        pub fn new<S: AsRef<crate::ffi::OsStr> + ?Sized>(s: &S) -> &Path {
            unsafe { &*(s.as_ref() as *const crate::ffi::OsStr as *const Path) }
        }

        pub fn to_path_buf(&self) -> PathBuf {
            PathBuf { inner: String::from(&self.inner) }
        }

        pub fn into_path_buf(self: alloc_crate::boxed::Box<Self>) -> PathBuf {
            let raw = alloc_crate::boxed::Box::into_raw(self) as *mut str;
            let boxed = unsafe { alloc_crate::boxed::Box::from_raw(raw) };
            PathBuf { inner: String::from(boxed) }
        }

        pub fn metadata(&self) -> crate::io::Result<crate::fs::Metadata> {
            crate::fs::metadata(self)
        }

        pub fn symlink_metadata(&self) -> crate::io::Result<crate::fs::Metadata> {
            crate::fs::symlink_metadata(self)
        }

        pub fn is_file(&self) -> bool {
            self.metadata().map(|m| m.is_file()).unwrap_or(false)
        }

        pub fn is_symlink(&self) -> bool {
            self.symlink_metadata().map(|metadata| metadata.file_type().is_symlink()).unwrap_or(false)
        }

        pub fn is_dir(&self) -> bool {
            self.metadata().map(|m| m.is_dir()).unwrap_or(false)
        }

        pub fn exists(&self) -> bool {
            self.try_exists().unwrap_or(false)
        }

        pub fn try_exists(&self) -> crate::io::Result<bool> {
            match self.metadata() {
                Ok(_) => Ok(true),
                Err(e) if e.kind() == crate::io::ErrorKind::NotFound => Ok(false),
                Err(e) => Err(e),
            }
        }

        pub fn parent(&self) -> Option<&Path> {
            let text = self.inner.trim_end_matches('/');
            if text.is_empty() { return None; }
            match text.rfind('/') {
                Some(0) => Some(Path::new("/")),
                Some(n) => Some(Path::new(&text[..n])),
                None => Some(Path::new("")),
            }
        }

        pub fn file_name(&self) -> Option<&crate::ffi::OsStr> {
            let s = self.inner.trim_end_matches('/');
            if s.is_empty() {
                return None;
            }
            let name = match s.rfind('/') {
                Some(pos) => &s[pos + 1..],
                None => s,
            };
            if name.is_empty() {
                None
            } else {
                Some(crate::ffi::OsStr::new(name))
            }
        }

        pub fn file_stem(&self) -> Option<&crate::ffi::OsStr> {
            let name = self.file_name()?.to_str()?;
            let stem = match name.rfind('.') {
                Some(pos) => &name[..pos],
                None => name,
            };
            Some(crate::ffi::OsStr::new(stem))
        }

        pub fn extension(&self) -> Option<&crate::ffi::OsStr> {
            let name = self.file_name()?.to_str()?;
            let pos = name.rfind('.')?;
            Some(crate::ffi::OsStr::new(&name[pos + 1..]))
        }

        pub fn to_owned(&self) -> PathBuf {
            self.to_path_buf()
        }

        pub fn is_absolute(&self) -> bool {
            self.has_root()
        }

        pub fn has_root(&self) -> bool {
            self.inner.starts_with('/')
        }

        pub fn is_relative(&self) -> bool {
            !self.is_absolute()
        }

        pub fn strip_prefix<P: AsRef<Path>>(&self, base: P) -> Result<&Path, StripPrefixError> {
            let base = base.as_ref();
            if base.inner.is_empty() {
                return Ok(self);
            }
            if &base.inner == "/" && self.is_absolute() {
                return Ok(Path::new(self.inner.trim_start_matches('/')));
            }
            let base = base.inner.trim_end_matches('/');
            match self.inner.strip_prefix(base) {
                Some("") => Ok(Path::new("")),
                Some(rest) if rest.starts_with('/') => Ok(Path::new(rest.trim_start_matches('/'))),
                _ => Err(StripPrefixError),
            }
        }

        pub fn starts_with<P: AsRef<Path>>(&self, base: P) -> bool {
            let base = &base.as_ref().inner;
            self.inner == *base
                || (self.inner.starts_with(base)
                    && self.inner.as_bytes().get(base.len()) == Some(&b'/'))
        }

        pub fn ends_with<P: AsRef<Path>>(&self, child: P) -> bool {
            let child = &child.as_ref().inner;
            self.inner == *child
                || (self.inner.ends_with(child)
                    && (child.is_empty()
                        || self.inner.len() == child.len()
                        || self.inner.as_bytes().get(self.inner.len() - child.len() - 1) == Some(&b'/')))
        }

        pub fn join<P: AsRef<Path>>(&self, path: P) -> PathBuf {
            let mut buf = self.to_path_buf();
            buf.push(path);
            buf
        }

        pub fn with_file_name<S: AsRef<crate::ffi::OsStr>>(&self, file_name: S) -> PathBuf {
            let mut buf = self.to_path_buf();
            buf.set_file_name(file_name);
            buf
        }

        pub fn display(&self) -> Display<'_> {
            Display { path: self }
        }

        pub fn to_str(&self) -> Option<&str> {
            Some(&self.inner)
        }

        pub fn to_string_lossy(&self) -> Cow<'_, str> {
            Cow::Borrowed(&self.inner)
        }

        pub fn components(&self) -> Components<'_> {
            Components { path: &self.inner, at_start: true }
        }

        pub fn iter(&self) -> Iter<'_> {
            Iter { inner: self.components() }
        }

        pub fn as_os_str(&self) -> &crate::ffi::OsStr {
            crate::ffi::OsStr::new(&self.inner)
        }

        pub fn with_extension<S: AsRef<crate::ffi::OsStr>>(&self, extension: S) -> PathBuf {
            let mut buf = self.to_path_buf();
            buf.set_extension(extension);
            buf
        }

        pub fn canonicalize(&self) -> crate::io::Result<PathBuf> {
            Ok(self.to_path_buf())
        }

        pub fn ancestors(&self) -> Ancestors<'_> {
            Ancestors { next: Some(self) }
        }
    }

    #[derive(Copy, Clone, Debug)]
    pub struct Ancestors<'a> {
        next: Option<&'a Path>,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct StripPrefixError;

    impl core::fmt::Display for StripPrefixError {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str("prefix not found")
        }
    }

    impl core::error::Error for StripPrefixError {}

    impl<'a> Iterator for Ancestors<'a> {
        type Item = &'a Path;
        fn next(&mut self) -> Option<Self::Item> {
            let next = self.next;
            self.next = next.and_then(|p| p.parent());
            next
        }
    }

    #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    pub enum Component<'a> {
        Prefix(PrefixComponent<'a>),
        RootDir,
        CurDir,
        ParentDir,
        Normal(&'a crate::ffi::OsStr),
    }

    impl<'a> Component<'a> {
        pub fn as_os_str(&self) -> &'a crate::ffi::OsStr {
            match self {
                Component::Prefix(p) => crate::ffi::OsStr::new(p.raw),
                Component::RootDir => crate::ffi::OsStr::new("/"),
                Component::CurDir => crate::ffi::OsStr::new("."),
                Component::ParentDir => crate::ffi::OsStr::new(".."),
                Component::Normal(s) => s,
            }
        }
    }

    impl<'a> AsRef<Path> for Component<'a> {
        fn as_ref(&self) -> &Path {
            Path::new(self.as_os_str())
        }
    }

    impl<'a> AsRef<crate::ffi::OsStr> for Component<'a> {
        fn as_ref(&self) -> &crate::ffi::OsStr {
            self.as_os_str()
        }
    }

    #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    pub enum Prefix<'a> {
        Verbatim(&'a crate::ffi::OsStr),
        VerbatimUNC(&'a crate::ffi::OsStr, &'a crate::ffi::OsStr),
        VerbatimDisk(u8),
        DeviceNS(&'a crate::ffi::OsStr),
        UNC(&'a crate::ffi::OsStr, &'a crate::ffi::OsStr),
        Disk(u8),
    }

    impl Prefix<'_> {
        pub fn is_verbatim(&self) -> bool {
            matches!(self, Self::Verbatim(_) | Self::VerbatimUNC(_, _) | Self::VerbatimDisk(_))
        }
    }

    #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    pub struct PrefixComponent<'a> {
        raw: &'a str,
        parsed: Prefix<'a>,
    }

    impl<'a> PrefixComponent<'a> {
        pub fn kind(&self) -> Prefix<'a> {
            self.parsed
        }
        pub fn as_os_str(&self) -> &'a crate::ffi::OsStr {
            crate::ffi::OsStr::new(self.raw)
        }
    }

    #[derive(Clone, Debug)]
    pub struct Components<'a> {
        path: &'a str,
        at_start: bool,
    }

    impl<'a> Components<'a> {
        pub fn as_path(&self) -> &'a Path {
            let mut path = self.path;
            // Components normalize repeated separators and non-leading `.`.
            if !self.at_start {
                path = Self::trim_front(path);
            }
            loop {
                if path.len() > 1 && path.ends_with('/') {
                    path = &path[..path.len() - 1];
                } else if path.ends_with("/.") {
                    path = &path[..path.len() - 1];
                } else {
                    break;
                }
            }
            Path::new(path)
        }

        fn trim_front(mut path: &'a str) -> &'a str {
            loop {
                if path.starts_with('/') {
                    path = &path[1..];
                } else if path == "." {
                    return "";
                } else if path.starts_with("./") {
                    path = &path[2..];
                } else {
                    return path;
                }
            }
        }
    }

    impl<'a> Iterator for Components<'a> {
        type Item = Component<'a>;
        fn next(&mut self) -> Option<Self::Item> {
            self.path = &self.as_path().inner;
            if self.path.is_empty() {
                return None;
            }
            let at_start = self.at_start;
            self.at_start = false;
            if at_start && self.path.starts_with('/') {
                self.path = Self::trim_front(self.path);
                return Some(Component::RootDir);
            }
            let end = self.path.find('/').unwrap_or(self.path.len());
            let part = &self.path[..end];
            self.path = Self::trim_front(&self.path[end..]);
            Some(match part {
                "." => Component::CurDir,
                ".." => Component::ParentDir,
                _ => Component::Normal(crate::ffi::OsStr::new(part)),
            })
        }
    }

    impl<'a> DoubleEndedIterator for Components<'a> {
        fn next_back(&mut self) -> Option<Component<'a>> {
            self.path = &self.as_path().inner;
            if self.path.is_empty() {
                return None;
            }
            if self.path == "/" {
                self.path = "";
                return Some(Component::RootDir);
            }
            let end = self.path.rfind('/');
            let part = match end {
                Some(index) => {
                    let part = &self.path[index + 1..];
                    self.path = &self.path[..if index == 0 { 1 } else { index }];
                    part
                }
                None => {
                    let part = self.path;
                    self.path = "";
                    part
                }
            };
            Some(match part {
                "." => Component::CurDir,
                ".." => Component::ParentDir,
                _ => Component::Normal(crate::ffi::OsStr::new(part)),
            })
        }
    }

    #[derive(Clone, Debug)]
    pub struct Iter<'a> {
        inner: Components<'a>,
    }

    impl<'a> Iter<'a> {
        pub fn as_path(&self) -> &'a Path {
            self.inner.as_path()
        }
    }

    impl<'a> Iterator for Iter<'a> {
        type Item = &'a crate::ffi::OsStr;
        fn next(&mut self) -> Option<Self::Item> {
            self.inner.next().map(|component| component.as_os_str())
        }
    }

    impl<'a> DoubleEndedIterator for Iter<'a> {
        fn next_back(&mut self) -> Option<Self::Item> {
            self.inner.next_back().map(|component| component.as_os_str())
        }
    }

    impl AsRef<Path> for Path {
        fn as_ref(&self) -> &Path {
            self
        }
    }

    impl AsRef<crate::ffi::OsStr> for Path {
        fn as_ref(&self) -> &crate::ffi::OsStr {
            self.as_os_str()
        }
    }

    pub struct Display<'a> {
        path: &'a Path,
    }

    impl core::fmt::Display for Display<'_> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(f, "{}", &self.path.inner)
        }
    }

    impl core::fmt::Debug for Path {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(f, "{:?}", &self.inner)
        }
    }

    impl PartialEq for Path {
        fn eq(&self, other: &Self) -> bool {
            self.inner == other.inner
        }
    }

    impl Eq for Path {}

    impl PartialEq<str> for Path {
        fn eq(&self, other: &str) -> bool {
            &self.inner == other
        }
    }

    impl PartialEq<&str> for Path {
        fn eq(&self, other: &&str) -> bool {
            &self.inner == *other
        }
    }

    impl PartialEq<PathBuf> for Path {
        fn eq(&self, other: &PathBuf) -> bool {
            self == other.as_path()
        }
    }

    impl PartialEq<Path> for PathBuf {
        fn eq(&self, other: &Path) -> bool {
            self.as_path() == other
        }
    }

    impl<'a> PartialEq<&'a Path> for PathBuf {
        fn eq(&self, other: &&'a Path) -> bool {
            self.as_path() == *other
        }
    }

    impl<'a> PartialEq<PathBuf> for &'a Path {
        fn eq(&self, other: &PathBuf) -> bool {
            *self == other.as_path()
        }
    }

    impl core::hash::Hash for Path {
        fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
            self.inner.hash(state);
        }
    }


    #[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct PathBuf {
        inner: String,
    }

    impl PathBuf {
        pub fn new() -> Self {
            Self { inner: String::new() }
        }

        pub fn with_capacity(capacity: usize) -> Self {
            Self { inner: String::with_capacity(capacity) }
        }

        pub fn clear(&mut self) {
            self.inner.clear();
        }

        pub fn into_boxed_path(self) -> alloc_crate::boxed::Box<Path> {
            let raw = alloc_crate::boxed::Box::leak(self.inner.into_boxed_str());
            unsafe { alloc_crate::boxed::Box::from_raw(Path::new(raw) as *const Path as *mut Path) }
        }

        pub fn as_path(&self) -> &Path {
            Path::new(&self.inner)
        }

        pub fn try_exists(&self) -> crate::io::Result<bool> {
            self.as_path().try_exists()
        }

        pub fn canonicalize(&self) -> crate::io::Result<PathBuf> {
            self.as_path().canonicalize()
        }

        pub fn ancestors(&self) -> Ancestors<'_> {
            self.as_path().ancestors()
        }

        pub fn push<P: AsRef<Path>>(&mut self, path: P) {
            let p = path.as_ref();
            if p.is_absolute() { self.inner.clear(); }
            if !self.inner.is_empty() && !self.inner.ends_with('/') {
                self.inner.push('/');
            }
            self.inner.push_str(&p.inner);
        }

        pub fn pop(&mut self) -> bool {
            if let Some(parent) = self.as_path().parent() {
                let len = parent.inner.len();
                self.inner.truncate(len);
                true
            } else {
                false
            }
        }

        pub fn with_extension<S: AsRef<str>>(&self, ext: S) -> PathBuf {
            let mut s = self.inner.clone();
            if let Some(pos) = s.rfind('.') {
                s.truncate(pos);
            }
            s.push('.');
            s.push_str(ext.as_ref());
            PathBuf { inner: s }
        }

        pub fn set_file_name<S: AsRef<crate::ffi::OsStr>>(&mut self, file_name: S) {
            if self.file_name().is_some() {
                let _ = self.pop();
            }
            self.push(file_name.as_ref());
        }

        pub fn set_extension<S: AsRef<crate::ffi::OsStr>>(&mut self, extension: S) -> bool {
            let ext = extension.as_ref().to_str().unwrap_or("");
            if ext.is_empty() {
                if let Some(pos) = self.inner.rfind('.') {
                    self.inner.truncate(pos);
                }
            } else {
                if let Some(pos) = self.inner.rfind('.') {
                    self.inner.truncate(pos);
                }
                self.inner.push('.');
                self.inner.push_str(ext);
            }
            true
        }

        pub fn as_os_str(&self) -> &crate::ffi::OsStr {
            crate::ffi::OsStr::new(&self.inner)
        }

        pub fn into_os_string(self) -> crate::ffi::OsString {
            crate::ffi::OsString::from(&self.inner)
        }
    }

    impl<T: ?Sized + AsRef<crate::ffi::OsStr>> From<&T> for PathBuf {
        fn from(s: &T) -> Self {
            PathBuf { inner: s.as_ref().to_string_lossy().into_owned() }
        }
    }

    impl From<String> for PathBuf {
        fn from(s: String) -> Self {
            PathBuf { inner: s }
        }
    }

    impl From<crate::ffi::OsString> for PathBuf {
        fn from(s: crate::ffi::OsString) -> Self {
            PathBuf { inner: s.to_string_lossy().into_owned() }
        }
    }





    impl From<&Path> for alloc_crate::boxed::Box<Path> {
        fn from(p: &Path) -> Self {
            p.to_path_buf().into_boxed_path()
        }
    }

    impl From<PathBuf> for alloc_crate::boxed::Box<Path> {
        fn from(p: PathBuf) -> Self {
            p.into_boxed_path()
        }
    }

    impl From<&str> for alloc_crate::boxed::Box<Path> {
        fn from(s: &str) -> Self {
            PathBuf::from(s).into_boxed_path()
        }
    }

    impl From<alloc_crate::boxed::Box<Path>> for PathBuf {
        fn from(boxed: alloc_crate::boxed::Box<Path>) -> Self {
            boxed.into_path_buf()
        }
    }

    impl Clone for alloc_crate::boxed::Box<Path> {
        fn clone(&self) -> Self {
            self.to_path_buf().into_boxed_path()
        }
    }

    impl core::fmt::Debug for PathBuf {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(f, "{:?}", &self.inner)
        }
    }

    impl AsRef<crate::ffi::OsStr> for PathBuf {
        fn as_ref(&self) -> &crate::ffi::OsStr {
            self.as_os_str()
        }
    }

    impl core::ops::Deref for PathBuf {
        type Target = Path;
        fn deref(&self) -> &Path {
            self.as_path()
        }
    }

    impl AsRef<Path> for PathBuf {
        fn as_ref(&self) -> &Path {
            self.as_path()
        }
    }

    impl AsRef<Path> for str {
        fn as_ref(&self) -> &Path {
            Path::new(self)
        }
    }

    impl AsRef<Path> for String {
        fn as_ref(&self) -> &Path {
            Path::new(self)
        }
    }

    impl AsRef<Path> for crate::ffi::OsStr {
        fn as_ref(&self) -> &Path {
            Path::new(self)
        }
    }

    impl AsRef<Path> for crate::ffi::OsString {
        fn as_ref(&self) -> &Path {
            Path::new(self)
        }
    }

    impl<P: AsRef<Path>> FromIterator<P> for PathBuf {
        fn from_iter<I: IntoIterator<Item = P>>(iter: I) -> Self {
            let mut buf = PathBuf::new();
            for p in iter {
                buf.push(p);
            }
            buf
        }
    }

    impl alloc_crate::borrow::ToOwned for Path {
        type Owned = PathBuf;
        fn to_owned(&self) -> PathBuf {
            self.to_path_buf()
        }
    }

    impl core::borrow::Borrow<Path> for PathBuf {
        fn borrow(&self) -> &Path {
            self.as_path()
        }
    }

    impl core::borrow::Borrow<Path> for Path {
        fn borrow(&self) -> &Path {
            self
        }
    }

    impl Default for &Path {
        fn default() -> Self {
            Path::new("")
        }
    }

    impl<'a> From<&'a Path> for alloc_crate::borrow::Cow<'a, Path> {
        fn from(s: &'a Path) -> Self {
            alloc_crate::borrow::Cow::Borrowed(s)
        }
    }

    impl<'a> From<PathBuf> for alloc_crate::borrow::Cow<'a, Path> {
        fn from(s: PathBuf) -> Self {
            alloc_crate::borrow::Cow::Owned(s)
        }
    }

    impl<'a> From<alloc_crate::borrow::Cow<'a, Path>> for PathBuf {
        fn from(s: alloc_crate::borrow::Cow<'a, Path>) -> Self {
            s.into_owned()
        }
    }

    impl From<PathBuf> for crate::ffi::OsString {
        fn from(p: PathBuf) -> Self {
            p.into_os_string()
        }
    }

    impl From<&Path> for crate::ffi::OsString {
        fn from(p: &Path) -> Self {
            p.as_os_str().to_os_string()
        }
    }

    impl<A: alloc_crate::alloc::Allocator> From<&crate::sync::Arc<Path, A>> for PathBuf {
        fn from(s: &crate::sync::Arc<Path, A>) -> Self {
            s.to_path_buf()
        }
    }

    impl<A: alloc_crate::alloc::Allocator> From<crate::sync::Arc<Path, A>> for PathBuf {
        fn from(s: crate::sync::Arc<Path, A>) -> Self {
            s.to_path_buf()
        }
    }
}

pub mod ffi {
    pub use core::ffi::*;
    use alloc_crate::string::String;
    use alloc_crate::vec::Vec;
    use core::convert::AsRef;

    pub struct OsString {
        inner: String,
    }

    impl OsString {
        pub fn with_capacity(capacity: usize) -> Self {
            Self { inner: String::with_capacity(capacity) }
        }
        pub fn new() -> Self {
            Self { inner: String::new() }
        }
        pub fn as_os_str(&self) -> &OsStr {
            OsStr::new(&self.inner)
        }
        pub fn is_empty(&self) -> bool {
            self.inner.is_empty()
        }
        pub fn len(&self) -> usize {
            self.inner.len()
        }
        pub fn clear(&mut self) {
            self.inner.clear();
        }
        pub fn reserve(&mut self, additional: usize) {
            self.inner.reserve(additional);
        }
        pub fn reserve_exact(&mut self, additional: usize) {
            self.inner.reserve_exact(additional);
        }
        pub fn push<T: AsRef<OsStr>>(&mut self, s: T) {
            self.inner.push_str(s.as_ref().to_str().unwrap_or(""));
        }
        pub fn extend<T: Into<OsString>>(&mut self, iter: impl IntoIterator<Item = T>) {
            for item in iter {
                self.push(item.into());
            }
        }
        pub fn into_boxed_os_str(self) -> alloc_crate::boxed::Box<OsStr> {
            let raw = alloc_crate::boxed::Box::leak(self.inner.into_boxed_str());
            unsafe { alloc_crate::boxed::Box::from_raw(OsStr::new(raw) as *const OsStr as *mut OsStr) }
        }
        pub fn into_string(self) -> Result<String, OsString> {
            Ok(self.inner)
        }
    }

    impl core::fmt::Debug for OsString {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(f, "{:?}", &self.inner)
        }
    }

    impl core::ops::Deref for OsString {
        type Target = OsStr;
        fn deref(&self) -> &OsStr {
            self.as_os_str()
        }
    }

    impl Clone for OsString {
        fn clone(&self) -> Self {
            Self { inner: self.inner.clone() }
        }
    }
    impl Default for OsString {
        fn default() -> Self {
            Self::new()
        }
    }
    impl core::str::FromStr for OsString {
        type Err = core::convert::Infallible;
        fn from_str(value: &str) -> Result<Self, Self::Err> {
            Ok(Self::from(value))
        }
    }

    impl PartialEq for OsString {
        fn eq(&self, other: &Self) -> bool {
            self.inner == other.inner
        }
    }
    impl Eq for OsString {}
    impl PartialEq<OsStr> for OsString {
        fn eq(&self, other: &OsStr) -> bool {
            self.as_os_str() == other
        }
    }
    impl PartialEq<&OsStr> for OsString {
        fn eq(&self, other: &&OsStr) -> bool {
            self == *other
        }
    }
    impl PartialEq<OsString> for OsStr {
        fn eq(&self, other: &OsString) -> bool {
            self == other.as_os_str()
        }
    }
    impl PartialEq<&OsStr> for alloc_crate::borrow::Cow<'_, OsStr> {
        fn eq(&self, other: &&OsStr) -> bool { self.as_ref() == *other }
    }
    impl PartialEq<alloc_crate::borrow::Cow<'_, OsStr>> for &OsStr {
        fn eq(&self, other: &alloc_crate::borrow::Cow<'_, OsStr>) -> bool {
            *self == other.as_ref()
        }
    }
    impl PartialEq<OsString> for &OsStr {
        fn eq(&self, other: &OsString) -> bool {
            *self == other
        }
    }
    impl PartialOrd for OsString {
        fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
            self.inner.partial_cmp(&other.inner)
        }
    }
    impl Ord for OsString {
        fn cmp(&self, other: &Self) -> core::cmp::Ordering {
            self.inner.cmp(&other.inner)
        }
    }
    impl core::hash::Hash for OsString {
        fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
            self.inner.hash(state);
        }
    }
    impl From<String> for OsString {
        fn from(s: String) -> Self {
            Self { inner: s }
        }
    }
    impl<T: ?Sized + AsRef<OsStr>> From<&T> for OsString {
        fn from(s: &T) -> Self {
            s.as_ref().to_os_string()
        }
    }
    impl<T: ?Sized + AsRef<OsStr>> Extend<alloc_crate::boxed::Box<T>> for OsString {
        fn extend<I: IntoIterator<Item = alloc_crate::boxed::Box<T>>>(&mut self, iter: I) {
            for item in iter {
                self.push((*item).as_ref());
            }
        }
    }
    impl<'a, T: ?Sized + AsRef<OsStr>> Extend<&'a T> for OsString {
        fn extend<I: IntoIterator<Item = &'a T>>(&mut self, iter: I) {
            for item in iter {
                self.push(item.as_ref());
            }
        }
    }
    impl Extend<OsString> for OsString {
        fn extend<I: IntoIterator<Item = OsString>>(&mut self, iter: I) {
            for item in iter {
                self.push(item);
            }
        }
    }
    impl<'a> From<alloc_crate::borrow::Cow<'a, OsStr>> for OsString {
        fn from(s: alloc_crate::borrow::Cow<'a, OsStr>) -> Self {
            s.into_owned()
        }
    }

    impl PartialEq<str> for OsString {
        fn eq(&self, other: &str) -> bool {
            self.inner == other
        }
    }

    impl PartialEq<&str> for OsString {
        fn eq(&self, other: &&str) -> bool {
            self.inner == *other
        }
    }

    #[repr(transparent)]
    pub struct OsStr {
        inner: str,
    }

    impl OsStr {
        pub fn from_str(s: &str) -> &OsStr {
            unsafe { &*(s as *const str as *const OsStr) }
        }
        pub fn new<S: AsRef<OsStr> + ?Sized>(s: &S) -> &OsStr {
            s.as_ref()
        }
        pub fn to_str(&self) -> Option<&str> {
            Some(&self.inner)
        }
        pub fn as_encoded_bytes(&self) -> &[u8] {
            self.inner.as_bytes()
        }
        pub unsafe fn from_encoded_bytes_unchecked(bytes: &[u8]) -> &OsStr {
            Self::from_str(unsafe { core::str::from_utf8_unchecked(bytes) })
        }
        pub fn to_string_lossy(&self) -> alloc_crate::borrow::Cow<'_, str> {
            alloc_crate::borrow::Cow::Borrowed(&self.inner)
        }
        pub fn eq_ignore_ascii_case<S: AsRef<OsStr>>(&self, other: S) -> bool {
            self.inner.eq_ignore_ascii_case(&other.as_ref().inner)
        }
        pub fn to_ascii_lowercase(&self) -> OsString {
            OsString { inner: self.inner.to_ascii_lowercase() }
        }
        pub fn to_ascii_uppercase(&self) -> OsString {
            OsString { inner: self.inner.to_ascii_uppercase() }
        }
        pub fn to_os_string(&self) -> OsString {
            OsString { inner: String::from(&self.inner) }
        }
        pub fn is_empty(&self) -> bool {
            self.inner.is_empty()
        }
        pub fn len(&self) -> usize {
            self.inner.len()
        }
    }

    impl core::fmt::Debug for OsStr {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(f, "{:?}", &self.inner)
        }
    }

    impl PartialEq for OsStr {
        fn eq(&self, other: &Self) -> bool {
            self.inner == other.inner
        }
    }

    impl Eq for OsStr {}

    impl PartialOrd for OsStr {
        fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
            Some(self.cmp(other))
        }
    }

    impl Ord for OsStr {
        fn cmp(&self, other: &Self) -> core::cmp::Ordering {
            self.inner.cmp(&other.inner)
        }
    }

    impl core::hash::Hash for OsStr {
        fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
            self.inner.hash(state);
        }
    }

    impl PartialEq<str> for OsStr {
        fn eq(&self, other: &str) -> bool {
            &self.inner == other
        }
    }

    impl PartialEq<OsStr> for str {
        fn eq(&self, other: &OsStr) -> bool {
            self == &other.inner
        }
    }

    impl AsRef<OsStr> for str {
        fn as_ref(&self) -> &OsStr {
            OsStr::from_str(self)
        }
    }

    impl AsRef<OsStr> for String {
        fn as_ref(&self) -> &OsStr {
            OsStr::from_str(self)
        }
    }

    impl AsRef<OsStr> for OsString {
        fn as_ref(&self) -> &OsStr {
            self.as_os_str()
        }
    }

    impl<'a> PartialEq<&'a str> for OsStr {
        fn eq(&self, other: &&'a str) -> bool {
            &self.inner == *other
        }
    }

    impl<'a> PartialEq<OsStr> for &'a str {
        fn eq(&self, other: &OsStr) -> bool {
            *self == &other.inner
        }
    }

    impl alloc_crate::borrow::ToOwned for OsStr {
        type Owned = OsString;
        fn to_owned(&self) -> OsString {
            self.to_os_string()
        }
    }

    impl core::borrow::Borrow<OsStr> for OsString {
        fn borrow(&self) -> &OsStr {
            self.as_os_str()
        }
    }

    impl core::borrow::Borrow<OsStr> for OsStr {
        fn borrow(&self) -> &OsStr {
            self
        }
    }

    impl AsRef<OsStr> for OsStr {
        fn as_ref(&self) -> &OsStr {
            self
        }
    }

    impl AsRef<str> for OsStr {
        fn as_ref(&self) -> &str {
            &self.inner
        }
    }



    impl Default for &OsStr {
        fn default() -> Self {
            OsStr::new("")
        }
    }

    impl<'a> From<&'a OsStr> for alloc_crate::borrow::Cow<'a, OsStr> {
        fn from(s: &'a OsStr) -> Self {
            alloc_crate::borrow::Cow::Borrowed(s)
        }
    }

    impl<'a> From<OsString> for alloc_crate::borrow::Cow<'a, OsStr> {
        fn from(s: OsString) -> Self {
            alloc_crate::borrow::Cow::Owned(s)
        }
    }

    impl From<&OsStr> for alloc_crate::boxed::Box<OsStr> {
        fn from(s: &OsStr) -> Self {
            s.to_os_string().into_boxed_os_str()
        }
    }

    impl From<OsString> for alloc_crate::boxed::Box<OsStr> {
        fn from(s: OsString) -> Self {
            s.into_boxed_os_str()
        }
    }

    impl From<&str> for alloc_crate::boxed::Box<OsStr> {
        fn from(s: &str) -> Self {
            OsString::from(s).into_boxed_os_str()
        }
    }

    impl From<alloc_crate::boxed::Box<OsStr>> for OsString {
        fn from(boxed: alloc_crate::boxed::Box<OsStr>) -> Self {
            boxed.to_os_string()
        }
    }

    impl Clone for alloc_crate::boxed::Box<OsStr> {
        fn clone(&self) -> Self {
            self.to_os_string().into_boxed_os_str()
        }
    }


    impl<A: alloc_crate::alloc::Allocator> From<crate::sync::Arc<OsStr, A>> for OsString {
        fn from(s: crate::sync::Arc<OsStr, A>) -> Self {
            s.to_os_string()
        }
    }

    pub use alloc_crate::ffi::*;
}

pub mod ascii;

pub mod env {
    use super::ffi::{OsStr, OsString};
    use alloc_crate::string::String;
    use alloc_crate::vec::Vec;

    pub fn var<K: AsRef<OsStr>>(key: K) -> Result<String, VarError> {
        var_os(key).ok_or(VarError::NotPresent)?.into_string().map_err(VarError::NotUnicode)
    }

    pub fn var_os<K: AsRef<OsStr>>(key: K) -> Option<OsString> {
        let key = key.as_ref();
        vars_os().find(|(name, _)| name.as_os_str() == key).map(|(_, value)| value)
    }

    /// The caller must exclude concurrent environment access by other threads.
    #[rustc_deprecated_safe_2024(audit_that = "environment access is confined to single-threaded code")]
    pub unsafe fn set_var<K: AsRef<OsStr>, V: AsRef<OsStr>>(key: K, value: V) {
        let key = key.as_ref().as_encoded_bytes();
        assert!(!key.is_empty() && !key.contains(&b'='), "invalid environment variable name");
        let key = super::ffi::CString::new(key).expect("environment variable name contains NUL");
        let value = super::ffi::CString::new(value.as_ref().as_encoded_bytes()).expect("environment variable value contains NUL");
        #[cfg(unix)]
        {
            unsafe extern "C" {
                fn setenv(key: *const core::ffi::c_char, value: *const core::ffi::c_char, overwrite: core::ffi::c_int) -> core::ffi::c_int;
            }
            assert!(unsafe { setenv(key.as_ptr(), value.as_ptr(), 1) } == 0, "failed to set environment variable");
        }
        #[cfg(not(unix))]
        unimplemented!("setting environment variables on this target");
    }

    /// The caller must exclude concurrent environment access by other threads.
    #[rustc_deprecated_safe_2024(audit_that = "environment access is confined to single-threaded code")]
    pub unsafe fn remove_var<K: AsRef<OsStr>>(key: K) {
        let key = key.as_ref().as_encoded_bytes();
        assert!(!key.is_empty() && !key.contains(&b'='), "invalid environment variable name");
        let key = super::ffi::CString::new(key).expect("environment variable name contains NUL");
        #[cfg(unix)]
        {
            unsafe extern "C" {
                fn unsetenv(key: *const core::ffi::c_char) -> core::ffi::c_int;
            }
            assert!(unsafe { unsetenv(key.as_ptr()) } == 0, "failed to remove environment variable");
        }
        #[cfg(not(unix))]
        unimplemented!("removing environment variables on this target");
    }

    pub fn vars_os() -> VarsOs {
        let mut snapshot = Vec::new();
        #[cfg(unix)]
        unsafe {
            use core::ffi::{c_char, CStr};
            #[cfg(target_vendor = "apple")]
            unsafe extern "C" { fn _NSGetEnviron() -> *mut *mut *mut c_char; }
            #[cfg(not(target_vendor = "apple"))]
            unsafe extern "C" { static mut environ: *mut *mut c_char; }
            #[cfg(target_vendor = "apple")]
            let mut entries = *_NSGetEnviron();
            #[cfg(not(target_vendor = "apple"))]
            let mut entries = environ;
            if !entries.is_null() {
                while !(*entries).is_null() {
                    let entry = CStr::from_ptr(*entries).to_bytes();
                    if let Some(separator) = entry.iter().position(|&byte| byte == b'=') {
                        let key = String::from_utf8_lossy(&entry[..separator]);
                        let value = String::from_utf8_lossy(&entry[separator + 1..]);
                        snapshot.push((OsString::from(key.as_ref()), OsString::from(value.as_ref())));
                    }
                    entries = entries.add(1);
                }
            }
        }
        VarsOs { inner: snapshot.into_iter() }
    }

    #[derive(Clone, Debug)]
    pub struct VarsOs {
        inner: alloc_crate::vec::IntoIter<(OsString, OsString)>,
    }

    impl Iterator for VarsOs {
        type Item = (OsString, OsString);
        fn next(&mut self) -> Option<Self::Item> { self.inner.next() }
        fn size_hint(&self) -> (usize, Option<usize>) { self.inner.size_hint() }
    }

    impl DoubleEndedIterator for VarsOs {
        fn next_back(&mut self) -> Option<Self::Item> { self.inner.next_back() }
    }

    pub fn vars() -> Vars { Vars { inner: vars_os() } }

    #[derive(Clone, Debug)]
    pub struct Vars { inner: VarsOs }

    impl Iterator for Vars {
        type Item = (String, String);
        fn next(&mut self) -> Option<Self::Item> {
            self.inner.next().map(|(key, value)| (key.into_string().unwrap(), value.into_string().unwrap()))
        }
        fn size_hint(&self) -> (usize, Option<usize>) { self.inner.size_hint() }
    }

    impl DoubleEndedIterator for Vars {
        fn next_back(&mut self) -> Option<Self::Item> {
            self.inner.next_back().map(|(key, value)| (key.into_string().unwrap(), value.into_string().unwrap()))
        }
    }

    static START_ARGC: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
    static START_ARGV: core::sync::atomic::AtomicPtr<*const core::ffi::c_char> = core::sync::atomic::AtomicPtr::new(core::ptr::null_mut());

    // The generated C entry point records the process-owned argument vector
    // before entering Rust. No allocation or environment access is needed here.
    #[no_mangle]
    pub unsafe extern "C" fn __urc_init_args(argc: core::ffi::c_int, argv: *mut *const core::ffi::c_char) {
        START_ARGV.store(argv, core::sync::atomic::Ordering::Relaxed);
        START_ARGC.store(argc.max(0) as usize, core::sync::atomic::Ordering::Release);
    }

    pub fn args() -> Args {
        Args { inner: args_os() }
    }
    pub struct Args {
        inner: ArgsOs,
    }
    impl Iterator for Args {
        type Item = String;
        fn next(&mut self) -> Option<String> { self.inner.next().map(|argument| argument.into_string().unwrap()) }
        fn size_hint(&self) -> (usize, Option<usize>) { self.inner.size_hint() }
    }
    impl DoubleEndedIterator for Args { fn next_back(&mut self) -> Option<String> { self.inner.next_back().map(|argument| argument.into_string().unwrap()) } }
    impl ExactSizeIterator for Args {}

    pub fn args_os() -> ArgsOs {
        let mut argc = START_ARGC.load(core::sync::atomic::Ordering::Acquire);
        let mut argv = START_ARGV.load(core::sync::atomic::Ordering::Relaxed);
        #[cfg(target_os="macos")]
        if argv.is_null() {
            // Also works in foreign constructors and programs with a custom
            // no_main entry point, before our normal entry point has run.
            unsafe extern "C" {
                fn _NSGetArgc() -> *const core::ffi::c_int;
                fn _NSGetArgv() -> *const *mut *const core::ffi::c_char;
            }
            unsafe { argc = (*_NSGetArgc()).max(0) as usize; argv = *_NSGetArgv(); }
        }
        let mut arguments = Vec::with_capacity(argc);
        if !argv.is_null() {
            for index in 0..argc {
                unsafe {
                    let bytes = core::ffi::CStr::from_ptr(*argv.add(index)).to_bytes();
                    arguments.push(OsStr::from_encoded_bytes_unchecked(bytes).to_os_string());
                }
            }
        }
        ArgsOs { inner: arguments.into_iter() }
    }
    pub struct ArgsOs {
        inner: alloc_crate::vec::IntoIter<OsString>,
    }
    impl Iterator for ArgsOs {
        type Item = OsString;
        fn next(&mut self) -> Option<OsString> { self.inner.next() }
        fn size_hint(&self) -> (usize, Option<usize>) { self.inner.size_hint() }
    }
    impl DoubleEndedIterator for ArgsOs { fn next_back(&mut self) -> Option<OsString> { self.inner.next_back() } }
    impl ExactSizeIterator for ArgsOs {}

    pub fn current_dir() -> super::io::Result<super::path::PathBuf> {
        #[cfg(unix)]
        unsafe {
            unsafe extern "C" {
                fn getcwd(buffer: *mut core::ffi::c_char, size: usize) -> *mut core::ffi::c_char;
                fn free(pointer: *mut core::ffi::c_void);
            }
            let buffer = getcwd(core::ptr::null_mut(), 0);
            if buffer.is_null() { return Err(super::io::Error::last_os_error()); }
            let bytes = core::ffi::CStr::from_ptr(buffer).to_bytes();
            let path = OsStr::from_encoded_bytes_unchecked(bytes).to_os_string();
            free(buffer.cast());
            return Ok(super::path::PathBuf::from(path));
        }
        #[cfg(not(unix))]
        unimplemented!("reading the working directory on this target");
    }

    pub fn set_current_dir<P: AsRef<super::path::Path>>(path: P) -> super::io::Result<()> {
        let path = super::ffi::CString::new(path.as_ref().as_os_str().as_encoded_bytes())
            .map_err(|_| super::io::Error::new(super::io::ErrorKind::InvalidInput, "path contains NUL"))?;
        #[cfg(unix)]
        unsafe {
            unsafe extern "C" { fn chdir(path: *const core::ffi::c_char) -> core::ffi::c_int; }
            if chdir(path.as_ptr()) == 0 { return Ok(()); }
            return Err(super::io::Error::last_os_error());
        }
        #[cfg(not(unix))]
        unimplemented!("changing the working directory on this target");
    }

    pub fn current_exe() -> super::io::Result<super::path::PathBuf> {
        #[cfg(target_os = "macos")]
        unsafe {
            unsafe extern "C" { fn _NSGetExecutablePath(buffer: *mut core::ffi::c_char, size: *mut u32) -> i32; }
            let mut size = 0;
            _NSGetExecutablePath(core::ptr::null_mut(), &mut size);
            let mut bytes = alloc_crate::vec![0u8; size as usize];
            if _NSGetExecutablePath(bytes.as_mut_ptr().cast(), &mut size) != 0 {
                return Err(super::io::ErrorKind::Other.into());
            }
            let path = super::path::PathBuf::from(OsStr::from_encoded_bytes_unchecked(core::ffi::CStr::from_ptr(bytes.as_ptr().cast()).to_bytes()).to_os_string());
            return super::fs::canonicalize(path);
        }
        #[cfg(target_os = "linux")]
        return super::fs::read_link("/proc/self/exe");
        #[cfg(not(any(target_os = "macos", target_os = "linux")))]
        Err(super::io::ErrorKind::Unsupported.into())
    }

    pub fn temp_dir() -> super::path::PathBuf {
        var_os("TMPDIR").map(super::path::PathBuf::from).unwrap_or_else(|| super::path::PathBuf::from("/tmp"))
    }

    pub fn home_dir() -> Option<super::path::PathBuf> {
        var_os("HOME").map(|s| super::path::PathBuf::from(s.to_str().unwrap_or("")))
    }

    pub fn split_paths<T: AsRef<OsStr> + ?Sized>(unparsed: &T) -> SplitPaths<'_> {
        let paths = unparsed.as_ref().as_encoded_bytes().split(|b| *b == b':')
            .map(|bytes| super::path::PathBuf::from(unsafe { OsStr::from_encoded_bytes_unchecked(bytes) }.to_os_string()))
            .collect::<Vec<_>>();
        SplitPaths { inner: paths.into_iter(), _marker: core::marker::PhantomData }
    }

    pub struct SplitPaths<'a> {
        inner: alloc_crate::vec::IntoIter<super::path::PathBuf>,
        _marker: core::marker::PhantomData<&'a OsStr>,
    }

    impl<'a> Iterator for SplitPaths<'a> {
        type Item = super::path::PathBuf;
        fn next(&mut self) -> Option<Self::Item> {
            self.inner.next()
        }
    }
    impl DoubleEndedIterator for SplitPaths<'_> { fn next_back(&mut self) -> Option<super::path::PathBuf> { self.inner.next_back() } }

    pub fn join_paths<I, T>(paths: I) -> Result<OsString, JoinPathsError>
    where
        I: IntoIterator<Item = T>,
        T: AsRef<OsStr>,
    {
        let mut bytes = Vec::new();
        for (index, path) in paths.into_iter().enumerate() {
            let value = path.as_ref().as_encoded_bytes();
            if value.contains(&b':') { return Err(JoinPathsError); }
            if index != 0 { bytes.push(b':'); }
            bytes.extend_from_slice(value);
        }
        Ok(unsafe { OsStr::from_encoded_bytes_unchecked(&bytes) }.to_os_string())
    }

    #[derive(Debug)]
    pub struct JoinPathsError;

    impl core::fmt::Display for JoinPathsError {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(f, "failed to join paths")
        }
    }

    impl core::error::Error for JoinPathsError {}

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum VarError {
        NotPresent,
        NotUnicode(super::ffi::OsString),
    }

    impl core::fmt::Display for VarError {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match self {
                Self::NotPresent => f.write_str("environment variable not found"),
                Self::NotUnicode(value) => write!(f, "environment variable was not valid unicode: {:?}", value),
            }
        }
    }
    impl core::error::Error for VarError {}

    pub mod consts {
        #[cfg(target_arch = "aarch64")] pub const ARCH: &str = "aarch64";
        #[cfg(target_arch = "x86_64")] pub const ARCH: &str = "x86_64";
        #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))] pub const ARCH: &str = "unknown";
        #[cfg(target_os = "macos")] pub const OS: &str = "macos";
        #[cfg(target_os = "linux")] pub const OS: &str = "linux";
        #[cfg(not(any(target_os = "macos", target_os = "linux")))] pub const OS: &str = "unknown";
        pub const FAMILY: &str = "unix";
        pub const EXE_SUFFIX: &str = "";
        pub const EXE_EXTENSION: &str = "";
        pub const DLL_PREFIX: &str = "lib";
        #[cfg(target_os = "macos")] pub const DLL_SUFFIX: &str = ".dylib";
        #[cfg(not(target_os = "macos"))] pub const DLL_SUFFIX: &str = ".so";
        #[cfg(target_os = "macos")] pub const DLL_EXTENSION: &str = "dylib";
        #[cfg(not(target_os = "macos"))] pub const DLL_EXTENSION: &str = "so";
    }

    pub const ARCH: &str = consts::ARCH;
    pub const OS: &str = consts::OS;
    pub const FAMILY: &str = consts::FAMILY;
}

#[cfg(unix)]
pub mod fs;
#[cfg(not(unix))]
pub mod fs {
    use super::io::{self, Read, Seek, Write};
    use super::path::Path;
    use alloc_crate::string::String;
    use alloc_crate::vec::Vec;

    #[derive(Debug)]
    pub struct File;

    #[derive(Clone, Copy, Debug, Default)]
    pub struct FileTimes {
        accessed: Option<crate::time::SystemTime>,
        modified: Option<crate::time::SystemTime>,
    }

    impl FileTimes {
        pub const fn new() -> Self {
            Self { accessed: None, modified: None }
        }
        pub fn set_accessed(mut self, time: crate::time::SystemTime) -> Self {
            self.accessed = Some(time);
            self
        }
        pub fn set_modified(mut self, time: crate::time::SystemTime) -> Self {
            self.modified = Some(time);
            self
        }
    }

    #[derive(Clone, Debug, Default)]
    pub struct OpenOptions;

    impl OpenOptions {
        pub fn new() -> Self { Self }
        pub fn read(&mut self, _read: bool) -> &mut Self { self }
        pub fn write(&mut self, _write: bool) -> &mut Self { self }
        pub fn append(&mut self, _append: bool) -> &mut Self { self }
        pub fn truncate(&mut self, _truncate: bool) -> &mut Self { self }
        pub fn create(&mut self, _create: bool) -> &mut Self { self }
        pub fn create_new(&mut self, _create_new: bool) -> &mut Self { self }
        pub fn open<P: AsRef<Path>>(&self, path: P) -> io::Result<File> { File::open(path) }
    }

    impl File {
        pub fn open<P: AsRef<Path>>(path: P) -> io::Result<File> {
            let _ = path;
            Ok(File)
        }
        pub fn create<P: AsRef<Path>>(path: P) -> io::Result<File> {
            let _ = path;
            Ok(File)
        }
        pub fn try_clone(&self) -> io::Result<File> {
            Ok(File)
        }
        pub fn sync_all(&self) -> io::Result<()> {
            Ok(())
        }
        pub fn sync_data(&self) -> io::Result<()> {
            Ok(())
        }
        pub fn set_len(&self, size: u64) -> io::Result<()> {
            let _ = size;
            Ok(())
        }
        pub fn metadata(&self) -> io::Result<Metadata> {
            Ok(Metadata)
        }
        pub fn set_permissions(&self, perm: Permissions) -> io::Result<()> {
            let _ = perm;
            Ok(())
        }
        pub fn set_times(&self, _times: FileTimes) -> io::Result<()> {
            Err(io::Error::new(io::ErrorKind::Unsupported, "setting file timestamps is not implemented"))
        }
        pub fn set_modified(&self, time: crate::time::SystemTime) -> io::Result<()> {
            self.set_times(FileTimes::new().set_modified(time))
        }
    }

    impl Seek for File {
        fn seek(&mut self, pos: io::SeekFrom) -> io::Result<u64> {
            let _ = pos;
            Ok(0)
        }
    }

    impl<'a> Read for &'a File {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            let _ = buf;
            Ok(0)
        }
    }

    impl<'a> Write for &'a File {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            Ok(buf.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    impl<'a> Seek for &'a File {
        fn seek(&mut self, pos: io::SeekFrom) -> io::Result<u64> {
            let _ = pos;
            Ok(0)
        }
    }

    impl Read for File {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            let _ = buf;
            Ok(0)
        }
    }

    impl Write for File {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            Ok(buf.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    impl crate::os::fd::AsRawFd for File {
        fn as_raw_fd(&self) -> crate::os::fd::RawFd { 0 }
    }
    impl crate::os::fd::FromRawFd for File {
        unsafe fn from_raw_fd(_fd: crate::os::fd::RawFd) -> Self { File }
    }
    impl crate::os::fd::IntoRawFd for File {
        fn into_raw_fd(self) -> crate::os::fd::RawFd { 0 }
    }
    impl crate::os::fd::AsFd for File {
        fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> {
            unsafe { crate::os::fd::BorrowedFd::borrow_raw(0) }
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct FileType(u8);

    impl FileType {
        pub fn is_dir(&self) -> bool { self.0 == 1 }
        pub fn is_file(&self) -> bool { self.0 == 0 }
        pub fn is_symlink(&self) -> bool { self.0 == 2 }
    }

    impl crate::os::unix::fs::FileTypeExt for FileType {}

    #[derive(Clone, Debug)]
    pub struct Metadata;

    impl Metadata {
        pub fn is_dir(&self) -> bool { false }
        pub fn is_file(&self) -> bool { true }
        pub fn is_symlink(&self) -> bool { false }
        pub fn file_type(&self) -> FileType { FileType(0) }
        pub fn len(&self) -> u64 { 0 }
        pub fn permissions(&self) -> Permissions { Permissions }
        pub fn modified(&self) -> io::Result<crate::time::SystemTime> { Ok(crate::time::SystemTime::UNIX_EPOCH) }
        pub fn accessed(&self) -> io::Result<crate::time::SystemTime> { Ok(crate::time::SystemTime::UNIX_EPOCH) }
        pub fn created(&self) -> io::Result<crate::time::SystemTime> { Ok(crate::time::SystemTime::UNIX_EPOCH) }
    }

    impl crate::os::unix::fs::MetadataExt for Metadata {}

    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct Permissions;

    impl Permissions {
        pub fn readonly(&self) -> bool { false }
        pub fn set_readonly(&mut self, _readonly: bool) {}
    }

    impl crate::os::unix::fs::PermissionsExt for Permissions {
        fn from_mode(_mode: u32) -> Self { Permissions }
    }

    #[derive(Debug)]
    pub struct ReadDir;
    impl Iterator for ReadDir {
        type Item = io::Result<DirEntry>;
        fn next(&mut self) -> Option<Self::Item> { None }
    }

    #[derive(Debug)]
    pub struct DirEntry;
    impl DirEntry {
        pub fn path(&self) -> super::path::PathBuf { super::path::PathBuf::new() }
        pub fn file_name(&self) -> super::ffi::OsString { super::ffi::OsString::new() }
        pub fn metadata(&self) -> io::Result<Metadata> { Ok(Metadata) }
        pub fn file_type(&self) -> io::Result<FileType> { Ok(FileType(0)) }
    }
    impl crate::os::unix::fs::DirEntryExt for DirEntry {}

    pub fn read<P: AsRef<Path>>(path: P) -> io::Result<Vec<u8>> {
        let _ = path;
        Ok(Vec::new())
    }

    pub fn read_to_string<P: AsRef<Path>>(path: P) -> io::Result<String> {
        let _ = path;
        Ok(String::new())
    }

    pub fn write<P: AsRef<Path>, C: AsRef<[u8]>>(path: P, contents: C) -> io::Result<()> {
        let _ = (path, contents);
        Ok(())
    }

    pub fn create_dir_all<P: AsRef<Path>>(path: P) -> io::Result<()> {
        let _ = path;
        Ok(())
    }

    pub fn create_dir<P: AsRef<Path>>(path: P) -> io::Result<()> {
        let _ = path;
        Ok(())
    }

    pub fn remove_file<P: AsRef<Path>>(path: P) -> io::Result<()> {
        let _ = path;
        Ok(())
    }

    pub fn remove_dir<P: AsRef<Path>>(path: P) -> io::Result<()> {
        let _ = path;
        Ok(())
    }

    pub fn remove_dir_all<P: AsRef<Path>>(path: P) -> io::Result<()> {
        let _ = path;
        Ok(())
    }

    pub fn canonicalize<P: AsRef<Path>>(path: P) -> io::Result<super::path::PathBuf> {
        Ok(path.as_ref().to_path_buf())
    }

    pub fn metadata<P: AsRef<Path>>(path: P) -> io::Result<Metadata> {
        let _ = path;
        Ok(Metadata)
    }

    pub fn symlink_metadata<P: AsRef<Path>>(path: P) -> io::Result<Metadata> {
        let _ = path;
        Ok(Metadata)
    }

    pub fn copy<P: AsRef<Path>, Q: AsRef<Path>>(from: P, to: Q) -> io::Result<u64> {
        let _ = (from, to);
        Ok(0)
    }

    pub fn hard_link<P: AsRef<Path>, Q: AsRef<Path>>(original: P, link: Q) -> io::Result<()> {
        let _ = (original, link);
        Ok(())
    }

    pub fn rename<P: AsRef<Path>, Q: AsRef<Path>>(from: P, to: Q) -> io::Result<()> {
        let _ = (from, to);
        Ok(())
    }

    pub fn read_dir<P: AsRef<Path>>(path: P) -> io::Result<ReadDir> {
        let _ = path;
        Ok(ReadDir)
    }

    #[derive(Debug, Default)]
    pub struct DirBuilder {
        recursive: bool,
    }

    impl DirBuilder {
        pub fn new() -> Self {
            Self::default()
        }
        pub fn recursive(&mut self, recursive: bool) -> &mut Self {
            self.recursive = recursive;
            self
        }
        pub fn create<P: AsRef<Path>>(&self, path: P) -> io::Result<()> {
            let _ = path;
            Ok(())
        }
    }

    pub fn read_link<P: AsRef<Path>>(path: P) -> io::Result<super::path::PathBuf> {
        let _ = path;
        Ok(super::path::PathBuf::new())
    }

    pub fn set_permissions<P: AsRef<Path>>(path: P, perm: Permissions) -> io::Result<()> {
        let _ = (path, perm);
        Ok(())
    }
}

#[cfg(unix)]
pub mod time;
#[cfg(not(unix))]
pub mod time {
    pub use core::time::Duration;

    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    pub struct Instant;

    impl Instant {
        pub fn now() -> Self {
            Instant
        }
        pub fn elapsed(&self) -> Duration {
            Duration::from_secs(0)
        }
        pub fn duration_since(&self, earlier: Self) -> Duration {
            let _ = earlier;
            Duration::from_secs(0)
        }
        pub fn saturating_duration_since(&self, earlier: Self) -> Duration {
            let _ = earlier;
            Duration::from_secs(0)
        }
        pub fn checked_duration_since(&self, earlier: Self) -> Option<Duration> {
            Some(self.duration_since(earlier))
        }
        pub fn checked_add(&self, _duration: Duration) -> Option<Instant> { Some(*self) }
        pub fn checked_sub(&self, _duration: Duration) -> Option<Instant> { Some(*self) }
    }

    impl core::ops::Sub for Instant {
        type Output = Duration;
        fn sub(self, _other: Instant) -> Duration { Duration::from_secs(0) }
    }

    impl core::ops::Sub<Duration> for Instant {
        type Output = Instant;
        fn sub(self, _other: Duration) -> Instant { self }
    }

    impl core::ops::SubAssign<Duration> for Instant {
        fn sub_assign(&mut self, _other: Duration) {}
    }

    impl core::ops::Add<Duration> for Instant {
        type Output = Instant;
        fn add(self, _duration: Duration) -> Instant { self }
    }

    impl core::ops::AddAssign<Duration> for Instant {
        fn add_assign(&mut self, _other: Duration) {}
    }

    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    pub struct SystemTime;

    #[derive(Clone, Debug)]
    pub struct SystemTimeError(Duration);

    impl SystemTimeError {
        pub fn duration(&self) -> Duration { self.0 }
    }

    impl core::fmt::Display for SystemTimeError {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str("second time provided was later than self")
        }
    }

    impl core::error::Error for SystemTimeError {}

    impl SystemTime {
        pub fn now() -> Self {
            SystemTime
        }
        pub const UNIX_EPOCH: SystemTime = SystemTime;

        pub fn duration_since(&self, earlier: SystemTime) -> Result<Duration, SystemTimeError> {
            let _ = earlier;
            Ok(Duration::from_secs(0))
        }

        pub fn elapsed(&self) -> Result<Duration, SystemTimeError> {
            Ok(Duration::from_secs(0))
        }

        pub fn checked_add(&self, duration: Duration) -> Option<SystemTime> {
            let _ = duration;
            Some(*self)
        }

        pub fn checked_sub(&self, duration: Duration) -> Option<SystemTime> {
            let _ = duration;
            Some(*self)
        }
    }

    impl core::ops::Add<Duration> for SystemTime {
        type Output = SystemTime;
        fn add(self, other: Duration) -> SystemTime {
            let _ = other;
            self
        }
    }
    impl core::ops::Sub<Duration> for SystemTime {
        type Output = SystemTime;
        fn sub(self, other: Duration) -> SystemTime {
            let _ = other;
            self
        }
    }
    impl core::ops::Sub<SystemTime> for SystemTime {
        type Output = Duration;
        fn sub(self, other: SystemTime) -> Duration {
            let _ = other;
            Duration::from_secs(0)
        }
    }
    impl core::ops::AddAssign<Duration> for SystemTime {
        fn add_assign(&mut self, other: Duration) {
            let _ = other;
        }
    }
    impl core::ops::SubAssign<Duration> for SystemTime {
        fn sub_assign(&mut self, other: Duration) {
            let _ = other;
        }
    }

    pub const UNIX_EPOCH: SystemTime = SystemTime;
}

pub mod hash {
    pub use core::hash::*;

    #[derive(Clone, Default, Debug)]
    pub struct RandomState {
        k0: u64,
        k1: u64,
    }

    impl RandomState {
        pub const fn new() -> Self {
            Self { k0: 0, k1: 0 }
        }
    }

    impl BuildHasher for RandomState {
        type Hasher = DefaultHasher;
        fn build_hasher(&self) -> DefaultHasher {
            DefaultHasher::new()
        }
    }

    impl BuildHasher for () {
        type Hasher = DefaultHasher;
        fn build_hasher(&self) -> DefaultHasher {
            DefaultHasher::new()
        }
    }

    #[derive(Clone, Default, Debug)]
    pub struct DefaultHasher {
        state: u64,
    }

    impl DefaultHasher {
        pub const fn new() -> Self {
            Self { state: 0 }
        }
    }

    impl Hasher for DefaultHasher {
        fn finish(&self) -> u64 {
            self.state
        }
        fn write(&mut self, bytes: &[u8]) {
            for &b in bytes {
                self.state = self.state.wrapping_mul(31).wrapping_add(b as u64);
            }
        }
    }
}

pub mod collections {
    pub use alloc_crate::collections::*;
    use alloc_crate::vec::Vec;
    use core::marker::PhantomData;

    pub mod hash_map {
        pub use crate::hash::{DefaultHasher, RandomState};
        pub use super::{Entry, HashMap, OccupiedEntry, VacantEntry};

        pub struct IntoValues<K, V> {
            pub(super) inner: alloc_crate::vec::IntoIter<(K, V)>,
        }
        impl<K, V> Iterator for IntoValues<K, V> {
            type Item = V;
            fn next(&mut self) -> Option<V> {
                self.inner.next().map(|(_, value)| value)
            }
            fn size_hint(&self) -> (usize, Option<usize>) { self.inner.size_hint() }
        }
        impl<K, V> ExactSizeIterator for IntoValues<K, V> {}
        impl<K, V> core::iter::FusedIterator for IntoValues<K, V> {}

        pub struct Iter<'a, K: 'a, V: 'a> {
            pub(super) inner: core::slice::Iter<'a, (K, V)>,
        }
        impl<K, V> Clone for Iter<'_, K, V> {
            fn clone(&self) -> Self { Self { inner: self.inner.clone() } }
        }
        impl<'a, K, V> Iterator for Iter<'a, K, V> {
            type Item = (&'a K, &'a V);
            fn next(&mut self) -> Option<Self::Item> {
                self.inner.next().map(|(key, value)| (key, value))
            }
            fn size_hint(&self) -> (usize, Option<usize>) { self.inner.size_hint() }
        }
        impl<K, V> ExactSizeIterator for Iter<'_, K, V> {}
        impl<K, V> core::iter::FusedIterator for Iter<'_, K, V> {}
        impl<K: core::fmt::Debug, V: core::fmt::Debug> core::fmt::Debug for Iter<'_, K, V> {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                f.debug_list().entries(self.clone()).finish()
            }
        }
    }

    pub enum Entry<'a, K: 'a, V: 'a> {
        Occupied(OccupiedEntry<'a, K, V>),
        Vacant(VacantEntry<'a, K, V>),
    }

    pub struct OccupiedEntry<'a, K: 'a, V: 'a> {
        entry: &'a mut (K, V),
    }

    pub struct VacantEntry<'a, K: 'a, V: 'a> {
        key: K,
        map: &'a mut alloc_crate::vec::Vec<(K, V)>,
    }

    impl<'a, K: 'a, V: 'a> Entry<'a, K, V> {
        pub fn or_insert(self, default: V) -> &'a mut V {
            match self {
                Entry::Occupied(o) => o.into_mut(),
                Entry::Vacant(v) => v.insert(default),
            }
        }
        pub fn or_insert_with<F: FnOnce() -> V>(self, default: F) -> &'a mut V {
            match self {
                Entry::Occupied(o) => o.into_mut(),
                Entry::Vacant(v) => v.insert(default()),
            }
        }
        pub fn key(&self) -> &K {
            match self {
                Entry::Occupied(o) => o.key(),
                Entry::Vacant(v) => v.key(),
            }
        }
        pub fn and_modify<F: FnOnce(&mut V)>(mut self, f: F) -> Self {
            if let Entry::Occupied(ref mut o) = self {
                f(o.get_mut());
            }
            self
        }
        pub fn or_default(self) -> &'a mut V
        where
            V: Default,
        {
            self.or_insert_with(Default::default)
        }
    }

    impl<'a, K: 'a, V: 'a> OccupiedEntry<'a, K, V> {
        pub fn key(&self) -> &K {
            &self.entry.0
        }
        pub fn get(&self) -> &V {
            &self.entry.1
        }
        pub fn get_mut(&mut self) -> &mut V {
            &mut self.entry.1
        }
        pub fn into_mut(self) -> &'a mut V {
            &mut self.entry.1
        }
        pub fn insert(&mut self, value: V) -> V {
            core::mem::replace(&mut self.entry.1, value)
        }
    }

    impl<'a, K: 'a, V: 'a> VacantEntry<'a, K, V> {
        pub fn key(&self) -> &K {
            &self.key
        }
        pub fn into_key(self) -> K {
            self.key
        }
        pub fn insert(self, value: V) -> &'a mut V {
            self.map.push((self.key, value));
            &mut self.map.last_mut().unwrap().1
        }
    }

    #[derive(Clone)]
    pub struct HashMap<K, V, S = crate::hash::RandomState> {
        entries: Vec<(K, V)>,
        _marker: PhantomData<S>,
    }

    impl<K: core::fmt::Debug, V: core::fmt::Debug, S> core::fmt::Debug for HashMap<K, V, S> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.debug_map().entries(self.entries.iter().map(|(k, v)| (k, v))).finish()
        }
    }

    impl<K, V, S: Default> Default for HashMap<K, V, S> {
        fn default() -> Self {
            Self {
                entries: Vec::new(),
                _marker: PhantomData,
            }
        }
    }

    impl<K, V> HashMap<K, V, crate::hash::RandomState> {
        pub fn new() -> Self {
            Self { entries: Vec::new(), _marker: PhantomData }
        }
        pub fn with_capacity(cap: usize) -> Self {
            Self { entries: Vec::with_capacity(cap), _marker: PhantomData }
        }
    }

    impl<K, V> HashMap<K, V, ()> {
        pub fn new() -> Self {
            Self { entries: Vec::new(), _marker: PhantomData }
        }
        pub fn with_capacity(cap: usize) -> Self {
            Self { entries: Vec::with_capacity(cap), _marker: PhantomData }
        }
    }

    impl<K, V, S> HashMap<K, V, S> {
        pub fn with_hasher(hash_builder: S) -> Self {
            let _ = hash_builder;
            Self { entries: Vec::new(), _marker: PhantomData }
        }
        pub fn with_capacity_and_hasher(cap: usize, hash_builder: S) -> Self {
            let _ = hash_builder;
            Self { entries: Vec::with_capacity(cap), _marker: PhantomData }
        }
        pub fn len(&self) -> usize {
            self.entries.len()
        }
        pub fn is_empty(&self) -> bool {
            self.entries.is_empty()
        }
        pub fn clear(&mut self) {
            self.entries.clear();
        }
        pub fn retain<F: FnMut(&K, &mut V) -> bool>(&mut self, mut f: F) {
            self.entries.retain_mut(|(key, value)| f(key, value));
        }
        pub fn capacity(&self) -> usize {
            self.entries.capacity()
        }
        pub fn reserve(&mut self, additional: usize) {
            self.entries.reserve(additional);
        }
        pub fn iter(&self) -> hash_map::Iter<'_, K, V> {
            hash_map::Iter { inner: self.entries.iter() }
        }
        pub fn iter_mut(&mut self) -> impl Iterator<Item = (&K, &mut V)> {
            self.entries.iter_mut().map(|(k, v)| (&*k, v))
        }
        pub fn keys(&self) -> impl Iterator<Item = &K> {
            self.entries.iter().map(|(k, _)| k)
        }
        pub fn values(&self) -> impl Iterator<Item = &V> {
            self.entries.iter().map(|(_, v)| v)
        }
        pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
            self.entries.iter_mut().map(|(_, v)| v)
        }
        pub fn drain(&mut self) -> alloc_crate::vec::IntoIter<(K, V)> {
            core::mem::take(&mut self.entries).into_iter()
        }
        pub fn into_values(self) -> hash_map::IntoValues<K, V> {
            hash_map::IntoValues { inner: self.entries.into_iter() }
        }
    }

    impl<K: PartialEq, V, S> HashMap<K, V, S> {
        pub fn get<Q>(&self, k: &Q) -> Option<&V>
        where
            K: core::borrow::Borrow<Q>,
            Q: ?Sized + PartialEq,
        {
            self.entries.iter().find(|(key, _)| key.borrow() == k).map(|(_, v)| v)
        }

        pub fn get_mut<Q>(&mut self, k: &Q) -> Option<&mut V>
        where
            K: core::borrow::Borrow<Q>,
            Q: ?Sized + PartialEq,
        {
            self.entries.iter_mut().find(|(key, _)| key.borrow() == k).map(|(_, v)| v)
        }

        pub fn contains_key<Q>(&self, k: &Q) -> bool
        where
            K: core::borrow::Borrow<Q>,
            Q: ?Sized + PartialEq,
        {
            self.get(k).is_some()
        }

        pub fn insert(&mut self, k: K, v: V) -> Option<V> {
            if let Some(existing) = self.entries.iter_mut().find(|(key, _)| *key == k) {
                Some(core::mem::replace(&mut existing.1, v))
            } else {
                self.entries.push((k, v));
                None
            }
        }

        pub fn remove<Q>(&mut self, k: &Q) -> Option<V>
        where
            K: core::borrow::Borrow<Q>,
            Q: ?Sized + PartialEq,
        {
            if let Some(pos) = self.entries.iter().position(|(key, _)| key.borrow() == k) {
                Some(self.entries.remove(pos).1)
            } else {
                None
            }
        }

        pub fn entry(&mut self, key: K) -> hash_map::Entry<'_, K, V> {
            if let Some(pos) = self.entries.iter().position(|(k, _)| *k == key) {
                hash_map::Entry::Occupied(hash_map::OccupiedEntry {
                    entry: &mut self.entries[pos],
                })
            } else {
                hash_map::Entry::Vacant(hash_map::VacantEntry {
                    key,
                    map: &mut self.entries,
                })
            }
        }
    }

    pub struct Iter<'a, T> {
        inner: alloc_crate::vec::IntoIter<T>,
    }

    impl<'a, T> Iterator for Iter<'a, T> {
        type Item = T;
        fn next(&mut self) -> Option<Self::Item> {
            self.inner.next()
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            self.inner.size_hint()
        }
    }

    impl<K, V, S> IntoIterator for HashMap<K, V, S> {
        type Item = (K, V);
        type IntoIter = alloc_crate::vec::IntoIter<(K, V)>;
        fn into_iter(self) -> Self::IntoIter {
            self.entries.into_iter()
        }
    }

    impl<'a, K: 'a, V: 'a, S> IntoIterator for &'a HashMap<K, V, S> {
        type Item = (&'a K, &'a V);
        type IntoIter = hash_map::Iter<'a, K, V>;
        fn into_iter(self) -> Self::IntoIter {
            self.iter()
        }
    }

    impl<'a, K: 'a, V: 'a, S> IntoIterator for &'a mut HashMap<K, V, S> {
        type Item = (&'a K, &'a mut V);
        type IntoIter = Iter<'a, (&'a K, &'a mut V)>;
        fn into_iter(self) -> Self::IntoIter {
            let v: Vec<(&'a K, &'a mut V)> = self.entries.iter_mut().map(|(k, v)| (&*k, v)).collect();
            Iter { inner: v.into_iter() }
        }
    }

    impl<K, V, S, Q> core::ops::Index<&Q> for HashMap<K, V, S>
    where
        K: core::borrow::Borrow<Q> + PartialEq,
        Q: ?Sized + PartialEq,
    {
        type Output = V;
        fn index(&self, key: &Q) -> &V {
            self.get(key).expect("no entry found for key")
        }
    }

    impl<K: PartialEq, V, S> Extend<(K, V)> for HashMap<K, V, S> {
        fn extend<T: IntoIterator<Item = (K, V)>>(&mut self, iter: T) {
            for (k, v) in iter {
                self.insert(k, v);
            }
        }
    }

    impl<'a, K: PartialEq + Copy, V: Copy, S> Extend<(&'a K, &'a V)> for HashMap<K, V, S> {
        fn extend<T: IntoIterator<Item = (&'a K, &'a V)>>(&mut self, iter: T) {
            for (&k, &v) in iter {
                self.insert(k, v);
            }
        }
    }

    impl<K: PartialEq, V, S: Default> FromIterator<(K, V)> for HashMap<K, V, S> {
        fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
            let mut map = Self::default();
            map.extend(iter);
            map
        }
    }

    impl<'a, K: PartialEq + Clone + 'a, V: Clone + 'a, S: Default> FromIterator<(&'a K, &'a V)> for HashMap<K, V, S> {
        fn from_iter<T: IntoIterator<Item = (&'a K, &'a V)>>(iter: T) -> Self {
            let mut map = Self::default();
            for (&ref k, &ref v) in iter {
                map.insert(k.clone(), v.clone());
            }
            map
        }
    }

    impl<K: PartialEq, V: PartialEq, S> PartialEq for HashMap<K, V, S> {
        fn eq(&self, other: &Self) -> bool {
            if self.len() != other.len() {
                return false;
            }
            for (k, v) in self.iter() {
                match other.get(k) {
                    Some(ov) => if ov != v { return false; },
                    None => return false,
                }
            }
            true
        }
    }

    impl<K: Eq, V: Eq, S> Eq for HashMap<K, V, S> {}

    pub mod hash_set {
        pub use super::HashSet;

        pub struct Iter<'a, T: 'a> {
            pub(super) inner: super::hash_map::Iter<'a, T, ()>,
        }

        impl<T> Clone for Iter<'_, T> {
            fn clone(&self) -> Self {
                Self { inner: self.inner.clone() }
            }
        }

        impl<'a, T> Iterator for Iter<'a, T> {
            type Item = &'a T;
            fn next(&mut self) -> Option<Self::Item> {
                self.inner.next().map(|(key, ())| key)
            }
            fn size_hint(&self) -> (usize, Option<usize>) {
                self.inner.size_hint()
            }
        }

        impl<T> ExactSizeIterator for Iter<'_, T> {}
        impl<T> core::iter::FusedIterator for Iter<'_, T> {}

        pub struct Difference<'a, T, S = crate::hash::RandomState> {
            pub(super) iter: Iter<'a, T>,
            pub(super) other: &'a super::HashSet<T, S>,
        }

        impl<T, S> Clone for Difference<'_, T, S> {
            fn clone(&self) -> Self {
                Self { iter: self.iter.clone(), other: self.other }
            }
        }

        impl<'a, T: PartialEq, S> Iterator for Difference<'a, T, S> {
            type Item = &'a T;

            fn next(&mut self) -> Option<Self::Item> {
                self.iter.find(|item| !self.other.contains(*item))
            }

            fn size_hint(&self) -> (usize, Option<usize>) {
                (0, Some(self.iter.len()))
            }
        }

        impl<T: PartialEq, S> core::iter::FusedIterator for Difference<'_, T, S> {}

        impl<T: PartialEq + core::fmt::Debug, S> core::fmt::Debug for Difference<'_, T, S> {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                f.debug_list().entries(self.clone()).finish()
            }
        }

        pub struct Intersection<'a, T, S> {
            pub(super) iter: Iter<'a, T>,
            pub(super) other: &'a super::HashSet<T, S>,
        }

        impl<T, S> Clone for Intersection<'_, T, S> {
            fn clone(&self) -> Self {
                Self { iter: self.iter.clone(), other: self.other }
            }
        }

        impl<'a, T: PartialEq, S> Iterator for Intersection<'a, T, S> {
            type Item = &'a T;

            fn next(&mut self) -> Option<Self::Item> {
                self.iter.find(|item| self.other.contains(*item))
            }

            fn size_hint(&self) -> (usize, Option<usize>) {
                (0, Some(self.iter.len()))
            }
        }

        impl<T: PartialEq, S> core::iter::FusedIterator for Intersection<'_, T, S> {}

        impl<T: PartialEq + core::fmt::Debug, S> core::fmt::Debug for Intersection<'_, T, S> {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                f.debug_list().entries(self.clone()).finish()
            }
        }
    }

    #[derive(Clone, Debug)]
    pub struct HashSet<T, S = crate::hash::RandomState> {
        map: HashMap<T, (), S>,
    }

    impl<T, S: Default> Default for HashSet<T, S> {
        fn default() -> Self {
            Self {
                map: HashMap::default(),
            }
        }
    }

    impl<T: PartialEq, S> Extend<T> for HashSet<T, S> {
        fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
            for item in iter {
                self.insert(item);
            }
        }
    }

    impl<'a, T: PartialEq + Copy, S> Extend<&'a T> for HashSet<T, S> {
        fn extend<I: IntoIterator<Item = &'a T>>(&mut self, iter: I) {
            for &item in iter {
                self.insert(item);
            }
        }
    }

    impl<T> HashSet<T, crate::hash::RandomState> {
        pub fn new() -> Self {
            Self { map: HashMap::default() }
        }
        pub fn with_capacity(cap: usize) -> Self {
            Self { map: HashMap::with_capacity(cap) }
        }
    }

    impl<T> HashSet<T, ()> {
        pub fn new() -> Self {
            Self { map: HashMap::default() }
        }
        pub fn with_capacity(cap: usize) -> Self {
            Self { map: HashMap::with_capacity_and_hasher(cap, ()) }
        }
    }

    impl<T, S> HashSet<T, S> {
        pub fn with_hasher(hash_builder: S) -> Self {
            Self { map: HashMap::with_hasher(hash_builder) }
        }
        pub fn with_capacity_and_hasher(cap: usize, hash_builder: S) -> Self {
            Self { map: HashMap::with_capacity_and_hasher(cap, hash_builder) }
        }
        pub fn len(&self) -> usize {
            self.map.len()
        }
        pub fn is_empty(&self) -> bool {
            self.map.is_empty()
        }
        pub fn clear(&mut self) {
            self.map.clear();
        }
        pub fn iter(&self) -> hash_set::Iter<'_, T> {
            hash_set::Iter { inner: self.map.iter() }
        }
        pub fn reserve(&mut self, additional: usize) {
            self.map.reserve(additional);
        }
        pub fn drain(&mut self) -> impl Iterator<Item = T> {
            self.map.drain().map(|(k, _)| k)
        }
    }

    impl<T: PartialEq, S> HashSet<T, S> {
        pub fn difference<'a>(&'a self, other: &'a Self) -> hash_set::Difference<'a, T, S> {
            hash_set::Difference { iter: self.iter(), other }
        }

        pub fn intersection<'a>(&'a self, other: &'a Self) -> hash_set::Intersection<'a, T, S> {
            let (smaller, larger) = if self.len() <= other.len() {
                (self, other)
            } else {
                (other, self)
            };
            hash_set::Intersection { iter: smaller.iter(), other: larger }
        }

        pub fn get<Q: ?Sized + PartialEq>(&self, value: &Q) -> Option<&T>
        where T: core::borrow::Borrow<Q>,
        {
            self.map.entries.iter().find(|(key, _)| key.borrow() == value).map(|(key, _)| key)
        }
        pub fn contains<Q>(&self, value: &Q) -> bool
        where
            T: core::borrow::Borrow<Q>,
            Q: ?Sized + PartialEq,
        {
            self.map.contains_key(value)
        }

        pub fn insert(&mut self, value: T) -> bool {
            self.map.insert(value, ()).is_none()
        }

        pub fn replace(&mut self, value: T) -> Option<T> {
            if let Some((key, _)) = self.map.entries.iter_mut().find(|(key, _)| *key == value) {
                Some(core::mem::replace(key, value))
            } else {
                self.map.entries.push((value, ()));
                None
            }
        }

        pub fn remove<Q>(&mut self, value: &Q) -> bool
        where
            T: core::borrow::Borrow<Q>,
            Q: ?Sized + PartialEq,
        {
            self.map.remove(value).is_some()
        }
    }

    impl<T, S> IntoIterator for HashSet<T, S> {
        type Item = T;
        type IntoIter = core::iter::Map<alloc_crate::vec::IntoIter<(T, ())>, fn((T, ())) -> T>;
        fn into_iter(self) -> Self::IntoIter {
            self.map.into_iter().map(|(t, ())| t)
        }
    }

    impl<'a, T: 'a, S> IntoIterator for &'a HashSet<T, S> {
        type Item = &'a T;
        type IntoIter = Iter<'a, &'a T>;
        fn into_iter(self) -> Self::IntoIter {
            let v: Vec<&'a T> = self.map.keys().collect();
            Iter { inner: v.into_iter() }
        }
    }

    impl<T: PartialEq, S: Default> FromIterator<T> for HashSet<T, S> {
        fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
            let mut set = Self::default();
            set.extend(iter);
            set
        }
    }

    impl<T: Eq + core::hash::Hash, const N: usize> From<[T; N]> for HashSet<T> {
        fn from(values: [T; N]) -> Self {
            values.into_iter().collect()
        }
    }

    impl<'a, T: PartialEq + Clone + 'a, S: Default> FromIterator<&'a T> for HashSet<T, S> {
        fn from_iter<I: IntoIterator<Item = &'a T>>(iter: I) -> Self {
            let mut set = Self::default();
            for &ref item in iter {
                set.insert(item.clone());
            }
            set
        }
    }

    impl<T: PartialEq, S> PartialEq for HashSet<T, S> {
        fn eq(&self, other: &Self) -> bool {
            self.map == other.map
        }
    }

    impl<T: Eq, S> Eq for HashSet<T, S> {}
}

pub mod arch {
    pub use core::arch::*;
    #[cfg(target_arch = "x86_64")]
    pub use core::arch::x86_64::*;
    #[cfg(target_arch = "x86")]
    pub use core::arch::x86::*;
    #[cfg(target_arch = "aarch64")]
    pub use core::arch::aarch64::*;

    #[macro_export]
    macro_rules! is_x86_feature_detected {
        ($($arg:tt)*) => {
            false
        };
    }
    pub use is_x86_feature_detected;

    #[doc(hidden)]
    pub fn __aarch64_apple_feature(name: &[u8]) -> bool {
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        {
            use core::ffi::{c_char, c_int, c_void};
            unsafe extern "C" {
                fn sysctlbyname(
                    name: *const c_char,
                    old: *mut c_void,
                    old_len: *mut usize,
                    new: *mut c_void,
                    new_len: usize,
                ) -> c_int;
            }
            if name.last() != Some(&0) {
                return false;
            }
            let mut value: c_int = 0;
            let mut length = core::mem::size_of::<c_int>();
            let result = unsafe {
                sysctlbyname(
                    name.as_ptr().cast(),
                    (&mut value as *mut c_int).cast(),
                    &mut length,
                    core::ptr::null_mut(),
                    0,
                )
            };
            result == 0 && length == core::mem::size_of::<c_int>() && value != 0
        }
        #[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
        {
            let _ = name;
            false
        }
    }

    #[macro_export]
    macro_rules! is_aarch64_feature_detected {
        ("dit") => {
            cfg!(target_feature = "dit")
                || $crate::arch::__aarch64_apple_feature(b"hw.optional.arm.FEAT_DIT\0")
        };
        ("sb") => {
            cfg!(target_feature = "sb")
                || $crate::arch::__aarch64_apple_feature(b"hw.optional.arm.FEAT_SB\0")
        };
        ($($arg:tt)*) => {
            false
        };
    }
    pub use is_aarch64_feature_detected;
}
pub use arch::is_x86_feature_detected;
pub use arch::is_aarch64_feature_detected;

pub mod task {
    pub use core::task::*;
    pub use alloc_crate::task::*;

    #[macro_export]
    macro_rules! ready {
        ($e:expr) => {
            match $e {
                $crate::task::Poll::Ready(t) => t,
                $crate::task::Poll::Pending => return $crate::task::Poll::Pending,
            }
        };
    }
    pub use ready;
}
pub use task::ready;

pub mod thread {
    use alloc_crate::boxed::Box;
    use alloc_crate::vec::Vec;
    use core::any::Any;
    use core::ffi::c_void;
    use core::marker::PhantomData;

    pub type Result<T> = core::result::Result<T, Box<dyn Any + Send + 'static>>;

    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct ThreadId(usize);

    #[cfg(unix)]
    mod parking;

    #[derive(Clone)]
    pub struct Thread {
        id: ThreadId,
        #[cfg(unix)]
        parker: parking::Parker,
    }
    impl core::fmt::Debug for Thread {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.debug_struct("Thread").field("id", &self.id).field("name", &self.name()).finish()
        }
    }

    impl Thread {
        pub fn id(&self) -> ThreadId {
            self.id
        }

        pub fn name(&self) -> Option<&str> {
            #[cfg(unix)] { self.parker.name() }
            #[cfg(not(unix))] { None }
        }

        pub fn unpark(&self) {
            #[cfg(unix)] self.parker.unpark();
        }
    }

    #[cfg(unix)]
    unsafe extern "C" {
        fn pthread_self() -> usize;
        fn __urc_thread_create(
            thread: *mut usize,
            start: unsafe extern "C" fn(*mut c_void) -> *mut c_void,
            arg: *mut c_void,
            stack: usize,
        ) -> i32;
        fn pthread_join(thread: usize, value: *mut *mut c_void) -> i32;
        fn pthread_detach(thread: usize) -> i32;
        fn sched_yield() -> i32;
    }

    #[cfg(unix)]
    fn current_id() -> usize {
        unsafe extern "C" { fn __urc_current_thread_id() -> usize; }
        unsafe { __urc_current_thread_id() }
    }

    #[cfg(not(unix))]
    fn current_id() -> usize {
        0
    }

    pub fn current() -> Thread {
        Thread {
            id: ThreadId(current_id()),
            #[cfg(unix)]
            parker: parking::Parker::current(),
        }
    }

    pub(crate) fn __urc_init_main_thread() {
        #[cfg(unix)] parking::Parker::new(Some("main")).unwrap().install();
    }

    pub fn panicking() -> bool {
        crate::panic::active()
    }

    pub fn yield_now() {
        #[cfg(unix)]
        unsafe {
            let _ = sched_yield();
        }
        #[cfg(not(unix))]
        core::hint::spin_loop();
    }

    pub fn park() {
        #[cfg(unix)] current().parker.park(None);
        #[cfg(not(unix))] yield_now();
    }

    pub fn park_timeout(duration: crate::time::Duration) {
        #[cfg(unix)] current().parker.park(Some(duration));
        #[cfg(not(unix))] { let _ = duration; yield_now(); }
    }

    struct Start<F>(F, crate::sync::Arc<core::sync::atomic::AtomicBool>, Thread);

    unsafe extern "C" fn start_thread<F, T>(data: *mut c_void) -> *mut c_void
    where
        F: FnOnce() -> T,
    {
        // Install the handle before freeing Start or running user code: custom
        // allocators and TLS initializers may call thread::current().
        let start = unsafe { &*data.cast::<Start<F>>() };
        unsafe extern "C" { fn __urc_set_thread_id(id: usize); }
        unsafe { __urc_set_thread_id(start.2.id.0); }
        #[cfg(unix)]
        {
            start.2.parker.install();
            start.2.parker.set_os_name();
        }
        let start = unsafe { Box::from_raw(data.cast::<Start<F>>()) };
        let Start(f, finished, _thread) = *start;
        let result = Box::into_raw(Box::new(f())).cast::<c_void>();
        finished.store(true, core::sync::atomic::Ordering::Release);
        result
    }

    pub struct JoinHandle<T> {
        finished: crate::sync::Arc<core::sync::atomic::AtomicBool>,
        pthread: usize,
        thread: Thread,
        joined: bool,
        output: PhantomData<T>,
    }

    unsafe impl<T: Send> Send for JoinHandle<T> {}
    unsafe impl<T: Send> Sync for JoinHandle<T> {}

    impl<T> JoinHandle<T> {
        pub fn is_finished(&self) -> bool { self.finished.load(core::sync::atomic::Ordering::Acquire) }
        pub fn thread(&self) -> &Thread {
            &self.thread
        }

        pub fn join(mut self) -> Result<T> {
            let mut output = core::ptr::null_mut();
            let status = unsafe { pthread_join(self.pthread, &mut output) };
            self.joined = true;
            if status != 0 || output.is_null() {
                return Err(Box::new("thread failed to join"));
            }
            Ok(*unsafe { Box::from_raw(output.cast::<T>()) })
        }

        #[doc(hidden)]
        pub fn as_pthread_t(&self) -> usize {
            self.pthread
        }
    }

    impl<T> core::fmt::Debug for JoinHandle<T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.pad("JoinHandle { .. }")
        }
    }

    impl<T> Drop for JoinHandle<T> {
        fn drop(&mut self) {
            if !self.joined {
                unsafe {
                    let _ = pthread_detach(self.pthread);
                }
            }
        }
    }

    #[derive(Clone, Debug, Default)]
    pub struct Builder {
        name: Option<alloc_crate::string::String>,
        stack_size: Option<usize>,
    }

    impl Builder {
        pub fn new() -> Self {
            Self {
                name: None,
                stack_size: None,
            }
        }

        pub fn name(mut self, name: alloc_crate::string::String) -> Self {
            self.name = Some(name);
            self
        }

        pub fn stack_size(mut self, size: usize) -> Self {
            self.stack_size = Some(size);
            self
        }

        pub fn spawn<F, T>(self, f: F) -> crate::io::Result<JoinHandle<T>>
        where
            F: FnOnce() -> T + Send + 'static,
            T: Send + 'static,
        {
            unsafe { self.spawn_unchecked(f) }
        }

        // The caller must join before any borrowed input expires. The scoped
        // registry below owns that obligation even if a handle is forgotten.
        unsafe fn spawn_unchecked<F, T>(self, f: F) -> crate::io::Result<JoinHandle<T>>
        where F: FnOnce() -> T + Send, T: Send,
        {
            static DEFAULT_STACK: crate::sync::OnceLock<usize> = crate::sync::OnceLock::new();
            let stack = self.stack_size.unwrap_or_else(|| *DEFAULT_STACK.get_or_init(|| {
                crate::env::var("RUST_MIN_STACK").ok().and_then(|value| value.parse().ok())
                    .unwrap_or(2 * 1024 * 1024)
            }));
            if let Some(name) = &self.name {
                assert!(!name.as_bytes().contains(&0), "thread name may not contain null bytes");
            }
            let finished = crate::sync::Arc::new(core::sync::atomic::AtomicBool::new(false));
            unsafe extern "C" { fn __urc_next_thread_id() -> usize; }
            let id = unsafe { __urc_next_thread_id() };
            let thread = Thread {
                id: ThreadId(id),
                #[cfg(unix)]
                parker: parking::Parker::new(self.name.as_deref())?,
            };
            let start = Box::new(Start(f, finished.clone(), thread.clone()));
            let data = Box::into_raw(start).cast::<c_void>();
            let mut pthread = 0usize;
            let status = unsafe {
                __urc_thread_create(
                    &mut pthread,
                    start_thread::<F, T>,
                    data,
                    stack,
                )
            };
            if status != 0 {
                unsafe {
                    drop(Box::from_raw(data.cast::<Start<F>>()));
                }
                return Err(crate::io::Error::from_raw_os_error(status));
            }
            Ok(JoinHandle {
                finished,
                pthread,
                thread,
                joined: false,
                output: PhantomData,
            })
        }

        pub fn spawn_scoped<'scope, 'env, F, T>(
            self,
            scope: &'scope Scope<'scope, 'env>,
            f: F,
        ) -> crate::io::Result<ScopedJoinHandle<'scope, T>>
        where
            F: FnOnce() -> T + Send + 'scope,
            T: Send + 'scope,
        {
            scope.spawn_with(self, f)
        }
    }

    pub fn spawn<F, T>(f: F) -> JoinHandle<T>
    where
        F: FnOnce() -> T + Send + 'static,
        T: Send + 'static,
    {
        Builder::new().spawn(f).unwrap()
    }

    pub struct Scope<'scope, 'env: 'scope> {
        tasks: crate::sync::Arc<ScopedTasks>,
        _marker: PhantomData<(&'scope mut &'scope (), &'env ())>,
    }

    struct ScopedTasks(crate::sync::Mutex<Vec<crate::sync::Arc<ScopedTask>>>);
    struct ScopedTask {
        handle: crate::sync::Mutex<Option<JoinHandle<()>>>,
        thread: Thread,
    }
    impl ScopedTask {
        fn join(&self) -> Result<()> {
            // Hold this lock until the OS join completes, so another joiner
            // cannot mistake a taken but still running handle for completion.
            let mut handle = self.handle.lock().unwrap();
            if let Some(handle) = handle.take() { handle.join() } else { Ok(()) }
        }
    }
    impl ScopedTasks {
        fn join_all(&self) {
            loop {
                let task = self.0.lock().unwrap().pop();
                match task { Some(task) => { task.join().unwrap(); }, None => break }
            }
        }
    }
    impl Drop for ScopedTasks { fn drop(&mut self) { self.join_all(); } }
    struct ScopedResult<T> {
        value: crate::sync::Mutex<Option<T>>,
        finished: core::sync::atomic::AtomicBool,
    }
    pub struct ScopedJoinHandle<'scope, T> {
        task: crate::sync::Arc<ScopedTask>,
        result: crate::sync::Arc<ScopedResult<T>>,
        _marker: PhantomData<(&'scope (), T)>,
    }

    impl<'scope, T> ScopedJoinHandle<'scope, T> {
        pub fn join(self) -> Result<T> {
            self.task.join()?;
            Ok(self.result.value.lock().unwrap().take().unwrap())
        }
        pub fn thread(&self) -> &Thread {
            &self.task.thread
        }
        pub fn is_finished(&self) -> bool {
            self.result.finished.load(core::sync::atomic::Ordering::Acquire)
        }
    }

    impl<'scope, 'env> Scope<'scope, 'env> {
        pub fn spawn<F, T>(&'scope self, f: F) -> ScopedJoinHandle<'scope, T>
        where
            F: FnOnce() -> T + Send + 'scope,
            T: Send + 'scope,
        {
            self.spawn_with(Builder::new(), f).unwrap()
        }

        fn spawn_with<F, T>(&'scope self, builder: Builder, f: F) -> crate::io::Result<ScopedJoinHandle<'scope, T>>
        where F: FnOnce() -> T + Send + 'scope, T: Send + 'scope,
        {
            let result = crate::sync::Arc::new(ScopedResult {
                value: crate::sync::Mutex::new(None),
                finished: core::sync::atomic::AtomicBool::new(false),
            });
            let output = result.clone();
            let handle = unsafe { builder.spawn_unchecked(move || {
                *output.value.lock().unwrap() = Some(f());
                output.finished.store(true, core::sync::atomic::Ordering::Release);
            }) }?;
            let task = crate::sync::Arc::new(ScopedTask {
                thread: handle.thread().clone(),
                handle: crate::sync::Mutex::new(Some(handle)),
            });
            self.tasks.0.lock().unwrap().push(task.clone());
            Ok(ScopedJoinHandle { task, result, _marker: PhantomData })
        }
    }

    pub fn scope<'env, F, T>(f: F) -> T
    where
        F: for<'scope> FnOnce(&'scope Scope<'scope, 'env>) -> T,
    {
        let scope = Scope {
            tasks: crate::sync::Arc::new(ScopedTasks(crate::sync::Mutex::new(Vec::new()))),
            _marker: PhantomData,
        };
        let result = f(&scope);
        scope.tasks.join_all();
        result
    }

    pub fn sleep(duration: crate::time::Duration) {
        #[cfg(unix)] {
            unsafe extern "C" { fn __urc_sleep(seconds: u64, nanos: u32) -> i32; }
            assert_eq!(unsafe { __urc_sleep(duration.as_secs(), duration.subsec_nanos()) }, 0, "could not sleep");
        }
        #[cfg(not(unix))]
        { let _ = duration; }
    }

    pub fn available_parallelism() -> crate::io::Result<core::num::NonZeroUsize> {
        Ok(core::num::NonZeroUsize::new(4).unwrap())
    }

    #[cfg(unix)]
    mod local;
    #[cfg(unix)]
    pub use local::{LocalKey, AccessError};

    pub(crate) fn __urc_cleanup_current_thread() {
        #[cfg(unix)]
        { local::cleanup_current(); parking::cleanup_current(); }
    }


    #[cfg(not(unix))]
    mod fallback_local {
        use super::*;
    pub struct LocalKey<T: 'static> {
        #[doc(hidden)]
        pub init: fn() -> T,
        #[doc(hidden)]
        pub storage: crate::sync::Mutex<Vec<(ThreadId, Box<T>)>>,
    }

    unsafe impl<T: 'static> Sync for LocalKey<T> {}

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct AccessError;

    impl<T: 'static> LocalKey<T> {
        pub const fn new(init: fn() -> T) -> Self {
            Self {
                init,
                storage: crate::sync::Mutex::new(Vec::new()),
            }
        }

        pub fn with<F, R>(&'static self, f: F) -> R
        where
            F: FnOnce(&T) -> R,
        {
            let id = current().id();
            let mut values = self.storage.lock().unwrap();
            let index = values
                .iter()
                .position(|(owner, _)| *owner == id)
                .unwrap_or_else(|| {
                    values.push((id, Box::new((self.init)())));
                    values.len() - 1
                });
            let value = &*values[index].1 as *const T;
            drop(values);
            // Each entry belongs to one thread and its box has a stable address even when the
            // protected vector grows. Reentrant `with` calls therefore remain valid as well.
            unsafe {
                f(&*value)
            }
        }

        pub fn try_with<F, R>(&'static self, f: F) -> core::result::Result<R, AccessError>
        where
            F: FnOnce(&T) -> R,
        {
            Ok(self.with(f))
        }
    }

    }
    #[cfg(not(unix))]
    pub use fallback_local::{LocalKey, AccessError};

    impl<T: 'static> LocalKey<core::cell::Cell<T>> {
        pub fn get(&'static self) -> T
        where
            T: Copy,
        {
            self.with(|c| c.get())
        }

        pub fn set(&'static self, value: T) {
            #[cfg(unix)]
            self.initialize_with(core::cell::Cell::new(value), |initial, cell| {
                if let Some(initial) = initial { cell.set(initial.into_inner()); }
            });
            #[cfg(not(unix))]
            self.with(|c| c.set(value));
        }

        pub fn replace(&'static self, value: T) -> T {
            self.with(|c| c.replace(value))
        }

        pub fn take(&'static self) -> T
        where
            T: Default,
        {
            self.with(|c| c.take())
        }
    }

    impl<T: 'static> LocalKey<core::cell::RefCell<T>> {
        pub fn set(&'static self, value: T) {
            #[cfg(unix)]
            self.initialize_with(core::cell::RefCell::new(value), |initial, cell| {
                if let Some(initial) = initial { *cell.borrow_mut() = initial.into_inner(); }
            });
            #[cfg(not(unix))]
            self.with(|cell| *cell.borrow_mut() = value);
        }

        pub fn take(&'static self) -> T where T: Default {
            self.with(|cell| cell.take())
        }

        pub fn replace(&'static self, value: T) -> T {
            self.with(|cell| cell.replace(value))
        }

        pub fn with_borrow<F, R>(&'static self, f: F) -> R
        where
            F: FnOnce(&T) -> R,
        {
            self.with(|c| f(&c.borrow()))
        }

        pub fn with_borrow_mut<F, R>(&'static self, f: F) -> R
        where
            F: FnOnce(&mut T) -> R,
        {
            self.with(|c| f(&mut c.borrow_mut()))
        }
    }
}

#[macro_export]
macro_rules! thread_local {
    () => {};
    ($(#[$attr:meta])* $vis:vis static $name:ident: $t:ty = const { $init:expr }; $($rest:tt)*) => {
        $(#[$attr])* $vis static $name: $crate::thread::LocalKey<$t> =
            $crate::thread::LocalKey::new(|| $init);
        $crate::thread_local!($($rest)*);
    };
    ($(#[$attr:meta])* $vis:vis static $name:ident: $t:ty = const { $init:expr } $($rest:tt)*) => {
        $(#[$attr])* $vis static $name: $crate::thread::LocalKey<$t> =
            $crate::thread::LocalKey::new(|| $init);
        $crate::thread_local!($($rest)*);
    };
    ($(#[$attr:meta])* $vis:vis static $name:ident: $t:ty = $init:expr; $($rest:tt)*) => {
        $(#[$attr])* $vis static $name: $crate::thread::LocalKey<$t> =
            $crate::thread::LocalKey::new(|| $init);
        $crate::thread_local!($($rest)*);
    };
    ($(#[$attr:meta])* $vis:vis static $name:ident: $t:ty = $init:expr $($rest:tt)*) => {
        $(#[$attr])* $vis static $name: $crate::thread::LocalKey<$t> =
            $crate::thread::LocalKey::new(|| $init);
        $crate::thread_local!($($rest)*);
    };
}
pub use thread_local;

#[cfg(unix)]
pub mod net;
#[cfg(not(unix))]
pub mod net {
    pub use core::net::*;
    use crate::io;

    #[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
    pub enum Shutdown {
        Read,
        Write,
        Both,
    }

    pub trait ToSocketAddrs {
        type Iter: Iterator<Item = SocketAddr>;
        fn to_socket_addrs(&self) -> io::Result<Self::Iter>;
    }

    impl ToSocketAddrs for SocketAddr {
        type Iter = core::option::IntoIter<SocketAddr>;
        fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
            Ok(Some(*self).into_iter())
        }
    }

    impl ToSocketAddrs for (IpAddr, u16) {
        type Iter = core::option::IntoIter<SocketAddr>;
        fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
            Ok(Some(SocketAddr::new(self.0, self.1)).into_iter())
        }
    }

    impl ToSocketAddrs for (&str, u16) {
        type Iter = alloc_crate::vec::IntoIter<SocketAddr>;
        fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
            Ok(alloc_crate::vec::Vec::new().into_iter())
        }
    }

    impl ToSocketAddrs for &str {
        type Iter = alloc_crate::vec::IntoIter<SocketAddr>;
        fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
            Ok(alloc_crate::vec::Vec::new().into_iter())
        }
    }

    impl ToSocketAddrs for alloc_crate::string::String {
        type Iter = alloc_crate::vec::IntoIter<SocketAddr>;
        fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
            Ok(alloc_crate::vec::Vec::new().into_iter())
        }
    }

    impl ToSocketAddrs for &alloc_crate::string::String {
        type Iter = alloc_crate::vec::IntoIter<SocketAddr>;
        fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
            Ok(alloc_crate::vec::Vec::new().into_iter())
        }
    }

    impl ToSocketAddrs for (alloc_crate::string::String, u16) {
        type Iter = alloc_crate::vec::IntoIter<SocketAddr>;
        fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
            Ok(alloc_crate::vec::Vec::new().into_iter())
        }
    }

    impl ToSocketAddrs for (&alloc_crate::string::String, u16) {
        type Iter = alloc_crate::vec::IntoIter<SocketAddr>;
        fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
            Ok(alloc_crate::vec::Vec::new().into_iter())
        }
    }

    impl<'a> ToSocketAddrs for &'a [SocketAddr] {
        type Iter = core::iter::Cloned<core::slice::Iter<'a, SocketAddr>>;
        fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
            Ok(self.iter().cloned())
        }
    }

    #[derive(Debug)]
    pub struct TcpStream;
    impl TcpStream {
        pub fn connect<A: ToSocketAddrs>(_addr: A) -> io::Result<Self> { Ok(Self) }
        pub fn try_clone(&self) -> io::Result<Self> { Ok(Self) }
        pub fn local_addr(&self) -> io::Result<SocketAddr> { Ok(SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0))) }
        pub fn peer_addr(&self) -> io::Result<SocketAddr> { Ok(SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0))) }
        pub fn shutdown(&self, _how: Shutdown) -> io::Result<()> { Ok(()) }
        pub fn set_nodelay(&self, _nodelay: bool) -> io::Result<()> { Ok(()) }
        pub fn nodelay(&self) -> io::Result<bool> { Ok(true) }
        pub fn peek(&self, _buf: &mut [u8]) -> io::Result<usize> { Ok(0) }
        pub fn set_nonblocking(&self, _nonblocking: bool) -> io::Result<()> { Ok(()) }
        pub fn set_ttl(&self, _ttl: u32) -> io::Result<()> { Ok(()) }
        pub fn ttl(&self) -> io::Result<u32> { Ok(64) }
        pub fn take_error(&self) -> io::Result<Option<io::Error>> { Ok(None) }
    }
    impl io::Read for TcpStream {
        fn read(&mut self, _buf: &mut [u8]) -> io::Result<usize> { Ok(0) }
    }
    impl io::Write for TcpStream {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> { Ok(buf.len()) }
        fn flush(&mut self) -> io::Result<()> { Ok(()) }
    }
    impl crate::os::fd::AsRawFd for TcpStream { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 0 } }
    impl crate::os::fd::FromRawFd for TcpStream { unsafe fn from_raw_fd(_fd: crate::os::fd::RawFd) -> Self { Self } }
    impl crate::os::fd::IntoRawFd for TcpStream { fn into_raw_fd(self) -> crate::os::fd::RawFd { 0 } }
    impl crate::os::fd::AsFd for TcpStream { fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> { unsafe { crate::os::fd::BorrowedFd::borrow_raw(0) } } }
    impl From<TcpStream> for crate::os::fd::OwnedFd { fn from(_s: TcpStream) -> Self { unsafe { crate::os::fd::FromRawFd::from_raw_fd(0) } } }
    impl From<crate::os::fd::OwnedFd> for TcpStream { fn from(_fd: crate::os::fd::OwnedFd) -> Self { Self } }

    #[derive(Debug)]
    pub struct TcpListener;
    impl TcpListener {
        pub fn bind<A: ToSocketAddrs>(_addr: A) -> io::Result<Self> { Ok(Self) }
        pub fn accept(&self) -> io::Result<(TcpStream, SocketAddr)> {
            Ok((TcpStream, SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0))))
        }
        pub fn try_clone(&self) -> io::Result<Self> { Ok(Self) }
        pub fn local_addr(&self) -> io::Result<SocketAddr> { Ok(SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0))) }
        pub fn set_ttl(&self, _ttl: u32) -> io::Result<()> { Ok(()) }
        pub fn ttl(&self) -> io::Result<u32> { Ok(64) }
        pub fn set_nonblocking(&self, _nonblocking: bool) -> io::Result<()> { Ok(()) }
        pub fn take_error(&self) -> io::Result<Option<io::Error>> { Ok(None) }
    }
    impl crate::os::fd::AsRawFd for TcpListener { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 0 } }
    impl crate::os::fd::FromRawFd for TcpListener { unsafe fn from_raw_fd(_fd: crate::os::fd::RawFd) -> Self { Self } }
    impl crate::os::fd::IntoRawFd for TcpListener { fn into_raw_fd(self) -> crate::os::fd::RawFd { 0 } }
    impl crate::os::fd::AsFd for TcpListener { fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> { unsafe { crate::os::fd::BorrowedFd::borrow_raw(0) } } }
    impl From<TcpListener> for crate::os::fd::OwnedFd { fn from(_s: TcpListener) -> Self { unsafe { crate::os::fd::FromRawFd::from_raw_fd(0) } } }
    impl From<crate::os::fd::OwnedFd> for TcpListener { fn from(_fd: crate::os::fd::OwnedFd) -> Self { Self } }

    #[derive(Debug)]
    pub struct UdpSocket;
    impl UdpSocket {
        pub fn bind<A: ToSocketAddrs>(_addr: A) -> io::Result<Self> { Ok(Self) }
        pub fn recv_from(&self, _buf: &mut [u8]) -> io::Result<(usize, SocketAddr)> {
            Ok((0, SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0))))
        }
        pub fn send_to<A: ToSocketAddrs>(&self, buf: &[u8], _addr: A) -> io::Result<usize> {
            Ok(buf.len())
        }
        pub fn try_clone(&self) -> io::Result<Self> { Ok(Self) }
        pub fn local_addr(&self) -> io::Result<SocketAddr> { Ok(SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0))) }
        pub fn peer_addr(&self) -> io::Result<SocketAddr> { Ok(SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0))) }
        pub fn connect<A: ToSocketAddrs>(&self, _addr: A) -> io::Result<()> { Ok(()) }
        pub fn send(&self, buf: &[u8]) -> io::Result<usize> { Ok(buf.len()) }
        pub fn recv(&self, _buf: &mut [u8]) -> io::Result<usize> { Ok(0) }
        pub fn peek(&self, _buf: &mut [u8]) -> io::Result<usize> { Ok(0) }
        pub fn peek_from(&self, _buf: &mut [u8]) -> io::Result<(usize, SocketAddr)> {
            Ok((0, SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0))))
        }
        pub fn broadcast(&self) -> io::Result<bool> { Ok(false) }
        pub fn set_broadcast(&self, _broadcast: bool) -> io::Result<()> { Ok(()) }
        pub fn multicast_loop_v4(&self) -> io::Result<bool> { Ok(false) }
        pub fn set_multicast_loop_v4(&self, _loop: bool) -> io::Result<()> { Ok(()) }
        pub fn multicast_ttl_v4(&self) -> io::Result<u32> { Ok(1) }
        pub fn set_multicast_ttl_v4(&self, _ttl: u32) -> io::Result<()> { Ok(()) }
        pub fn multicast_loop_v6(&self) -> io::Result<bool> { Ok(false) }
        pub fn set_multicast_loop_v6(&self, _loop: bool) -> io::Result<()> { Ok(()) }
        pub fn join_multicast_v4(&self, _multi: &Ipv4Addr, _interface: &Ipv4Addr) -> io::Result<()> { Ok(()) }
        pub fn leave_multicast_v4(&self, _multi: &Ipv4Addr, _interface: &Ipv4Addr) -> io::Result<()> { Ok(()) }
        pub fn join_multicast_v6(&self, _multi: &Ipv6Addr, _interface: u32) -> io::Result<()> { Ok(()) }
        pub fn leave_multicast_v6(&self, _multi: &Ipv6Addr, _interface: u32) -> io::Result<()> { Ok(()) }
        pub fn set_nonblocking(&self, _nonblocking: bool) -> io::Result<()> { Ok(()) }
        pub fn set_ttl(&self, _ttl: u32) -> io::Result<()> { Ok(()) }
        pub fn ttl(&self) -> io::Result<u32> { Ok(64) }
        pub fn take_error(&self) -> io::Result<Option<io::Error>> { Ok(None) }
    }
    impl crate::os::fd::AsRawFd for UdpSocket { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 0 } }
    impl crate::os::fd::FromRawFd for UdpSocket { unsafe fn from_raw_fd(_fd: crate::os::fd::RawFd) -> Self { Self } }
    impl crate::os::fd::IntoRawFd for UdpSocket { fn into_raw_fd(self) -> crate::os::fd::RawFd { 0 } }
    impl crate::os::fd::AsFd for UdpSocket { fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> { unsafe { crate::os::fd::BorrowedFd::borrow_raw(0) } } }
    impl From<UdpSocket> for crate::os::fd::OwnedFd { fn from(_s: UdpSocket) -> Self { unsafe { crate::os::fd::FromRawFd::from_raw_fd(0) } } }
    impl From<crate::os::fd::OwnedFd> for UdpSocket { fn from(_fd: crate::os::fd::OwnedFd) -> Self { Self } }
}

pub mod os {
    #[cfg(target_vendor = "apple")]
    pub mod darwin {
        pub mod fs {
            pub trait FileTimesExt {
                fn set_created(self, time: crate::time::SystemTime) -> Self;
            }

            impl FileTimesExt for crate::fs::FileTimes {
                fn set_created(mut self, time: crate::time::SystemTime) -> Self {
                    self.created = Some(time);
                    self
                }
            }
        }
    }

    pub mod raw {
        pub use core::ffi::{
            c_char, c_double, c_float, c_int, c_long, c_longlong, c_schar, c_short, c_uchar,
            c_uint, c_ulong, c_ulonglong, c_ushort, c_void,
        };
    }

    pub mod fd {
        pub type RawFd = i32;

        pub trait AsRawFd {
            fn as_raw_fd(&self) -> RawFd;
        }
        pub trait FromRawFd {
            unsafe fn from_raw_fd(fd: RawFd) -> Self;
        }
        pub trait IntoRawFd {
            fn into_raw_fd(self) -> RawFd;
        }

        #[derive(Debug, Copy, Clone)]
        pub struct BorrowedFd<'a> {
            fd: RawFd,
            _marker: core::marker::PhantomData<&'a ()>,
        }

        impl<'a> BorrowedFd<'a> {
            pub const unsafe fn borrow_raw(fd: RawFd) -> Self {
                Self { fd, _marker: core::marker::PhantomData }
            }

            pub fn try_clone_to_owned(&self) -> crate::io::Result<OwnedFd> {
                unsafe extern "C" { fn __urc_dup(fd: i32) -> i32; }
                let fd = unsafe { __urc_dup(self.fd) };
                if fd < 0 { Err(crate::io::Error::last_os_error()) } else { Ok(unsafe { OwnedFd::from_raw_fd(fd) }) }
            }
        }

        impl AsRawFd for BorrowedFd<'_> {
            fn as_raw_fd(&self) -> RawFd {
                self.fd
            }
        }

        #[derive(Debug)]
        pub struct OwnedFd {
            fd: RawFd,
        }

        impl OwnedFd {
            pub unsafe fn from_raw_fd(fd: RawFd) -> Self {
                Self { fd }
            }
            pub fn try_clone(&self) -> crate::io::Result<Self> {
                unsafe extern "C" { fn __urc_dup(fd: i32) -> i32; }
                let fd = unsafe { __urc_dup(self.fd) };
                if fd < 0 { Err(crate::io::Error::last_os_error()) } else { Ok(Self { fd }) }
            }
        }

        impl Drop for OwnedFd {
            fn drop(&mut self) {
                unsafe extern "C" { fn close(fd: i32) -> i32; }
                unsafe { close(self.fd); }
            }
        }

        impl FromRawFd for OwnedFd {
            unsafe fn from_raw_fd(fd: RawFd) -> Self {
                Self { fd }
            }
        }

        impl From<crate::fs::File> for OwnedFd {
            fn from(f: crate::fs::File) -> Self {
                unsafe { Self::from_raw_fd(crate::os::fd::IntoRawFd::into_raw_fd(f)) }
            }
        }

        impl From<OwnedFd> for crate::fs::File {
            fn from(fd: OwnedFd) -> Self {
                unsafe { crate::os::fd::FromRawFd::from_raw_fd(crate::os::fd::IntoRawFd::into_raw_fd(fd)) }
            }
        }

        impl AsRawFd for OwnedFd {
            fn as_raw_fd(&self) -> RawFd {
                self.fd
            }
        }

        impl IntoRawFd for OwnedFd {
            fn into_raw_fd(self) -> RawFd {
                let fd = self.fd;
                core::mem::forget(self);
                fd
            }
        }

        pub trait AsFd {
            fn as_fd(&self) -> BorrowedFd<'_>;
        }

        impl AsFd for BorrowedFd<'_> {
            fn as_fd(&self) -> BorrowedFd<'_> {
                *self
            }
        }

        impl AsFd for OwnedFd {
            fn as_fd(&self) -> BorrowedFd<'_> {
                unsafe { BorrowedFd::borrow_raw(self.fd) }
            }
        }

        impl<T: AsFd + ?Sized> AsFd for &T {
            fn as_fd(&self) -> BorrowedFd<'_> {
                (**self).as_fd()
            }
        }

        impl<T: AsFd + ?Sized> AsFd for &mut T {
            fn as_fd(&self) -> BorrowedFd<'_> {
                (**self).as_fd()
            }
        }
    }

    pub mod unix {
        pub mod prelude {
            pub use crate::os::fd::{AsFd, AsRawFd, BorrowedFd, FromRawFd, IntoRawFd, OwnedFd, RawFd};
            pub use crate::os::unix::fs::{DirBuilderExt, DirEntryExt, FileExt, FileTypeExt, MetadataExt, OpenOptionsExt, PermissionsExt};
            pub use crate::os::unix::process::{CommandExt, ExitStatusExt};
            pub use crate::os::unix::ffi::{OsStrExt, OsStringExt};
        }

        pub mod io {
            pub use crate::os::fd::*;
        }

        pub mod thread {
            pub type RawPthread = usize;

            pub trait JoinHandleExt {
                fn as_pthread_t(&self) -> RawPthread;
                fn into_pthread_t(self) -> RawPthread;
            }

            impl<T> JoinHandleExt for crate::thread::JoinHandle<T> {
                fn as_pthread_t(&self) -> RawPthread {
                    self.as_pthread_t()
                }

                fn into_pthread_t(self) -> RawPthread {
                    let pthread = self.as_pthread_t();
                    core::mem::forget(self);
                    pthread
                }
            }
        }

        pub mod fs {
            pub trait DirEntryExt {
                fn ino(&self) -> u64 { 0 }
            }
            pub trait FileExt {
                fn read_at(&self, buf: &mut [u8], offset: u64) -> crate::io::Result<usize> { let _ = (buf, offset); Ok(0) }
                fn write_at(&self, buf: &[u8], offset: u64) -> crate::io::Result<usize> { let _ = (buf, offset); Ok(buf.len()) }
            }
            #[cfg(not(unix))]
            impl FileExt for crate::fs::File {
                fn read_at(&self, _buf: &mut [u8], _offset: u64) -> crate::io::Result<usize> {
                    Err(crate::io::ErrorKind::Unsupported.into())
                }
                fn write_at(&self, _buf: &[u8], _offset: u64) -> crate::io::Result<usize> {
                    Err(crate::io::ErrorKind::Unsupported.into())
                }
            }
            pub trait FileTypeExt {
                fn is_block_device(&self) -> bool { false }
                fn is_char_device(&self) -> bool { false }
                fn is_fifo(&self) -> bool { false }
                fn is_socket(&self) -> bool { false }
            }
            pub trait MetadataExt {
                fn dev(&self) -> u64 { 0 }
                fn ino(&self) -> u64 { 0 }
                fn mode(&self) -> u32 { 0 }
                fn nlink(&self) -> u64 { 0 }
                fn uid(&self) -> u32 { 0 }
                fn gid(&self) -> u32 { 0 }
                fn rdev(&self) -> u64 { 0 }
                fn size(&self) -> u64 { 0 }
                fn atime(&self) -> i64 { 0 }
                fn atime_nsec(&self) -> i64 { 0 }
                fn mtime(&self) -> i64 { 0 }
                fn mtime_nsec(&self) -> i64 { 0 }
                fn ctime(&self) -> i64 { 0 }
                fn ctime_nsec(&self) -> i64 { 0 }
                fn blksize(&self) -> u64 { 0 }
                fn blocks(&self) -> u64 { 0 }
            }
            pub trait OpenOptionsExt {
                fn mode(&mut self, mode: u32) -> &mut Self;
                fn custom_flags(&mut self, flags: i32) -> &mut Self;
            }
            impl OpenOptionsExt for crate::fs::OpenOptions {
                fn mode(&mut self, mode: u32) -> &mut Self {
                    #[cfg(unix)] { self.mode = mode; }
                    let _ = mode;
                    self
                }
                fn custom_flags(&mut self, flags: i32) -> &mut Self {
                    #[cfg(unix)] { self.custom = flags; }
                    let _ = flags;
                    self
                }
            }
            pub trait PermissionsExt {
                fn mode(&self) -> u32 { 0 }
                fn set_mode(&mut self, mode: u32) { let _ = mode; }
                fn from_mode(mode: u32) -> Self;
            }

            pub trait DirBuilderExt {
                fn mode(&mut self, mode: u32) -> &mut Self;
            }

            impl DirBuilderExt for crate::fs::DirBuilder {
                fn mode(&mut self, mode: u32) -> &mut Self {
                    #[cfg(unix)] { self.mode = mode; }
                    let _ = mode;
                    self
                }
            }

            pub fn symlink<P: AsRef<crate::path::Path>, Q: AsRef<crate::path::Path>>(original: P, link: Q) -> crate::io::Result<()> {
                unsafe extern "C" { #[link_name = "symlink"] fn libc_symlink(from: *const core::ffi::c_char, to: *const core::ffi::c_char) -> i32; }
                let original = crate::ffi::CString::new(original.as_ref().as_os_str().as_encoded_bytes())?;
                let link = crate::ffi::CString::new(link.as_ref().as_os_str().as_encoded_bytes())?;
                if unsafe { libc_symlink(original.as_ptr(), link.as_ptr()) } == 0 { Ok(()) } else { Err(crate::io::Error::last_os_error()) }
            }
        }

        pub mod process {
            pub trait CommandExt {
                #[cfg(unix)]
                fn arg0<S: AsRef<crate::ffi::OsStr>>(&mut self, arg: S) -> &mut Self;
                #[cfg(unix)]
                fn process_group(&mut self, pgroup: i32) -> &mut Self;
                unsafe fn pre_exec<F>(&mut self, f: F) -> &mut Self
                where
                    F: FnMut() -> crate::io::Result<()> + Send + Sync + 'static;
                fn uid(&mut self, id: u32) -> &mut Self;
                fn gid(&mut self, id: u32) -> &mut Self;
                fn exec(&mut self) -> crate::io::Error;
            }

            impl CommandExt for crate::process::Command {
                #[cfg(unix)]
                fn arg0<S: AsRef<crate::ffi::OsStr>>(&mut self, arg: S) -> &mut Self {
                    self.set_arg0(arg.as_ref())
                }
                #[cfg(unix)]
                fn process_group(&mut self, pgroup: i32) -> &mut Self {
                    self.set_process_group(pgroup)
                }
                unsafe fn pre_exec<F>(&mut self, f: F) -> &mut Self
                where
                    F: FnMut() -> crate::io::Result<()> + Send + Sync + 'static,
                {
                    #[cfg(unix)] { unsafe { self.add_pre_exec(f); } }
                    #[cfg(not(unix))] { let _ = f; }
                    self
                }
                fn uid(&mut self, _id: u32) -> &mut Self { #[cfg(unix)] { self.unsupported_setup(); } self }
                fn gid(&mut self, _id: u32) -> &mut Self { #[cfg(unix)] { self.unsupported_setup(); } self }
                fn exec(&mut self) -> crate::io::Error {
                    #[cfg(unix)]
                    { self.exec_inner() }
                    #[cfg(not(unix))]
                    crate::io::Error::new(crate::io::ErrorKind::Other, "exec not supported")
                }
            }

            pub trait ExitStatusExt {
                fn from_raw(raw: i32) -> Self;
                fn signal(&self) -> Option<i32> { None }
                fn core_dumped(&self) -> bool { false }
                fn stopped_signal(&self) -> Option<i32> { None }
                fn continued(&self) -> bool { false }
                fn into_raw(self) -> i32;
            }
            impl ExitStatusExt for crate::process::ExitStatus {
                fn from_raw(raw: i32) -> Self { Self::from_raw_status(raw) }
                fn into_raw(self) -> i32 { self.raw_status() }
                fn signal(&self) -> Option<i32> {
                    match self.raw_status() & 0x7f { 0 | 0x7f => None, signal => Some(signal) }
                }
            }
        }

        pub mod net {
            use crate::io;
            use crate::path::Path;

            #[cfg(unix)]
            pub use crate::net::local::{SocketAddr, UnixListener, UnixStream};

            #[cfg(not(unix))]
            mod fallback {
                use super::{io, Path};
                #[derive(Clone, Debug)]
                pub struct SocketAddr;
                impl SocketAddr {
                    pub(super) fn unnamed() -> Self { Self }
                    pub fn from_pathname<P: AsRef<Path>>(_path: P) -> io::Result<Self> { Ok(Self) }
                    pub fn as_pathname(&self) -> Option<&Path> { None }
                    pub fn is_unnamed(&self) -> bool { false }
                }

                #[derive(Debug)]
                pub struct UnixStream;
                impl UnixStream {
                    pub fn connect<P: AsRef<Path>>(_path: P) -> io::Result<Self> { Ok(Self) }
                    pub fn pair() -> io::Result<(Self, Self)> { Ok((Self, Self)) }
                    pub fn try_clone(&self) -> io::Result<Self> { Ok(Self) }
                    pub fn local_addr(&self) -> io::Result<SocketAddr> { Ok(SocketAddr) }
                    pub fn peer_addr(&self) -> io::Result<SocketAddr> { Ok(SocketAddr) }
                    pub fn set_read_timeout(&self, _dur: Option<core::time::Duration>) -> io::Result<()> { Ok(()) }
                    pub fn set_write_timeout(&self, _dur: Option<core::time::Duration>) -> io::Result<()> { Ok(()) }
                    pub fn set_nonblocking(&self, _nonblocking: bool) -> io::Result<()> { Ok(()) }
                    pub fn shutdown(&self, _how: crate::net::Shutdown) -> io::Result<()> { Ok(()) }
                    pub fn take_error(&self) -> io::Result<Option<io::Error>> { Ok(None) }
                }
                impl io::Read for UnixStream {
                    fn read(&mut self, _buf: &mut [u8]) -> io::Result<usize> { Ok(0) }
                }
                impl io::Write for UnixStream {
                    fn write(&mut self, buf: &[u8]) -> io::Result<usize> { Ok(buf.len()) }
                    fn flush(&mut self) -> io::Result<()> { Ok(()) }
                }
                impl crate::os::fd::AsRawFd for UnixStream { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 0 } }
                impl crate::os::fd::FromRawFd for UnixStream { unsafe fn from_raw_fd(_fd: crate::os::fd::RawFd) -> Self { Self } }
                impl crate::os::fd::IntoRawFd for UnixStream { fn into_raw_fd(self) -> crate::os::fd::RawFd { 0 } }
                impl crate::os::fd::AsFd for UnixStream { fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> { unsafe { crate::os::fd::BorrowedFd::borrow_raw(0) } } }
                impl From<UnixStream> for crate::os::fd::OwnedFd { fn from(_s: UnixStream) -> Self { unsafe { crate::os::fd::FromRawFd::from_raw_fd(0) } } }
                impl From<crate::os::fd::OwnedFd> for UnixStream { fn from(_fd: crate::os::fd::OwnedFd) -> Self { Self } }

                #[derive(Debug)]
                pub struct UnixListener;
                impl UnixListener {
                    pub fn bind<P: AsRef<Path>>(_path: P) -> io::Result<Self> { Ok(Self) }
                    pub fn accept(&self) -> io::Result<(UnixStream, SocketAddr)> { Ok((UnixStream, SocketAddr)) }
                    pub fn try_clone(&self) -> io::Result<Self> { Ok(Self) }
                    pub fn local_addr(&self) -> io::Result<SocketAddr> { Ok(SocketAddr) }
                    pub fn set_nonblocking(&self, _nonblocking: bool) -> io::Result<()> { Ok(()) }
                    pub fn take_error(&self) -> io::Result<Option<io::Error>> { Ok(None) }
                }
                impl crate::os::fd::AsRawFd for UnixListener { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 0 } }
                impl crate::os::fd::FromRawFd for UnixListener { unsafe fn from_raw_fd(_fd: crate::os::fd::RawFd) -> Self { Self } }
                impl crate::os::fd::IntoRawFd for UnixListener { fn into_raw_fd(self) -> crate::os::fd::RawFd { 0 } }
                impl crate::os::fd::AsFd for UnixListener { fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> { unsafe { crate::os::fd::BorrowedFd::borrow_raw(0) } } }
                impl From<UnixListener> for crate::os::fd::OwnedFd { fn from(_s: UnixListener) -> Self { unsafe { crate::os::fd::FromRawFd::from_raw_fd(0) } } }
                impl From<crate::os::fd::OwnedFd> for UnixListener { fn from(_fd: crate::os::fd::OwnedFd) -> Self { Self } }

            }

            #[cfg(not(unix))]
            pub use fallback::{SocketAddr, UnixListener, UnixStream};

            #[derive(Debug)]
            pub struct UnixDatagram;
            impl UnixDatagram {
                pub fn bind<P: AsRef<Path>>(_path: P) -> io::Result<Self> { Ok(Self) }
                pub fn connect<P: AsRef<Path>>(&self, _path: P) -> io::Result<()> { Ok(()) }
                pub fn pair() -> io::Result<(Self, Self)> { Ok((Self, Self)) }
                pub fn try_clone(&self) -> io::Result<Self> { Ok(Self) }
                pub fn local_addr(&self) -> io::Result<SocketAddr> { Ok(SocketAddr::unnamed()) }
                pub fn peer_addr(&self) -> io::Result<SocketAddr> { Ok(SocketAddr::unnamed()) }
                pub fn recv_from(&self, _buf: &mut [u8]) -> io::Result<(usize, SocketAddr)> { Ok((0, SocketAddr::unnamed())) }
                pub fn recv(&self, _buf: &mut [u8]) -> io::Result<usize> { Ok(0) }
                pub fn send_to<P: AsRef<Path>>(&self, buf: &[u8], _path: P) -> io::Result<usize> { Ok(buf.len()) }
                pub fn send(&self, buf: &[u8]) -> io::Result<usize> { Ok(buf.len()) }
                pub fn set_nonblocking(&self, _nonblocking: bool) -> io::Result<()> { Ok(()) }
                pub fn shutdown(&self, _how: crate::net::Shutdown) -> io::Result<()> { Ok(()) }
                pub fn take_error(&self) -> io::Result<Option<io::Error>> { Ok(None) }
            }
            impl crate::os::fd::AsRawFd for UnixDatagram { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 0 } }
            impl crate::os::fd::FromRawFd for UnixDatagram { unsafe fn from_raw_fd(_fd: crate::os::fd::RawFd) -> Self { Self } }
            impl crate::os::fd::IntoRawFd for UnixDatagram { fn into_raw_fd(self) -> crate::os::fd::RawFd { 0 } }
            impl crate::os::fd::AsFd for UnixDatagram { fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> { unsafe { crate::os::fd::BorrowedFd::borrow_raw(0) } } }
            impl From<UnixDatagram> for crate::os::fd::OwnedFd { fn from(_s: UnixDatagram) -> Self { unsafe { crate::os::fd::FromRawFd::from_raw_fd(0) } } }
            impl From<crate::os::fd::OwnedFd> for UnixDatagram { fn from(_fd: crate::os::fd::OwnedFd) -> Self { Self } }
        }

        pub mod ffi {
            pub use crate::ffi::*;
            pub trait OsStrExt {
                fn from_bytes(slice: &[u8]) -> &Self;
                fn as_bytes(&self) -> &[u8];
            }
            impl OsStrExt for super::super::super::ffi::OsStr {
                fn from_bytes(slice: &[u8]) -> &Self {
                    unsafe { &*(slice as *const [u8] as *const str as *const Self) }
                }
                fn as_bytes(&self) -> &[u8] {
                    self.to_str().unwrap_or("").as_bytes()
                }
            }
            pub trait OsStringExt {
                fn from_vec(vec: alloc_crate::vec::Vec<u8>) -> Self;
                fn into_vec(self) -> alloc_crate::vec::Vec<u8>;
            }
            impl OsStringExt for super::super::super::ffi::OsString {
                fn from_vec(vec: alloc_crate::vec::Vec<u8>) -> Self {
                    Self::from(alloc_crate::string::String::from_utf8_lossy(&vec).as_ref())
                }
                fn into_vec(self) -> alloc_crate::vec::Vec<u8> {
                    self.to_string_lossy().into_owned().into_bytes()
                }
            }
        }
    }
}

// The native C entry uses this typed wrapper so Rust main's return ABI,
// Termination report and main-thread TLS cleanup follow the same path.
pub mod rt {
    pub fn __urc_run_main<T: crate::process::Termination>(main: fn() -> T) -> i32 {
        crate::thread::__urc_init_main_thread();
        let result = main().report().to_i32();
        crate::thread::__urc_cleanup_current_thread();
        result
    }
}

pub mod process {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct ExitCode(u8);
    impl ExitCode {
        pub const SUCCESS: Self = Self(0);
        pub const FAILURE: Self = Self(1);
        pub fn to_i32(self) -> i32 { self.0 as i32 }
    }
    impl From<u8> for ExitCode { fn from(value:u8)->Self { Self(value) } }
    pub trait Termination { fn report(self) -> ExitCode; }
    impl Termination for ! { fn report(self) -> ExitCode { self } }
    impl Termination for () { fn report(self) -> ExitCode { ExitCode::SUCCESS } }
    impl Termination for ExitCode { fn report(self)->ExitCode { self } }
    impl<T:Termination,E:core::fmt::Debug> Termination for Result<T,E> {
        fn report(self)->ExitCode { match self { Ok(value)=>value.report(),Err(error)=>{ crate::eprintln!("Error: {:?}",error);ExitCode::FAILURE } } }
    }
    #[cfg(unix)]
    mod unix;
    #[cfg(unix)]
    pub use unix::*;
    use crate::os::fd::AsRawFd;
    use alloc_crate::string::{String, ToString};
    use alloc_crate::vec::Vec;

    #[cfg(not(unix))]
    mod fallback_pipes {
    use super::*;
    #[derive(Debug)]
    pub struct ChildStdin;
    #[derive(Debug)]
    pub struct ChildStdout;
    #[derive(Debug)]
    pub struct ChildStderr;

    impl crate::io::Write for ChildStdin {
        fn write(&mut self, buf: &[u8]) -> crate::io::Result<usize> { Ok(buf.len()) }
        fn flush(&mut self) -> crate::io::Result<()> { Ok(()) }
    }
    impl crate::io::Read for ChildStdout {
        fn read(&mut self, _buf: &mut [u8]) -> crate::io::Result<usize> { Ok(0) }
    }
    impl crate::io::Read for ChildStderr {
        fn read(&mut self, _buf: &mut [u8]) -> crate::io::Result<usize> { Ok(0) }
    }
    impl crate::os::fd::AsRawFd for ChildStdin { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 0 } }
    impl crate::os::fd::AsRawFd for ChildStdout { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 1 } }
    impl crate::os::fd::AsRawFd for ChildStderr { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 2 } }
    impl crate::os::fd::IntoRawFd for ChildStdin { fn into_raw_fd(self) -> crate::os::fd::RawFd { 0 } }
    impl crate::os::fd::IntoRawFd for ChildStdout { fn into_raw_fd(self) -> crate::os::fd::RawFd { 1 } }
    impl crate::os::fd::IntoRawFd for ChildStderr { fn into_raw_fd(self) -> crate::os::fd::RawFd { 2 } }
    impl crate::os::fd::AsFd for ChildStdin {
        fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> {
            unsafe { crate::os::fd::BorrowedFd::borrow_raw(self.as_raw_fd()) }
        }
    }
    impl crate::os::fd::AsFd for ChildStdout {
        fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> {
            unsafe { crate::os::fd::BorrowedFd::borrow_raw(self.as_raw_fd()) }
        }
    }
    impl crate::os::fd::AsFd for ChildStderr {
        fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> {
            unsafe { crate::os::fd::BorrowedFd::borrow_raw(self.as_raw_fd()) }
        }
    }

    }
    #[cfg(not(unix))]
    pub use fallback_pipes::*;

    impl crate::os::fd::AsRawFd for crate::io::Stdin { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 0 } }
    impl crate::os::fd::AsRawFd for crate::io::Stdout { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 1 } }
    impl crate::os::fd::AsRawFd for crate::io::Stderr { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 2 } }
    impl crate::os::fd::AsRawFd for crate::io::StdinLock<'_> { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 0 } }
    impl crate::os::fd::AsRawFd for crate::io::StdoutLock<'_> { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 1 } }
    impl crate::os::fd::AsRawFd for crate::io::StderrLock<'_> { fn as_raw_fd(&self) -> crate::os::fd::RawFd { 2 } }

    impl crate::os::fd::AsFd for crate::io::Stdin {
        fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> {
            unsafe { crate::os::fd::BorrowedFd::borrow_raw(0) }
        }
    }
    impl crate::os::fd::AsFd for crate::io::Stdout {
        fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> {
            unsafe { crate::os::fd::BorrowedFd::borrow_raw(1) }
        }
    }
    impl crate::os::fd::AsFd for crate::io::Stderr {
        fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> {
            unsafe { crate::os::fd::BorrowedFd::borrow_raw(2) }
        }
    }
    impl crate::os::fd::AsFd for crate::io::StdinLock<'_> {
        fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> {
            unsafe { crate::os::fd::BorrowedFd::borrow_raw(0) }
        }
    }
    impl crate::os::fd::AsFd for crate::io::StdoutLock<'_> {
        fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> {
            unsafe { crate::os::fd::BorrowedFd::borrow_raw(1) }
        }
    }
    impl crate::os::fd::AsFd for crate::io::StderrLock<'_> {
        fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> {
            unsafe { crate::os::fd::BorrowedFd::borrow_raw(2) }
        }
    }

    #[cfg(not(unix))]
    mod fallback_child {
    use super::*;
    pub struct Child {
        pub id: u32,
        pub stdin: Option<ChildStdin>,
        pub stdout: Option<ChildStdout>,
        pub stderr: Option<ChildStderr>,
    }

    impl Child {
        pub fn id(&self) -> u32 {
            self.id
        }
        pub fn wait(&mut self) -> crate::io::Result<ExitStatus> {
            Ok(ExitStatus { code: Some(0), raw: 0 })
        }
        pub fn try_wait(&mut self) -> crate::io::Result<Option<ExitStatus>> {
            Ok(Some(ExitStatus { code: Some(0), raw: 0 }))
        }
        pub fn wait_with_output(self) -> crate::io::Result<Output> {
            Ok(Output {
                status: ExitStatus { code: Some(0), raw: 0 },
                stdout: Vec::new(),
                stderr: Vec::new(),
            })
        }
        pub fn kill(&mut self) -> crate::io::Result<()> {
            Ok(())
        }
    }

    }
    #[cfg(not(unix))]
    pub use fallback_child::*;

    #[derive(Copy, Clone, PartialEq, Eq, Debug)]
    pub struct ExitStatus {
        pub code: Option<i32>,
        raw: i32,
    }

    impl ExitStatus {
        pub(crate) fn from_raw_status(raw: i32) -> Self {
            let code = if raw & 0x7f == 0 { Some((raw >> 8) & 0xff) } else { None };
            Self { code, raw }
        }
        pub(crate) fn raw_status(&self) -> i32 { self.raw }
        pub fn success(&self) -> bool {
            self.code == Some(0)
        }
        pub fn code(&self) -> Option<i32> {
            self.code
        }
    }

    impl core::fmt::Display for ExitStatus {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match self.code {
                Some(c) => write!(f, "exit status: {c}"),
                None => write!(f, "exit status: signal"),
            }
        }
    }

    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct Output {
        pub status: ExitStatus,
        pub stdout: Vec<u8>,
        pub stderr: Vec<u8>,
    }

    #[cfg(not(unix))]
    mod fallback_command {
    use super::*;
    pub struct Command {
        program: String,
        args: Vec<String>,
        envs: Vec<(String, Option<String>)>,
        dir: Option<crate::path::PathBuf>,
    }

    impl core::fmt::Debug for Command {
        fn fmt(&self,f:&mut core::fmt::Formatter<'_>)->core::fmt::Result {
            core::fmt::Debug::fmt(&self.program,f)?;
            for arg in &self.args {
                f.write_str(" ")?;
                core::fmt::Debug::fmt(arg,f)?;
            }
            Ok(())
        }
    }

    pub struct CommandArgs<'a> {
        iter: core::slice::Iter<'a, String>,
    }

    impl<'a> Iterator for CommandArgs<'a> {
        type Item = &'a crate::ffi::OsStr;
        fn next(&mut self) -> Option<Self::Item> {
            self.iter.next().map(|s| crate::ffi::OsStr::new(s.as_str()))
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            self.iter.size_hint()
        }
    }

    impl<'a> ExactSizeIterator for CommandArgs<'a> {
        fn len(&self) -> usize {
            self.iter.len()
        }
    }

    pub struct CommandEnvs<'a> {
        iter: core::slice::Iter<'a, (String, Option<String>)>,
    }

    impl<'a> Iterator for CommandEnvs<'a> {
        type Item = (&'a crate::ffi::OsStr, Option<&'a crate::ffi::OsStr>);
        fn next(&mut self) -> Option<Self::Item> {
            self.iter.next().map(|(k, v)| {
                (
                    crate::ffi::OsStr::new(k.as_str()),
                    v.as_ref().map(|s| crate::ffi::OsStr::new(s.as_str())),
                )
            })
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            self.iter.size_hint()
        }
    }

    impl<'a> ExactSizeIterator for CommandEnvs<'a> {
        fn len(&self) -> usize {
            self.iter.len()
        }
    }

    impl Command {
        pub fn new<S: AsRef<crate::ffi::OsStr>>(program: S) -> Self {
            Self {
                program: String::from(program.as_ref().to_str().unwrap_or("")),
                args: Vec::new(),
                envs: Vec::new(),
                dir: None,
            }
        }
        pub fn arg<S: AsRef<crate::ffi::OsStr>>(&mut self, arg: S) -> &mut Self {
            self.args.push(String::from(arg.as_ref().to_str().unwrap_or("")));
            self
        }
        pub fn args<I, S>(&mut self, args: I) -> &mut Self
        where
            I: IntoIterator<Item = S>,
            S: AsRef<crate::ffi::OsStr>,
        {
            for a in args {
                self.arg(a);
            }
            self
        }
        pub fn env<K: AsRef<crate::ffi::OsStr>, V: AsRef<crate::ffi::OsStr>>(&mut self, key: K, val: V) -> &mut Self {
            let k = key.as_ref().to_str().unwrap_or("").to_string();
            let v = val.as_ref().to_str().unwrap_or("").to_string();
            self.envs.push((k, Some(v)));
            self
        }
        pub fn envs<I, K, V>(&mut self, vars: I) -> &mut Self
        where
            I: IntoIterator<Item = (K, V)>,
            K: AsRef<crate::ffi::OsStr>,
            V: AsRef<crate::ffi::OsStr>,
        {
            for (k, v) in vars {
                self.env(k, v);
            }
            self
        }
        pub fn env_remove<K: AsRef<crate::ffi::OsStr>>(&mut self, key: K) -> &mut Self {
            let k = key.as_ref().to_str().unwrap_or("").to_string();
            self.envs.push((k, None));
            self
        }
        pub fn env_clear(&mut self) -> &mut Self {
            self.envs.clear();
            self
        }
        pub fn current_dir<P: AsRef<crate::path::Path>>(&mut self, dir: P) -> &mut Self {
            self.dir = Some(dir.as_ref().to_path_buf());
            self
        }
        pub fn stdin<T>(&mut self, cfg: T) -> &mut Self {
            let _ = cfg;
            self
        }
        pub fn stdout<T>(&mut self, cfg: T) -> &mut Self {
            let _ = cfg;
            self
        }
        pub fn stderr<T>(&mut self, cfg: T) -> &mut Self {
            let _ = cfg;
            self
        }
        pub fn spawn(&mut self) -> crate::io::Result<Child> {
            Ok(Child {
                id: 1,
                stdin: Some(ChildStdin),
                stdout: Some(ChildStdout),
                stderr: Some(ChildStderr),
            })
        }
        pub fn output(&mut self) -> crate::io::Result<Output> {
            Ok(Output {
                status: ExitStatus { code: Some(0), raw: 0 },
                stdout: Vec::new(),
                stderr: Vec::new(),
            })
        }
        pub fn status(&mut self) -> crate::io::Result<ExitStatus> {
            Ok(ExitStatus { code: Some(0), raw: 0 })
        }
        pub fn get_program(&self) -> &crate::ffi::OsStr {
            crate::ffi::OsStr::new(&self.program)
        }
        pub fn get_args(&self) -> CommandArgs<'_> {
            CommandArgs {
                iter: self.args.iter(),
            }
        }
        pub fn get_envs(&self) -> CommandEnvs<'_> {
            CommandEnvs {
                iter: self.envs.iter(),
            }
        }
        pub fn get_current_dir(&self) -> Option<&crate::path::Path> {
            self.dir.as_ref().map(|p| p.as_path())
        }
    }

    }
    #[cfg(not(unix))]
    pub use fallback_command::*;

    pub enum Stdio { Inherit, Piped, Null, File(crate::fs::File) }
    impl Stdio {
        pub fn inherit() -> Stdio { Stdio::Inherit }
        pub fn piped() -> Stdio { Stdio::Piped }
        pub fn null() -> Stdio { Stdio::Null }
    }
    impl From<crate::fs::File> for Stdio {
        fn from(file: crate::fs::File) -> Self { Stdio::File(file) }
    }

    pub fn id() -> u32 {
        #[cfg(unix)]
        {
            extern "C" {
                fn getpid() -> i32;
            }
            unsafe { getpid() as u32 }
        }
        #[cfg(not(unix))]
        {
            1
        }
    }

    pub fn exit(code: i32) -> ! {
        unsafe extern "C" { #[link_name = "exit"] fn libc_exit(code: i32) -> !; }
        unsafe { libc_exit(code) }
    }

    pub fn abort() -> ! {
        unsafe extern "C" { #[link_name = "abort"] fn libc_abort() -> !; }
        unsafe { libc_abort() }
    }
}

#[doc(hidden)]
#[cfg(unix)]
pub mod __urc_test;

pub mod prelude {
    pub mod v1 {
        pub use super::rust_2015::*;
    }
    pub mod rust_2024 {
        pub use core::prelude::rust_2024::*;
        pub use alloc_crate::vec::Vec;
        pub use alloc_crate::string::{String, ToString};
        pub use alloc_crate::boxed::Box;
        pub use alloc_crate::borrow::ToOwned;
    }
    pub mod rust_2021 {
        pub use core::prelude::rust_2021::*;
        pub use alloc_crate::vec::Vec;
        pub use alloc_crate::string::{String, ToString};
        pub use alloc_crate::boxed::Box;
        pub use alloc_crate::borrow::ToOwned;
    }
    pub mod rust_2018 {
        pub use core::prelude::rust_2018::*;
        pub use alloc_crate::vec::Vec;
        pub use alloc_crate::string::{String, ToString};
        pub use alloc_crate::boxed::Box;
        pub use alloc_crate::borrow::ToOwned;
    }
    pub mod rust_2015 {
        pub use core::prelude::rust_2015::*;
        pub use alloc_crate::vec::Vec;
        pub use alloc_crate::string::{String, ToString};
        pub use alloc_crate::boxed::Box;
        pub use alloc_crate::borrow::ToOwned;
    }
}

// Floating-point methods use the platform math runtime, matching Rust semantics.
mod float_math {
    unsafe extern "C" {
        pub fn sqrt(value: f64) -> f64;
        pub fn cbrt(value: f64) -> f64;
        pub fn fma(value: f64, multiplier: f64, addend: f64) -> f64;
        pub fn exp(value: f64) -> f64;
        pub fn log(value: f64) -> f64;
        pub fn log2(value: f64) -> f64;
        pub fn log10(value: f64) -> f64;
        pub fn floor(value: f64) -> f64;
        pub fn ceil(value: f64) -> f64;
        pub fn round(value: f64) -> f64;
        pub fn trunc(value: f64) -> f64;
        pub fn sin(value: f64) -> f64;
        pub fn cos(value: f64) -> f64;
        pub fn tan(value: f64) -> f64;
        pub fn pow(value: f64, exponent: f64) -> f64;
        pub fn sqrtf(value: f32) -> f32;
        pub fn cbrtf(value: f32) -> f32;
        pub fn fmaf(value: f32, multiplier: f32, addend: f32) -> f32;
        pub fn expf(value: f32) -> f32;
        pub fn logf(value: f32) -> f32;
        pub fn log2f(value: f32) -> f32;
        pub fn log10f(value: f32) -> f32;
        pub fn floorf(value: f32) -> f32;
        pub fn ceilf(value: f32) -> f32;
        pub fn roundf(value: f32) -> f32;
        pub fn truncf(value: f32) -> f32;
        pub fn sinf(value: f32) -> f32;
        pub fn cosf(value: f32) -> f32;
        pub fn tanf(value: f32) -> f32;
        pub fn powf(value: f32, exponent: f32) -> f32;
    }
}

impl f64 {
    pub fn powf(self, n: f64) -> f64 { unsafe { float_math::pow(self, n) } }
    pub fn powi(self, n: i32) -> f64 {
        let mut base = if n < 0 { 1.0 / self } else { self };
        let mut exponent = if n < 0 { n.wrapping_neg() as u32 } else { n as u32 };
        let mut result = 1.0;
        while exponent != 0 {
            if exponent & 1 != 0 { result *= base; }
            exponent >>= 1;
            if exponent != 0 { base *= base; }
        }
        result
    }
    pub fn sqrt(self) -> f64 { unsafe { float_math::sqrt(self) } }
    pub fn cbrt(self) -> f64 { unsafe { float_math::cbrt(self) } }
    pub fn mul_add(self, a: f64, b: f64) -> f64 { unsafe { float_math::fma(self, a, b) } }
    pub fn div_euclid(self, rhs: f64) -> f64 {
        let quotient = (self / rhs).trunc();
        if self % rhs < 0.0 {
            if rhs > 0.0 { quotient - 1.0 } else { quotient + 1.0 }
        } else {
            quotient
        }
    }
    pub fn rem_euclid(self, rhs: f64) -> f64 {
        let remainder = self % rhs;
        if remainder < 0.0 { remainder + rhs.abs() } else { remainder }
    }
    pub fn exp(self) -> f64 { unsafe { float_math::exp(self) } }
    pub fn ln(self) -> f64 { unsafe { float_math::log(self) } }
    pub fn log(self, base: f64) -> f64 { self.ln() / base.ln() }
    pub fn log2(self) -> f64 { unsafe { float_math::log2(self) } }
    pub fn log10(self) -> f64 { unsafe { float_math::log10(self) } }
    pub fn floor(self) -> f64 { unsafe { float_math::floor(self) } }
    pub fn ceil(self) -> f64 { unsafe { float_math::ceil(self) } }
    pub fn round(self) -> f64 { unsafe { float_math::round(self) } }
    pub fn round_ties_even(self) -> f64 {
        let rounded = self.round();
        if (self - rounded).abs() == 0.5 && rounded % 2.0 != 0.0 {
            self.trunc()
        } else {
            rounded
        }
    }
    pub fn trunc(self) -> f64 { unsafe { float_math::trunc(self) } }
    pub fn sin(self) -> f64 { unsafe { float_math::sin(self) } }
    pub fn cos(self) -> f64 { unsafe { float_math::cos(self) } }
    pub fn tan(self) -> f64 { unsafe { float_math::tan(self) } }
    pub fn abs(self) -> f64 { f64::from_bits(self.to_bits() & 0x7fffffffffffffff) }
    pub fn fract(self) -> f64 { self - self.trunc() }
}

impl f32 {
    pub fn powf(self, n: f32) -> f32 { unsafe { float_math::powf(self, n) } }
    pub fn powi(self, n: i32) -> f32 {
        let mut base = if n < 0 { 1.0 / self } else { self };
        let mut exponent = if n < 0 { n.wrapping_neg() as u32 } else { n as u32 };
        let mut result = 1.0;
        while exponent != 0 {
            if exponent & 1 != 0 { result *= base; }
            exponent >>= 1;
            if exponent != 0 { base *= base; }
        }
        result
    }
    pub fn sqrt(self) -> f32 { unsafe { float_math::sqrtf(self) } }
    pub fn cbrt(self) -> f32 { unsafe { float_math::cbrtf(self) } }
    pub fn mul_add(self, a: f32, b: f32) -> f32 { unsafe { float_math::fmaf(self, a, b) } }
    pub fn div_euclid(self, rhs: f32) -> f32 {
        let quotient = (self / rhs).trunc();
        if self % rhs < 0.0 {
            if rhs > 0.0 { quotient - 1.0 } else { quotient + 1.0 }
        } else {
            quotient
        }
    }
    pub fn rem_euclid(self, rhs: f32) -> f32 {
        let remainder = self % rhs;
        if remainder < 0.0 { remainder + rhs.abs() } else { remainder }
    }
    pub fn exp(self) -> f32 { unsafe { float_math::expf(self) } }
    pub fn ln(self) -> f32 { unsafe { float_math::logf(self) } }
    pub fn log(self, base: f32) -> f32 { self.ln() / base.ln() }
    pub fn log2(self) -> f32 { unsafe { float_math::log2f(self) } }
    pub fn log10(self) -> f32 { unsafe { float_math::log10f(self) } }
    pub fn floor(self) -> f32 { unsafe { float_math::floorf(self) } }
    pub fn ceil(self) -> f32 { unsafe { float_math::ceilf(self) } }
    pub fn round(self) -> f32 { unsafe { float_math::roundf(self) } }
    pub fn round_ties_even(self) -> f32 {
        let rounded = self.round();
        if (self - rounded).abs() == 0.5 && rounded % 2.0 != 0.0 {
            self.trunc()
        } else {
            rounded
        }
    }
    pub fn trunc(self) -> f32 { unsafe { float_math::truncf(self) } }
    pub fn sin(self) -> f32 { unsafe { float_math::sinf(self) } }
    pub fn cos(self) -> f32 { unsafe { float_math::cosf(self) } }
    pub fn tan(self) -> f32 { unsafe { float_math::tanf(self) } }
    pub fn abs(self) -> f32 { f32::from_bits(self.to_bits() & 0x7fffffff) }
    pub fn fract(self) -> f32 { self - self.trunc() }
}
