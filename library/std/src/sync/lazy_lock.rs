//! Once-only lazy initialization for the current aborting-panic runtime.
use super::Once;
use core::cell::UnsafeCell;
use core::fmt;
use core::mem::MaybeUninit;

pub struct LazyLock<T, F = fn() -> T> {
    once: Once,
    value: UnsafeCell<MaybeUninit<T>>,
    init: UnsafeCell<Option<F>>,
}

// The initializer is moved to the winning thread, never shared with it. Once
// publishes the initialized value with release/acquire synchronization.
unsafe impl<T: Send + Sync, F: Send> Sync for LazyLock<T, F> {}
impl<T: core::panic::RefUnwindSafe + core::panic::UnwindSafe, F: core::panic::UnwindSafe>
    core::panic::RefUnwindSafe for LazyLock<T, F>
{
}
impl<T: core::panic::UnwindSafe, F: core::panic::UnwindSafe> core::panic::UnwindSafe
    for LazyLock<T, F>
{
}

impl<T, F: FnOnce() -> T> LazyLock<T, F> {
    pub const fn new(init: F) -> Self {
        Self {
            once: Once::new(),
            value: UnsafeCell::new(MaybeUninit::uninit()),
            init: UnsafeCell::new(Some(init)),
        }
    }
    pub fn force(this: &Self) -> &T {
        this.once.call_once(|| {
            let init = unsafe { (*this.init.get()).take().unwrap() };
            unsafe {
                (*this.value.get()).write(init());
            }
        });
        unsafe { (&*this.value.get()).assume_init_ref() }
    }
}
impl<T, F: FnOnce() -> T> core::ops::Deref for LazyLock<T, F> {
    type Target = T;
    fn deref(&self) -> &T {
        Self::force(self)
    }
}
impl<T: Default> Default for LazyLock<T> {
    fn default() -> Self {
        Self::new(T::default)
    }
}
impl<T: fmt::Debug, F> fmt::Debug for LazyLock<T, F> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut tuple = formatter.debug_tuple("LazyLock");
        if self.once.is_completed() {
            tuple
                .field(unsafe { (&*self.value.get()).assume_init_ref() })
                .finish()
        } else {
            tuple.field(&format_args!("<uninit>")).finish()
        }
    }
}
impl<T, F> Drop for LazyLock<T, F> {
    fn drop(&mut self) {
        if self.once.is_completed() {
            unsafe {
                self.value.get_mut().assume_init_drop();
            }
        }
        // Option<F> drops an initializer that was never called.
    }
}
