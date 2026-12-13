//! Shared parking tokens and names. Platform state outlives the OS thread when
//! a cloned Thread handle survives; pthread TLS owns one additional reference.
use core::ffi::c_void;

unsafe extern "C" {
    fn __urc_thread_state_new(name: *const u8, length: usize) -> *mut c_void;
    fn __urc_thread_state_current() -> *mut c_void;
    fn __urc_thread_state_set(state: *mut c_void);
    fn __urc_thread_set_os_name(state: *mut c_void);
    fn __urc_thread_state_retain(state: *mut c_void);
    fn __urc_thread_state_release(state: *mut c_void);
    fn __urc_thread_state_name(state: *mut c_void, length: *mut usize) -> *const u8;
    fn __urc_thread_unpark(state: *mut c_void);
    fn __urc_thread_park(state: *mut c_void, timed: i32, seconds: u64, nanos: u32);
    fn __urc_thread_state_clear();
}

pub(super) struct Parker(*mut c_void);
// All token accesses use the platform mutex; the name is immutable. References
// are counted atomically and a waiter retains its state for the whole wait.
unsafe impl Send for Parker {}
unsafe impl Sync for Parker {}
impl Clone for Parker {
    fn clone(&self) -> Self {
        unsafe { __urc_thread_state_retain(self.0) };
        Self(self.0)
    }
}
impl Drop for Parker {
    fn drop(&mut self) {
        unsafe { __urc_thread_state_release(self.0) };
    }
}
impl Parker {
    pub(super) fn new(name: Option<&str>) -> crate::io::Result<Self> {
        let (pointer, length) =
            name.map_or((core::ptr::null(), 0), |name| (name.as_ptr(), name.len()));
        let state = unsafe { __urc_thread_state_new(pointer, length) };
        if state.is_null() {
            Err(crate::io::Error::last_os_error())
        } else {
            Ok(Self(state))
        }
    }
    pub(super) fn current() -> Self {
        Self(unsafe { __urc_thread_state_current() })
    }
    pub(super) fn install(&self) {
        unsafe { __urc_thread_state_set(self.0) };
    }
    pub(super) fn set_os_name(&self) {
        unsafe { __urc_thread_set_os_name(self.0) };
    }
    pub(super) fn name(&self) -> Option<&str> {
        let mut length = 0;
        let pointer = unsafe { __urc_thread_state_name(self.0, &mut length) };
        if pointer.is_null() {
            None
        } else {
            // Names come from Rust str values; the platform copies their bytes
            // and keeps the allocation immutable until the final handle drops.
            Some(unsafe {
                core::str::from_utf8_unchecked(core::slice::from_raw_parts(pointer, length))
            })
        }
    }
    pub(super) fn unpark(&self) {
        unsafe { __urc_thread_unpark(self.0) };
    }
    pub(super) fn park(&self, duration: Option<crate::time::Duration>) {
        let (timed, seconds, nanos) = duration.map_or((0, 0, 0), |duration| {
            (1, duration.as_secs(), duration.subsec_nanos())
        });
        unsafe { __urc_thread_park(self.0, timed, seconds, nanos) };
    }
}
pub(super) fn cleanup_current() {
    unsafe { __urc_thread_state_clear() };
}
