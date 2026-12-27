//! Finds the names of functions in backtraces with `dladdr`. URC uses it in place of the
//! `gimli` module of the standard library, as its programs have no debug information.

use super::{BytesOrWideString, ResolveWhat, SymbolName};
use core::ffi::{CStr, c_void};

pub unsafe fn resolve(what: ResolveWhat<'_>, call: &mut dyn FnMut(&super::Symbol)) {
    let mut info: libc::Dl_info = unsafe { core::mem::zeroed() };
    let found = unsafe { libc::dladdr(what.address_or_ip().cast_const().cast(), &mut info) };
    if found == 0 || info.dli_sname.is_null() {
        return;
    }
    let name = unsafe { CStr::from_ptr(info.dli_sname) };
    let inner = Symbol {
        name: name.to_bytes(),
        address: info.dli_saddr.cast(),
    };
    call(&super::Symbol { inner });
}

pub struct Symbol<'a> {
    name: &'a [u8],
    address: *mut c_void,
}

impl Symbol<'_> {
    pub fn name(&self) -> Option<SymbolName<'_>> {
        Some(SymbolName::new(self.name))
    }

    pub fn addr(&self) -> Option<*mut c_void> {
        Some(self.address)
    }

    pub fn filename_raw(&self) -> Option<BytesOrWideString<'_>> {
        None
    }

    pub fn filename(&self) -> Option<&crate::path::Path> {
        None
    }

    pub fn lineno(&self) -> Option<u32> {
        None
    }

    pub fn colno(&self) -> Option<u32> {
        None
    }
}

pub unsafe fn clear_symbol_cache() {}
