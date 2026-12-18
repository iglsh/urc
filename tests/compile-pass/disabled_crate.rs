#![cfg_attr(all(), cfg(any()))]

mod disabled_module_must_not_be_loaded;
compile_error!("disabled crate was expanded");
use disabled_crate_must_not_be_resolved::Item;
