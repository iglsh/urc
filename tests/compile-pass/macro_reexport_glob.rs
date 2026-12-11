mod consumer {
    use crate::helpers::*;
    pub fn answer() -> u32 {
        debug_unwrap!(Some(42), return 0)
    }
}
mod helpers {
    macro_rules! debug_unwrap {
        ($value:expr, return $fallback:expr) => {
            debug_unwrap!($value, return $fallback, "missing value")
        };
        ($value:expr, return $fallback:expr, $message:literal) => {
            match $value { Some(value) => value, None => return $fallback }
        };
    }
    pub(crate) use debug_unwrap;
}
