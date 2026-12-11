pub use core::ascii::{EscapeDefault, escape_default};

use alloc_crate::{string::String, vec::Vec};

#[deprecated(note = "use the inherent ASCII methods instead")]
pub trait AsciiExt {
    type Owned;

    fn is_ascii(&self) -> bool;
    fn to_ascii_uppercase(&self) -> Self::Owned;
    fn to_ascii_lowercase(&self) -> Self::Owned;
    fn eq_ignore_ascii_case(&self, other: &Self) -> bool;
    fn make_ascii_uppercase(&mut self);
    fn make_ascii_lowercase(&mut self);
}

macro_rules! impl_ascii_ext {
    ($ty:ty, $owned:ty) => {
        #[allow(deprecated)]
        impl AsciiExt for $ty {
            type Owned = $owned;

            fn is_ascii(&self) -> bool {
                <$ty>::is_ascii(self)
            }
            fn to_ascii_uppercase(&self) -> Self::Owned {
                <$ty>::to_ascii_uppercase(self)
            }
            fn to_ascii_lowercase(&self) -> Self::Owned {
                <$ty>::to_ascii_lowercase(self)
            }
            fn eq_ignore_ascii_case(&self, other: &Self) -> bool {
                <$ty>::eq_ignore_ascii_case(self, other)
            }
            fn make_ascii_uppercase(&mut self) {
                <$ty>::make_ascii_uppercase(self);
            }
            fn make_ascii_lowercase(&mut self) {
                <$ty>::make_ascii_lowercase(self);
            }
        }
    };
}

impl_ascii_ext!(u8, u8);
impl_ascii_ext!(char, char);
impl_ascii_ext!([u8], Vec<u8>);
impl_ascii_ext!(str, String);
