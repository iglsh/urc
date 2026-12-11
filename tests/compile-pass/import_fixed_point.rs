pub use left::Token;

mod left {
    pub use crate::right::*;
}
mod right {
    pub use crate::generated::*;
}

macro_rules! introduce_module {
    () => {
        mod generated {
            pub use crate::payload::Token;
        }
    };
}
introduce_module!();

macro_rules! introduce_payload {
    () => {
        mod payload {
            pub struct Token(pub u32);
        }
    };
}
introduce_payload!();

pub fn value() -> u32 {
    Token(42).0
}
