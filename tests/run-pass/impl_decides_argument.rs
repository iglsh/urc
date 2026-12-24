// The only impl decides `T` before the second argument is coerced: `&At` dereferences.
use std::ops::Deref;

struct Context(u32);
struct At {
    context: Context,
}

impl Deref for At {
    type Target = Context;
    fn deref(&self) -> &Context {
        &self.context
    }
}

trait Attributes<T> {
    fn get(self, context: &T) -> u32;
}

impl Attributes<Context> for u8 {
    fn get(self, context: &Context) -> u32 {
        context.0 + self as u32
    }
}

fn main() {
    let at = At {
        context: Context(40),
    };
    println!("{}", Attributes::get(2u8, &at));
}
