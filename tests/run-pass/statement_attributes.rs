// Attributes of a statement that starts with a macro call are those of all of it.
use std::fmt::{self, Debug, Formatter, Write};

struct Id {
    #[cfg(any())]
    name: String,
    id: u64,
}

impl Debug for Id {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        #[cfg(any())]
        write!(f, "{}", self.name)?;
        #[cfg(all())]
        write!(f, "[{:X}]", self.id)?;
        #[cfg(any())]
        write!(f, "{}", self.name).unwrap();
        #[cfg(any())]
        write! { f, "{}", self.name }?;
        #[cfg(any())]
        write!(f, "{}", self.name);
        #[allow(unused_must_use)]
        write!(f, "!").is_ok();
        #[cfg(any())]
        vec![self.name].into_iter().for_each(drop);
        Ok(())
    }
}

fn main() {
    println!("{:?}", Id { id: 77 });
    let mut out = String::new();
    #[cfg(any())]
    write!(out, "not this")?;
    #[cfg(all())]
    write!(out, "this").unwrap();
    println!("{out}");
}
