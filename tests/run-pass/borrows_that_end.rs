//! Borrows that are over although their lifetime is still in a type.
struct Noisy<'a>(&'a str);
impl Drop for Noisy<'_> {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

trait Lend {
    type Lent<'a>
    where
        Self: 'a;
    type Seen<'a, 'b>: 'a
    where
        Self: 'a;
    fn lend(&mut self) -> Self::Lent<'_>;
    fn see<'a, 'b>(&'a self, by: &'b u8) -> Self::Seen<'a, 'b>;
    fn seen(&self) -> u8 {
        let mut by = 0u8;
        let seen = self.see(&by);
        by += 1;
        let _seen = seen;
        by
    }
}

impl Lend for u8 {
    type Lent<'a> = u8;
    type Seen<'a, 'b> = &'a u8;
    fn lend(&mut self) -> u8 {
        *self += 1;
        *self
    }
    fn see<'a, 'b>(&'a self, _: &'b u8) -> &'a u8 {
        self
    }
}

fn twice<T: Lend>(mut of: T) -> bool
where
    for<'a> T::Lent<'a>: 'static + PartialEq,
{
    let one = of.lend();
    let other = of.lend();
    one == other
}

fn none_of<T>(_: T) -> [T; 0] {
    []
}

struct Printer;

impl Printer {
    fn print(&self) -> impl Fn(u32, &Printer) + '_ {
        move |left, printer| {
            println!("{left}");
            if left > 0 {
                printer.print()(left - 1, printer);
            }
        }
    }
}

fn main() {
    let mut empty = ([], String::new());
    {
        let text = String::from("temporary");
        empty.0 = none_of(Noisy(&text));
    }
    println!("{} {}", twice(1u8), 1u8.seen());
    Printer.print()(2, &Printer);
}
