// `impl Fn(I::Ty) -> bool` returned for a known `I`: its output is what the bound says.
trait Interner: Copy {
    type Ty: PartialEq + Copy;
}

#[derive(Clone, Copy)]
struct Bytes;

impl Interner for Bytes {
    type Ty = u8;
}

struct Filter<I, F> {
    interner: I,
    keep: F,
}

impl<I: Interner, F> Filter<I, F> {
    fn equal(self, ty: I::Ty) -> Filter<I, impl Fn(I::Ty) -> bool> {
        Filter {
            interner: self.interner,
            keep: move |x| x == ty,
        }
    }
}

impl<I: Interner, F: Fn(I::Ty) -> bool> Filter<I, F> {
    fn apply(&self, x: I::Ty) -> bool {
        (self.keep)(x)
    }
}

fn main() {
    let filter = Filter {
        interner: Bytes,
        keep: (),
    };
    let filter = filter.equal(4);
    println!("{} {} {}", filter.apply(4), filter.apply(5), (filter.keep)(4));
}
