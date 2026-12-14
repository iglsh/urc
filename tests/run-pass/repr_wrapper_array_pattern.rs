use std::cell::UnsafeCell;
use std::mem::size_of;

trait Storage {
    type Repr;
}
impl Storage for u64 {
    type Repr = u64;
}
#[repr(C)]
struct Wrapper<T: Storage>(UnsafeCell<T::Repr>);
type Word = Wrapper<u64>;
type Payload = [Word; 3];
type Bitmap = [Word; 2 + size_of::<Payload>() / 8];

fn words(bitmap: &Bitmap) -> &Payload {
    let [_, _, words @ ..] = bitmap;
    words
}
fn main() {
    let bitmap = std::array::from_fn(|i| Wrapper::<u64>(UnsafeCell::new(i as u64)));
    println!("{}", unsafe { *words(&bitmap)[0].0.get() });
}
