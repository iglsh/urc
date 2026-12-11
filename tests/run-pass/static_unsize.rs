trait Value {
    fn value(&self) -> u32;
}
struct Number(u32);
impl Value for Number {
    fn value(&self) -> u32 {
        self.0
    }
}
static NUMBER: Number = Number(37);
static OBJECT: &(dyn Value + Sync) = &NUMBER;
const VIEW: &dyn Value = OBJECT;
#[repr(C)]
struct Header<T: ?Sized> {
    head: u64,
    tail: T,
}
static ARRAY: Header<[u16; 3]> = Header {
    head: 11,
    tail: [13, 17, 19],
};
static SLICE: &Header<[u16]> = &ARRAY;
static DYNAMIC: &Header<dyn Value + Sync> = &Header {
    head: 41,
    tail: Number(43),
};
fn main() {
    println!("{} {}", OBJECT.value(), VIEW.value());
    println!("{} {} {}", SLICE.head, SLICE.tail.len(), SLICE.tail[2]);
    println!(
        "{} {} {} {}",
        DYNAMIC.head,
        DYNAMIC.tail.value(),
        core::mem::size_of_val(DYNAMIC),
        core::mem::align_of_val(DYNAMIC)
    );
}
