unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
trait Value {
    fn value(&self) -> u64;
}
#[repr(align(16))]
struct Aligned(u64);
impl Value for Aligned {
    fn value(&self) -> u64 {
        self.0
    }
}
fn main() {
    let values = [1u32, 2, 3, 4, 5];
    let slice: &[u32] = &values;
    assert!(std::mem::size_of_val(slice) == 20 && std::mem::align_of_val(slice) == 4);
    let empty: &[u32] = &[];
    assert!(std::mem::size_of_val(empty) == 0 && std::mem::align_of_val(empty) == 4);
    let zst: &[()] = &[(); 7];
    assert!(std::mem::size_of_val(zst) == 0 && std::mem::align_of_val(zst) == 1);
    let text: &str = "héllo";
    assert!(std::mem::size_of_val(text) == 6 && std::mem::align_of_val(text) == 1);
    let value = Aligned(19);
    let object: &dyn Value = &value;
    assert!(std::mem::size_of_val(object) == 16 && std::mem::align_of_val(object) == 16);
    assert!(object.value() == 19 && std::mem::size_of_val(&value) == 16);
    unsafe {
        puts(b"value layouts passed\0".as_ptr());
    }
}
