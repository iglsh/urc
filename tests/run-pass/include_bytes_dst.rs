#[repr(C)]
struct Aligned<B: ?Sized, T> {
    align: [T; 0],
    bytes: B,
}
static ALIGNED: &Aligned<[u8], u32> = &Aligned {
    align: [],
    bytes: *include_bytes!("include_bytes_dst.data"),
};
fn main() {
    println!("{}", ALIGNED.bytes.len());
}
