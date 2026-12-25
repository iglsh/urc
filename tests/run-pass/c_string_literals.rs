use std::ffi::CStr;
const K: &CStr = c"const";
static ST: &CStr = c"static";
fn main() {
    let a: &CStr = c"ab";
    println!("{:?} {} {:?} {}", a, a.to_bytes_with_nul().len(), unsafe { std::slice::from_raw_parts(a.as_ptr() as *const u8, 3) }, std::mem::size_of_val(a));
    println!("{:?} {:?}", K, ST);
    more();
}
fn more() {
    let a: &CStr = c"ab";
    println!("{}", a.to_bytes().len());
    println!("{}", a.count_bytes());
    let b = CStr::from_bytes_with_nul(b"aA\0").unwrap();
    println!("{} {:?}", b.to_bytes().len(), b.to_bytes());
    let d = <&CStr>::default();
    println!("{}", d.count_bytes());
    println!("{}", d.to_bytes().len());
}
