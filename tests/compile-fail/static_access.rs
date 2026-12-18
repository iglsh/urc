static mut LOCAL: [u8; 2] = [0; 2];

unsafe extern "C" {
    static FOREIGN: u8;
    safe static SAFE_FOREIGN: u8;
}

fn main() {
    let _ = &raw mut LOCAL;
    let _ = &raw const FOREIGN;
    let _ = SAFE_FOREIGN;
    let _ = &raw const LOCAL[0];
    let _ = FOREIGN;
}
