unsafe extern "C" {
    fn printf(format: *const u8, ...) -> i32;
}

#[repr(C)]
struct Header {
    code: u32,
    flags: [u16; 4],
    pointer: *mut u8,
}

fn main() {
    let header: Header = unsafe { core::mem::zeroed() };
    let optional: Option<&u32> = unsafe { core::mem::zeroed() };
    let tuple: (u32, bool, [u8; 3]) = unsafe { core::mem::zeroed() };
    unsafe {
        printf(
            "%u %u %u %u %u\n\0" as *const str as *const u8,
            header.code,
            header.flags[3] as u32,
            header.pointer.is_null() as u32,
            optional.is_none() as u32,
            (tuple.0 == 0 && !tuple.1 && tuple.2[2] == 0) as u32,
        );
    }
}
