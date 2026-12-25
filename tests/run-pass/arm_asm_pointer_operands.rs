// References and function items are inputs as pointers.
#[cfg(target_arch = "aarch64")]
fn check() {
    extern "C" fn answer() -> u64 {
        42
    }
    let bytes = [1u8, 2, 3, 4, 5, 6, 7, 8];
    let array: &[u8; 8] = &bytes;
    let mut target = 0u64;
    let exclusive = &mut target;
    let called: u64;
    let address: u64;
    unsafe {
        core::arch::asm!(
            "ldr {value}, [{from}]",
            "str {value}, [{to}]",
            value = out(reg) _,
            from = in(reg) array,
            to = in(reg) exclusive,
        );
        core::arch::asm!("blr {f}", f = in(reg) answer, out("x0") called, clobber_abi("C"));
        core::arch::asm!("/* {p} */", p = inout(reg) &bytes => address);
    }
    assert_eq!(target, u64::from_le_bytes(bytes));
    assert_eq!(called, 42);
    assert_eq!(address, bytes.as_ptr() as u64);
}

fn main() {
    #[cfg(target_arch = "aarch64")]
    check();
    println!("ok");
}
