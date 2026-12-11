#[cfg(target_arch = "aarch64")]
fn check() {
    use core::arch::aarch64::{uint16x8_t, uint8x16_t, uint8x8_t};
    unsafe {
        let a: uint8x16_t = core::mem::transmute([7u8; 16]);
        let b: uint8x16_t =
            core::mem::transmute([7u8, 8, 7, 8, 7, 8, 7, 8, 7, 8, 7, 8, 7, 8, 7, 8]);
        let mut compared: uint8x16_t;
        core::arch::asm!(
            "cmeq {c:v}.16b, {a:v}.16b, {b:v}.16b",
            c = lateout(vreg) compared,
            a = in(vreg) a,
            b = in(vreg) b,
            options(pure, nomem, preserves_flags, nostack),
        );
        let mut masked: uint8x16_t;
        core::arch::asm!(
            "and {c:v}.16b, {a:v}.16b, {b:v}.16b",
            c = lateout(vreg) masked,
            a = in(vreg) compared,
            b = in(vreg) b,
            options(pure, nomem, preserves_flags, nostack),
        );
        let lanes: [u8; 16] = core::mem::transmute(masked);
        assert_eq!(lanes, [7, 0, 7, 0, 7, 0, 7, 0, 7, 0, 7, 0, 7, 0, 7, 0]);

        let wide: uint16x8_t = core::mem::transmute([0x1234u16; 8]);
        let mut narrow: uint8x8_t;
        core::arch::asm!(
            "shrn {c:v}.8b, {a:v}.8h, #4",
            c = lateout(vreg) narrow,
            a = in(vreg) wide,
            options(pure, nomem, preserves_flags, nostack),
        );
        let lanes: [u8; 8] = core::mem::transmute(narrow);
        assert_eq!(lanes, [0x23; 8]);

        let mut word = u64::from_ne_bytes(lanes);
        core::arch::asm!(
            "/* {0} */",
            inlateout(reg) word,
            options(pure, nomem, preserves_flags, nostack),
        );
        assert_eq!(word, 0x2323_2323_2323_2323);
    }
}

fn main() {
    #[cfg(target_arch = "aarch64")]
    check();
}
