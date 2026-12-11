unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
unsafe fn check() {
    use core::arch::aarch64::*;
    fn add(a: u32, b: u32) -> u32 {
        a.wrapping_add(b)
    }
    fn small0(x: u32) -> u32 {
        x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
    }
    fn small1(x: u32) -> u32 {
        x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
    }
    let mut state = 0x12345678u32;
    for _ in 0..32 {
        let mut words = [0u32; 16];
        for index in 0..16 {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            words[index] = state;
        }
        let a = [words[0], words[1], words[2], words[3]];
        let b = [words[4], words[5], words[6], words[7]];
        let c = [words[8], words[9], words[10], words[11]];
        let d = [words[12], words[13], words[14], words[15]];
        let av = unsafe { core::mem::transmute(a) };
        let bv = unsafe { core::mem::transmute(b) };
        let cv = unsafe { core::mem::transmute(c) };
        let dv = unsafe { core::mem::transmute(d) };
        let partial = unsafe { vsha256su0q_u32(av, bv) };
        let result: [u32; 4] = unsafe { core::mem::transmute(partial) };
        assert!(
            result
                == [
                    add(a[0], small0(a[1])),
                    add(a[1], small0(a[2])),
                    add(a[2], small0(a[3])),
                    add(a[3], small0(b[0]))
                ]
        );
        let next: [u32; 4] = unsafe { core::mem::transmute(vsha256su1q_u32(partial, cv, dv)) };
        let n0 = add(add(result[0], c[1]), small1(d[2]));
        let n1 = add(add(result[1], c[2]), small1(d[3]));
        let n2 = add(add(result[2], c[3]), small1(n0));
        let n3 = add(add(result[3], d[0]), small1(n1));
        assert!(next == [n0, n1, n2, n3]);
        let mut reference = [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]];
        for index in 0..4 {
            let [a, b, c, d, e, f, g, h] = reference;
            let sigma1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let sigma0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let choice = (e & f) ^ (!e & g);
            let majority = (a & b) ^ (a & c) ^ (b & c);
            let t1 = add(add(add(h, sigma1), choice), words[8 + index]);
            let t2 = add(sigma0, majority);
            reference = [add(t1, t2), a, b, c, add(d, t1), e, f, g];
        }
        let first: [u32; 4] = unsafe { core::mem::transmute(vsha256hq_u32(av, bv, cv)) };
        let second: [u32; 4] = unsafe { core::mem::transmute(vsha256h2q_u32(bv, av, cv)) };
        assert!(first == [reference[0], reference[1], reference[2], reference[3]]);
        assert!(second == [reference[4], reference[5], reference[6], reference[7]]);
    }
    let all = unsafe { core::mem::transmute([255u8; 16]) };
    let sums = unsafe { vpaddlq_u8(all) };
    let result: [u16; 8] = unsafe { core::mem::transmute(sums) };
    assert!(result == [510; 8]);
    let result: [u32; 4] = unsafe { core::mem::transmute(vpaddlq_u16(sums)) };
    assert!(result == [1020; 4]);
    let left = unsafe { core::mem::transmute([u32::MAX, 1]) };
    let right = unsafe { core::mem::transmute([7u32, 9]) };
    let result: [u32; 2] = unsafe { core::mem::transmute(vpadd_u32(left, right)) };
    assert!(result == [0, 16]);
}
fn main() {
    #[cfg(target_arch = "aarch64")]
    unsafe {
        check();
    }
    unsafe {
        puts(b"platform hash passed\0".as_ptr());
    }
}
