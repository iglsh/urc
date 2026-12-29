//! Vectors of 8 and 16 bytes: operations, moves, calls, and values that outlive calls.
#![cfg_attr(not(target_arch = "aarch64"), allow(unused))]
#[cfg(not(target_arch = "aarch64"))]
fn main() {
    print!("{}", include_str!("vectors.stdout"));
}
#[cfg(target_arch = "aarch64")]
fn main() {
    test::main();
}
#[cfg(target_arch = "aarch64")]
mod test {
    use std::arch::aarch64::*;
    use std::hint::black_box;

    trait Bytes: Copy {
        fn show(self) -> u64;
    }
    fn mix(bytes: &[u8]) -> u64 {
        bytes.iter().fold(0xcbf29ce484222325, |hash, &byte| {
            (hash ^ byte as u64).wrapping_mul(0x100000001b3)
        })
    }
    macro_rules! bytes {
    ($($ty:ty, $n:literal;)*) => {$(
        impl Bytes for $ty {
            fn show(self) -> u64 {
                mix(&unsafe { std::mem::transmute::<$ty, [u8; $n]>(self) })
            }
        }
    )*};
}
    bytes! {int8x8_t, 8;
    int8x16_t, 16;
    int16x4_t, 8;
    int16x8_t, 16;
    int32x2_t, 8;
    int32x4_t, 16;
    int64x1_t, 8;
    int64x2_t, 16;
    uint8x8_t, 8;
    uint8x16_t, 16;
    uint16x4_t, 8;
    uint16x8_t, 16;
    uint32x2_t, 8;
    uint32x4_t, 16;
    uint64x1_t, 8;
    uint64x2_t, 16;
    float32x2_t, 8;
    float32x4_t, 16;
    float64x1_t, 8;
    float64x2_t, 16;
    }
    fn seed(i: u64) -> [u8; 16] {
        let a = i.wrapping_mul(0x9e3779b97f4a7c15) ^ (i << 7);
        let b = a.rotate_left(29).wrapping_mul(0xbf58476d1ce4e5b9);
        let mut out = [0; 16];
        out[..8].copy_from_slice(&a.to_le_bytes());
        out[8..].copy_from_slice(&b.to_le_bytes());
        if i % 3 == 0 {
            out[5] = 0;
            out[9] = 255
        }
        out
    }
    #[inline(never)]
    fn pass_s8(a: int8x8_t, n: u64, b: int8x8_t) -> int8x8_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_s8(a: int8x8_t, b: int8x8_t) -> int8x8_t {
        unsafe { vadd_s8(b, a) }
    }
    fn test_s8() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdup_n_s8(0 as _);
            for i in 0..12u64 {
                let a: int8x8_t = vld1_s8(seed(i).as_ptr().cast());
                let b: int8x8_t = if i % 4 == 1 {
                    a
                } else {
                    vld1_s8(seed(i + 100).as_ptr().cast())
                };
                let c: int8x8_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 8]>(seed_8(i + 200)));
                let x: i8 = vget_lane_s8::<7>(b);
                out.push(vadd_s8(a, b).show());
                out.push(vsub_s8(a, b).show());
                out.push(vand_s8(a, b).show());
                out.push(vorr_s8(a, b).show());
                out.push(veor_s8(a, b).show());
                out.push(vceq_s8(a, b).show());
                out.push(vclt_s8(a, b).show());
                out.push(vcle_s8(a, b).show());
                out.push(vcgt_s8(a, b).show());
                out.push(vcge_s8(a, b).show());
                out.push(vqadd_s8(a, b).show());
                out.push(vqsub_s8(a, b).show());
                out.push(vbic_s8(a, b).show());
                out.push(vorn_s8(a, b).show());
                out.push(vtst_s8(a, b).show());
                out.push(vmul_s8(a, b).show());
                out.push(vmax_s8(a, b).show());
                out.push(vmin_s8(a, b).show());
                out.push(vabd_s8(a, b).show());
                out.push(vhadd_s8(a, b).show());
                out.push(vrhadd_s8(a, b).show());
                out.push(vmla_s8(a, b, c).show());
                out.push(vmls_s8(a, b, c).show());
                out.push(vshl_s8(a, vdup_n_s8(3)).show());
                out.push(vshl_s8(a, vdup_n_s8(-2)).show());
                out.push(vzip1_s8(a, b).show());
                out.push(vzip2_s8(a, b).show());
                out.push(vuzp1_s8(a, b).show());
                out.push(vuzp2_s8(a, b).show());
                out.push(vtrn1_s8(a, b).show());
                out.push(vtrn2_s8(a, b).show());
                out.push(vpadd_s8(a, b).show());
                out.push(vneg_s8(a).show());
                out.push(vabs_s8(a).show());
                out.push(vcnt_s8(a).show());
                out.push(vmvn_s8(a).show());
                out.push(vext_s8::<1>(a, b).show());
                out.push(vext_s8::<4>(a, b).show());
                out.push(vext_s8::<7>(a, b).show());
                out.push(vdup_lane_s8::<7>(a).show());
                out.push(vget_lane_s8::<0>(a) as u64);
                out.push(vset_lane_s8::<0>(77, a).show());
                out.push(vget_lane_s8::<7>(a) as u64);
                out.push(vset_lane_s8::<7>(77, a).show());
                out.push(vrev16_s8(a).show());
                out.push(vaddv_s8(a) as u64);
                out.push(vmaxv_s8(a) as u64);
                out.push(vminv_s8(a) as u64);
                out.push(vmovl_s8(a).show());
                out.push(vmull_s8(a, b).show());
                out.push(vaddl_s8(a, b).show());
                out.push(vaddw_s8(vmovl_s8(b), a).show());
                out.push(vshr_n_s8::<3>(a).show());
                out.push(vshl_n_s8::<5>(a).show());
                out.push(vsra_n_s8::<2>(a, b).show());
                let mask = vcgt_s8(a, b);
                out.push(vbsl_s8(mask, a, c).show());
                out.push(vdup_n_s8(x).show());
                out.push(vdup_n_s8(0 as _).show());
                live = pass_s8(vadd_s8(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_s8(live, b);
                let mut stored = [0u8; 24];
                vst1_s8(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("s8 {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_s8q(a: int8x16_t, n: u64, b: int8x16_t) -> int8x16_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_s8q(a: int8x16_t, b: int8x16_t) -> int8x16_t {
        unsafe { vaddq_s8(b, a) }
    }
    fn test_s8q() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdupq_n_s8(0 as _);
            for i in 0..12u64 {
                let a: int8x16_t = vld1q_s8(seed(i).as_ptr().cast());
                let b: int8x16_t = if i % 4 == 1 {
                    a
                } else {
                    vld1q_s8(seed(i + 100).as_ptr().cast())
                };
                let c: int8x16_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 16]>(seed_16(i + 200)));
                let x: i8 = vgetq_lane_s8::<15>(b);
                out.push(vaddq_s8(a, b).show());
                out.push(vsubq_s8(a, b).show());
                out.push(vandq_s8(a, b).show());
                out.push(vorrq_s8(a, b).show());
                out.push(veorq_s8(a, b).show());
                out.push(vceqq_s8(a, b).show());
                out.push(vcltq_s8(a, b).show());
                out.push(vcleq_s8(a, b).show());
                out.push(vcgtq_s8(a, b).show());
                out.push(vcgeq_s8(a, b).show());
                out.push(vqaddq_s8(a, b).show());
                out.push(vqsubq_s8(a, b).show());
                out.push(vbicq_s8(a, b).show());
                out.push(vornq_s8(a, b).show());
                out.push(vtstq_s8(a, b).show());
                out.push(vmulq_s8(a, b).show());
                out.push(vmaxq_s8(a, b).show());
                out.push(vminq_s8(a, b).show());
                out.push(vabdq_s8(a, b).show());
                out.push(vhaddq_s8(a, b).show());
                out.push(vrhaddq_s8(a, b).show());
                out.push(vmlaq_s8(a, b, c).show());
                out.push(vmlsq_s8(a, b, c).show());
                out.push(vshlq_s8(a, vdupq_n_s8(3)).show());
                out.push(vshlq_s8(a, vdupq_n_s8(-2)).show());
                out.push(vzip1q_s8(a, b).show());
                out.push(vzip2q_s8(a, b).show());
                out.push(vuzp1q_s8(a, b).show());
                out.push(vuzp2q_s8(a, b).show());
                out.push(vtrn1q_s8(a, b).show());
                out.push(vtrn2q_s8(a, b).show());
                out.push(vpaddq_s8(a, b).show());
                out.push(vnegq_s8(a).show());
                out.push(vabsq_s8(a).show());
                out.push(vcntq_s8(a).show());
                out.push(vmvnq_s8(a).show());
                out.push(vextq_s8::<1>(a, b).show());
                out.push(vextq_s8::<8>(a, b).show());
                out.push(vextq_s8::<15>(a, b).show());
                out.push(vdupq_laneq_s8::<15>(a).show());
                out.push(vgetq_lane_s8::<0>(a) as u64);
                out.push(vsetq_lane_s8::<0>(77, a).show());
                out.push(vgetq_lane_s8::<15>(a) as u64);
                out.push(vsetq_lane_s8::<15>(77, a).show());
                out.push(vrev16q_s8(a).show());
                out.push(vaddvq_s8(a) as u64);
                out.push(vmaxvq_s8(a) as u64);
                out.push(vminvq_s8(a) as u64);
                out.push(vshrq_n_s8::<3>(a).show());
                out.push(vshlq_n_s8::<5>(a).show());
                out.push(vsraq_n_s8::<2>(a, b).show());
                out.push(vget_low_s8(a).show());
                out.push(vget_high_s8(a).show());
                out.push(vcombine_s8(vget_high_s8(a), vget_low_s8(b)).show());
                let mask = vcgtq_s8(a, b);
                out.push(vbslq_s8(mask, a, c).show());
                out.push(vdupq_n_s8(x).show());
                out.push(vdupq_n_s8(0 as _).show());
                live = pass_s8q(vaddq_s8(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_s8q(live, b);
                let mut stored = [0u8; 24];
                vst1q_s8(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("s8q {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_s16(a: int16x4_t, n: u64, b: int16x4_t) -> int16x4_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_s16(a: int16x4_t, b: int16x4_t) -> int16x4_t {
        unsafe { vadd_s16(b, a) }
    }
    fn test_s16() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdup_n_s16(0 as _);
            for i in 0..12u64 {
                let a: int16x4_t = vld1_s16(seed(i).as_ptr().cast());
                let b: int16x4_t = if i % 4 == 1 {
                    a
                } else {
                    vld1_s16(seed(i + 100).as_ptr().cast())
                };
                let c: int16x4_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 8]>(seed_8(i + 200)));
                let x: i16 = vget_lane_s16::<3>(b);
                out.push(vadd_s16(a, b).show());
                out.push(vsub_s16(a, b).show());
                out.push(vand_s16(a, b).show());
                out.push(vorr_s16(a, b).show());
                out.push(veor_s16(a, b).show());
                out.push(vceq_s16(a, b).show());
                out.push(vclt_s16(a, b).show());
                out.push(vcle_s16(a, b).show());
                out.push(vcgt_s16(a, b).show());
                out.push(vcge_s16(a, b).show());
                out.push(vqadd_s16(a, b).show());
                out.push(vqsub_s16(a, b).show());
                out.push(vbic_s16(a, b).show());
                out.push(vorn_s16(a, b).show());
                out.push(vtst_s16(a, b).show());
                out.push(vmul_s16(a, b).show());
                out.push(vmax_s16(a, b).show());
                out.push(vmin_s16(a, b).show());
                out.push(vabd_s16(a, b).show());
                out.push(vhadd_s16(a, b).show());
                out.push(vrhadd_s16(a, b).show());
                out.push(vmla_s16(a, b, c).show());
                out.push(vmls_s16(a, b, c).show());
                out.push(vshl_s16(a, vdup_n_s16(3)).show());
                out.push(vshl_s16(a, vdup_n_s16(-2)).show());
                out.push(vzip1_s16(a, b).show());
                out.push(vzip2_s16(a, b).show());
                out.push(vuzp1_s16(a, b).show());
                out.push(vuzp2_s16(a, b).show());
                out.push(vtrn1_s16(a, b).show());
                out.push(vtrn2_s16(a, b).show());
                out.push(vpadd_s16(a, b).show());
                out.push(vneg_s16(a).show());
                out.push(vabs_s16(a).show());
                out.push(vmvn_s16(a).show());
                out.push(vext_s16::<1>(a, b).show());
                out.push(vext_s16::<2>(a, b).show());
                out.push(vext_s16::<3>(a, b).show());
                out.push(vdup_lane_s16::<3>(a).show());
                out.push(vget_lane_s16::<0>(a) as u64);
                out.push(vset_lane_s16::<0>(77, a).show());
                out.push(vget_lane_s16::<3>(a) as u64);
                out.push(vset_lane_s16::<3>(77, a).show());
                out.push(vrev32_s16(a).show());
                out.push(vaddv_s16(a) as u64);
                out.push(vmaxv_s16(a) as u64);
                out.push(vminv_s16(a) as u64);
                out.push(vmovl_s16(a).show());
                out.push(vmull_s16(a, b).show());
                out.push(vaddl_s16(a, b).show());
                out.push(vaddw_s16(vmovl_s16(b), a).show());
                out.push(vshr_n_s16::<3>(a).show());
                out.push(vshl_n_s16::<5>(a).show());
                out.push(vsra_n_s16::<2>(a, b).show());
                let mask = vcgt_s16(a, b);
                out.push(vbsl_s16(mask, a, c).show());
                out.push(vdup_n_s16(x).show());
                out.push(vdup_n_s16(0 as _).show());
                live = pass_s16(vadd_s16(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_s16(live, b);
                let mut stored = [0u8; 24];
                vst1_s16(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("s16 {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_s16q(a: int16x8_t, n: u64, b: int16x8_t) -> int16x8_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_s16q(a: int16x8_t, b: int16x8_t) -> int16x8_t {
        unsafe { vaddq_s16(b, a) }
    }
    fn test_s16q() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdupq_n_s16(0 as _);
            for i in 0..12u64 {
                let a: int16x8_t = vld1q_s16(seed(i).as_ptr().cast());
                let b: int16x8_t = if i % 4 == 1 {
                    a
                } else {
                    vld1q_s16(seed(i + 100).as_ptr().cast())
                };
                let c: int16x8_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 16]>(seed_16(i + 200)));
                let x: i16 = vgetq_lane_s16::<7>(b);
                out.push(vaddq_s16(a, b).show());
                out.push(vsubq_s16(a, b).show());
                out.push(vandq_s16(a, b).show());
                out.push(vorrq_s16(a, b).show());
                out.push(veorq_s16(a, b).show());
                out.push(vceqq_s16(a, b).show());
                out.push(vcltq_s16(a, b).show());
                out.push(vcleq_s16(a, b).show());
                out.push(vcgtq_s16(a, b).show());
                out.push(vcgeq_s16(a, b).show());
                out.push(vqaddq_s16(a, b).show());
                out.push(vqsubq_s16(a, b).show());
                out.push(vbicq_s16(a, b).show());
                out.push(vornq_s16(a, b).show());
                out.push(vtstq_s16(a, b).show());
                out.push(vmulq_s16(a, b).show());
                out.push(vmaxq_s16(a, b).show());
                out.push(vminq_s16(a, b).show());
                out.push(vabdq_s16(a, b).show());
                out.push(vhaddq_s16(a, b).show());
                out.push(vrhaddq_s16(a, b).show());
                out.push(vmlaq_s16(a, b, c).show());
                out.push(vmlsq_s16(a, b, c).show());
                out.push(vshlq_s16(a, vdupq_n_s16(3)).show());
                out.push(vshlq_s16(a, vdupq_n_s16(-2)).show());
                out.push(vzip1q_s16(a, b).show());
                out.push(vzip2q_s16(a, b).show());
                out.push(vuzp1q_s16(a, b).show());
                out.push(vuzp2q_s16(a, b).show());
                out.push(vtrn1q_s16(a, b).show());
                out.push(vtrn2q_s16(a, b).show());
                out.push(vpaddq_s16(a, b).show());
                out.push(vnegq_s16(a).show());
                out.push(vabsq_s16(a).show());
                out.push(vmvnq_s16(a).show());
                out.push(vextq_s16::<1>(a, b).show());
                out.push(vextq_s16::<4>(a, b).show());
                out.push(vextq_s16::<7>(a, b).show());
                out.push(vdupq_laneq_s16::<7>(a).show());
                out.push(vgetq_lane_s16::<0>(a) as u64);
                out.push(vsetq_lane_s16::<0>(77, a).show());
                out.push(vgetq_lane_s16::<7>(a) as u64);
                out.push(vsetq_lane_s16::<7>(77, a).show());
                out.push(vrev32q_s16(a).show());
                out.push(vaddvq_s16(a) as u64);
                out.push(vmaxvq_s16(a) as u64);
                out.push(vminvq_s16(a) as u64);
                out.push(vmovn_s16(a).show());
                out.push(vqmovn_s16(a).show());
                out.push(vshrn_n_s16::<3>(a).show());
                out.push(vmovn_high_s16(vmovn_s16(b), a).show());
                out.push(vshrq_n_s16::<3>(a).show());
                out.push(vshlq_n_s16::<5>(a).show());
                out.push(vsraq_n_s16::<2>(a, b).show());
                out.push(vget_low_s16(a).show());
                out.push(vget_high_s16(a).show());
                out.push(vcombine_s16(vget_high_s16(a), vget_low_s16(b)).show());
                let mask = vcgtq_s16(a, b);
                out.push(vbslq_s16(mask, a, c).show());
                out.push(vdupq_n_s16(x).show());
                out.push(vdupq_n_s16(0 as _).show());
                live = pass_s16q(vaddq_s16(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_s16q(live, b);
                let mut stored = [0u8; 24];
                vst1q_s16(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("s16q {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_s32(a: int32x2_t, n: u64, b: int32x2_t) -> int32x2_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_s32(a: int32x2_t, b: int32x2_t) -> int32x2_t {
        unsafe { vadd_s32(b, a) }
    }
    fn test_s32() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdup_n_s32(0 as _);
            for i in 0..12u64 {
                let a: int32x2_t = vld1_s32(seed(i).as_ptr().cast());
                let b: int32x2_t = if i % 4 == 1 {
                    a
                } else {
                    vld1_s32(seed(i + 100).as_ptr().cast())
                };
                let c: int32x2_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 8]>(seed_8(i + 200)));
                let x: i32 = vget_lane_s32::<1>(b);
                out.push(vadd_s32(a, b).show());
                out.push(vsub_s32(a, b).show());
                out.push(vand_s32(a, b).show());
                out.push(vorr_s32(a, b).show());
                out.push(veor_s32(a, b).show());
                out.push(vceq_s32(a, b).show());
                out.push(vclt_s32(a, b).show());
                out.push(vcle_s32(a, b).show());
                out.push(vcgt_s32(a, b).show());
                out.push(vcge_s32(a, b).show());
                out.push(vqadd_s32(a, b).show());
                out.push(vqsub_s32(a, b).show());
                out.push(vbic_s32(a, b).show());
                out.push(vorn_s32(a, b).show());
                out.push(vtst_s32(a, b).show());
                out.push(vmul_s32(a, b).show());
                out.push(vmax_s32(a, b).show());
                out.push(vmin_s32(a, b).show());
                out.push(vabd_s32(a, b).show());
                out.push(vhadd_s32(a, b).show());
                out.push(vrhadd_s32(a, b).show());
                out.push(vmla_s32(a, b, c).show());
                out.push(vmls_s32(a, b, c).show());
                out.push(vshl_s32(a, vdup_n_s32(3)).show());
                out.push(vshl_s32(a, vdup_n_s32(-2)).show());
                out.push(vzip1_s32(a, b).show());
                out.push(vzip2_s32(a, b).show());
                out.push(vuzp1_s32(a, b).show());
                out.push(vuzp2_s32(a, b).show());
                out.push(vtrn1_s32(a, b).show());
                out.push(vtrn2_s32(a, b).show());
                out.push(vpadd_s32(a, b).show());
                out.push(vneg_s32(a).show());
                out.push(vabs_s32(a).show());
                out.push(vmvn_s32(a).show());
                out.push(vext_s32::<1>(a, b).show());
                out.push(vdup_lane_s32::<1>(a).show());
                out.push(vget_lane_s32::<0>(a) as u64);
                out.push(vset_lane_s32::<0>(77, a).show());
                out.push(vget_lane_s32::<1>(a) as u64);
                out.push(vset_lane_s32::<1>(77, a).show());
                out.push(vaddv_s32(a) as u64);
                out.push(vmaxv_s32(a) as u64);
                out.push(vminv_s32(a) as u64);
                out.push(vmovl_s32(a).show());
                out.push(vmull_s32(a, b).show());
                out.push(vaddl_s32(a, b).show());
                out.push(vaddw_s32(vmovl_s32(b), a).show());
                out.push(vshr_n_s32::<3>(a).show());
                out.push(vshl_n_s32::<5>(a).show());
                out.push(vsra_n_s32::<2>(a, b).show());
                let mask = vcgt_s32(a, b);
                out.push(vbsl_s32(mask, a, c).show());
                out.push(vcvt_f32_s32(a).show());
                out.push(vdup_n_s32(x).show());
                out.push(vdup_n_s32(0 as _).show());
                live = pass_s32(vadd_s32(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_s32(live, b);
                let mut stored = [0u8; 24];
                vst1_s32(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("s32 {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_s32q(a: int32x4_t, n: u64, b: int32x4_t) -> int32x4_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_s32q(a: int32x4_t, b: int32x4_t) -> int32x4_t {
        unsafe { vaddq_s32(b, a) }
    }
    fn test_s32q() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdupq_n_s32(0 as _);
            for i in 0..12u64 {
                let a: int32x4_t = vld1q_s32(seed(i).as_ptr().cast());
                let b: int32x4_t = if i % 4 == 1 {
                    a
                } else {
                    vld1q_s32(seed(i + 100).as_ptr().cast())
                };
                let c: int32x4_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 16]>(seed_16(i + 200)));
                let x: i32 = vgetq_lane_s32::<3>(b);
                out.push(vaddq_s32(a, b).show());
                out.push(vsubq_s32(a, b).show());
                out.push(vandq_s32(a, b).show());
                out.push(vorrq_s32(a, b).show());
                out.push(veorq_s32(a, b).show());
                out.push(vceqq_s32(a, b).show());
                out.push(vcltq_s32(a, b).show());
                out.push(vcleq_s32(a, b).show());
                out.push(vcgtq_s32(a, b).show());
                out.push(vcgeq_s32(a, b).show());
                out.push(vqaddq_s32(a, b).show());
                out.push(vqsubq_s32(a, b).show());
                out.push(vbicq_s32(a, b).show());
                out.push(vornq_s32(a, b).show());
                out.push(vtstq_s32(a, b).show());
                out.push(vmulq_s32(a, b).show());
                out.push(vmaxq_s32(a, b).show());
                out.push(vminq_s32(a, b).show());
                out.push(vabdq_s32(a, b).show());
                out.push(vhaddq_s32(a, b).show());
                out.push(vrhaddq_s32(a, b).show());
                out.push(vmlaq_s32(a, b, c).show());
                out.push(vmlsq_s32(a, b, c).show());
                out.push(vshlq_s32(a, vdupq_n_s32(3)).show());
                out.push(vshlq_s32(a, vdupq_n_s32(-2)).show());
                out.push(vzip1q_s32(a, b).show());
                out.push(vzip2q_s32(a, b).show());
                out.push(vuzp1q_s32(a, b).show());
                out.push(vuzp2q_s32(a, b).show());
                out.push(vtrn1q_s32(a, b).show());
                out.push(vtrn2q_s32(a, b).show());
                out.push(vpaddq_s32(a, b).show());
                out.push(vnegq_s32(a).show());
                out.push(vabsq_s32(a).show());
                out.push(vmvnq_s32(a).show());
                out.push(vextq_s32::<1>(a, b).show());
                out.push(vextq_s32::<2>(a, b).show());
                out.push(vextq_s32::<3>(a, b).show());
                out.push(vdupq_laneq_s32::<3>(a).show());
                out.push(vgetq_lane_s32::<0>(a) as u64);
                out.push(vsetq_lane_s32::<0>(77, a).show());
                out.push(vgetq_lane_s32::<3>(a) as u64);
                out.push(vsetq_lane_s32::<3>(77, a).show());
                out.push(vaddvq_s32(a) as u64);
                out.push(vmaxvq_s32(a) as u64);
                out.push(vminvq_s32(a) as u64);
                out.push(vmovn_s32(a).show());
                out.push(vqmovn_s32(a).show());
                out.push(vshrn_n_s32::<3>(a).show());
                out.push(vmovn_high_s32(vmovn_s32(b), a).show());
                out.push(vshrq_n_s32::<3>(a).show());
                out.push(vshlq_n_s32::<5>(a).show());
                out.push(vsraq_n_s32::<2>(a, b).show());
                out.push(vget_low_s32(a).show());
                out.push(vget_high_s32(a).show());
                out.push(vcombine_s32(vget_high_s32(a), vget_low_s32(b)).show());
                let mask = vcgtq_s32(a, b);
                out.push(vbslq_s32(mask, a, c).show());
                out.push(vcvtq_f32_s32(a).show());
                out.push(vdupq_n_s32(x).show());
                out.push(vdupq_n_s32(0 as _).show());
                live = pass_s32q(vaddq_s32(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_s32q(live, b);
                let mut stored = [0u8; 24];
                vst1q_s32(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("s32q {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_s64(a: int64x1_t, n: u64, b: int64x1_t) -> int64x1_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_s64(a: int64x1_t, b: int64x1_t) -> int64x1_t {
        unsafe { vadd_s64(b, a) }
    }
    fn test_s64() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdup_n_s64(0 as _);
            for i in 0..12u64 {
                let a: int64x1_t = vld1_s64(seed(i).as_ptr().cast());
                let b: int64x1_t = if i % 4 == 1 {
                    a
                } else {
                    vld1_s64(seed(i + 100).as_ptr().cast())
                };
                let c: int64x1_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 8]>(seed_8(i + 200)));
                let x: i64 = vget_lane_s64::<0>(b);
                out.push(vadd_s64(a, b).show());
                out.push(vsub_s64(a, b).show());
                out.push(vand_s64(a, b).show());
                out.push(vorr_s64(a, b).show());
                out.push(veor_s64(a, b).show());
                out.push(vceq_s64(a, b).show());
                out.push(vclt_s64(a, b).show());
                out.push(vcle_s64(a, b).show());
                out.push(vcgt_s64(a, b).show());
                out.push(vcge_s64(a, b).show());
                out.push(vqadd_s64(a, b).show());
                out.push(vqsub_s64(a, b).show());
                out.push(vbic_s64(a, b).show());
                out.push(vorn_s64(a, b).show());
                out.push(vtst_s64(a, b).show());
                out.push(vshl_s64(a, vdup_n_s64(3)).show());
                out.push(vshl_s64(a, vdup_n_s64(-2)).show());
                out.push(vneg_s64(a).show());
                out.push(vabs_s64(a).show());
                out.push(vget_lane_s64::<0>(a) as u64);
                out.push(vset_lane_s64::<0>(77, a).show());
                out.push(vshr_n_s64::<3>(a).show());
                out.push(vshl_n_s64::<5>(a).show());
                out.push(vsra_n_s64::<2>(a, b).show());
                let mask = vcgt_s64(a, b);
                out.push(vbsl_s64(mask, a, c).show());
                out.push(vcvt_f64_s64(a).show());
                out.push(vdup_n_s64(x).show());
                out.push(vdup_n_s64(0 as _).show());
                live = pass_s64(vadd_s64(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_s64(live, b);
                let mut stored = [0u8; 24];
                vst1_s64(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("s64 {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_s64q(a: int64x2_t, n: u64, b: int64x2_t) -> int64x2_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_s64q(a: int64x2_t, b: int64x2_t) -> int64x2_t {
        unsafe { vaddq_s64(b, a) }
    }
    fn test_s64q() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdupq_n_s64(0 as _);
            for i in 0..12u64 {
                let a: int64x2_t = vld1q_s64(seed(i).as_ptr().cast());
                let b: int64x2_t = if i % 4 == 1 {
                    a
                } else {
                    vld1q_s64(seed(i + 100).as_ptr().cast())
                };
                let c: int64x2_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 16]>(seed_16(i + 200)));
                let x: i64 = vgetq_lane_s64::<1>(b);
                out.push(vaddq_s64(a, b).show());
                out.push(vsubq_s64(a, b).show());
                out.push(vandq_s64(a, b).show());
                out.push(vorrq_s64(a, b).show());
                out.push(veorq_s64(a, b).show());
                out.push(vceqq_s64(a, b).show());
                out.push(vcltq_s64(a, b).show());
                out.push(vcleq_s64(a, b).show());
                out.push(vcgtq_s64(a, b).show());
                out.push(vcgeq_s64(a, b).show());
                out.push(vqaddq_s64(a, b).show());
                out.push(vqsubq_s64(a, b).show());
                out.push(vbicq_s64(a, b).show());
                out.push(vornq_s64(a, b).show());
                out.push(vtstq_s64(a, b).show());
                out.push(vshlq_s64(a, vdupq_n_s64(3)).show());
                out.push(vshlq_s64(a, vdupq_n_s64(-2)).show());
                out.push(vzip1q_s64(a, b).show());
                out.push(vzip2q_s64(a, b).show());
                out.push(vuzp1q_s64(a, b).show());
                out.push(vuzp2q_s64(a, b).show());
                out.push(vtrn1q_s64(a, b).show());
                out.push(vtrn2q_s64(a, b).show());
                out.push(vpaddq_s64(a, b).show());
                out.push(vnegq_s64(a).show());
                out.push(vabsq_s64(a).show());
                out.push(vextq_s64::<1>(a, b).show());
                out.push(vdupq_laneq_s64::<1>(a).show());
                out.push(vgetq_lane_s64::<0>(a) as u64);
                out.push(vsetq_lane_s64::<0>(77, a).show());
                out.push(vgetq_lane_s64::<1>(a) as u64);
                out.push(vsetq_lane_s64::<1>(77, a).show());
                out.push(vaddvq_s64(a) as u64);
                out.push(vmovn_s64(a).show());
                out.push(vqmovn_s64(a).show());
                out.push(vshrn_n_s64::<3>(a).show());
                out.push(vmovn_high_s64(vmovn_s64(b), a).show());
                out.push(vshrq_n_s64::<3>(a).show());
                out.push(vshlq_n_s64::<5>(a).show());
                out.push(vsraq_n_s64::<2>(a, b).show());
                out.push(vget_low_s64(a).show());
                out.push(vget_high_s64(a).show());
                out.push(vcombine_s64(vget_high_s64(a), vget_low_s64(b)).show());
                let mask = vcgtq_s64(a, b);
                out.push(vbslq_s64(mask, a, c).show());
                out.push(vcvtq_f64_s64(a).show());
                out.push(vdupq_n_s64(x).show());
                out.push(vdupq_n_s64(0 as _).show());
                live = pass_s64q(vaddq_s64(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_s64q(live, b);
                let mut stored = [0u8; 24];
                vst1q_s64(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("s64q {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_u8(a: uint8x8_t, n: u64, b: uint8x8_t) -> uint8x8_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_u8(a: uint8x8_t, b: uint8x8_t) -> uint8x8_t {
        unsafe { vadd_u8(b, a) }
    }
    fn test_u8() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdup_n_u8(0 as _);
            for i in 0..12u64 {
                let a: uint8x8_t = vld1_u8(seed(i).as_ptr().cast());
                let b: uint8x8_t = if i % 4 == 1 {
                    a
                } else {
                    vld1_u8(seed(i + 100).as_ptr().cast())
                };
                let c: uint8x8_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 8]>(seed_8(i + 200)));
                let x: u8 = vget_lane_u8::<7>(b);
                out.push(vadd_u8(a, b).show());
                out.push(vsub_u8(a, b).show());
                out.push(vand_u8(a, b).show());
                out.push(vorr_u8(a, b).show());
                out.push(veor_u8(a, b).show());
                out.push(vceq_u8(a, b).show());
                out.push(vclt_u8(a, b).show());
                out.push(vcle_u8(a, b).show());
                out.push(vcgt_u8(a, b).show());
                out.push(vcge_u8(a, b).show());
                out.push(vqadd_u8(a, b).show());
                out.push(vqsub_u8(a, b).show());
                out.push(vbic_u8(a, b).show());
                out.push(vorn_u8(a, b).show());
                out.push(vtst_u8(a, b).show());
                out.push(vmul_u8(a, b).show());
                out.push(vmax_u8(a, b).show());
                out.push(vmin_u8(a, b).show());
                out.push(vabd_u8(a, b).show());
                out.push(vhadd_u8(a, b).show());
                out.push(vrhadd_u8(a, b).show());
                out.push(vmla_u8(a, b, c).show());
                out.push(vmls_u8(a, b, c).show());
                out.push(vshl_u8(a, vdup_n_s8(3)).show());
                out.push(vshl_u8(a, vdup_n_s8(-2)).show());
                out.push(vzip1_u8(a, b).show());
                out.push(vzip2_u8(a, b).show());
                out.push(vuzp1_u8(a, b).show());
                out.push(vuzp2_u8(a, b).show());
                out.push(vtrn1_u8(a, b).show());
                out.push(vtrn2_u8(a, b).show());
                out.push(vpadd_u8(a, b).show());
                out.push(vcnt_u8(a).show());
                out.push(vmvn_u8(a).show());
                out.push(vext_u8::<1>(a, b).show());
                out.push(vext_u8::<4>(a, b).show());
                out.push(vext_u8::<7>(a, b).show());
                out.push(vdup_lane_u8::<7>(a).show());
                out.push(vget_lane_u8::<0>(a) as u64);
                out.push(vset_lane_u8::<0>(77, a).show());
                out.push(vget_lane_u8::<7>(a) as u64);
                out.push(vset_lane_u8::<7>(77, a).show());
                out.push(vrev16_u8(a).show());
                out.push(vaddv_u8(a) as u64);
                out.push(vmaxv_u8(a) as u64);
                out.push(vminv_u8(a) as u64);
                out.push(vmovl_u8(a).show());
                out.push(vmull_u8(a, b).show());
                out.push(vaddl_u8(a, b).show());
                out.push(vaddw_u8(vmovl_u8(b), a).show());
                out.push(vshr_n_u8::<3>(a).show());
                out.push(vshl_n_u8::<5>(a).show());
                out.push(vsra_n_u8::<2>(a, b).show());
                let mask = vcgt_u8(a, b);
                out.push(vbsl_u8(mask, a, c).show());
                out.push(vdup_n_u8(x).show());
                out.push(vdup_n_u8(0 as _).show());
                live = pass_u8(vadd_u8(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_u8(live, b);
                let mut stored = [0u8; 24];
                vst1_u8(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("u8 {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_u8q(a: uint8x16_t, n: u64, b: uint8x16_t) -> uint8x16_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_u8q(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
        unsafe { vaddq_u8(b, a) }
    }
    fn test_u8q() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdupq_n_u8(0 as _);
            for i in 0..12u64 {
                let a: uint8x16_t = vld1q_u8(seed(i).as_ptr().cast());
                let b: uint8x16_t = if i % 4 == 1 {
                    a
                } else {
                    vld1q_u8(seed(i + 100).as_ptr().cast())
                };
                let c: uint8x16_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 16]>(seed_16(i + 200)));
                let x: u8 = vgetq_lane_u8::<15>(b);
                out.push(vaddq_u8(a, b).show());
                out.push(vsubq_u8(a, b).show());
                out.push(vandq_u8(a, b).show());
                out.push(vorrq_u8(a, b).show());
                out.push(veorq_u8(a, b).show());
                out.push(vceqq_u8(a, b).show());
                out.push(vcltq_u8(a, b).show());
                out.push(vcleq_u8(a, b).show());
                out.push(vcgtq_u8(a, b).show());
                out.push(vcgeq_u8(a, b).show());
                out.push(vqaddq_u8(a, b).show());
                out.push(vqsubq_u8(a, b).show());
                out.push(vbicq_u8(a, b).show());
                out.push(vornq_u8(a, b).show());
                out.push(vtstq_u8(a, b).show());
                out.push(vmulq_u8(a, b).show());
                out.push(vmaxq_u8(a, b).show());
                out.push(vminq_u8(a, b).show());
                out.push(vabdq_u8(a, b).show());
                out.push(vhaddq_u8(a, b).show());
                out.push(vrhaddq_u8(a, b).show());
                out.push(vmlaq_u8(a, b, c).show());
                out.push(vmlsq_u8(a, b, c).show());
                out.push(vshlq_u8(a, vdupq_n_s8(3)).show());
                out.push(vshlq_u8(a, vdupq_n_s8(-2)).show());
                out.push(vzip1q_u8(a, b).show());
                out.push(vzip2q_u8(a, b).show());
                out.push(vuzp1q_u8(a, b).show());
                out.push(vuzp2q_u8(a, b).show());
                out.push(vtrn1q_u8(a, b).show());
                out.push(vtrn2q_u8(a, b).show());
                out.push(vpaddq_u8(a, b).show());
                out.push(vcntq_u8(a).show());
                out.push(vmvnq_u8(a).show());
                out.push(vextq_u8::<1>(a, b).show());
                out.push(vextq_u8::<8>(a, b).show());
                out.push(vextq_u8::<15>(a, b).show());
                out.push(vdupq_laneq_u8::<15>(a).show());
                out.push(vgetq_lane_u8::<0>(a) as u64);
                out.push(vsetq_lane_u8::<0>(77, a).show());
                out.push(vgetq_lane_u8::<15>(a) as u64);
                out.push(vsetq_lane_u8::<15>(77, a).show());
                out.push(vrev16q_u8(a).show());
                out.push(vaddvq_u8(a) as u64);
                out.push(vmaxvq_u8(a) as u64);
                out.push(vminvq_u8(a) as u64);
                out.push(vshrq_n_u8::<3>(a).show());
                out.push(vshlq_n_u8::<5>(a).show());
                out.push(vsraq_n_u8::<2>(a, b).show());
                out.push(vget_low_u8(a).show());
                out.push(vget_high_u8(a).show());
                out.push(vcombine_u8(vget_high_u8(a), vget_low_u8(b)).show());
                let mask = vcgtq_u8(a, b);
                out.push(vbslq_u8(mask, a, c).show());
                out.push(vqtbl1q_u8(a, vandq_u8(b, vdupq_n_u8(31))).show());
                out.push(vpmaxq_u8(a, b).show());
                out.push(vpaddlq_u8(a).show());
                out.push(vld1q_dup_u8(&77).show());
                let four = vld1q_u8_x2([a, b].as_ptr().cast());
                out.push(vqtbl2q_u8(four, vandq_u8(c, vdupq_n_u8(63))).show());
                out.push(vdupq_n_u8(x).show());
                out.push(vdupq_n_u8(0 as _).show());
                live = pass_u8q(vaddq_u8(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_u8q(live, b);
                let mut stored = [0u8; 24];
                vst1q_u8(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("u8q {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_u16(a: uint16x4_t, n: u64, b: uint16x4_t) -> uint16x4_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_u16(a: uint16x4_t, b: uint16x4_t) -> uint16x4_t {
        unsafe { vadd_u16(b, a) }
    }
    fn test_u16() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdup_n_u16(0 as _);
            for i in 0..12u64 {
                let a: uint16x4_t = vld1_u16(seed(i).as_ptr().cast());
                let b: uint16x4_t = if i % 4 == 1 {
                    a
                } else {
                    vld1_u16(seed(i + 100).as_ptr().cast())
                };
                let c: uint16x4_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 8]>(seed_8(i + 200)));
                let x: u16 = vget_lane_u16::<3>(b);
                out.push(vadd_u16(a, b).show());
                out.push(vsub_u16(a, b).show());
                out.push(vand_u16(a, b).show());
                out.push(vorr_u16(a, b).show());
                out.push(veor_u16(a, b).show());
                out.push(vceq_u16(a, b).show());
                out.push(vclt_u16(a, b).show());
                out.push(vcle_u16(a, b).show());
                out.push(vcgt_u16(a, b).show());
                out.push(vcge_u16(a, b).show());
                out.push(vqadd_u16(a, b).show());
                out.push(vqsub_u16(a, b).show());
                out.push(vbic_u16(a, b).show());
                out.push(vorn_u16(a, b).show());
                out.push(vtst_u16(a, b).show());
                out.push(vmul_u16(a, b).show());
                out.push(vmax_u16(a, b).show());
                out.push(vmin_u16(a, b).show());
                out.push(vabd_u16(a, b).show());
                out.push(vhadd_u16(a, b).show());
                out.push(vrhadd_u16(a, b).show());
                out.push(vmla_u16(a, b, c).show());
                out.push(vmls_u16(a, b, c).show());
                out.push(vshl_u16(a, vdup_n_s16(3)).show());
                out.push(vshl_u16(a, vdup_n_s16(-2)).show());
                out.push(vzip1_u16(a, b).show());
                out.push(vzip2_u16(a, b).show());
                out.push(vuzp1_u16(a, b).show());
                out.push(vuzp2_u16(a, b).show());
                out.push(vtrn1_u16(a, b).show());
                out.push(vtrn2_u16(a, b).show());
                out.push(vpadd_u16(a, b).show());
                out.push(vmvn_u16(a).show());
                out.push(vext_u16::<1>(a, b).show());
                out.push(vext_u16::<2>(a, b).show());
                out.push(vext_u16::<3>(a, b).show());
                out.push(vdup_lane_u16::<3>(a).show());
                out.push(vget_lane_u16::<0>(a) as u64);
                out.push(vset_lane_u16::<0>(77, a).show());
                out.push(vget_lane_u16::<3>(a) as u64);
                out.push(vset_lane_u16::<3>(77, a).show());
                out.push(vrev32_u16(a).show());
                out.push(vaddv_u16(a) as u64);
                out.push(vmaxv_u16(a) as u64);
                out.push(vminv_u16(a) as u64);
                out.push(vmovl_u16(a).show());
                out.push(vmull_u16(a, b).show());
                out.push(vaddl_u16(a, b).show());
                out.push(vaddw_u16(vmovl_u16(b), a).show());
                out.push(vshr_n_u16::<3>(a).show());
                out.push(vshl_n_u16::<5>(a).show());
                out.push(vsra_n_u16::<2>(a, b).show());
                let mask = vcgt_u16(a, b);
                out.push(vbsl_u16(mask, a, c).show());
                out.push(vdup_n_u16(x).show());
                out.push(vdup_n_u16(0 as _).show());
                live = pass_u16(vadd_u16(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_u16(live, b);
                let mut stored = [0u8; 24];
                vst1_u16(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("u16 {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_u16q(a: uint16x8_t, n: u64, b: uint16x8_t) -> uint16x8_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_u16q(a: uint16x8_t, b: uint16x8_t) -> uint16x8_t {
        unsafe { vaddq_u16(b, a) }
    }
    fn test_u16q() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdupq_n_u16(0 as _);
            for i in 0..12u64 {
                let a: uint16x8_t = vld1q_u16(seed(i).as_ptr().cast());
                let b: uint16x8_t = if i % 4 == 1 {
                    a
                } else {
                    vld1q_u16(seed(i + 100).as_ptr().cast())
                };
                let c: uint16x8_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 16]>(seed_16(i + 200)));
                let x: u16 = vgetq_lane_u16::<7>(b);
                out.push(vaddq_u16(a, b).show());
                out.push(vsubq_u16(a, b).show());
                out.push(vandq_u16(a, b).show());
                out.push(vorrq_u16(a, b).show());
                out.push(veorq_u16(a, b).show());
                out.push(vceqq_u16(a, b).show());
                out.push(vcltq_u16(a, b).show());
                out.push(vcleq_u16(a, b).show());
                out.push(vcgtq_u16(a, b).show());
                out.push(vcgeq_u16(a, b).show());
                out.push(vqaddq_u16(a, b).show());
                out.push(vqsubq_u16(a, b).show());
                out.push(vbicq_u16(a, b).show());
                out.push(vornq_u16(a, b).show());
                out.push(vtstq_u16(a, b).show());
                out.push(vmulq_u16(a, b).show());
                out.push(vmaxq_u16(a, b).show());
                out.push(vminq_u16(a, b).show());
                out.push(vabdq_u16(a, b).show());
                out.push(vhaddq_u16(a, b).show());
                out.push(vrhaddq_u16(a, b).show());
                out.push(vmlaq_u16(a, b, c).show());
                out.push(vmlsq_u16(a, b, c).show());
                out.push(vshlq_u16(a, vdupq_n_s16(3)).show());
                out.push(vshlq_u16(a, vdupq_n_s16(-2)).show());
                out.push(vzip1q_u16(a, b).show());
                out.push(vzip2q_u16(a, b).show());
                out.push(vuzp1q_u16(a, b).show());
                out.push(vuzp2q_u16(a, b).show());
                out.push(vtrn1q_u16(a, b).show());
                out.push(vtrn2q_u16(a, b).show());
                out.push(vpaddq_u16(a, b).show());
                out.push(vmvnq_u16(a).show());
                out.push(vextq_u16::<1>(a, b).show());
                out.push(vextq_u16::<4>(a, b).show());
                out.push(vextq_u16::<7>(a, b).show());
                out.push(vdupq_laneq_u16::<7>(a).show());
                out.push(vgetq_lane_u16::<0>(a) as u64);
                out.push(vsetq_lane_u16::<0>(77, a).show());
                out.push(vgetq_lane_u16::<7>(a) as u64);
                out.push(vsetq_lane_u16::<7>(77, a).show());
                out.push(vrev32q_u16(a).show());
                out.push(vaddvq_u16(a) as u64);
                out.push(vmaxvq_u16(a) as u64);
                out.push(vminvq_u16(a) as u64);
                out.push(vmovn_u16(a).show());
                out.push(vqmovn_u16(a).show());
                out.push(vshrn_n_u16::<3>(a).show());
                out.push(vmovn_high_u16(vmovn_u16(b), a).show());
                out.push(vshrq_n_u16::<3>(a).show());
                out.push(vshlq_n_u16::<5>(a).show());
                out.push(vsraq_n_u16::<2>(a, b).show());
                out.push(vget_low_u16(a).show());
                out.push(vget_high_u16(a).show());
                out.push(vcombine_u16(vget_high_u16(a), vget_low_u16(b)).show());
                let mask = vcgtq_u16(a, b);
                out.push(vbslq_u16(mask, a, c).show());
                out.push(vdupq_n_u16(x).show());
                out.push(vdupq_n_u16(0 as _).show());
                live = pass_u16q(vaddq_u16(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_u16q(live, b);
                let mut stored = [0u8; 24];
                vst1q_u16(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("u16q {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_u32(a: uint32x2_t, n: u64, b: uint32x2_t) -> uint32x2_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_u32(a: uint32x2_t, b: uint32x2_t) -> uint32x2_t {
        unsafe { vadd_u32(b, a) }
    }
    fn test_u32() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdup_n_u32(0 as _);
            for i in 0..12u64 {
                let a: uint32x2_t = vld1_u32(seed(i).as_ptr().cast());
                let b: uint32x2_t = if i % 4 == 1 {
                    a
                } else {
                    vld1_u32(seed(i + 100).as_ptr().cast())
                };
                let c: uint32x2_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 8]>(seed_8(i + 200)));
                let x: u32 = vget_lane_u32::<1>(b);
                out.push(vadd_u32(a, b).show());
                out.push(vsub_u32(a, b).show());
                out.push(vand_u32(a, b).show());
                out.push(vorr_u32(a, b).show());
                out.push(veor_u32(a, b).show());
                out.push(vceq_u32(a, b).show());
                out.push(vclt_u32(a, b).show());
                out.push(vcle_u32(a, b).show());
                out.push(vcgt_u32(a, b).show());
                out.push(vcge_u32(a, b).show());
                out.push(vqadd_u32(a, b).show());
                out.push(vqsub_u32(a, b).show());
                out.push(vbic_u32(a, b).show());
                out.push(vorn_u32(a, b).show());
                out.push(vtst_u32(a, b).show());
                out.push(vmul_u32(a, b).show());
                out.push(vmax_u32(a, b).show());
                out.push(vmin_u32(a, b).show());
                out.push(vabd_u32(a, b).show());
                out.push(vhadd_u32(a, b).show());
                out.push(vrhadd_u32(a, b).show());
                out.push(vmla_u32(a, b, c).show());
                out.push(vmls_u32(a, b, c).show());
                out.push(vshl_u32(a, vdup_n_s32(3)).show());
                out.push(vshl_u32(a, vdup_n_s32(-2)).show());
                out.push(vzip1_u32(a, b).show());
                out.push(vzip2_u32(a, b).show());
                out.push(vuzp1_u32(a, b).show());
                out.push(vuzp2_u32(a, b).show());
                out.push(vtrn1_u32(a, b).show());
                out.push(vtrn2_u32(a, b).show());
                out.push(vpadd_u32(a, b).show());
                out.push(vmvn_u32(a).show());
                out.push(vext_u32::<1>(a, b).show());
                out.push(vdup_lane_u32::<1>(a).show());
                out.push(vget_lane_u32::<0>(a) as u64);
                out.push(vset_lane_u32::<0>(77, a).show());
                out.push(vget_lane_u32::<1>(a) as u64);
                out.push(vset_lane_u32::<1>(77, a).show());
                out.push(vaddv_u32(a) as u64);
                out.push(vmaxv_u32(a) as u64);
                out.push(vminv_u32(a) as u64);
                out.push(vmovl_u32(a).show());
                out.push(vmull_u32(a, b).show());
                out.push(vaddl_u32(a, b).show());
                out.push(vaddw_u32(vmovl_u32(b), a).show());
                out.push(vshr_n_u32::<3>(a).show());
                out.push(vshl_n_u32::<5>(a).show());
                out.push(vsra_n_u32::<2>(a, b).show());
                let mask = vcgt_u32(a, b);
                out.push(vbsl_u32(mask, a, c).show());
                out.push(vcvt_f32_u32(a).show());
                out.push(vdup_n_u32(x).show());
                out.push(vdup_n_u32(0 as _).show());
                live = pass_u32(vadd_u32(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_u32(live, b);
                let mut stored = [0u8; 24];
                vst1_u32(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("u32 {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_u32q(a: uint32x4_t, n: u64, b: uint32x4_t) -> uint32x4_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_u32q(a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
        unsafe { vaddq_u32(b, a) }
    }
    fn test_u32q() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdupq_n_u32(0 as _);
            for i in 0..12u64 {
                let a: uint32x4_t = vld1q_u32(seed(i).as_ptr().cast());
                let b: uint32x4_t = if i % 4 == 1 {
                    a
                } else {
                    vld1q_u32(seed(i + 100).as_ptr().cast())
                };
                let c: uint32x4_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 16]>(seed_16(i + 200)));
                let x: u32 = vgetq_lane_u32::<3>(b);
                out.push(vaddq_u32(a, b).show());
                out.push(vsubq_u32(a, b).show());
                out.push(vandq_u32(a, b).show());
                out.push(vorrq_u32(a, b).show());
                out.push(veorq_u32(a, b).show());
                out.push(vceqq_u32(a, b).show());
                out.push(vcltq_u32(a, b).show());
                out.push(vcleq_u32(a, b).show());
                out.push(vcgtq_u32(a, b).show());
                out.push(vcgeq_u32(a, b).show());
                out.push(vqaddq_u32(a, b).show());
                out.push(vqsubq_u32(a, b).show());
                out.push(vbicq_u32(a, b).show());
                out.push(vornq_u32(a, b).show());
                out.push(vtstq_u32(a, b).show());
                out.push(vmulq_u32(a, b).show());
                out.push(vmaxq_u32(a, b).show());
                out.push(vminq_u32(a, b).show());
                out.push(vabdq_u32(a, b).show());
                out.push(vhaddq_u32(a, b).show());
                out.push(vrhaddq_u32(a, b).show());
                out.push(vmlaq_u32(a, b, c).show());
                out.push(vmlsq_u32(a, b, c).show());
                out.push(vshlq_u32(a, vdupq_n_s32(3)).show());
                out.push(vshlq_u32(a, vdupq_n_s32(-2)).show());
                out.push(vzip1q_u32(a, b).show());
                out.push(vzip2q_u32(a, b).show());
                out.push(vuzp1q_u32(a, b).show());
                out.push(vuzp2q_u32(a, b).show());
                out.push(vtrn1q_u32(a, b).show());
                out.push(vtrn2q_u32(a, b).show());
                out.push(vpaddq_u32(a, b).show());
                out.push(vmvnq_u32(a).show());
                out.push(vextq_u32::<1>(a, b).show());
                out.push(vextq_u32::<2>(a, b).show());
                out.push(vextq_u32::<3>(a, b).show());
                out.push(vdupq_laneq_u32::<3>(a).show());
                out.push(vgetq_lane_u32::<0>(a) as u64);
                out.push(vsetq_lane_u32::<0>(77, a).show());
                out.push(vgetq_lane_u32::<3>(a) as u64);
                out.push(vsetq_lane_u32::<3>(77, a).show());
                out.push(vaddvq_u32(a) as u64);
                out.push(vmaxvq_u32(a) as u64);
                out.push(vminvq_u32(a) as u64);
                out.push(vmovn_u32(a).show());
                out.push(vqmovn_u32(a).show());
                out.push(vshrn_n_u32::<3>(a).show());
                out.push(vmovn_high_u32(vmovn_u32(b), a).show());
                out.push(vshrq_n_u32::<3>(a).show());
                out.push(vshlq_n_u32::<5>(a).show());
                out.push(vsraq_n_u32::<2>(a, b).show());
                out.push(vget_low_u32(a).show());
                out.push(vget_high_u32(a).show());
                out.push(vcombine_u32(vget_high_u32(a), vget_low_u32(b)).show());
                let mask = vcgtq_u32(a, b);
                out.push(vbslq_u32(mask, a, c).show());
                out.push(vcvtq_f32_u32(a).show());
                out.push(vdupq_n_u32(x).show());
                out.push(vdupq_n_u32(0 as _).show());
                live = pass_u32q(vaddq_u32(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_u32q(live, b);
                let mut stored = [0u8; 24];
                vst1q_u32(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("u32q {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_u64(a: uint64x1_t, n: u64, b: uint64x1_t) -> uint64x1_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_u64(a: uint64x1_t, b: uint64x1_t) -> uint64x1_t {
        unsafe { vadd_u64(b, a) }
    }
    fn test_u64() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdup_n_u64(0 as _);
            for i in 0..12u64 {
                let a: uint64x1_t = vld1_u64(seed(i).as_ptr().cast());
                let b: uint64x1_t = if i % 4 == 1 {
                    a
                } else {
                    vld1_u64(seed(i + 100).as_ptr().cast())
                };
                let c: uint64x1_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 8]>(seed_8(i + 200)));
                let x: u64 = vget_lane_u64::<0>(b);
                out.push(vadd_u64(a, b).show());
                out.push(vsub_u64(a, b).show());
                out.push(vand_u64(a, b).show());
                out.push(vorr_u64(a, b).show());
                out.push(veor_u64(a, b).show());
                out.push(vceq_u64(a, b).show());
                out.push(vclt_u64(a, b).show());
                out.push(vcle_u64(a, b).show());
                out.push(vcgt_u64(a, b).show());
                out.push(vcge_u64(a, b).show());
                out.push(vqadd_u64(a, b).show());
                out.push(vqsub_u64(a, b).show());
                out.push(vbic_u64(a, b).show());
                out.push(vorn_u64(a, b).show());
                out.push(vtst_u64(a, b).show());
                out.push(vshl_u64(a, vdup_n_s64(3)).show());
                out.push(vshl_u64(a, vdup_n_s64(-2)).show());
                out.push(vget_lane_u64::<0>(a) as u64);
                out.push(vset_lane_u64::<0>(77, a).show());
                out.push(vshr_n_u64::<3>(a).show());
                out.push(vshl_n_u64::<5>(a).show());
                out.push(vsra_n_u64::<2>(a, b).show());
                let mask = vcgt_u64(a, b);
                out.push(vbsl_u64(mask, a, c).show());
                out.push(vcvt_f64_u64(a).show());
                out.push(vdup_n_u64(x).show());
                out.push(vdup_n_u64(0 as _).show());
                live = pass_u64(vadd_u64(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_u64(live, b);
                let mut stored = [0u8; 24];
                vst1_u64(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("u64 {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_u64q(a: uint64x2_t, n: u64, b: uint64x2_t) -> uint64x2_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_u64q(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        unsafe { vaddq_u64(b, a) }
    }
    fn test_u64q() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdupq_n_u64(0 as _);
            for i in 0..12u64 {
                let a: uint64x2_t = vld1q_u64(seed(i).as_ptr().cast());
                let b: uint64x2_t = if i % 4 == 1 {
                    a
                } else {
                    vld1q_u64(seed(i + 100).as_ptr().cast())
                };
                let c: uint64x2_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 16]>(seed_16(i + 200)));
                let x: u64 = vgetq_lane_u64::<1>(b);
                out.push(vaddq_u64(a, b).show());
                out.push(vsubq_u64(a, b).show());
                out.push(vandq_u64(a, b).show());
                out.push(vorrq_u64(a, b).show());
                out.push(veorq_u64(a, b).show());
                out.push(vceqq_u64(a, b).show());
                out.push(vcltq_u64(a, b).show());
                out.push(vcleq_u64(a, b).show());
                out.push(vcgtq_u64(a, b).show());
                out.push(vcgeq_u64(a, b).show());
                out.push(vqaddq_u64(a, b).show());
                out.push(vqsubq_u64(a, b).show());
                out.push(vbicq_u64(a, b).show());
                out.push(vornq_u64(a, b).show());
                out.push(vtstq_u64(a, b).show());
                out.push(vshlq_u64(a, vdupq_n_s64(3)).show());
                out.push(vshlq_u64(a, vdupq_n_s64(-2)).show());
                out.push(vzip1q_u64(a, b).show());
                out.push(vzip2q_u64(a, b).show());
                out.push(vuzp1q_u64(a, b).show());
                out.push(vuzp2q_u64(a, b).show());
                out.push(vtrn1q_u64(a, b).show());
                out.push(vtrn2q_u64(a, b).show());
                out.push(vpaddq_u64(a, b).show());
                out.push(vextq_u64::<1>(a, b).show());
                out.push(vdupq_laneq_u64::<1>(a).show());
                out.push(vgetq_lane_u64::<0>(a) as u64);
                out.push(vsetq_lane_u64::<0>(77, a).show());
                out.push(vgetq_lane_u64::<1>(a) as u64);
                out.push(vsetq_lane_u64::<1>(77, a).show());
                out.push(vaddvq_u64(a) as u64);
                out.push(vmovn_u64(a).show());
                out.push(vqmovn_u64(a).show());
                out.push(vshrn_n_u64::<3>(a).show());
                out.push(vmovn_high_u64(vmovn_u64(b), a).show());
                out.push(vshrq_n_u64::<3>(a).show());
                out.push(vshlq_n_u64::<5>(a).show());
                out.push(vsraq_n_u64::<2>(a, b).show());
                out.push(vget_low_u64(a).show());
                out.push(vget_high_u64(a).show());
                out.push(vcombine_u64(vget_high_u64(a), vget_low_u64(b)).show());
                let mask = vcgtq_u64(a, b);
                out.push(vbslq_u64(mask, a, c).show());
                out.push(vcvtq_f64_u64(a).show());
                out.push(vdupq_n_u64(x).show());
                out.push(vdupq_n_u64(0 as _).show());
                live = pass_u64q(vaddq_u64(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_u64q(live, b);
                let mut stored = [0u8; 24];
                vst1q_u64(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("u64q {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_f32(a: float32x2_t, n: u64, b: float32x2_t) -> float32x2_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_f32(a: float32x2_t, b: float32x2_t) -> float32x2_t {
        unsafe { vadd_f32(b, a) }
    }
    fn test_f32() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdup_n_f32(0 as _);
            for i in 0..12u64 {
                let a: float32x2_t = vld1_f32(seed(i).as_ptr().cast());
                let b: float32x2_t = if i % 4 == 1 {
                    a
                } else {
                    vld1_f32(seed(i + 100).as_ptr().cast())
                };
                let c: float32x2_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 8]>(seed_8(i + 200)));
                let x: f32 = vget_lane_f32::<1>(b);
                out.push(vadd_f32(a, b).show());
                out.push(vsub_f32(a, b).show());
                out.push(vmul_f32(a, b).show());
                out.push(vceq_f32(a, b).show());
                out.push(vclt_f32(a, b).show());
                out.push(vcle_f32(a, b).show());
                out.push(vcgt_f32(a, b).show());
                out.push(vcge_f32(a, b).show());
                out.push(vdiv_f32(a, b).show());
                out.push(vzip1_f32(a, b).show());
                out.push(vzip2_f32(a, b).show());
                out.push(vuzp1_f32(a, b).show());
                out.push(vuzp2_f32(a, b).show());
                out.push(vtrn1_f32(a, b).show());
                out.push(vtrn2_f32(a, b).show());
                out.push(vzip1_f32(a, b).show());
                out.push(vneg_f32(a).show());
                out.push(vabs_f32(a).show());
                out.push(vext_f32::<1>(a, b).show());
                out.push(vdup_lane_f32::<1>(a).show());
                out.push(vget_lane_f32::<0>(a).to_bits() as u64);
                out.push(vset_lane_f32::<0>(1.5, a).show());
                out.push(vget_lane_f32::<1>(a).to_bits() as u64);
                out.push(vset_lane_f32::<1>(1.5, a).show());
                let mask = vcgt_f32(a, b);
                out.push(vbsl_f32(mask, a, c).show());
                out.push(vcvt_s32_f32(a).show());
                out.push(vcvt_u32_f32(a).show());
                out.push(vfma_f32(a, b, c).show());
                out.push(vsqrt_f32(vabs_f32(a)).show());
                out.push(vdup_n_f32(x).show());
                out.push(vdup_n_f32(0 as _).show());
                live = pass_f32(vadd_f32(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_f32(live, b);
                let mut stored = [0u8; 24];
                vst1_f32(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("f32 {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_f32q(a: float32x4_t, n: u64, b: float32x4_t) -> float32x4_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_f32q(a: float32x4_t, b: float32x4_t) -> float32x4_t {
        unsafe { vaddq_f32(b, a) }
    }
    fn test_f32q() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdupq_n_f32(0 as _);
            for i in 0..12u64 {
                let a: float32x4_t = vld1q_f32(seed(i).as_ptr().cast());
                let b: float32x4_t = if i % 4 == 1 {
                    a
                } else {
                    vld1q_f32(seed(i + 100).as_ptr().cast())
                };
                let c: float32x4_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 16]>(seed_16(i + 200)));
                let x: f32 = vgetq_lane_f32::<3>(b);
                out.push(vaddq_f32(a, b).show());
                out.push(vsubq_f32(a, b).show());
                out.push(vmulq_f32(a, b).show());
                out.push(vceqq_f32(a, b).show());
                out.push(vcltq_f32(a, b).show());
                out.push(vcleq_f32(a, b).show());
                out.push(vcgtq_f32(a, b).show());
                out.push(vcgeq_f32(a, b).show());
                out.push(vdivq_f32(a, b).show());
                out.push(vzip1q_f32(a, b).show());
                out.push(vzip2q_f32(a, b).show());
                out.push(vuzp1q_f32(a, b).show());
                out.push(vuzp2q_f32(a, b).show());
                out.push(vtrn1q_f32(a, b).show());
                out.push(vtrn2q_f32(a, b).show());
                out.push(vzip1q_f32(a, b).show());
                out.push(vnegq_f32(a).show());
                out.push(vabsq_f32(a).show());
                out.push(vextq_f32::<1>(a, b).show());
                out.push(vextq_f32::<2>(a, b).show());
                out.push(vextq_f32::<3>(a, b).show());
                out.push(vdupq_laneq_f32::<3>(a).show());
                out.push(vgetq_lane_f32::<0>(a).to_bits() as u64);
                out.push(vsetq_lane_f32::<0>(1.5, a).show());
                out.push(vgetq_lane_f32::<3>(a).to_bits() as u64);
                out.push(vsetq_lane_f32::<3>(1.5, a).show());
                out.push(vget_low_f32(a).show());
                out.push(vget_high_f32(a).show());
                out.push(vcombine_f32(vget_high_f32(a), vget_low_f32(b)).show());
                let mask = vcgtq_f32(a, b);
                out.push(vbslq_f32(mask, a, c).show());
                out.push(vcvtq_s32_f32(a).show());
                out.push(vcvtq_u32_f32(a).show());
                out.push(vfmaq_f32(a, b, c).show());
                out.push(vsqrtq_f32(vabsq_f32(a)).show());
                out.push(vdupq_n_f32(x).show());
                out.push(vdupq_n_f32(0 as _).show());
                live = pass_f32q(vaddq_f32(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_f32q(live, b);
                let mut stored = [0u8; 24];
                vst1q_f32(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("f32q {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_f64(a: float64x1_t, n: u64, b: float64x1_t) -> float64x1_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_f64(a: float64x1_t, b: float64x1_t) -> float64x1_t {
        unsafe { vadd_f64(b, a) }
    }
    fn test_f64() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdup_n_f64(0 as _);
            for i in 0..12u64 {
                let a: float64x1_t = vld1_f64(seed(i).as_ptr().cast());
                let b: float64x1_t = if i % 4 == 1 {
                    a
                } else {
                    vld1_f64(seed(i + 100).as_ptr().cast())
                };
                let c: float64x1_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 8]>(seed_8(i + 200)));
                let x: f64 = vget_lane_f64::<0>(b);
                out.push(vadd_f64(a, b).show());
                out.push(vsub_f64(a, b).show());
                out.push(vmul_f64(a, b).show());
                out.push(vceq_f64(a, b).show());
                out.push(vclt_f64(a, b).show());
                out.push(vcle_f64(a, b).show());
                out.push(vcgt_f64(a, b).show());
                out.push(vcge_f64(a, b).show());
                out.push(vdiv_f64(a, b).show());
                out.push(vneg_f64(a).show());
                out.push(vabs_f64(a).show());
                out.push(vget_lane_f64::<0>(a).to_bits() as u64);
                out.push(vset_lane_f64::<0>(1.5, a).show());
                let mask = vcgt_f64(a, b);
                out.push(vbsl_f64(mask, a, c).show());
                out.push(vcvt_s64_f64(a).show());
                out.push(vcvt_u64_f64(a).show());
                out.push(vfma_f64(a, b, c).show());
                out.push(vsqrt_f64(vabs_f64(a)).show());
                out.push(vdup_n_f64(x).show());
                out.push(vdup_n_f64(0 as _).show());
                live = pass_f64(vadd_f64(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_f64(live, b);
                let mut stored = [0u8; 24];
                vst1_f64(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("f64 {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    #[inline(never)]
    fn pass_f64q(a: float64x2_t, n: u64, b: float64x2_t) -> float64x2_t {
        black_box(n);
        if n & 1 == 0 {
            a
        } else {
            b
        }
    }
    #[inline(never)]
    extern "C" fn c_f64q(a: float64x2_t, b: float64x2_t) -> float64x2_t {
        unsafe { vaddq_f64(b, a) }
    }
    fn test_f64q() {
        unsafe {
            let mut out = Vec::new();
            let mut live = vdupq_n_f64(0 as _);
            for i in 0..12u64 {
                let a: float64x2_t = vld1q_f64(seed(i).as_ptr().cast());
                let b: float64x2_t = if i % 4 == 1 {
                    a
                } else {
                    vld1q_f64(seed(i + 100).as_ptr().cast())
                };
                let c: float64x2_t =
                    std::mem::transmute(std::mem::transmute::<_, [u8; 16]>(seed_16(i + 200)));
                let x: f64 = vgetq_lane_f64::<1>(b);
                out.push(vaddq_f64(a, b).show());
                out.push(vsubq_f64(a, b).show());
                out.push(vmulq_f64(a, b).show());
                out.push(vceqq_f64(a, b).show());
                out.push(vcltq_f64(a, b).show());
                out.push(vcleq_f64(a, b).show());
                out.push(vcgtq_f64(a, b).show());
                out.push(vcgeq_f64(a, b).show());
                out.push(vdivq_f64(a, b).show());
                out.push(vzip1q_f64(a, b).show());
                out.push(vzip2q_f64(a, b).show());
                out.push(vuzp1q_f64(a, b).show());
                out.push(vuzp2q_f64(a, b).show());
                out.push(vtrn1q_f64(a, b).show());
                out.push(vtrn2q_f64(a, b).show());
                out.push(vzip1q_f64(a, b).show());
                out.push(vnegq_f64(a).show());
                out.push(vabsq_f64(a).show());
                out.push(vextq_f64::<1>(a, b).show());
                out.push(vdupq_laneq_f64::<1>(a).show());
                out.push(vgetq_lane_f64::<0>(a).to_bits() as u64);
                out.push(vsetq_lane_f64::<0>(1.5, a).show());
                out.push(vgetq_lane_f64::<1>(a).to_bits() as u64);
                out.push(vsetq_lane_f64::<1>(1.5, a).show());
                out.push(vget_low_f64(a).show());
                out.push(vget_high_f64(a).show());
                out.push(vcombine_f64(vget_high_f64(a), vget_low_f64(b)).show());
                let mask = vcgtq_f64(a, b);
                out.push(vbslq_f64(mask, a, c).show());
                out.push(vcvtq_s64_f64(a).show());
                out.push(vcvtq_u64_f64(a).show());
                out.push(vfmaq_f64(a, b, c).show());
                out.push(vsqrtq_f64(vabsq_f64(a)).show());
                out.push(vdupq_n_f64(x).show());
                out.push(vdupq_n_f64(0 as _).show());
                live = pass_f64q(vaddq_f64(live, a), i, c);
                let held = Some((live, i as u32));
                out.push(held.map_or(0, |(v, n)| v.show() ^ n as u64));
                let mut array = [a, b, c];
                array[(i % 3) as usize] = live;
                let [p, r, t] = array;
                out.push(p.show() ^ r.show().rotate_left(3) ^ t.show().rotate_left(7));
                live = c_f64q(live, b);
                let mut stored = [0u8; 24];
                vst1q_f64(stored.as_mut_ptr().add((i % 8) as usize).cast(), live);
                out.push(mix(&stored));
            }
            let words: Vec<u8> = out.iter().flat_map(|word| word.to_le_bytes()).collect();
            println!("f64q {:016x} {}", mix(&words), out.len());
            if std::env::args().len() > 1 {
                println!("{out:x?}")
            }
        }
    }
    fn seed_8(i: u64) -> [u8; 8] {
        seed(i)[..8].try_into().unwrap()
    }
    fn seed_16(i: u64) -> [u8; 16] {
        seed(i)
    }
    pub fn main() {
        test_s8();
        test_s8q();
        test_s16();
        test_s16q();
        test_s32();
        test_s32q();
        test_s64();
        test_s64q();
        test_u8();
        test_u8q();
        test_u16();
        test_u16q();
        test_u32();
        test_u32q();
        test_u64();
        test_u64q();
        test_f32();
        test_f32q();
        test_f64();
        test_f64q();
    }
}
