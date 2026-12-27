//! What NEON instructions do with whole vectors, in every shape of them.
use std::arch::aarch64::*;
use std::hint::black_box as bb;
macro_rules! show {
    ($n:expr, $v:expr, $t:ty) => {{
        let v: $t = unsafe { std::mem::transmute($v) };
        println!("{} {:?}", $n, v);
    }};
}
macro_rules! all { ($($suffix:ident, $vec:ident, $array:ty, $a:expr, $b:expr);* $(;)?) => { $( {
    let a: $array = bb($a); let b: $array = bb($b);
    let (a, b): ($vec, $vec) = unsafe { (std::mem::transmute(a), std::mem::transmute(b)) };
    ops!($suffix, a, b, $array);
} )* } }
macro_rules! ops {
    ($s:ident, $a:ident, $b:ident, $t:ty) => {
        $s!($a, $b, $t)
    };
}
macro_rules! gen { ($($name:ident: $($op:ident)*);* $(;)?) => { $( macro_rules! $name { ($x:ident, $y:ident, $t:ty) => { unsafe { $( show!(stringify!($op), $op($x, $y), [u8; std::mem::size_of::<$t>()]); )* } } } )* } }
gen! {
 u8q: vaddq_u8 vsubq_u8 vmulq_u8 vandq_u8 vorrq_u8 veorq_u8 vceqq_u8 vcgtq_u8 vcgeq_u8 vcltq_u8 vcleq_u8 vqaddq_u8 vqsubq_u8;
 s8q: vaddq_s8 vsubq_s8 vcgtq_s8 vcgeq_s8 vcltq_s8 vcleq_s8 vqaddq_s8 vqsubq_s8;
 u16q: vaddq_u16 vsubq_u16 vmulq_u16 vceqq_u16 vcgtq_u16 vcleq_u16 vqaddq_u16;
 s32q: vaddq_s32 vsubq_s32 vmulq_s32 vceqq_s32 vcgtq_s32 vcltq_s32 vqsubq_s32;
 u64q: vaddq_u64 vsubq_u64 vceqq_u64 vcgtq_u64 vcgeq_u64 vandq_u64;
 s64q: vcltq_s64 vcgeq_s64 vqaddq_s64;
 f32q: vaddq_f32 vsubq_f32 vmulq_f32;
 f64q: vaddq_f64 vsubq_f64 vmulq_f64;
 u8d: vadd_u8 vsub_u8 vmul_u8 vand_u8 vcgt_u8 vclt_u8 vqadd_u8;
 s16d: vadd_s16 vcgt_s16 vcle_s16 vqsub_s16;
 u32d: vadd_u32 vmul_u32 vclt_u32;
 u64d: vadd_u64 vceq_u64 vcgt_u64;
 f32d: vadd_f32 vmul_f32;
}
fn main() {
    let x: [u8; 16] = [
        0, 1, 2, 127, 128, 129, 200, 255, 250, 60, 61, 62, 3, 4, 5, 250,
    ];
    let y: [u8; 16] = [
        0, 2, 1, 128, 127, 129, 100, 255, 10, 61, 60, 62, 250, 4, 200, 6,
    ];
    let w = |a: [u8; 16]| -> [u16; 8] { unsafe { std::mem::transmute(a) } };
    let d = |a: [u8; 16]| -> [i32; 4] { unsafe { std::mem::transmute(a) } };
    let q = |a: [u8; 16]| -> [u64; 2] { unsafe { std::mem::transmute(a) } };
    let h = |a: [u8; 16]| -> [u8; 8] { a[1..9].try_into().unwrap() };
    all! { u8q, uint8x16_t, [u8; 16], x, y; s8q, int8x16_t, [u8; 16], x, y; u16q, uint16x8_t, [u16; 8], w(x), w(y);
    s32q, int32x4_t, [i32; 4], d(x), d(y); u64q, uint64x2_t, [u64; 2], q(x), q(y); s64q, int64x2_t, [u64; 2], q(x), q(y);
    f32q, float32x4_t, [f32; 4], [1.5, -2.0, 1e30, 0.1], [3.25, 0.5, 1e10, 0.2]; f64q, float64x2_t, [f64; 2], [1.5, 0.1], [2.5, 0.2];
    u8d, uint8x8_t, [u8; 8], h(x), h(y); s16d, int16x4_t, [u8; 8], h(x), h(y); u32d, uint32x2_t, [u8; 8], h(x), h(y); u64d, uint64x1_t, [u8; 8], h(x), h(y);
    f32d, float32x2_t, [f32; 2], [1.5, 0.1], [2.5, 0.2] }
    unsafe {
        let v = vld1q_u8(bb(&x).as_ptr());
        let s = vreinterpretq_s8_u8(v);
        let i = vreinterpretq_s32_u8(v);
        let k = vreinterpretq_u16_u8(v);
        println!(
            "{} {} {} {}",
            vmaxvq_u8(v),
            vminvq_u8(v),
            vmaxvq_s8(s),
            vminvq_s8(s)
        );
        println!(
            "{} {} {} {}",
            vmaxvq_s32(i),
            vminvq_s32(i),
            vmaxvq_u16(k),
            vminvq_u16(k)
        );
        println!("{} {}", vmaxv_u8(vget_low_u8(v)), vminv_s8(vget_low_s8(s)));
        show!("dup8", vdupq_n_u8(bb(200)), [u8; 16]);
        show!("dup8h", vdup_n_u8(bb(7)), [u8; 8]);
        show!("dup16", vdupq_n_s16(bb(-300)), [i16; 8]);
        show!("dup32", vdupq_n_u32(bb(0x12345678)), [u32; 4]);
        show!("dup64", vdupq_n_u64(bb(u64::MAX - 5)), [u64; 2]);
        show!("dupf", vdupq_n_f32(bb(1.25)), [f32; 4]);
        show!("dupd", vdupq_n_f64(bb(0.1)), [f64; 2]);
    }
}
