#![feature(core_intrinsics, repr_simd, intrinsics, portable_simd, funnel_shifts, float_algebraic, float_minimum_maximum)]
#![allow(internal_features, dead_code)]
use std::intrinsics::simd::*;
#[repr(simd)] #[derive(Copy, Clone)] struct F4([f32; 4]);
#[repr(simd)] #[derive(Copy, Clone)] struct I4([i32; 4]);
#[repr(simd)] #[derive(Copy, Clone)] struct U4([u32; 4]);
#[repr(simd)] #[derive(Copy, Clone)] struct B16([u8; 16]);
#[repr(simd)] #[derive(Copy, Clone)] struct D2([f64; 2]);
#[repr(simd)] #[derive(Copy, Clone)] struct L2([i64; 2]);
#[repr(simd)] #[derive(Copy, Clone)] struct P4<T>([*const T; 4]);
fn f(x: F4) -> [f32; 4] { unsafe { std::mem::transmute(x) } }
fn i(x: I4) -> [i32; 4] { unsafe { std::mem::transmute(x) } }
fn u(x: U4) -> [u32; 4] { unsafe { std::mem::transmute(x) } }
fn b(x: B16) -> [u8; 16] { unsafe { std::mem::transmute(x) } }
fn d(x: D2) -> [f64; 2] { unsafe { std::mem::transmute(x) } }
fn main() { unsafe {
    let a = F4([1.5, -2.5, 3.25, 0.0]); let c = F4([2.0, 0.5, -1.0, 4.0]);
    println!("{:?} {:?} {:?}", f(simd_div(a, c)), f(simd_rem(a, c)), f(simd_neg(a)));
    println!("{:?} {:?} {:?} {:?}", f(simd_fabs(a)), f(simd_ceil(a)), f(simd_floor(a)), f(simd_trunc(a)));
    println!("{:?} {:?} {:?}", f(simd_round(a)), f(simd_round_ties_even(a)), f(simd_fsqrt(simd_fabs(a))));
    println!("{:?} {:?}", f(simd_fma(a, c, a)), f(simd_relaxed_fma(a, c, c)));
    println!("{:?} {:?}", f(simd_maximum_number_nsz(a, c)), f(simd_minimum_number_nsz(a, c)));
    println!("{:?}", d(simd_fexp2(D2([3.0, 0.5]))));
    let x = I4([1, -2, i32::MAX, i32::MIN]); let y = I4([3, 5, -7, 2]);
    println!("{:?} {:?} {:?}", i(simd_div(x, y)), i(simd_rem(x, y)), i(simd_neg(y)));
    println!("{:?} {:?} {:?} {:?} {:?}", i(simd_bswap(x)), i(simd_bitreverse(x)), i(simd_ctlz(x)), i(simd_cttz(x)), i(simd_ctpop(x)));
    let fi: I4 = simd_as(F4([1e20, f32::NAN, -3.7, 9.0])); let fu: U4 = simd_as(F4([1e20, -5.0, 3.7, 9.0]));
    println!("{:?} {:?}", i(fi), u(fu));
    let m = I4([-1, 0, -1, 0]);
    println!("{:?} {:?}", f(simd_select(m, a, c)), f(simd_select_bitmask(0b0110u8, a, c)));
    let s: f32 = simd_reduce_add_ordered(a, 10.0f32); let p: f32 = simd_reduce_mul_ordered(a, 2.0f32);
    let q: i32 = simd_reduce_add_unordered(y); let r: i32 = simd_reduce_xor(x); let o: i32 = simd_reduce_or(y); let n: i32 = simd_reduce_and(y); let w: i32 = simd_reduce_mul_unordered(y);
    println!("{s} {p} {q} {r} {o} {n} {w}");
    let mut data = [10i32, 20, 30, 40, 50];
    let ptrs = P4([&data[4], &data[0], &data[2], &data[1]]);
    println!("{:?}", i(simd_gather(y, ptrs, m)));
    let mptrs: P4<i32> = simd_arith_offset(ptrs, L4([0, 1, -1, 2]));
    println!("{:?}", i(simd_gather(y, mptrs, I4([0, -1, -1, -1]))));
    let base = data.as_mut_ptr();
    #[repr(simd)] #[derive(Copy, Clone)] struct M4([*mut i32; 4]); #[repr(simd)] #[derive(Copy, Clone)] struct L4([isize; 4]);
    simd_scatter(x, M4([base, base.add(1), base.add(2), base.add(3)]), m);
    println!("{data:?}");
    println!("{:?} {:?}", u(simd_funnel_shl(U4([1, 2, 3, 4]), U4([!0, 0, 5 << 28, 7]), U4([0, 4, 8, 31]))), u(simd_funnel_shr(U4([1, 2, 3, 4]), U4([!0, 0, 5 << 28, 7]), U4([0, 4, 8, 31]))));
    println!("{:?}", b(simd_bitreverse(B16([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]))));
    println!("{} {} {}", 3.7f64.to_int_unchecked::<i32>(), (-3.7f32).to_int_unchecked::<i64>(), 250.9f32.to_int_unchecked::<u8>());
    println!("{} {} {}", std::intrinsics::fadd_fast(1.5, 2.0), 5.5f64.algebraic_rem(2.0), 3f32.algebraic_div(2.0));
    println!("{} {} {:?}", 1f32.maximum(f32::NAN), (-0.0f64).minimum(0.0), 1u8.funnel_shl(128, 1));
    let mut v = [0u8; 4]; std::intrinsics::volatile_set_memory(v.as_mut_ptr(), 7, 3); println!("{v:?}");
    let w = std::intrinsics::unaligned_volatile_load(v.as_ptr().add(1) as *const u16); println!("{w}");
    println!("{:?} {:?}", 2, d(D2([1.0, 2.0])));
} }
