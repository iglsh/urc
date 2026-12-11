#![feature(core_intrinsics, sized_type_properties, ptr_alignment_type)]
#![allow(internal_features)]
unsafe extern "C" {
    fn puts(s: *const core::ffi::c_char) -> i32;
}
fn main() {
    assert!(f32::MIN_POSITIVE.to_bits() == 0x0080_0000);
    assert!(f64::MIN_POSITIVE.to_bits() == 0x0010_0000_0000_0000);
    assert!(u64::MAX.carrying_mul_add(u64::MAX, u64::MAX, u64::MAX) == (u64::MAX, u64::MAX));
    assert!(u8::MAX.carrying_mul_add(u8::MAX, u8::MAX, u8::MAX) == (u8::MAX, u8::MAX));
    assert!(u16::MAX.carrying_mul_add(u16::MAX, u16::MAX, u16::MAX) == (u16::MAX, u16::MAX));
    assert!(u32::MAX.carrying_mul_add(u32::MAX, u32::MAX, u32::MAX) == (u32::MAX, u32::MAX));
    assert!(1_000_000_000u64.carrying_mul_add(10, 10, 10) == (10_000_000_020, 0));
    assert!(u64::MAX.carrying_mul_add(1, 1, 0) == (0, 1));
    assert!(u8::BITS == 8 && i16::BITS == 16 && u32::BITS == 32 && i64::BITS == 64);
    #[repr(i16)]
    enum State {
        Idle = 11,
        Busy = 19,
    }
    let a = State::Idle;
    let b = State::Busy;
    assert!(core::mem::discriminant(&a) != core::mem::discriminant(&b));
    assert!(core::mem::discriminant(&a) == core::mem::discriminant(&State::Idle));
    let some = Some(12u64);
    let none: Option<u64> = None;
    assert!(core::mem::discriminant(&some) != core::mem::discriminant(&none));
    use core::mem::SizedTypeProperties;
    #[repr(C, align(32))]
    struct Aligned([u8; 65]);
    let layout = <Aligned as SizedTypeProperties>::LAYOUT;
    let alignment = <Aligned as SizedTypeProperties>::ALIGNMENT;
    assert!(alignment.as_usize() == 32);
    assert!(layout.size() == 96 && layout.align() == 32);
    assert!(<() as SizedTypeProperties>::MAX_SLICE_LEN == usize::MAX);
    assert!(<Aligned as SizedTypeProperties>::MAX_SLICE_LEN == (isize::MAX as usize) / 96);

    assert!(
        255u8.saturating_add(1) == 255
            && 0u8.saturating_sub(1) == 0
            && 20u8.saturating_sub(7) == 13
    );
    assert!(
        127i8.saturating_add(1) == 127
            && (-128i8).saturating_sub(1) == -128
            && (-128i8).saturating_add(-1) == -128
            && 127i8.saturating_sub(-1) == 127
    );
    assert!(u16::MAX.saturating_add(1) == u16::MAX && 0u16.saturating_sub(1) == 0);
    assert!(i16::MAX.saturating_sub(-1) == i16::MAX && i16::MIN.saturating_add(-1) == i16::MIN);
    assert!(u32::MAX.saturating_add(1) == u32::MAX && 0u32.saturating_sub(1) == 0);
    assert!(i32::MAX.saturating_add(1) == i32::MAX && i32::MIN.saturating_sub(1) == i32::MIN);
    assert!(u64::MAX.saturating_add(1) == u64::MAX && 0u64.saturating_sub(1) == 0);
    assert!(i64::MAX.saturating_sub(-1) == i64::MAX && i64::MIN.saturating_add(-1) == i64::MIN);
    assert!((-40i64).saturating_add(10) == -30 && (-10i64).saturating_sub(-20) == 10);
    let mut words = [0u32; 40];
    unsafe {
        core::ptr::write_bytes(words.as_mut_ptr().add(1), 0xab, 38);
        core::intrinsics::write_via_move(words.as_mut_ptr().add(39), 123u32);
    }
    assert!(words[0] == 0 && words[1] == 0xabababab && words[38] == 0xabababab && words[39] == 123);
    let mut copy = [0u32; 40];
    unsafe {
        core::ptr::copy_nonoverlapping(words.as_ptr(), copy.as_mut_ptr(), 40);
    }
    assert!(copy == words);
    let mut overlapping = [1u32, 2, 3, 4, 5];
    unsafe {
        core::ptr::copy(overlapping.as_ptr(), overlapping.as_mut_ptr().add(1), 4);
    }
    assert!(overlapping == [1, 1, 2, 3, 4]);
    unsafe {
        core::ptr::copy(overlapping.as_ptr().add(1), overlapping.as_mut_ptr(), 4);
    }
    assert!(overlapping == [1, 2, 3, 4, 4]);
    let mut volatile = 0u64;
    unsafe {
        core::ptr::write_volatile(&mut volatile, 0xfedc_ba98_7654_3210);
    }
    assert!(unsafe { core::ptr::read_volatile(&volatile) } == 0xfedc_ba98_7654_3210);
    let mut wide_volatile = 0u128;
    unsafe {
        core::ptr::write_volatile(
            &mut wide_volatile,
            0xfedc_ba98_7654_3210_0123_4567_89ab_cdef,
        );
    }
    assert!(
        unsafe { core::ptr::read_volatile(&wide_volatile) }
            == 0xfedc_ba98_7654_3210_0123_4567_89ab_cdef
    );
    let mut odd_volatile = [0u8; 35];
    odd_volatile[0] = 9;
    odd_volatile[34] = 11;
    let odd_middle = unsafe { odd_volatile.as_mut_ptr().add(1).cast::<[u8; 33]>() };
    unsafe { core::ptr::write_volatile(odd_middle, [7; 33]) };
    assert!(unsafe { core::ptr::read_volatile(odd_middle) } == [7; 33]);
    assert!(odd_volatile[0] == 9 && odd_volatile[34] == 11);
    let mut large_volatile = [0u8; 193];
    unsafe { core::ptr::write_volatile(&mut large_volatile, [13; 193]) };
    assert!(unsafe { core::ptr::read_volatile(&large_volatile) } == [13; 193]);
    unsafe {
        core::ptr::write_volatile(&mut (), ());
        core::ptr::read_volatile(&());
    }
    let mut large = [0u64; 32];
    unsafe {
        core::intrinsics::write_via_move(&mut large, [7u64; 32]);
    }
    assert!(large[0] == 7 && large[31] == 7);
    assert!(unsafe { core::intrinsics::raw_eq(&large, &[7u64; 32]) });
    assert!(!unsafe { core::intrinsics::raw_eq(&large, &[8u64; 32]) });
    assert!(unsafe { core::intrinsics::raw_eq(&(), &()) });
    assert!(0u8.leading_zeros() == 8 && 1u8.leading_zeros() == 7 && 0x80u8.leading_zeros() == 0);
    assert!(
        0u16.leading_zeros() == 16 && 1u16.leading_zeros() == 15 && 0x8000u16.leading_zeros() == 0
    );
    assert!(
        0u32.leading_zeros() == 32
            && 1u32.leading_zeros() == 31
            && 0x80000000u32.leading_zeros() == 0
    );
    assert!(
        0u64.leading_zeros() == 64
            && 1u64.leading_zeros() == 63
            && (1u64 << 63).leading_zeros() == 0
    );
    assert!((-1i8).leading_zeros() == 0 && (-1i16).trailing_zeros() == 0);
    assert!((-128i8).cmp(&127i8) as i8 == -1);
    assert!(255u8.cmp(&128u8) as i8 == 1);
    assert!(42u64.cmp(&42u64) as i8 == 0);
    assert!(unsafe { core::intrinsics::disjoint_bitor(0xf0u8, 0x0fu8) } == 255);
    unsafe {
        puts(b"memory and integer intrinsics passed\0".as_ptr() as *const core::ffi::c_char);
    }
}
