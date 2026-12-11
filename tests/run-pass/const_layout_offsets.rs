#![feature(repr_simd, int_roundings)]
#![allow(internal_features)]

unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
#[repr(C)]
struct Inner<T> {
    tag: u8,
    value: T,
}
#[repr(C)]
struct Outer<T> {
    prefix: u8,
    inner: Inner<T>,
}
#[repr(C, packed)]
struct Packed<T> {
    prefix: u8,
    inner: Inner<T>,
}
#[repr(C, packed(2))]
struct PackedTwo<T> {
    prefix: u8,
    inner: Inner<T>,
}
#[repr(C)]
union Union {
    byte: u8,
    wide: u64,
}
#[repr(simd)]
struct ByteVector([u8; 16]);
const BUCKETS: usize = 4096;
const BITMAP_WORDS: usize = BUCKETS.div_ceil(32) + 1;
type Bitmap = [u32; BITMAP_WORDS];
type NegativeCeil = [u8; -((-5_i32).div_ceil(2)) as usize];
type NegativeFloor = [u8; -((5_i32).div_floor(-2)) as usize];
type BothNegative = [u8; (-5_i32).div_ceil(-2) as usize];
fn bitmap_tail(bitmap: &Bitmap) -> u32 {
    bitmap[128]
}
type StripeLanes =
    [[u8; core::mem::size_of::<ByteVector>()]; 64 / core::mem::size_of::<ByteVector>()];
fn stripe_tail(input: &StripeLanes) -> u8 {
    input[3][15]
}
fn aligned_bytes(input: &[u8; core::mem::align_of::<Outer<u64>>()]) -> u8 {
    input[7]
}
const fn nested<T>() -> usize {
    core::mem::offset_of!(Outer<T>, inner.value)
}
const fn packed<T>() -> usize {
    core::mem::offset_of!(Packed<T>, inner.value)
}
mod trait_lengths {
    trait FloatTraits {
        const NUM_BITS: i32;
        const NUM_SIG_BITS: i32;
        const NUM_EXP_BITS: i32 = Self::NUM_BITS - Self::NUM_SIG_BITS - 1;
        const EXP_MASK: i32 = (1 << Self::NUM_EXP_BITS) - 1;
    }
    impl FloatTraits for f64 {
        const NUM_BITS: i32 = 64;
        const NUM_SIG_BITS: i32 = 52;
    }
    impl FloatTraits for f32 {
        const NUM_BITS: i32 = 32;
        const NUM_SIG_BITS: i32 = 23;
    }
    struct DoubleTable {
        data: [u8; if Self::ENABLE {
            f64::EXP_MASK as usize + 1
        } else {
            0
        }],
    }
    impl DoubleTable {
        const ENABLE: bool = true;
    }
    struct SingleTable {
        data: [u8; f32::EXP_MASK as usize + 1],
    }
    pub fn run() {
        assert!(core::mem::size_of::<DoubleTable>() == 2048);
        assert!(core::mem::size_of::<SingleTable>() == 256);
        let double = DoubleTable { data: [91; 2048] };
        let single = SingleTable { data: [17; 256] };
        assert!(double.data[2047] == 91 && single.data[255] == 17);
    }
}
fn main() {
    assert!(bitmap_tail(&[7; 129]) == 7);
    assert!(core::mem::size_of::<Bitmap>() == 516);
    assert!(core::mem::size_of::<NegativeCeil>() == 2);
    assert!(core::mem::size_of::<NegativeFloor>() == 3);
    assert!(core::mem::size_of::<BothNegative>() == 3);
    trait_lengths::run();
    let stripes = std::hint::black_box([[91_u8; 16]; 4]);
    assert!(stripe_tail(&stripes) == 91);
    assert!(core::mem::size_of::<StripeLanes>() == 64);
    assert!(aligned_bytes(&[17; 8]) == 17);
    assert!(const { nested::<u32>() } == 8 && const { nested::<u64>() } == 16);
    assert!(const { packed::<u32>() } == 5 && const { packed::<u64>() } == 9);
    assert!(const { core::mem::offset_of!(PackedTwo<u64>, inner.value) } == 10);
    assert!(const { core::mem::offset_of!(Union, wide) } == 0);
    assert!(core::mem::offset_of!(Outer<u64>, inner.value) == 16);
    let value = Packed {
        prefix: 3,
        inner: Inner {
            tag: 7,
            value: 0xfedcba9876543210u64,
        },
    };
    let pointer = core::ptr::addr_of!(value.inner.value);
    assert!(unsafe { core::ptr::read_unaligned(pointer) } == 0xfedcba9876543210);
    unsafe {
        puts(b"constant layout offsets passed\0".as_ptr());
    }
}
