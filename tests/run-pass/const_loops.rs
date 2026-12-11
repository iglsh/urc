unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
const fn generate<const N: usize>() -> [u64; N] {
    let mut result = [0; N];
    let mut i = 0;
    loop {
        if i == N {
            return result;
        }
        if i % 2 == 0 {
            result[i] = (2 * i + 1) as u64;
            i += 1;
            continue;
        }
        result[i] = (2 * i) as u64;
        i += 1;
    }
}
fn table<const N: usize>() -> [u64; N] {
    const { generate::<N>() }
}
const fn alias_reads() -> u8 {
    let mut value = 1u8;
    let pointer = &raw const value;
    value = 9;
    unsafe { *pointer }
}
const fn array_alias_reads() -> u8 {
    let mut values = [1u8, 2, 3];
    let pointer = &raw const values[1];
    values[1] = 17;
    unsafe { *pointer }
}
const NAMED: [u32; 4] = {
    let mut output = [0; 4];
    let mut i = 0;
    while i < 4 {
        output[i] = (i * i) as u32;
        i += 1;
    }
    output
};
static STATIC_VALUES: [u32; 3] = [17, 23, 41];
#[repr(u8)]
enum Choice {
    Empty,
    Pair(u16, u32),
}
enum Middle {
    First,
    Data(bool),
    Last,
}
const fn nested_niche(which: u32) -> u32 {
    let value = if which == 0 {
        Some(Middle::First)
    } else if which == 1 {
        Some(Middle::Data(true))
    } else {
        Some(Middle::Last)
    };
    match value {
        Some(Middle::First) => 10,
        Some(Middle::Data(true)) => 20,
        Some(Middle::Last) => 30,
        _ => 0,
    }
}
const fn enum_value(flag: bool) -> u32 {
    let choice = if flag {
        Choice::Pair(7, 19)
    } else {
        Choice::Empty
    };
    match choice {
        Choice::Empty => 0,
        Choice::Pair(a, b) => a as u32 + b,
    }
}
const fn static_tail() -> u32 {
    *STATIC_VALUES.last().unwrap()
}
fn main() {
    assert!(const { alias_reads() } == 9 && const { array_alias_reads() } == 17);
    assert!(const { enum_value(true) } == 26 && const { enum_value(false) } == 0);
    assert!(const { static_tail() } == 41);
    assert!(
        const { nested_niche(0) } == 10
            && const { nested_niche(1) } == 20
            && const { nested_niche(2) } == 30
    );
    let a = table::<4>();
    let b = table::<7>();
    let empty = table::<0>();
    assert!(a[0] == 1 && a[1] == 2 && a[2] == 5 && a[3] == 6);
    assert!(b[0] == 1 && b[6] == 13 && empty.len() == 0);
    assert!(NAMED[0] == 0 && NAMED[1] == 1 && NAMED[2] == 4 && NAMED[3] == 9);
    let unit = const {
        let mut i = 0;
        while i < 3 {
            i += 1;
        }
        assert!(i == 3);
    };
    let _ = unit;
    unsafe {
        puts(b"constant loops passed\0".as_ptr());
    }
}
