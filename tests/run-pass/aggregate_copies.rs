unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
#[repr(C, packed)]
#[derive(Copy, Clone)]
struct Packet<const N: usize> {
    before: u8,
    payload: [u8; N],
    after: u8,
}
fn transform<const N: usize>(mut data: [u8; N], marker: u8) -> [u8; N] {
    data[0] = marker;
    data[N - 1] = marker + 1;
    data
}
fn run<const N: usize>() {
    let mut data = [0_u8; N];
    let mut i = 0;
    while i < N {
        data[i] = (i % 251) as u8;
        i += 1;
    }
    let original = std::hint::black_box(Packet {
        before: 0xa5,
        payload: data,
        after: 0x5a,
    });
    let mut copied = original;
    copied.payload = transform(copied.payload, 91);
    assert!(original.before == 0xa5 && original.after == 0x5a);
    assert!(copied.before == 0xa5 && copied.after == 0x5a);
    i = 0;
    while i < N {
        assert!(original.payload[i] == (i % 251) as u8);
        let expected = if i == 0 {
            91
        } else if i == N - 1 {
            92
        } else {
            (i % 251) as u8
        };
        assert!(copied.payload[i] == expected);
        i += 1;
    }
    let mut first = original;
    let mut second = copied;
    core::mem::swap(&mut first, &mut second);
    assert!(first.payload[0] == 91 && first.payload[N - 1] == 92);
    assert!(second.payload[0] == 0 && second.payload[N - 1] == ((N - 1) % 251) as u8);
    assert!(first.before == 0xa5 && first.after == 0x5a);
    assert!(second.before == 0xa5 && second.after == 0x5a);
}
fn main() {
    run::<2>();
    run::<7>();
    run::<8>();
    run::<15>();
    run::<16>();
    run::<17>();
    run::<127>();
    run::<128>();
    run::<129>();
    run::<135>();
    run::<143>();
    run::<144>();
    run::<145>();
    run::<257>();
    run::<4095>();
    run::<4096>();
    run::<4097>();
    run::<8192>();
    unsafe {
        puts(b"aggregate copies passed\0".as_ptr());
    }
}
