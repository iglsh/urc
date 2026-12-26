// With debug assertions a misaligned or null pointer, an invalid enum and std's unsafe
// preconditions end the program; what only looks like one of them doesn't.
use std::hint::black_box;
use std::process::Command;

#[repr(C)]
struct Node {
    tag: u8,
    value: u32,
    next: *const Node,
}
#[repr(i16)]
#[derive(Debug, Clone, Copy)]
enum Number {
    Low = -1,
    High = 7,
}

const CASES: [&str; 10] = [
    "misaligned pointer dereference",
    "null pointer dereference occurred",
    "null reference produced",
    "trying to construct an enum from an invalid value 0xfffe",
    "trying to construct an enum from an invalid value 0x110001",
    "misaligned pointer dereference",
    "misaligned pointer dereference",
    "Vec::set_len requires",
    "slice::get_unchecked requires",
    "slice::from_raw_parts requires",
];

fn fail(case: usize) {
    let numbers = [0u64; 4];
    let odd = unsafe { numbers.as_ptr().byte_add(1) };
    let null = std::ptr::null::<u32>();
    let node = Node {
        tag: 1,
        value: 2,
        next: std::ptr::null(),
    };
    let node = black_box(&raw const node);
    unsafe {
        match case {
            0 => _ = black_box(*odd),
            1 => _ = black_box((*(*node).next).value),
            2 => _ = black_box(&*null as *const u32),
            3 => println!("{:?}", std::mem::transmute::<i16, Number>(black_box(-2))),
            4 => println!(
                "{:?}",
                std::mem::transmute::<u32, Option<char>>(black_box(0x110001))
            ),
            5 => *odd.cast_mut() = black_box(5),
            6 => {
                let slice = std::ptr::slice_from_raw_parts(odd as *const u32, 2);
                black_box(&(*slice)[1]);
            }
            7 => Vec::<i16>::with_capacity(5).set_len(10),
            8 => _ = black_box([1, 2, 3].get_unchecked(black_box(5))),
            _ => _ = black_box(std::slice::from_raw_parts(odd, 2)),
        }
    }
}

fn main() {
    if let Some(case) = std::env::args().nth(1) {
        return fail(case.parse().unwrap());
    }
    let program = std::env::current_exe().unwrap();
    for (case, expected) in CASES.iter().enumerate() {
        if cfg!(debug_assertions) {
            let output = Command::new(&program)
                .arg(case.to_string())
                .output()
                .unwrap();
            let message = String::from_utf8_lossy(&output.stderr);
            assert!(!output.status.success(), "{expected}");
            assert!(message.contains(expected), "{expected}: {message}");
        }
    }
    let null = std::ptr::null::<u32>();
    let node = Node {
        tag: 1,
        value: 2,
        next: std::ptr::null(),
    };
    let node = black_box(&raw const node);
    unsafe {
        _ = *null;
        let inner = &raw const (*(*node).next).value;
        println!("{} {} {}", (*node).tag, (*node).value, inner.addr());
        println!("{:?}", *std::ptr::null::<()>());
        println!("{:?}", std::mem::transmute::<i16, Number>(black_box(-1)));
        println!("{:?}", std::mem::transmute::<i16, Number>(black_box(7)));
        println!(
            "{:?}",
            std::mem::transmute::<u32, Option<char>>(black_box(0x110000))
        );
        println!(
            "{:?}",
            std::mem::transmute::<usize, Option<&u8>>(black_box(0))
        );
    }
}
