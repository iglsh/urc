// Values in the frame have the alignment of their types, also beyond that of the stack.
#[repr(align(256))]
#[derive(Clone, Copy, Debug, PartialEq)]
struct A(u8);
#[repr(align(4096))]
struct Page([u8; 5000]);
#[repr(C, align(64))]
struct Line {
    a: u32,
    b: u64,
}
enum Maybe {
    No,
    Yes(Line),
}

#[inline(never)]
fn address<T>(value: &T) -> usize {
    std::hint::black_box(value as *const T as usize)
}

fn check<T>(value: &T) {
    let align = std::mem::align_of_val(value);
    assert_eq!(address(value) % align, 0, "{align}");
}

#[inline(never)]
fn by_value(before: u8, a: A, page: Page, after: u64) -> A {
    check(&a);
    check(&page);
    println!("{before} {a:?} {} {} {after}", page.0[0], page.0[4999]);
    A(a.0 + 1)
}

#[inline(never)]
fn generic<T: Copy + std::fmt::Debug + PartialEq>(value: T) -> [T; 2] {
    let pair = [value; 2];
    check(&value);
    check(&pair);
    assert_eq!(pair[0], value);
    pair
}

fn boxed(v: u8) -> Box<dyn FnOnce() -> usize> {
    let a = A(v);
    Box::new(move || address(&a) % 256 + a.0 as usize)
}

fn depth(n: u32) -> u32 {
    let line = Line { a: n, b: n as u64 * 2 };
    check(&line);
    if n == 0 { 0 } else { depth(n - 1) + line.a + line.b as u32 }
}

fn main() {
    let mut page = Page([7; 5000]);
    page.0[4999] = 9;
    check(&page);
    let a = by_value(1, A(2), page, 3);
    check(&a);
    println!("{a:?} {:?}", generic(a));
    println!("{}", boxed(5)());
    println!("{}", depth(10));
    for n in 0..3 {
        let maybe = if n == 1 { Maybe::No } else { Maybe::Yes(Line { a: n, b: 1 }) };
        check(&maybe);
        match maybe {
            Maybe::No => println!("no"),
            Maybe::Yes(line) => {
                check(&line);
                println!("{} {}", line.a, line.b);
            }
        }
    }
    let result = std::panic::catch_unwind(|| {
        let line = Line { a: 1, b: 2 };
        check(&line);
        if address(&line) != 0 {
            std::panic::resume_unwind(Box::new(line.b));
        }
    });
    println!("{:?}", result.unwrap_err().downcast_ref::<u64>());
}
