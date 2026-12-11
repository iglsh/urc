struct Styles {
    first: [u64; 32],
    second: [u64; 32],
}
#[inline(never)]
fn styles() -> &'static Styles {
    const STYLES: Styles = Styles {
        first: [42; 32],
        second: [97; 32],
    };
    &STYLES
}
#[inline(never)]
fn clobber() -> u64 {
    let scratch = [1234u64; 1024];
    core::hint::black_box(scratch)[511]
}
fn main() {
    let value = styles();
    assert_eq!(clobber(), 1234);
    assert_eq!(value.first[0], 42);
    assert_eq!(value.second[31], 97);
    // Mutable and interior-mutable constant borrows remain fresh temporaries.
    const CELL: core::cell::Cell<u32> = core::cell::Cell::new(0);
    let a = &CELL;
    let b = &CELL;
    a.set(7);
    assert_eq!(b.get(), 0);
    const NUMBER: u32 = 1;
    let a = &mut NUMBER;
    let b = &mut NUMBER;
    *a = 9;
    assert_eq!(*b, 1);
    println!("promotion ok");
}
