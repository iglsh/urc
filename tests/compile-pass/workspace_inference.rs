use std::ptr::NonNull;

// zerovec casts an empty array to a slice pointer and forwards inferred slice
// element types through casts that strengthen pointer mutability.
fn empty_slice() -> *const [u8] {
    &[] as *const [u8]
}
fn slice_pointer(slice: &mut [u8]) -> NonNull<[u8]> {
    unsafe { NonNull::new_unchecked(slice as *const [_] as *mut [_]) }
}

// Linker map files concatenate byte strings with slices of different lengths.
fn names(name: &[u8]) -> Vec<u8> {
    [b"<merged>:(", name, b")"].concat()
}

struct Flags {
    needed: bool,
}
fn callbacks() {
    for (_, set) in [
        (
            "first",
            (|flags: &mut Flags| flags.needed = false) as fn(&mut Flags),
        ),
        ("second", |flags| flags.needed = true),
    ] {
        set(&mut Flags { needed: false });
    }
    let _ = [(&b"longer"[..], 0u8), (b"short", 1)];
}

fn shift_limit(value: u64, width: &u32) -> bool {
    value >= 1 << width
}
fn shifted(width: &u32) -> u64 {
    1 << width
}

fn annotated_fold(text: &str) -> usize {
    text.chars().rfold((0, false), |(sum, _), ch| -> (usize, bool) {
        (sum.wrapping_add_signed(isize::from(ch == 'x')), true)
    }).0
}
