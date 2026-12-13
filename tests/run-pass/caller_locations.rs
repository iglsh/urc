use std::panic::Location;

#[track_caller]
pub const fn tracked() -> &'static Location<'static> {
    Location::caller()
}

#[track_caller]
const fn forwarded() -> &'static Location<'static> {
    tracked()
}

macro_rules! location {
    () => {
        forwarded()
    };
}

const EXPECTED: u32 = line!() + 1;
const CONST_LOCATION: &Location<'static> = forwarded();

fn untracked() -> (u32, &'static Location<'static>) {
    let line = line!() + 1;
    (line, forwarded())
}

trait Tracked {
    #[track_caller]
    fn method(&self) -> &'static Location<'static>;
}
impl Tracked for u8 {
    fn method(&self) -> &'static Location<'static> {
        Location::caller()
    }
}

#[track_caller]
fn with_stack_arguments(values: [u64; 9], extra: u64) -> ([u64; 9], u32) {
    let line = Location::caller().line();
    (values.map(|value| value + extra), line)
}

fn main() {
    assert_eq!(CONST_LOCATION.line(), EXPECTED);
    assert_eq!(CONST_LOCATION.file(), file!());
    assert_eq!(
        CONST_LOCATION.file_as_c_str().to_bytes(),
        file!().as_bytes()
    );

    let line = line!() + 1;
    let direct = forwarded();
    assert_eq!(direct.line(), line);
    assert_eq!(direct.column(), 18);
    assert_eq!(direct.file(), file!());
    assert_eq!(direct.file_as_c_str().to_bytes(), file!().as_bytes());

    let line = line!() + 1;
    let through_macro = location!();
    assert_eq!(through_macro.line(), line);
    let (line, internal) = untracked();
    assert_eq!(internal.line(), line);

    let pointer: fn() -> &'static Location<'static> = std::hint::black_box(tracked as fn() -> _);
    // Reification supplies the tracked function's definition site.
    assert_eq!(pointer().file(), file!());
    assert_eq!((pointer().line(), pointer().column()), (4, 1));
    let value = std::hint::black_box(7u8);
    let line = line!() + 1;
    let direct = value.method();
    assert_eq!((direct.line(), direct.column()), (line, 24));
    let object = std::hint::black_box(&value as &dyn Tracked);
    let line = line!() + 1;
    let dynamic = object.method();
    assert_eq!((dynamic.line(), dynamic.column()), (line, 26));

    let line = line!() + 1;
    let (result, captured) = with_stack_arguments([9; 9], 7);
    assert_eq!(result, [16; 9]);
    assert_eq!(captured, line);

    println!("caller locations ok");
}
