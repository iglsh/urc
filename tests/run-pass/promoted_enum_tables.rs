#[derive(Clone, Copy, Debug, PartialEq)]
#[repr(i16)]
enum Mode {
    Fast = -7,
    Balanced = 11,
    Thorough = 300,
}

impl Mode {
    #[inline(never)]
    fn variants() -> &'static [Self] {
        &[Self::Fast, Self::Balanced, Self::Thorough]
    }
}

#[derive(Clone, Copy)]
struct Marker;

#[inline(never)]
fn markers() -> &'static [Marker] {
    &[Marker, Marker]
}

#[inline(never)]
fn empty() -> &'static Option<&'static str> {
    &None
}

#[inline(never)]
fn clobber() {
    std::hint::black_box([0x5555555555555555u64; 1024]);
}

fn main() {
    let modes = Mode::variants();
    let empty = empty();
    let markers = markers();
    clobber();
    assert_eq!(modes, &[Mode::Fast, Mode::Balanced, Mode::Thorough]);
    assert_eq!(modes[0] as i16, -7);
    assert_eq!(modes[1] as i16, 11);
    assert_eq!(modes[2] as i16, 300);
    assert!(empty.is_none());
    assert_eq!(markers.len(), 2);
    // This is the shape used by derive-generated CLI ValueEnum implementations:
    // an iterator retains the returned table across subsequent function calls.
    let mut names = modes.iter().filter_map(|mode| match mode {
        Mode::Fast => Some("fast mode"),
        Mode::Balanced => Some("balanced"),
        Mode::Thorough => None,
    });
    clobber();
    assert_eq!(names.next(), Some("fast mode"));
    assert_eq!(names.next(), Some("balanced"));
    assert_eq!(names.next(), None);
    println!("promoted enum tables ok");
}
