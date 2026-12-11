struct Length<T = usize>(T);
impl<T> Length<T> {
    const fn from_bits(value: T) -> Self {
        Self(value)
    }
}
impl Length<usize> {
    const fn bytes(&self) -> usize {
        let round_up = ((self.0 >> 2) | (self.0 >> 1) | self.0) & 1;
        (self.0 / 8) + round_up
    }
}
const SIZE: usize = Length::from_bits(8193).bytes();
const fn count() -> usize {
    let mut pair = (3usize, 7usize);
    let reference = &mut pair.1;
    *reference += 2;
    let mut values = [1usize, 2, 3];
    let mut i = 0;
    while i < values.len() {
        values[i] += pair.0;
        i += 1;
    }
    values[2] + pair.1
}
static DATA: [u8; SIZE] = [29; SIZE];
#[derive(Copy, Clone)]
enum Width {
    Short = 8,
    Long = 16,
}
impl Width {
    const MAX: Self = Self::Long;
    const fn into(self) -> usize {
        self as usize
    }
}
static WORDS: [u16; Width::MAX.into()] = [31; Width::MAX.into()];
const fn field_len(input: &str) -> usize {
    let mut raw = 0;
    let mut i = 0;
    while i < input.len() {
        if input.as_bytes()[i] == b'#' { raw += 1; }
        i += 1;
    }
    input.len() - 2 * raw
}
static NAME: [u8; field_len("prefix.r#type.suffix")] = [47; field_len("prefix.r#type.suffix")];
fn main() {
    let local = [13u8; count()];
    println!(
        "{} {} {} {}",
        DATA.len(),
        DATA[1024],
        local.len(),
        local[14]
    );
    println!("{} {} {}", WORDS.len(), WORDS[15], Width::Short.into());
    println!("{} {}", NAME.len(), NAME[0]);
}
