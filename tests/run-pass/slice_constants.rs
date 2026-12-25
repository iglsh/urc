// A constant slice keeps its element type, whatever its values fit in.
use std::hint::black_box;

const CHARS: &[char] = &['=', '+', '-'];
const WORDS: &[u32] = &[1, 2, 3];
const SIGNED: &[i64; 2] = &[4, 5];
const FLAGS: &[bool] = &[true, false, true];
const BYTES: &[u8] = &[7, 8, 9];
const TEXT: &str = "text";
const NESTED: &&str = &"nested";
const NESTED_BYTES: &&[u8] = &(b"nested" as &[u8]);

trait Table {
    const TABLE: &'static [u16];
}
struct Even;
impl Table for Even {
    const TABLE: &'static [u16] = &[2, 4, 6];
}

fn main() {
    println!("{CHARS:?} {WORDS:?} {SIGNED:?} {FLAGS:?} {BYTES:?}");
    println!("{TEXT} {NESTED} {NESTED_BYTES:?} {:?}", Even::TABLE);
    println!("{} {}", CHARS.contains(&black_box('+')), CHARS.contains(&black_box('x')));
    println!("{}", WORDS.iter().sum::<u32>() + black_box(1));

    // Matching what a raw slice pointer leads to.
    let name = black_box(b"min-llvm-version".to_vec());
    println!("{}", field(name));
}

struct Field;
impl Field {
    #[inline]
    fn borrowed(self, name: &[u8]) -> u32 {
        match name {
            b"min-llvm-version" => 1,
            b"other" => 2,
            _ => 3,
        }
    }
}
fn field(name: Vec<u8>) -> u32 {
    Field.borrowed(&name)
}
