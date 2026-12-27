// edition: 2024
//! Values that are there for longer than the expression they are written in.

struct Entry {
    call: fn() -> i32,
    number: i32,
}

/// Blocks are constants if all in them is.
fn entries() -> &'static [Entry] {
    &[
        Entry {
            call: {
                fn one() -> i32 {
                    1
                }
                one
            },
            number: { 2 },
        },
        Entry {
            call: const { || 3 },
            number: {
                const FOUR: i32 = 4;
                FOUR + unsafe { 0 }
            },
        },
    ]
}

struct Buffer {
    bytes: Option<Vec<u8>>,
}

impl Buffer {
    /// What `&` borrows is gone at the end of the block, after it was read.
    fn bytes(&self) -> &[u8] {
        &self.bytes.as_deref().unwrap_or_default()
    }

    fn last(&mut self) -> &mut u8 {
        &mut *self.bytes.as_mut().unwrap().last_mut().unwrap()
    }
}

/// `format_args!` is there for as long as the variable.
fn formatted(number: i32) -> String {
    let padded = format_args!("{number:>5}|{}", number + 1);
    overwrite(&[number as u64; 16]);
    padded.to_string()
}

#[inline(never)]
fn overwrite(with: &[u64; 16]) {
    let mut other = *with;
    std::hint::black_box(&mut other);
}

fn main() {
    let kept = entries();
    overwrite(&[7; 16]);
    for entry in kept {
        println!("{} {}", (entry.call)(), entry.number);
    }
    let mut buffer = Buffer {
        bytes: Some(vec![1, 2]),
    };
    *buffer.last() += 1;
    println!("{:?} {:?}", buffer.bytes(), Buffer { bytes: None }.bytes());
    println!("{}", formatted(42));
}
