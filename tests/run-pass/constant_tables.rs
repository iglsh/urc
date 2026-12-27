//! Constants that take long loops, deep recursion and reads of large tables to find.
const COUNT: usize = 3000;
static NUMBERS: [u64; COUNT] = {
    let mut numbers = [0; COUNT];
    let mut i = 0;
    while i < COUNT {
        numbers[i] = (i * i) as u64;
        i += 1;
    }
    numbers
};
static NAMES: [(&str, Option<u8>); 4] = [("a", None), ("bc", Some(2)), ("", Some(3)), ("def", None)];

const fn sum() -> u64 {
    let mut i = 0;
    let mut sum = 0;
    while i < NUMBERS.len() {
        sum += NUMBERS[i];
        i += 1;
    }
    sum
}

const fn described(names: &[(&str, Option<u8>)]) -> (usize, u8) {
    let mut i = 0;
    let mut length = 0;
    let mut sum = 0;
    while i < names.len() {
        length += names[i].0.len();
        if let Some(n) = names[i].1 {
            sum += n;
        }
        if let [first, .., last] = names.split_at(i).1 {
            length += first.0.len() * 10 + last.0.len() * 100;
        }
        i += 1;
    }
    (length, sum)
}

const fn depth(n: u32) -> u32 {
    if n == 0 { 0 } else { 1 + depth(n - 1) }
}

const fn steps() -> usize {
    let mut i = 0;
    let mut n = 0;
    while i < 50_000 {
        n += i % 7;
        i += 1;
    }
    n
}

const SUM: u64 = sum();
const DESCRIBED: (usize, u8) = described(&NAMES);
const DEPTH: u32 = depth(110);
const STEPS: usize = steps();

fn main() {
    println!("{SUM} {DESCRIBED:?} {DEPTH} {STEPS}");
    println!("{}", NUMBERS[COUNT - 1]);
}
