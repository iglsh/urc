const fn prefix(mut word: &[u8], mut prefix: &[u8]) -> bool {
    loop {
        word = match word {
            [b'_', rest @ ..] => rest,
            _ => break,
        };
    }
    loop {
        (word, prefix) = match (word, prefix) {
            ([a, word @ ..], [b, prefix @ ..]) => {
                if *a != *b {
                    return false;
                }
                (word, prefix)
            }
            ([], []) => return true,
            ([], _) => return false,
            ([a, ..], []) => return !a.is_ascii_lowercase(),
        };
    }
}

const fn category(word: &str) -> usize {
    match (
        prefix(word.as_bytes(), b"copy"),
        prefix(word.as_bytes(), b"init"),
    ) {
        (true, false) => 4,
        (false, true) => 3,
        _ => 0,
    }
}

trait Allowed {
    fn count() -> usize;
}
struct Case<const N: usize>;
impl Allowed for Case<4> {
    fn count() -> usize {
        4
    }
}
impl Allowed for Case<3> {
    fn count() -> usize {
        3
    }
}
impl Allowed for Case<0> {
    fn count() -> usize {
        0
    }
}

fn main() {
    println!(
        "{} {} {}",
        Case::<{ category("__copyData") }>::count(),
        Case::<{ category("init") }>::count(),
        Case::<{ category("copyright") }>::count()
    );
}
