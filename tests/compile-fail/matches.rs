// Each line with a pattern that isn't enough, or a call a constant can't make, names its code.
enum Shape {
    Dot(u8),
    Line { long: bool, width: u8 },
    Nothing,
}

enum Void {}

fn variants(shape: Shape) {
    match shape { //~ E0004
        Shape::Dot(0..=9) => {}
        Shape::Line { long: true, .. } => {}
        _ if true => {}
    }
}

fn nested(shape: Option<&Shape>) -> u8 {
    match shape { //~ E0004
        Some(Shape::Nothing | Shape::Dot(_)) => 1,
        None => 2,
    }
}

fn slices(bits: &[bool]) {
    match bits { //~ E0004
        [] => {}
        [true, ..] => {}
        [.., true] => {}
    }
}

fn numbers(a: usize, b: isize, c: char) {
    match a { //~ E0004
        0..=5 => {}
    }
    match b { //~ E0004
        0 => {}
        1.. => {}
    }
    match c { //~ E0004
        'a'..='z' => {}
    }
}

fn text(s: &str) {
    match s { //~ E0004
        "a" => {}
    }
}

fn parameters(Some(x): Option<u8>) -> u8 { //~ E0005
    let 1 = x; //~ E0005
    for Some(_) in [None::<u8>] {} //~ E0005
    x
}

// These cover everything.
fn enough(shape: Shape, r: Result<u8, Void>, none: [Void; 2], bits: &[bool], n: i8) -> u8 {
    match shape {
        Shape::Dot(0..=127) | Shape::Dot(128..) => {}
        Shape::Line { long: true, .. } | Shape::Line { long: false, .. } => {}
        Shape::Nothing => {}
    }
    match bits {
        [] | [_] => {}
        [true, .., _] | [false, .., _] => {}
    }
    match (n, n < 0) {
        (i8::MIN..=-1, _) | (0, true) => {}
        (0.., _) => {}
    }
    if n == 1 {
        match none {}
    }
    let Ok(x) = r;
    x
}

fn main() {}
