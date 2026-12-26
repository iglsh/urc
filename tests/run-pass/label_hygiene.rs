// Labels are hygienic: one written in a macro and one passed to it are never the same.
#![allow(unused_labels, unreachable_code)]

macro_rules! looped {
    ($e:expr) => {
        'x: loop {
            $e;
            break 'x;
        }
    };
}

macro_rules! once {
    ($e:expr) => {
        'x: for _ in 0..1 {
            $e
        }
    };
}

macro_rules! leave {
    ($label:lifetime) => {
        'inner: loop {
            break $label;
        }
    };
}

fn main() {
    let mut count = 0;
    'x: loop {
        looped!(break 'x);
        count += 1;
        break;
    }
    'x: for i in 0..3 {
        once!(continue 'x);
        count += 10 * i;
    }
    'x: while count == 0 {
        once!(break 'x);
        count += 100;
    }
    'inner: loop {
        leave!('inner);
        count += 1000;
        break;
    }
    println!("{count}");
    // A macro defined where the label is in scope means that one.
    let found = 'outer: loop {
        macro_rules! give {
            ($e:expr) => {
                break 'outer $e
            };
        }
        'outer: loop {
            give!(5);
        }
    };
    println!("{found}");
}
