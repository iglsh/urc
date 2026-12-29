#![allow(dead_code)]

enum Shape {
    Circle(u32),
    Square { side: u32, name: u32 },
    Point,
}

fn patterns(x: u32, flag: bool, o: Option<u32>, s: &str, shape: Shape, r: Result<u32, u32>, v: &[u32]) {
    match flag { true => {} false => patterns_end(), } //~ match_bool
    match o { Some(x) => println!("{x}"), _ => {} } //~ single_match
    match o { //~ single_match_else
        Some(x) => println!("{x}"),
        _ => {
            println!();
            patterns_end();
        }
    }
    match x {
        1 => patterns_end(), //~ match_same_arms
        2 => println!(),
        3 => patterns_end(),
        _ => {}
    }
    match x { x => println!("{x}") } //~ match_single_binding
    match &o { &Some(_) => {} &None => patterns_end() } //~ match_ref_pats
    match s.to_ascii_lowercase().as_str() { "A" => {} _ => patterns_end() } //~ match_str_case_mismatch
    match r { Ok(_) => {} Err(_) => panic!() } //~ match_wild_err_arm
    match x { 1 | _ => {} } //~ wildcard_in_or_patterns
    match o { Some(x) if x == 1 => {} _ => patterns_end() } //~ redundant_guards
    match o { y @ _ => println!("{y:?}") } //~ redundant_pattern match_single_binding
    match v { [_, rest @ ..] => println!("{rest:?}"), [] => {} }
    match v { [_, _, ..] => {} [_, _] => {} _ => patterns_end() } //~ unreachable_patterns match_same_arms
    match shape { Shape::Square { side: _, .. } => {} Shape::Circle(_) | Shape::Point => patterns_end() } //~ unneeded_field_pattern unneeded_wildcard_pattern
    let (_, _, ..) = (1, 2, 3); //~ unneeded_wildcard_pattern
    let Shape::Square { side: side, name } = Shape::Square { side: 1, name: 2 } else { return }; //~ non_shorthand_field_patterns
    println!("{side} {name}");
    if let _ = x {} //~ irrefutable_let_patterns
}

struct Wrapper(u32);
enum Only {
    One(u32),
}

fn destructured(only: Only) -> u32 {
    let one = match only { Only::One(x) => x }; //~ infallible_destructuring_match
    one
}

fn patterns_end() {}

fn fine(x: u32, o: Option<u32>, r: Result<u32, u32>, s: &str) {
    match o {
        Some(1) => patterns_end(),
        Some(_) => println!(),
        None => {}
    }
    match x {
        1 | 2 => patterns_end(),
        _ => println!(),
    }
    match o {
        Some(y) if y > 1 => println!("{y}"),
        _ => patterns_end(),
    }
    match r {
        Ok(_) => {}
        Err(e) => panic!("{e}"),
    }
    match s.to_ascii_lowercase().as_str() {
        "a" => {}
        _ => patterns_end(),
    }
}

fn main() {}

enum Query {
    Many(Vec<u32>),
    One,
    Two,
}

fn changes_in_guard(query: Query) -> u32 {
    match query {
        Query::Many(mut all) => {
            if all.pop().is_none() {
                return 1;
            }
        }
        Query::One => return 3,
        _ => {}
    }
    2
}

fn only_empty_left(parsed: Result<u32, std::convert::Infallible>) -> u32 {
    match parsed {
        Ok(0) => 1,
        Ok(n) => n,
        Err(_) => 3,
    }
}

fn arm_between(query: Query, wanted: bool) {
    match query {
        Query::Many(_) => {
            if wanted {
                println!("many");
            }
        }
        Query::One => println!("one"),
        _ => {}
    }
}
