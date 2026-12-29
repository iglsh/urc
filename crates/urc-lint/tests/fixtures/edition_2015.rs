#![allow(dead_code)]

trait Named {
    fn name(&self, u8); //~ anonymous_parameters
}

fn shown(x: &std::fmt::Debug, n: u8) { //~ bare_trait_objects
    println!("{:?}", x);
    match n {
        1...3 => {} //~ ellipsis_inclusive_range_patterns
        _ => println!(),
    }
}

fn fine(x: &dyn std::fmt::Debug, n: u8) {
    println!("{:?}", x);
    match n {
        1..=3 => {}
        _ => println!(),
    }
}

fn main() {}
