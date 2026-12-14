mod std {
    pub fn value() -> u32 {
        42
    }
}

fn main() {
    let value: Option<u32> = Some(std::value());
    println!("{}", value.unwrap());
}
