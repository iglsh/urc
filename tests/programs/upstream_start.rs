use std::process::{ExitCode, Termination};

struct Outcome([u64; 8], u8);
impl Termination for Outcome {
    fn report(self) -> ExitCode {
        assert_eq!(self.0, [7; 8]);
        println!("report {}", self.1);
        print!("buffered output");
        ExitCode::from(self.1)
    }
}
fn main() -> Outcome {
    let code = std::env::args().nth(1).unwrap().parse().unwrap();
    println!("upstream main returned");
    Outcome([7; 8], code)
}
