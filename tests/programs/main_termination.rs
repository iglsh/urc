use std::process::{ExitCode, Termination};

struct Guard;
impl Drop for Guard {
    fn drop(&mut self) {
        println!("main TLS dropped");
    }
}
std::thread_local! { static KEY: Guard = Guard; }

// Force an aggregate return ABI. A C entry that calls Rust main as returning
// unit cannot receive this value or preserve its Termination result.
struct Outcome {
    words: [u64; 8],
    code: u8,
}
impl Termination for Outcome {
    fn report(self) -> ExitCode {
        assert_eq!(self.words, [7; 8]);
        println!("report {}", self.code);
        ExitCode::from(self.code)
    }
}

fn main() -> Outcome {
    KEY.with(|_| ());
    let code = std::env::args().nth(1).unwrap().parse::<u8>().unwrap();
    println!("main returned");
    Outcome {
        words: [7; 8],
        code,
    }
}
