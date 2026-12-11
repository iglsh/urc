use std::io::{self, IsTerminal};
use std::os::fd::{AsFd, OwnedFd};

fn terminal<T: IsTerminal>(handle: &T) -> bool {
    handle.is_terminal()
}

fn main() {
    let args: Vec<_> = std::env::args_os().collect();
    let input = io::stdin();
    let output = io::stdout();
    let error = io::stderr();
    let input_lock = input.lock();
    let output_lock = output.lock();
    let error_lock = error.lock();
    let tty = std::fs::File::open(&args[2]).unwrap();
    let tty_file = tty.is_terminal();
    let owned: OwnedFd = tty.into();
    let borrowed = owned.as_fd();
    let regular = std::fs::File::open(&args[0]).unwrap();
    let null = std::fs::File::open("/dev/null").unwrap();
    let output_clone = output.as_fd().try_clone_to_owned().unwrap();
    let values = [
        input.is_terminal(),
        output.is_terminal(),
        error.is_terminal(),
        input_lock.is_terminal(),
        output_lock.is_terminal(),
        error_lock.is_terminal(),
        terminal(&input),
        terminal(&output),
        terminal(&error),
        terminal(&input_lock),
        terminal(&output_lock),
        terminal(&error_lock),
        tty_file,
        owned.is_terminal(),
        borrowed.is_terminal(),
        regular.is_terminal(),
        null.is_terminal(),
        output_clone.is_terminal(),
    ];
    let mut report = String::new();
    for value in values {
        report.push(if value { '1' } else { '0' });
    }
    std::fs::write(&args[1], report).unwrap();
}
