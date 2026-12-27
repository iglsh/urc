// Frames larger than the stack's guard page: an overflow has to hit it all the same.
use std::hint::black_box;
use std::process::Command;

#[inline(never)]
fn big(n: u8) -> u64 {
    let a = black_box([n; 100_000]);
    a.iter().map(|&b| u64::from(b)).sum()
}

#[inline(never)]
fn huge(n: u8, x: f64, y: u128) -> f64 {
    let a = black_box([n; 20_000_001]);
    f64::from(a[20_000_000]) + x + y as f64
}

#[inline(never)]
fn too_big() -> u8 {
    let a = black_box([1u8; 1 << 28]);
    a[1 << 27]
}

fn main() {
    if std::env::args().count() > 1 {
        println!("{}", too_big());
        return;
    }
    println!("{} {}", big(3), big(1));
    let thread = std::thread::Builder::new().stack_size(1 << 26);
    let thread = thread.spawn(|| huge(7, 0.5, 9)).unwrap();
    println!("{}", thread.join().unwrap());
    let unwound = std::panic::catch_unwind(|| {
        let a = black_box([1u8; 70_000]);
        if a[5] == 1 {
            std::panic::resume_unwind(Box::new(a[6]));
        }
    });
    println!("{:?}", unwound.unwrap_err().downcast_ref::<u8>());
    let exe = std::env::current_exe().unwrap();
    let output = Command::new(exe).arg("overflow").output().unwrap();
    let message = String::from_utf8_lossy(&output.stderr);
    println!("{} {}", output.status.success(), message.contains("overflowed its stack"));
}
