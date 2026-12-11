fn next(value: &mut u32) -> u32 {
    *value += 1;
    *value
}

#[derive(Debug)]
struct Named {
    value: u32,
}

fn main() {
    println!();
    eprintln!();
    println!("literal {{braces}}");
    let value = 42u32;
    println!("native {value} {value:#06x}");
    println!("{0} {0:X} {0:08b} {0:#o}", value);
    println!("{:+08} | {:^7} | {:<5}", -42i32, "abc", "z");
    let (width, precision) = (8usize, 3usize);
    println!("{text:*>width$.precision$}", text = "éabcd");
    println!("{:.*} {}", 3usize, "éabcd", "tail");
    let mut count = 0;
    println!("{1} {0} {1:x}", next(&mut count), next(&mut count));
    println!("evaluated {count}");
    println!("{:?} {:?}", Named { value: 42 }, [10u8, 11u8]);
    println!("{}", std::sync::PoisonError::new(()));
    let stdout = std::io::stdout();
    let stderr = std::io::stderr();
    let stdin = std::io::stdin();
    assert_eq!(format!("{stdin:?}"), "Stdin { .. }");
    assert_eq!(format!("{:?}", stdin.lock()), "StdinLock { .. }");
    let empty: std::sync::OnceLock<Result<(), u32>> = Default::default();
    assert!(empty.get().is_none());
    assert_eq!(format!("{stdout:?}"), "Stdout { .. }");
    assert_eq!(format!("{stderr:?}"), "Stderr { .. }");
    assert_eq!(format!("{:?}", stdout.lock()), "StdoutLock { .. }");
    assert_eq!(format!("{:?}", stderr.lock()), "StderrLock { .. }");
    let buffered = std::io::BufWriter::with_capacity(8, stdout);
    assert_eq!(
        format!("{buffered:?}"),
        "BufWriter { writer: Stdout { .. }, buffer: 0/8 }"
    );
    eprintln!("stderr {value}");
}
