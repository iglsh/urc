//! Native test driver. Each test runs in an isolated process; crashes are
//! failures, and only an explicit Rust-panic record satisfies should_panic.
use alloc_crate::string::{String, ToString};
use alloc_crate::vec::Vec;
use core::ffi::c_void;

pub struct Test {
    pub name: &'static str,
    pub function: fn() -> i32,
    pub ignored: bool,
    pub should_panic: bool,
    pub expected: Option<&'static str>,
}
#[repr(C)]
struct Capture {
    out: *mut u8,
    out_len: usize,
    panic: *mut u8,
    panic_len: usize,
}
unsafe extern "C" {
    fn __urc_test_active() -> i32;
    fn _exit(status: i32) -> !;
    fn __urc_test_panic(data: *const u8, len: usize);
    fn __urc_test_run(
        function: unsafe extern "C" fn(*mut c_void) -> i32,
        data: *mut c_void,
        result: *mut Capture,
        status: *mut i32,
        nocapture: i32,
    ) -> i32;
    fn free(data: *mut c_void);
}
pub(crate) fn record_panic(message: Option<core::fmt::Arguments<'_>>) -> bool {
    if unsafe { __urc_test_active() } == 0 {
        return false;
    }
    if let Some(message) = message {
        let message = alloc_crate::fmt::format(message);
        unsafe { __urc_test_panic(message.as_ptr(), message.len()) };
    } else {
        unsafe { __urc_test_panic(core::ptr::null(), 0) };
    }
    true
}
// Finish separately so installed hooks run after recording the original panic.
pub(crate) fn finish_panic() {
    if unsafe { __urc_test_active() } != 0 {
        unsafe { _exit(101) }
    }
}

pub fn outcome<R: crate::process::Termination>(value: R) -> i32 {
    value.report().to_i32()
}
unsafe extern "C" fn invoke(data: *mut c_void) -> i32 {
    (unsafe { &*data.cast::<Test>() }.function)()
}
fn usage_error(message: &str) -> ! {
    crate::eprintln!("error: {message}");
    crate::process::exit(2)
}
fn bytes(data: *const u8, len: usize) -> Vec<u8> {
    if len == 0 {
        Vec::new()
    } else {
        unsafe { core::slice::from_raw_parts(data, len) }.to_vec()
    }
}

pub fn run(tests: &[Test]) -> ! {
    let args = crate::env::args().skip(1).collect::<Vec<_>>();
    let (
        mut list,
        mut exact,
        mut only_ignored,
        mut include_ignored,
        mut nocapture,
        mut show_output,
    ) = (false, false, false, false, false, false);
    let mut filters = Vec::new();
    let mut skips = Vec::new();
    let mut index = 0;
    while index < args.len() {
        let arg = &args[index];
        index += 1;
        match arg.as_str() {
            "--list" => list = true,
            "--exact" => exact = true,
            "--ignored" => only_ignored = true,
            "--include-ignored" => include_ignored = true,
            "--nocapture" | "--no-capture" => nocapture = true,
            "--show-output" => show_output = true,
            "--quiet" | "-q" | "--test" => {}
            "--help" | "-h" => {
                crate::println!(
                    "Native tests: [FILTER] [--exact] [--skip FILTER] [--list] [--ignored] [--include-ignored] [--nocapture] [--test-threads N]"
                );
                crate::process::exit(0);
            }
            "--skip" => {
                if index == args.len() {
                    usage_error("--skip needs a filter");
                }
                skips.push(args[index].clone());
                index += 1;
            }
            "--test-threads" | "--format" | "--color" => {
                if index == args.len() {
                    usage_error("option needs a value");
                }
                let value = &args[index];
                index += 1;
                if arg == "--test-threads"
                    && value.parse::<usize>().ok().filter(|n| *n > 0).is_none()
                {
                    usage_error("test threads must be positive");
                }
                if arg == "--format" && value != "pretty" && value != "terse" {
                    usage_error("supported test formats: pretty, terse");
                }
            }
            _ if arg.starts_with("--skip=") => skips.push(arg[7..].to_string()),
            _ if arg.starts_with("--test-threads=") => {
                if arg[15..].parse::<usize>().ok().filter(|n| *n > 0).is_none() {
                    usage_error("test threads must be positive");
                }
            }
            _ if arg == "--format=terse"
                || arg == "--format=pretty"
                || arg.starts_with("--color=") => {}
            _ if arg.starts_with('-') => usage_error("unsupported test-runner option"),
            _ => filters.push(arg.clone()),
        }
    }
    let matches = |name: &str, filter: &String| {
        if exact {
            name == filter.as_str()
        } else {
            name.contains(filter.as_str())
        }
    };
    let selected = tests
        .iter()
        .filter(|test| {
            (filters.is_empty() || filters.iter().any(|filter| matches(test.name, filter)))
                && !skips.iter().any(|filter| matches(test.name, filter))
                && (!only_ignored || test.ignored)
        })
        .collect::<Vec<_>>();
    if list {
        for test in &selected {
            crate::println!("{}: test", test.name);
        }
        crate::process::exit(0);
    }
    let start = crate::time::Instant::now();
    let (mut passed, mut failed, mut ignored) = (0usize, 0usize, 0usize);
    let mut failures = Vec::new();
    crate::println!("\nrunning {} tests", selected.len());
    for test in &selected {
        if test.ignored && !include_ignored && !only_ignored {
            ignored += 1;
            crate::println!("test {} ... ignored", test.name);
            continue;
        }
        let mut capture = Capture {
            out: core::ptr::null_mut(),
            out_len: 0,
            panic: core::ptr::null_mut(),
            panic_len: 0,
        };
        let mut status = 0;
        let result = unsafe {
            __urc_test_run(
                invoke,
                *test as *const Test as *mut c_void,
                &mut capture,
                &mut status,
                nocapture as i32,
            )
        };
        if result < 0 {
            crate::eprintln!(
                "could not start test {}: {}",
                test.name,
                crate::io::Error::last_os_error()
            );
            crate::process::exit(101);
        }
        let output = bytes(capture.out, capture.out_len);
        let panic = bytes(capture.panic, capture.panic_len);
        unsafe {
            free(capture.out.cast());
            free(capture.panic.cast());
        }
        let panicked = panic.first() == Some(&b'P');
        let panic_message = panic.strip_prefix(b"PS").map(String::from_utf8_lossy);
        let ok = if test.should_panic {
            panicked
                && test.expected.map_or(true, |expected| {
                    panic_message
                        .as_ref()
                        .is_some_and(|message| message.contains(expected))
                })
        } else {
            !panicked && status == 0
        };
        if ok {
            passed += 1;
            crate::println!("test {} ... ok", test.name);
        } else {
            failed += 1;
            failures.push(test.name);
            crate::println!("test {} ... FAILED", test.name);
        }
        if (!ok || show_output) && !output.is_empty() {
            crate::println!(
                "---- {} output ----\n{}",
                test.name,
                String::from_utf8_lossy(&output)
            );
        }
        if !ok && panicked {
            crate::println!("{}", panic_message.as_deref().unwrap_or("Box<dyn Any>"));
        }
        if !ok && test.should_panic && !panicked {
            crate::println!("test did not panic as expected (status {})", status);
        }
        if !ok && status & 127 != 0 {
            crate::println!("test terminated by signal {}", status & 127);
        }
    }
    if !failures.is_empty() {
        crate::println!("\nfailures:");
        for name in failures {
            crate::println!("    {}", name);
        }
    }
    crate::println!(
        "\ntest result: {}. {} passed; {} failed; {} ignored; 0 measured; {} filtered out; finished in {:.2}s\n",
        if failed == 0 { "ok" } else { "FAILED" },
        passed,
        failed,
        ignored,
        tests.len() - selected.len(),
        start.elapsed().as_secs_f64()
    );
    crate::process::exit(if failed == 0 { 0 } else { 101 })
}
