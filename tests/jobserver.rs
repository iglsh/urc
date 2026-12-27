//! Compilers in a build take over the cores others leave free, and give them back.
#![cfg(unix)]

use std::fmt::Write;
use std::process::Command;

fn program(functions: usize) -> String {
    let mut source = String::new();
    for i in 0..functions {
        writeln!(
            source,
            "#[inline(never)] fn f{i}(n: u64) -> u64 {{ let v = vec![n; 3]; v.iter().sum::<u64>() ^ {i} }}"
        )
        .unwrap();
    }
    source.push_str("fn main() { let mut n = 1;\n");
    for i in 0..functions {
        writeln!(source, "n = f{i}(n) % 1_000_003;").unwrap();
    }
    source.push_str("println!(\"{n}\"); }\n");
    source
}

fn expected(functions: usize) -> String {
    let next = |n: u64, i: usize| (n * 3 ^ i as u64) % 1_000_003;
    format!("{}\n", (0..functions).fold(1, next))
}

/// Compiles in a build with that many tokens left and returns whether it worked.
fn compile(name: &str, source: &str, tokens: usize) -> Option<String> {
    let directory =
        std::env::temp_dir().join(format!("urc-jobserver-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("main.rs"), source).unwrap();
    let client = jobserver::Client::new(tokens).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_urc"));
    command
        .args(["--edition=2021", "main.rs"])
        .current_dir(&directory)
        .env("RAYON_NUM_THREADS", "1");
    client.configure(&mut command);
    let output = command.output().unwrap();
    assert_eq!(client.available().unwrap(), tokens, "tokens were lost");
    let result = output.status.success().then(|| {
        let output = Command::new(directory.join("main")).output().unwrap();
        String::from_utf8(output.stdout).unwrap()
    });
    std::fs::remove_dir_all(directory).unwrap();
    result
}

#[test]
fn uses_free_tokens_and_returns_them() {
    for tokens in [0, 1, 3, 20] {
        for functions in [3, 400] {
            let name = format!("{tokens}-{functions}");
            let printed = compile(&name, &program(functions), tokens);
            assert_eq!(printed, Some(expected(functions)), "{name}");
        }
    }
}

#[test]
fn returns_tokens_after_errors() {
    let source = program(400).replace("fn f399(n: u64) -> u64 {", "fn f399(n: u64) -> u64 { 'c';");
    let wrong = source.replace("let mut n = 1;", "let mut n = \"\";");
    assert_eq!(compile("wrong", &wrong, 4), None);
}
