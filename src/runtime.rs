//! The small platform adapter is compiled once per target/source revision.
//! It deliberately contains no compiler or language implementation.
use std::hash::{Hash, Hasher};
use std::path::PathBuf;
use urc_span::target::Target;

pub(crate) fn object(target: &Target) -> Result<Option<PathBuf>, String> {
    if !matches!(target.os.as_str(), "macos" | "linux") {
        return Ok(None);
    }
    let source = concat!(
        include_str!("../library/std/runtime/process.c"),
        "\n",
        include_str!("../library/std/runtime/unix.c"),
        "\n",
        include_str!("../library/std/runtime/net.c"),
        "\n#include <stdio.h>\n",
        include_str!("../library/std/runtime/tests.c")
    );
    let mut hash = std::collections::hash_map::DefaultHasher::new();
    source.hash(&mut hash);
    target.triple.hash(&mut hash);
    let directory = std::env::temp_dir().join("urc-platform-runtime");
    std::fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
    let output = directory.join(format!("{:016x}.o", hash.finish()));
    if output.is_file() {
        return Ok(Some(output));
    }
    compile(target, source, "c", &["-O2", "-fPIC"], &output)
        .map_err(|error| format!("could not compile platform runtime: {error}"))?;
    Ok(Some(output))
}

/// Assembles the program's `asm!`, `global_asm!` and naked functions.
pub(crate) fn assemble(target: &Target, source: &str) -> Result<PathBuf, String> {
    let mut hash = std::collections::hash_map::DefaultHasher::new();
    source.hash(&mut hash);
    target.triple.hash(&mut hash);
    let directory = std::env::temp_dir().join("urc-assembly");
    std::fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
    let output = directory.join(format!("{:016x}.o", hash.finish()));
    if output.is_file() {
        return Ok(output);
    }
    // rustc checks an instruction against the function's target features. The assembler
    // accepts everything instead: the program decides what it executes.
    let features: &[&str] = if target.arch_name == "aarch64" {
        &["-march=armv9.4-a+crypto+sha3+sm4+crc+fp16+rng+ls64+mops+sme2"]
    } else {
        &[]
    };
    compile(target, source, "s", features, &output)
        .map_err(|error| format!("could not assemble inline assembly: {error}"))?;
    Ok(output)
}

/// Links the assembled code into an object.
pub(crate) fn combine(
    target: &Target,
    object: &std::path::Path,
    assembly: &std::path::Path,
) -> Result<(), String> {
    let combined = object.with_extension("urc-combined.o");
    let result = driver(target)
        .args(["-r", "-nostdlib"])
        .arg(object)
        .arg(assembly)
        .arg("-o")
        .arg(&combined)
        .output()
        .map_err(|e| format!("couldn't run the linker: {e}"))?;
    if !result.status.success() {
        let _ = std::fs::remove_file(&combined);
        return Err(format!(
            "couldn't add inline assembly to the object: {}",
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    std::fs::rename(&combined, object).map_err(|e| e.to_string())
}

/// The C compiler driver for a target.
fn driver(target: &Target) -> std::process::Command {
    let cross = target.triple != Target::host().triple;
    let mut command = std::process::Command::new(if cross { "clang" } else { "cc" });
    if target.os == "macos" {
        command.args([
            "-arch",
            if target.arch_name == "aarch64" {
                "arm64"
            } else {
                "x86_64"
            },
        ]);
    } else if cross {
        command.arg(format!("--target={}", target.triple));
    }
    command
}

/// Runs the C compiler driver on generated source and publishes the object.
fn compile(
    target: &Target,
    source: &str,
    extension: &str,
    options: &[&str],
    output: &std::path::Path,
) -> Result<(), String> {
    // Separate work files allow concurrent compiler processes to populate the
    // immutable cache. Publication is an atomic rename of a complete object.
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let unique = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let temporary = output.with_extension(format!("{}-{unique}.o", std::process::id()));
    let input = temporary.with_extension(extension);
    std::fs::write(&input, source).map_err(|e| e.to_string())?;
    let mut command = driver(target);
    command.args(options).arg("-c");
    let result = command.arg(&input).arg("-o").arg(&temporary).output();
    let _ = std::fs::remove_file(&input);
    let result = result.map_err(|e| e.to_string())?;
    if !result.status.success() {
        let _ = std::fs::remove_file(&temporary);
        return Err(String::from_utf8_lossy(&result.stderr).into_owned());
    }
    std::fs::rename(&temporary, output).map_err(|e| e.to_string())
}
