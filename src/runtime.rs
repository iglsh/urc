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
    // Separate work files allow concurrent compiler processes to populate the
    // immutable cache. Publication is an atomic rename of a complete object.
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let unique = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let temporary = output.with_extension(format!("{}-{unique}.o", std::process::id()));
    let input = temporary.with_extension("c");
    std::fs::write(&input, source).map_err(|e| e.to_string())?;
    let cross = target.triple != Target::host().triple;
    let mut command = std::process::Command::new(if cross { "clang" } else { "cc" });
    command.args(["-O2", "-fPIC", "-c"]);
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
    let result = command.arg(&input).arg("-o").arg(&temporary).output();
    let _ = std::fs::remove_file(&input);
    let result = result.map_err(|e| format!("could not compile platform runtime: {e}"))?;
    if !result.status.success() {
        let _ = std::fs::remove_file(&temporary);
        return Err(format!(
            "could not compile platform runtime: {}",
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    std::fs::rename(&temporary, &output).map_err(|e| e.to_string())?;
    Ok(Some(output))
}
