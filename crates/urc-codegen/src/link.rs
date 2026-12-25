//! Linking: runs the C compiler driver (`cc`, or `-C linker`) the way rustc does, which
//! finds the C runtime and libc and runs the linker (`-fuse-ld` picks hyprlnk or another).

mod direct;

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A linker in this executable: takes a command line, the name first, and gives the exit code.
pub type Embedded = fn(Vec<OsString>) -> i32;

pub struct LinkRequest<'a> {
    /// Producer-specific linker/SDK/driver environment for shared native jobs.
    pub environment: &'a [(String, String)],
    pub target: &'a urc_span::target::Target,
    pub objects: Vec<PathBuf>,
    pub output: &'a Path,
    pub linker: Option<&'a Path>,
    pub flavor: Option<&'a str>,
    pub args: &'a [String],
    pub libs: &'a [(String, String)],
    pub search_paths: &'a [(String, PathBuf)],
    /// `#![no_core]`/`#![no_std]` programs without the standard library's startup code still
    /// link with libc (they call `printf`).
    pub pie: bool,
    /// A C-compatible dynamic library rather than an executable.
    pub shared: bool,
    /// Where to keep how the C compiler calls the linker.
    pub cache: Option<&'a Path>,
    pub embedded: Option<Embedded>,
}

pub fn link(req: &LinkRequest<'_>) -> Result<(), String> {
    let linker = req
        .linker
        .map_or_else(|| PathBuf::from("cc"), Path::to_path_buf);
    let direct = req.flavor.is_some_and(|flavor| {
        matches!(
            flavor,
            "ld64.lld" | "ld64" | "darwin" | "darwin-lld" | "ld.lld" | "gnu-lld" | "ld"
        )
    });
    // A C driver supplies the SDK, libc and startup arguments. For a configured
    // raw linker (including Igel's embedded hyprlnk), let clang invoke that
    // linker with its native command line rather than passing driver flags to ld.
    let mut cmd = if direct {
        Command::new("cc")
    } else {
        Command::new(&linker)
    };
    // The Igel executable also hosts the compiler. Its child must enter the
    // linker, not recursively interpret ld's flags as a Rust compilation.
    cmd.envs(req.environment.iter().map(|(key, value)| (key, value)));
    cmd.env_remove("IGEL_URC");
    let apple = req.target.os == "macos";
    if apple {
        cmd.arg("-arch")
            .arg(if req.target.arch == urc_span::target::Arch::Aarch64 {
                "arm64"
            } else {
                "x86_64"
            });
    }
    cmd.args(&req.objects);
    cmd.arg("-o").arg(req.output);
    if req.shared {
        cmd.arg(if apple { "-dynamiclib" } else { "-shared" });
    } else if req.pie {
        cmd.arg("-pie");
    } else {
        cmd.arg("-no-pie");
    }
    if req.target.os == "linux" {
        cmd.arg("-Wl,-z,noexecstack");
    }
    for (kind, p) in req.search_paths {
        if kind == "native" || kind == "all" {
            cmd.arg(format!("-L{}", p.display()));
        } else if kind == "framework" {
            cmd.arg("-F").arg(p);
        }
    }
    for (kind, name) in req.libs {
        match kind.as_str() {
            "framework" => cmd.arg("-framework").arg(name),
            "static" if !apple => cmd.arg(format!("-l:lib{name}.a")),
            "static" => {
                // Darwin has no -Bstatic switch. Passing -lfoo could silently
                // select libfoo.dylib even when Rust explicitly requested static.
                let file = format!("lib{name}.a");
                let archive = req
                    .search_paths
                    .iter()
                    .filter(|(kind, _)| kind == "native" || kind == "all")
                    .map(|(_, path)| path.join(&file))
                    .find(|path| path.is_file())
                    .ok_or_else(|| {
                        format!("could not find static library `{file}` in native search paths")
                    })?;
                cmd.arg(archive)
            }
            _ => cmd.arg(format!("-l{name}")),
        };
    }
    if req.target.os == "linux" {
        // Floating-point remainder lowers to the C runtime's fmod/fmodf.
        cmd.arg("-lm");
    }
    for arg in req.args {
        if !direct || !arg.starts_with("-fuse-ld=") {
            cmd.arg(arg);
        }
    }
    if direct {
        cmd.arg(format!("-fuse-ld={}", linker.display()));
    }
    // A linker that isn't the C compiler's own can treat its caller in its own way.
    let driver = direct || req.linker.is_none();
    if apple
        && driver
        && let Some(cache) = req.cache
        && let Some(result) = direct::link(&cmd, &req.objects, req.output, cache, req.embedded)
    {
        return result;
    }
    run(cmd)
}

fn run(mut linker: Command) -> Result<(), String> {
    let name = Path::new(linker.get_program()).display().to_string();
    let out = linker
        .output()
        .map_err(|e| format!("couldn't run the linker `{name}`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "linking with `{name}` failed: {}\n{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}
