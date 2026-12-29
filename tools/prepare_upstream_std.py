#!/usr/bin/env python3
"""Prepare a checked, source-backed upstream std sysroot for urc.

urc makes such a sysroot itself when it first uses a toolchain, without checking it;
this checks each crate on its own. Requires rust-src with its vendored dependencies.
The recipe targets Unix hosts.
No installed toolchain files are modified. Output retains absolute source paths;
it is a local development sysroot, not a relocatable binary distribution.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import sys

from release_smoke import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--urc", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True,
                        help="new or empty directory for the sysroot and build report")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--timeout", type=float, default=120)
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    compiler = args.urc.resolve(strict=True)
    output = args.output.resolve()
    if output.exists() and any(output.iterdir()):
        parser.error("--output must be new or empty; existing artifacts are never overwritten")
    output.mkdir(parents=True, exist_ok=True)
    report = {"compiler": str(compiler), "compiler_sha256": hashlib.sha256(compiler.read_bytes()).hexdigest(),
              "steps": [], "prepared": False, "panic": "unwind",
              "backtrace_symbolization": False, "native_tls": True}
    env = dict(os.environ)
    for key in list(env):
        if key.startswith("CARGO_") or key.startswith("URC_") or key in (
                "RUSTC", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "RUSTFLAGS",
                "OUT_DIR", "HOST", "TARGET", "STD_ENV_ARCH"):
            env.pop(key, None)

    def execute(label, command, cwd=output, environment=env):
        result = run([str(arg) for arg in command], cwd, environment, args.timeout)
        result["label"] = label
        report["steps"].append(result)
        (output / "build-report.json").write_text(json.dumps(report, indent=2) + "\n")
        passed = result["exit"] == 0 and not result["timeout"]
        print(f'{"PASS" if passed else "FAIL"} {label} ({result["seconds"]:.2f}s)', flush=True)
        if not passed:
            raise RuntimeError(result["stderr"] or result["stdout"] or "command timed out")
        return result["stdout"]

    try:
        report["rustc"] = execute("rustc version", [args.rustc, "-vV"])
        release = re.search(r"^release: (.+)$", report["rustc"], re.M).group(1)
        if release not in ("1.98.1", "1.101.0-beta.1", "1.102.0-nightly"):
            raise RuntimeError(f"no upstream std source recipe for Rust {release}")
        host = re.search(r"^host: (.+)$", report["rustc"], re.M).group(1)
        sysroot = Path(execute("rust source sysroot", [args.rustc, "--print", "sysroot"]).strip())
        library = sysroot / "lib/rustlib/src/rust/library"
        if not (library / "std/src/lib.rs").is_file():
            raise RuntimeError("rust-src is missing; install it with rustup component add rust-src")
        cfg = execute("target configuration", [compiler, "--target", host, "--print", "cfg"])
        if "unix" not in cfg.splitlines():
            raise RuntimeError("this upstream std recipe currently supports Unix targets")
        arch = re.search(r'^target_arch="([^"]+)"$', cfg, re.M).group(1)
        packages = {}
        for name in ("cfg-if", "getopts", "hashbrown", "libc", "rustc-demangle"):
            found = sorted((library / "vendor").glob(f"{name}-[0-9]*/Cargo.toml"))
            if not found:
                raise RuntimeError(f"rust-src is missing vendored sources: {name}")
            packages[name] = found[-1].parent
        interface_dir = output / "lib/rustlib" / host / "lib"
        interface_dir.mkdir(parents=True)
        entries = [
            ("core", library / "core", [], {}),
            ("alloc", library / "alloc", [], {"core": "core"}),
            ("cfg_if", packages["cfg-if"],
             ["rustc-dep-of-std"], {"core": "core"}),
            ("hashbrown", packages["hashbrown"],
             ["rustc-dep-of-std", "rustc-internal-api", "nightly", "core", "alloc"],
             {"core": "core", "alloc": "alloc"}),
            ("libc", packages["libc"],
             ["rustc-dep-of-std"], {"rustc_std_workspace_core": "core"}),
            ("rustc_demangle", packages["rustc-demangle"],
             ["rustc-dep-of-std"], {"core": "core"}),
            ("std_detect", library / "std_detect", [], {"core": "core", "alloc": "alloc", "libc": "libc"}),
            ("unwind", library / "unwind", [], {"core": "core", "libc": "libc"}),
            ("panic_abort", library / "panic_abort", [], {"core": "core"}),
            ("panic_unwind", library / "panic_unwind", [],
             {"core": "core", "alloc": "alloc", "libc": "libc", "unwind": "unwind"}),
            ("std", library / "std", [], {name: name for name in (
                "core", "alloc", "cfg_if", "hashbrown", "libc", "rustc_demangle",
                "std_detect", "unwind", "panic_abort", "panic_unwind")}),
            ("getopts", packages["getopts"],
             ["rustc-dep-of-std"], {"core": "core", "std": "std"}),
            ("test", library / "test", [],
             {"core": "core", "std": "std", "getopts": "getopts", "libc": "libc"}),
        ]
        for name, directory, features, dependencies in entries:
            manifest = (directory / "Cargo.toml").read_text()
            edition_match = re.search(r'^edition\s*=\s*"(\d+)"', manifest, re.M)
            edition = edition_match.group(1) if edition_match else "2015"
            command = [compiler, "--sysroot", sysroot, "--target", host,
                       "--crate-name", name, "--crate-type=lib", "--emit=metadata",
                       f"--edition={edition}", "--out-dir", interface_dir,
                       directory / "src/lib.rs"]
            for feature in features:
                command += ["--cfg", f'feature="{feature}"']
            if name == "std":
                command += ["--cfg", "backtrace_in_libstd"]
            for alias, dependency in dependencies.items():
                command += ["--extern", f"{alias}={interface_dir}/lib{dependency}.rmeta"]
            producer_env = dict(env, CARGO_MANIFEST_DIR=str(directory),
                                CARGO_PKG_NAME=name, STD_ENV_ARCH=arch,
                                RUSTC_BOOTSTRAP="1")
            execute(f"check {name}", command, directory, producer_env)
        report.update(prepared=True, host=host, rust_library=str(library),
                      interfaces={name: hashlib.sha256((interface_dir / f"lib{name}.rmeta").read_bytes()).hexdigest()
                                  for name, *_ in entries})
        (output / "build-report.json").write_text(json.dumps(report, indent=2) + "\n")
        print("Prepared checked source interfaces. Compile with:")
        print(shlex.join([str(compiler), "--sysroot", str(output), "input.rs"]))
        return 0
    except (OSError, RuntimeError, ValueError, AttributeError) as error:
        print(f"upstream std preparation failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
