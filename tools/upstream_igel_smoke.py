#!/usr/bin/env python3
"""Check upstream std selection, host tools and cache invalidation through Igel.

Requires a sysroot from prepare_upstream_std.py. Uses only local packages,
loopback Unix sockets and a private cache. All child processes have deadlines.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile

from release_smoke import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--igl", type=Path, required=True)
    parser.add_argument("--urc", type=Path, required=True)
    parser.add_argument("--sysroot", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    igl = args.igl.resolve(strict=True)
    compiler = args.urc.resolve(strict=True)
    sysroot = args.sysroot.resolve(strict=True)
    preparation = json.loads((sysroot / "build-report.json").read_text())
    if not preparation.get("prepared"):
        parser.error("the upstream sysroot preparation did not complete")
    report_path = args.report.resolve()
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report = {"igl_sha256": hashlib.sha256(igl.read_bytes()).hexdigest(),
              "compiler_sha256": hashlib.sha256(compiler.read_bytes()).hexdigest(),
              "sysroot": str(sysroot), "preparation": preparation, "results": []}
    environment = dict(os.environ)
    for key in list(environment):
        if key.startswith("IGEL_") or key.startswith("URC") or key in (
                "RUSTC", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "RUSTFLAGS",
                "CARGO_ENCODED_RUSTFLAGS", "CARGO_TARGET_DIR", "CARGO_BUILD_TARGET"):
            environment.pop(key, None)

    def record(label, command, root, env, timeout=120, cached=None, stdout=None):
        result = run([str(arg) for arg in command], root, env, timeout)
        result.update(label=label, passed=result["exit"] == 0 and not result["timeout"])
        if cached is not None:
            result["passed"] &= ("0 compiled" in result["stderr"]) == cached
        if stdout is not None:
            result["passed"] &= result["stdout"] == stdout and not result["stderr"]
        report["results"].append(result)
        report["passed"] = all(item["passed"] for item in report["results"])
        report_path.write_text(json.dumps(report, indent=2) + "\n")
        print(f'{"PASS" if result["passed"] else "FAIL"} {label}', flush=True)
        return result["passed"]

    with tempfile.TemporaryDirectory(prefix="urc-upstream-igel-") as temporary:
        for batch in ("1", "0"):
            root = Path(temporary) / f"batch{batch}"
            for package in ("app", "helper", "macros"):
                (root / package / "src").mkdir(parents=True)
            (root / "Cargo.toml").write_text('[workspace]\nmembers=["app","helper","macros"]\nresolver="2"\n')
            (root / "helper/Cargo.toml").write_text('[package]\nname="helper"\nversion="0.0.0"\nedition="2024"\n')
            (root / "helper/src/lib.rs").write_text('pub fn value()->u32 {42}\n')
            (root / "macros/Cargo.toml").write_text('[package]\nname="macros"\nversion="0.0.0"\nedition="2024"\n[lib]\nproc-macro=true\n')
            (root / "macros/src/lib.rs").write_text('''
extern crate proc_macro;
#[proc_macro]
pub fn answer(_: proc_macro::TokenStream)->proc_macro::TokenStream {
    "42u32".parse().unwrap()
}
''')
            (root / "app/Cargo.toml").write_text('''[package]
name="upstream-app"
version="0.0.0"
edition="2024"
[dependencies]
helper={path="../helper"}
macros={path="../macros"}
[build-dependencies]
helper={path="../helper"}
''')
            (root / "app/build.rs").write_text('''
fn main() {
    assert_eq!(helper::value(), 42);
    let out = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    std::fs::write(out.join("generated.rs"), "42u32").unwrap();
    println!("cargo:rustc-env=UPSTREAM_HOST_PROBE=passed");
}
''')
            (root / "app/src/main.rs").write_text('''
use std::io::{Read, Write};
fn main() {
    assert_eq!(env!("UPSTREAM_HOST_PROBE"), "passed");
    assert_eq!(include!(concat!(env!("OUT_DIR"), "/generated.rs")), macros::answer!());
    assert_eq!(helper::value(), macros::answer!());
    let (mut left, mut right) = std::os::unix::net::UnixStream::pair().unwrap();
    left.write_all(b"std").unwrap();
    let mut bytes = [0u8; 3];
    right.read_exact(&mut bytes).unwrap();
    assert_eq!(&bytes, b"std");
    println!("upstream Igel ok");
}
''')
            # Change only a private copy. Rebase its absolute interface paths
            # so automatic core discovery and std dependencies share identity;
            # producer source paths continue to name the installed sources.
            selected = root / "sysroot"
            shutil.copytree(sysroot / "lib", selected / "lib")
            for interface in selected.rglob("*.rmeta"):
                interface.write_text(interface.read_text().replace(str(sysroot), str(selected)))
            env = dict(environment, URC=str(compiler), IGEL_HOME=str(root / "home"),
                       IGEL_URC_BATCH=batch, IGEL_URC_SYSROOT=str(selected),
                       CARGO_ENCODED_RUSTFLAGS="-Cpanic=abort", NO_COLOR="1")
            build = [igl, "build", "--compiler", "urc", "--offline"]
            executable = root / ".igel/target/debug/upstream-app"
            label = f"batch{batch}"
            if not record(f"{label} build with host tools", build, root, env, cached=False):
                continue
            record(f"{label} execute", [executable], root, env, 20, stdout="upstream Igel ok\n")
            record(f"{label} cached build", build, root, env, cached=True)
            interface = selected / "lib/rustlib" / preparation["host"] / "lib/libstd.rmeta"
            with interface.open("a") as stream:
                stream.write("cfg=urc_sysroot_cache_probe\n")
            record(f"{label} changed std interface rebuilds", build, root, env, cached=False)
            record(f"{label} execute after rebuild", [executable], root, env, 20,
                   stdout="upstream Igel ok\n")
            record(f"{label} rebuilt result is cached", build, root, env, cached=True)
    return 0 if report.get("passed") else 1


if __name__ == "__main__":
    raise SystemExit(main())
