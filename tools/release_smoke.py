#!/usr/bin/env python3
"""Exercise a generated Igel executable; exit nonzero for failed release gates.

Run from any directory with --igl /absolute/path/to/igl --report results.json.
Requires a Unix host, installed Rust toolchain and bundled compiler sources.
It uses only local path dependencies and a private cache, without network access.
"""
import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import time


def run(command, root, env, timeout):
    start = time.monotonic()
    child = subprocess.Popen(command, cwd=root, env=env, stdin=subprocess.DEVNULL,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             start_new_session=True)
    timed_out = False
    try:
        stdout, stderr = child.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        stdout, stderr = child.communicate(timeout=5)
    except BaseException:
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        child.wait()
        raise
    return dict(command=command, exit=child.returncode, timeout=timed_out,
                seconds=time.monotonic() - start,
                stdout=stdout.decode(errors="replace"), stderr=stderr.decode(errors="replace"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--igl", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--timeout", type=float, default=30)
    args = parser.parse_args()
    if os.name != "posix" or args.timeout <= 0:
        parser.error("requires a Unix host and a positive timeout")
    binary = args.igl.resolve(strict=True)
    report = args.report.resolve()
    report.parent.mkdir(parents=True, exist_ok=True)
    results = []
    with tempfile.TemporaryDirectory(prefix="urc-release-smoke-") as directory:
        root = Path(directory)
        (root / "Cargo.toml").write_text('[workspace]\nmembers=["helper","app"]\nresolver="2"\n')
        for name in ("helper", "app"):
            (root / name / "src").mkdir(parents=True)
            manifest = f'[package]\nname="{name}"\nversion="0.0.0"\nedition="2021"\n'
            if name == "app":
                manifest += '[dependencies]\nhelper={path="../helper"}\n'
            (root / name / "Cargo.toml").write_text(manifest)
        (root / "helper/src/lib.rs").write_text(
            'pub fn value()->u32{42}\n#[test]fn answer(){assert_eq!(value(),42);}\n')
        (root / "app/src/main.rs").write_text(
            'fn main(){assert_eq!(helper::value(),42);println!("native-cli-ok");}\n')
        env = dict(os.environ)
        for key in list(env):
            if key.startswith("IGEL_") or key in ("URC", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER",
                    "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_TARGET_DIR", "CARGO_BUILD_TARGET_DIR"):
                env.pop(key, None)
        env.update(IGEL_HOME=str(root / "home"), NO_COLOR="1", PAGER="cat", IGEL_PAGER="cat")
        for command in [
            ["--version"], ["help", "build"], ["locate-project"],
            ["metadata", "--offline", "--no-deps", "--format-version", "1"],
            ["tree", "--offline"],
            ["check", "--compiler", "urc", "--offline"],
            ["build", "--compiler", "urc", "--offline"],
            ["run", "-p", "app", "--compiler", "urc", "--offline"],
            ["test", "--compiler", "urc", "--offline"],
        ]:
            result = run([str(binary)] + command, root, env, args.timeout)
            result["passed"] = result["exit"] == 0 and not result["timeout"]
            result["passed"] &= "mimalloc: error:" not in result["stderr"]
            if command[0] == "run":
                result["passed"] &= "native-cli-ok" in result["stdout"]
            if command[0] == "metadata" and result["passed"]:
                try:
                    result["passed"] &= len(json.loads(result["stdout"])["packages"]) == 2
                except (ValueError, KeyError, TypeError):
                    result["passed"] = False
            results.append(result)
            report.write_text(json.dumps(dict(binary=str(binary), results=results), indent=2) + "\n")
            print(f'{"PASS" if result["passed"] else "FAIL"} {" ".join(command)} ({result["seconds"]:.2f}s)', flush=True)
        # Exercise the compiler host independently of loading bundled std. A
        # produced executable alone does not prove compiler cleanup succeeded.
        source = Path(__file__).resolve().parents[1] / "tests/run-pass/basic.rs"
        executable = root / "compiler-basic"
        result = run([str(binary), "__urc", "--edition=2021", "-Coverflow-checks=off",
                      str(source), "-o", str(executable)], root, env, args.timeout)
        result["passed"] = (result["exit"] == 0 and not result["timeout"]
                            and "mimalloc: error:" not in result["stderr"])
        results.append(result)
        report.write_text(json.dumps(dict(binary=str(binary), results=results), indent=2) + "\n")
        print(f'{"PASS" if result["passed"] else "FAIL"} compiler basic ({result["seconds"]:.2f}s)', flush=True)
        if result["passed"]:
            result = run([str(executable)], root, env, args.timeout)
            result["passed"] = (result["exit"] == 0 and not result["timeout"]
                                and result["stdout"] == source.with_suffix(".stdout").read_text()
                                and not result["stderr"])
        else:
            result = dict(command=[str(executable)], passed=False, skipped=True,
                          reason="compiler did not complete successfully")
        results.append(result)
        report.write_text(json.dumps(dict(binary=str(binary), results=results), indent=2) + "\n")
        print(f'{"PASS" if result["passed"] else "FAIL"} execute compiler basic', flush=True)
    return 0 if all(result["passed"] for result in results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
