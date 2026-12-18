#!/usr/bin/env python3
"""Compare Rust's own standalone std tests with rustc and a prepared URC sysroot."""
import argparse
import json
import os
from pathlib import Path
import re
import tempfile

from release_smoke import run


def test_results(output):
    return {
        name.removesuffix(" - should panic"): status
        for name, status in re.findall(r"^test (.+?) \.\.\. (ok|ignored|FAILED)(?:,.*)?$", output, re.M)
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--urc", type=Path, required=True)
    parser.add_argument("--sysroot", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--program", action="append", default=[], metavar="STEM",
                        help="also compile and run a test with its own main")
    parser.add_argument("suites", nargs="*", default=["num", "error", "path", "thread", "time"])
    args = parser.parse_args()
    compiler = args.urc.resolve(strict=True)
    sysroot = args.sysroot.resolve(strict=True)
    prepared = json.loads((sysroot / "build-report.json").read_text())
    if not prepared.get("prepared"):
        parser.error("the upstream sysroot preparation did not complete")
    source_root = Path(prepared["rust_library"]) / "std/tests"
    names = [*args.suites, *args.program]
    if any(not re.fullmatch(r"[a-zA-Z0-9_-]+", name) for name in names):
        parser.error("select the file stem of a standalone std test")
    if len(set(names)) != len(names) or "harness" in names:
        parser.error("use distinct upstream test names")
    if missing := [name for name in names if not (source_root / f"{name}.rs").is_file()]:
        parser.error(f"standalone std tests not found: {', '.join(missing)}")
    env = dict(os.environ, RUSTC_BOOTSTRAP="1")
    for key in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "IGEL_URC_SYSROOT"):
        env.pop(key, None)
    report = {"preparation": prepared, "results": []}
    with tempfile.TemporaryDirectory(prefix="urc-upstream-tests-") as directory:
        root = Path(directory)
        harness = root / "harness.rs"
        harness.write_text('''
#[test]
fn result() -> Result<(), &'static str> { Ok(()) }
#[test]
#[should_panic(expected = "test panic payload")]
fn expected_panic() { panic!("test panic payload"); }
#[test]
#[ignore]
fn ignored() { panic!("this test should be ignored"); }
''')
        cases = [("harness", harness, True)]
        cases.extend((name, source_root / f"{name}.rs", name not in args.program) for name in names)
        for suite, source, harnessed in cases:
            result = {"suite": suite, "harnessed": harnessed}
            compile_args = ["--test"] if harnessed else []
            run_args = ["--test-threads", "1"] if harnessed else []
            for name, driver, flags in (
                ("rustc", "rustc", []),
                ("urc", str(compiler), ["--sysroot", str(sysroot), "-Cpanic=abort"]),
            ):
                executable = root / f"{name}-{suite}"
                built = run(
                    [driver, *compile_args, "--edition=2024", *flags, str(source), "-o", str(executable)],
                    root, env, 120,
                )
                result[name] = {"compile": built}
                if built["exit"] == 0 and not built["timeout"]:
                    executed = run([str(executable), *run_args], root, env, 60)
                    result[name]["run"] = executed
                    if harnessed:
                        result[name]["tests"] = test_results(executed["stdout"])
            stock, urc = result["rustc"], result["urc"]
            ran = all(
                part.get("run", {}).get("exit") == 0 and not part["run"]["timeout"]
                for part in (stock, urc)
            )
            if harnessed:
                result["passed"] = ran and bool(stock.get("tests")) and stock["tests"] == urc.get("tests")
                details = f"{len(urc.get('tests', {}))} tests"
            else:
                result["passed"] = ran and all(
                    stock["run"][stream] == urc["run"][stream] for stream in ("stdout", "stderr")
                )
                details = "program"
            report["results"].append(result)
            print(f"{'PASS' if result['passed'] else 'FAIL'} {suite} ({details})", flush=True)
    report["passed"] = all(result["passed"] for result in report["results"])
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
