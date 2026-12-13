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
    parser.add_argument("suites", nargs="*", default=["num", "error", "path", "thread", "time"])
    args = parser.parse_args()
    compiler = args.urc.resolve(strict=True)
    sysroot = args.sysroot.resolve(strict=True)
    prepared = json.loads((sysroot / "build-report.json").read_text())
    if not prepared.get("prepared"):
        parser.error("the upstream sysroot preparation did not complete")
    source_root = Path(prepared["rust_library"]) / "std/tests"
    if any(not re.fullmatch(r"[a-zA-Z0-9_-]+", suite) for suite in args.suites):
        parser.error("select the file stem of a standalone std test")
    sources = {suite: source_root / f"{suite}.rs" for suite in args.suites}
    if missing := [name for name, path in sources.items() if not path.is_file()]:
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
        for suite, source in [("harness", harness), *sources.items()]:
            result = {"suite": suite}
            for name, driver, flags in (
                ("rustc", "rustc", []),
                ("urc", str(compiler), ["--sysroot", str(sysroot), "-Cpanic=abort"]),
            ):
                executable = root / f"{name}-{suite}"
                built = run(
                    [driver, "--test", "--edition=2024", *flags, str(source), "-o", str(executable)],
                    root, env, 120,
                )
                result[name] = {"compile": built}
                if built["exit"] == 0 and not built["timeout"]:
                    executed = run([str(executable), "--test-threads", "1"], root, env, 60)
                    result[name].update(run=executed, tests=test_results(executed["stdout"]))
            stock, urc = result["rustc"], result["urc"]
            result["passed"] = (
                bool(stock.get("tests")) and stock.get("tests") == urc.get("tests")
                and all(
                    part.get("run", {}).get("exit") == 0 and not part["run"]["timeout"]
                    for part in (stock, urc)
                )
            )
            report["results"].append(result)
            count = len(urc.get("tests", {}))
            print(f"{'PASS' if result['passed'] else 'FAIL'} {suite} ({count} tests)", flush=True)
    report["passed"] = all(result["passed"] for result in report["results"])
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
