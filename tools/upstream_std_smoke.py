#!/usr/bin/env python3
"""Compare native upstream std workloads with rustc at O0/O2 in both editions.

First run prepare_upstream_std.py. All compiler and executable processes have
deadlines. Generated programs use temporary files and loopback networking only.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import tempfile

from release_smoke import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--urc", type=Path, required=True)
    parser.add_argument("--sysroot", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    compiler = args.urc.resolve(strict=True)
    sysroot = args.sysroot.resolve(strict=True)
    report_path = args.report.resolve()
    report_path.parent.mkdir(parents=True, exist_ok=True)
    prepared = json.loads((sysroot / "build-report.json").read_text())
    if not prepared.get("prepared"):
        parser.error("the upstream sysroot preparation did not complete")
    report = {"urc": str(compiler), "compiler_sha256": hashlib.sha256(compiler.read_bytes()).hexdigest(),
              "sysroot": str(sysroot), "preparation": prepared, "results": []}
    env = dict(os.environ, URC_UPSTREAM_TEST="producer arguments work", RUSTC_BOOTSTRAP="1")
    for key in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "IGEL_URC_SYSROOT"):
        env.pop(key, None)
    fixture_dir = Path(__file__).resolve().parents[1] / "tests/programs"
    with tempfile.TemporaryDirectory(prefix="urc-upstream-smoke-") as temporary:
        root = Path(temporary)
        for name, driver in [("rustc", "rustc"), ("urc", str(compiler))]:
            for edition in ("2021", "2024"):
                for opt in ("0", "2"):
                    for fixture, cases in [
                        ("upstream_std", [(["exercise", str(root / "files")], 0, "upstream std exercise ok\n", ""),
                                          (["panic"], -signal.SIGABRT, "", "upstream panic hook\n")]),
                        ("upstream_start", [(["37"], 37, "upstream main returned\nreport 37\nbuffered output", "")]),
                        ("lazy_lock", [([], 0, "lazy lock ok\n", "")]),
                        ("network", [([], 0, "network ok\n", "")]),
                        ("float_math", [([], 0, "float math passed\n", "")]),
                    ]:
                        label = f"{name}-{edition}-O{opt}-{fixture}"
                        executable = root / label
                        command = [driver, f"--edition={edition}", f"-Copt-level={opt}", "-Cpanic=abort"]
                        if name == "urc":
                            command += ["--sysroot", str(sysroot)]
                        source = (fixture_dir.parent / "run-pass/float_math.rs" if fixture == "float_math"
                                  else fixture_dir / f"{fixture}.rs")
                        command += [str(source), "-o", str(executable)]
                        result = {"label": label, "compile": run(command, root, env, 120), "runs": []}
                        result["passed"] = result["compile"]["exit"] == 0 and not result["compile"]["timeout"]
                        if result["passed"]:
                            for arguments, exit_code, stdout, stderr in cases:
                                executed = run([str(executable)] + arguments, root, env, 30)
                                executed["passed"] = (not executed["timeout"] and executed["exit"] == exit_code
                                                      and executed["stdout"] == stdout and executed["stderr"] == stderr)
                                if arguments and arguments[0] == "exercise":
                                    executed["passed"] &= not (root / "files").exists()
                                result["runs"].append(executed)
                                result["passed"] &= executed["passed"]
                        report["results"].append(result)
                        report["passed"] = all(result["passed"] for result in report["results"])
                        report_path.write_text(json.dumps(report, indent=2) + "\n")
                        print(f'{"PASS" if result["passed"] else "FAIL"} {label}', flush=True)
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
