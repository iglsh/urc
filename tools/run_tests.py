#!/usr/bin/env python3
"""Run the compiler's whole test suite with the test binaries in parallel.

Builds into its own target directory, so rebuilding the compiler during a run cannot
swap the executable under test. Arguments select test binaries by name; none means all.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*")
    parser.add_argument("--target-dir", type=Path, default=ROOT / "target/test-runner")
    parser.add_argument("--jobs", type=int, default=max(2, (os.cpu_count() or 4) // 3))
    args = parser.parse_args()
    env = dict(os.environ, CARGO_TARGET_DIR=str(args.target_dir))
    build = subprocess.run(
        ["cargo", "test", "--offline", "--workspace", "--all-targets", "--no-run",
         "--message-format=json-render-diagnostics"],
        cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if build.returncode:
        print(build.stderr, file=sys.stderr)
        return 1
    tests = []
    for line in build.stdout.splitlines():
        message = json.loads(line)
        if message.get("executable") and message.get("profile", {}).get("test"):
            name = message["target"]["name"]
            if not args.names or name in args.names:
                tests.append((name, message["executable"], Path(message["manifest_path"]).parent))
    # The longest one first keeps the end of the run from waiting on it.
    tests.sort(key=lambda test: test[0] != "run_pass")

    def execute(test):
        name, executable, directory = test
        start = time.monotonic()
        result = subprocess.run([executable, "--test-threads=4"], cwd=directory, env=env,
                                capture_output=True, text=True, errors="replace")
        return name, result, time.monotonic() - start

    passed = 0
    failures = []
    with ThreadPoolExecutor(args.jobs) as pool:
        for name, result, seconds in pool.map(execute, tests):
            count = sum(map(int, re.findall(r"^test result: .*?(\d+) passed", result.stdout, re.M)))
            passed += count
            if count or result.returncode:
                print(f'{"FAIL" if result.returncode else "ok  "} {name}: {count} passed ({seconds:.1f}s)', flush=True)
            if result.returncode:
                failures.append((name, result.stdout + result.stderr))
    for name, output in failures:
        print(f"\n=== {name}\n{output}")
    print(f"{passed} tests passed, {len(failures)} test binaries failed")
    return bool(failures)


if __name__ == "__main__":
    raise SystemExit(main())
