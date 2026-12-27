#!/usr/bin/env python3
"""Compares urc's linter with clippy on real crates, by lint and line.

    lint_crates.py REGISTRY [-v LINT] [-n COUNT] [-W GROUP]... [NAME...]

Takes the crates under REGISTRY that need no others, copies them to WORK ($LINT_CRATES, or a
folder in the system's temporary one) and runs the toolchain's clippy-driver and urc on them.
What clippy found is kept there.
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

try:
    import tomllib
except ImportError:
    from pip._vendor import tomli as tomllib

ROOT = Path(__file__).resolve().parent.parent
URC = ROOT / "target/debug/urc"
WORK = Path(os.environ.get("LINT_CRATES", Path(tempfile.gettempdir()) / "urc-lint-crates"))
THREADS = int(os.environ.get("LINT_UI_THREADS", "2"))


def supported():
    table = (ROOT / "crates/urc-lint/src/lint/table.rs").read_text()
    rows = re.findall(r"^    \w+ (\w+) true (\w+),$", table, re.M)
    return {name if group.startswith("Rustc") else f"clippy::{name}" for group, name in rows}


class Crate:
    def __init__(self, folder):
        self.name = folder.name
        manifest = tomllib.loads((folder / "Cargo.toml").read_text())
        package = manifest["package"]
        lib = manifest.get("lib", {})
        self.root = folder / lib.get("path", "src/lib.rs")
        self.crate = lib.get("name", package["name"]).replace("-", "_")
        self.edition = str(package.get("edition", "2015"))
        self.rust_version = str(package.get("rust-version", ""))
        self.version = package["version"]
        needed = [d for d in manifest.get("dependencies", {}).values()
                  if not (isinstance(d, dict) and d.get("optional"))]
        targets = [t for t in manifest.get("target", {}).values() if t.get("dependencies")]
        self.usable = not needed and not targets and not lib.get("proc-macro") and self.root.exists() \
            and not (folder / "build.rs").exists() and "path" in lib | {"path": 1}
        features, left = manifest.get("features", {}), ["default"]
        self.features = set()
        while left:
            feature = left.pop()
            if feature.startswith("dep:") or "/" in feature:
                self.usable = False
            if feature in features and feature not in self.features and "/" not in feature:
                self.features.add(feature)
                left += features[feature]

    def run(self, compiler, extra):
        out = tempfile.mkdtemp(dir=WORK)
        env = {k: v for k, v in os.environ.items() if not k.startswith("CARGO")}
        major, minor, patch = (re.split(r"[-+]", self.version)[0].split(".") + ["0", "0"])[:3]
        env |= {"RUSTC_ICE": "0", "CARGO_MANIFEST_DIR": str(self.root.parent.parent), "CARGO_PKG_VERSION": self.version,
                "CARGO_PKG_NAME": self.crate, "CARGO_PKG_RUST_VERSION": self.rust_version,
                "CARGO_PKG_VERSION_MAJOR": major, "CARGO_PKG_VERSION_MINOR": minor,
                "CARGO_PKG_VERSION_PATCH": patch}
        command = ["nice", *map(str, compiler), str(self.root), f"--crate-name={self.crate}", "--crate-type=lib",
                   f"--edition={self.edition}", "--error-format=json", "--emit=metadata", "--out-dir", out,
                   *(f'--cfg=feature="{f}"' for f in sorted(self.features)), *extra]
        start = time.time()
        try:
            done = subprocess.run(command, capture_output=True, text=True, errors="replace", env=env, timeout=120)
        except subprocess.TimeoutExpired:
            return [], "timeout", 120
        finally:
            shutil.rmtree(out, ignore_errors=True)
        took = time.time() - start
        found, broken = [], None
        for line in done.stderr.splitlines():
            if not line.startswith("{"):
                if "panicked at" in line:
                    broken = line
                continue
            message = json.loads(line)
            code = (message.get("code") or {}).get("code")
            spans = [s for s in message.get("spans", []) if s["is_primary"]]
            if not code or re.fullmatch(r"E\d{4}", code):
                if message.get("level") == "error" and "abort" not in message["message"]:
                    broken = broken or message["message"]
                continue
            for span in spans[:1]:
                found.append((code, os.path.relpath(span["file_name"], self.root.parent.parent), span["line_start"]))
        return found, broken, took


def main():
    arguments = sys.argv[1:]

    def option(name, default=None):
        if name not in arguments:
            return default
        at = arguments.index(name)
        value = arguments[at + 1]
        del arguments[at:at + 2]
        return value

    verbose, count = option("-v"), int(option("-n", "60"))
    groups = []
    while group := option("-W"):
        groups.append(f"-W{group}")
    registry, *names = arguments
    WORK.mkdir(parents=True, exist_ok=True)
    crates = []
    # The newest version of each.
    newest = {}
    for folder in Path(registry).iterdir():
        if match := re.fullmatch(r"(.+?)-(\d+)\.(\d+)\.(\d+)(.*)", folder.name):
            name, *version = match.groups()
            newest[name] = max(newest.get(name, ([], folder)), ([*map(int, version[:3])], folder))
    for _, folder in sorted(newest.values(), key=lambda found: found[1].name):
        if names and not any(folder.name.startswith(name) for name in names) or not (folder / "Cargo.toml").exists():
            continue
        try:
            if not Crate(folder).usable:
                continue
        except (KeyError, tomllib.TOMLDecodeError):
            continue
        copy = WORK / "src" / folder.name
        if not copy.exists():
            shutil.copytree(folder, copy, ignore=shutil.ignore_patterns("target", "benches", "tests"))
        crates.append(Crate(copy))
        if len(crates) == count:
            break
    key = "".join(groups).replace(":", "_") or "default"

    def expected(crate):
        kept = WORK / f"expected-{key}" / f"{crate.name}.json"
        if kept.exists():
            found, broken, took = json.loads(kept.read_text())
            return [tuple(f) for f in found], broken, took
        result = crate.run(["clippy-driver"], groups)
        kept.parent.mkdir(exist_ok=True)
        kept.write_text(json.dumps(result))
        return result

    with ThreadPoolExecutor(THREADS) as pool:
        wanted = list(pool.map(expected, crates))
        got = list(pool.map(lambda crate: crate.run([URC, "--urc-lint"], groups), crates))
    lints, scores, lacking = supported(), defaultdict(Counter), Counter()
    seconds, compared = [0, 0], 0
    for crate, (want, want_broken, a), (have, have_broken, b) in zip(crates, wanted, got):
        if want_broken or have_broken:
            print(f"  {crate.name}: {'clippy' if want_broken else 'urc'}: {(want_broken or have_broken)[:140]}")
            continue
        compared += 1
        if b > 1.5 * a + 0.2:
            print(f"  {crate.name}: slow, {b:.1f} s, clippy {a:.1f} s")
        seconds[0] += a
        seconds[1] += b
        lacking.update(f[0] for f in want if f[0] not in lints)
        want = Counter(f for f in want if f[0] in lints)
        have = Counter(f for f in have if f[0] in lints)
        for kind, found in ("matched", want & have), ("missed", want - have), ("false", have - want):
            for (lint, file, line), times in found.items():
                scores[lint][kind] += times
                if kind != "matched" and verbose and (verbose == "all" or verbose in lint or verbose == kind):
                    path = crate.root.parent.parent / file
                    source = path.read_text(errors="replace").splitlines()[line - 1] if path.exists() else ""
                    print(f"{kind:>7} {lint.removeprefix('clippy::')} {path}:{line}: {source.strip()[:100]}")
    total = Counter()
    for lint, score in sorted(scores.items(), key=lambda s: (-s[1]["false"], -s[1]["missed"])):
        total.update(score)
        print(f"{lint:<48} matched {score['matched']:>4}  missed {score['missed']:>4}  false {score['false']:>4}")
    print("not supported:", ", ".join(f"{name.removeprefix('clippy::')} {n}" for name, n in lacking.most_common(60)))
    print(f"{compared} of {len(crates)} crates; matched {total['matched']}, missed {total['missed']}, "
          f"false {total['false']}, of lints without a rule {sum(lacking.values())}; "
          f"clippy {seconds[0]:.1f} s, urc {seconds[1]:.1f} s")


main()
