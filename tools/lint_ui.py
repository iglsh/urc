#!/usr/bin/env python3
"""Compares urc's linter with clippy on clippy's UI tests, by lint and line.

    lint_ui.py CLIPPY_CHECKOUT REGISTRY [-v LINT] [FILTER...]
    lint_ui.py --rustc RUST_CHECKOUT REGISTRY [-v LINT] [FILTER...]

With --rustc it's the lints of rustc itself, on its own tests of them.

REGISTRY holds the unpacked sources of `syn`, `quote` and what they need. clippy-driver of the
active toolchain says what is expected; that and the auxiliary crates are kept in WORK
($LINT_UI, or a folder in the system's temporary one). Nothing is written elsewhere.
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
URC = ROOT / "target/debug/urc"
os.environ["RUSTC_ICE"] = "0"
OF_RUSTC = "--rustc" in sys.argv
FOLDERS = ["lint", "liveness", "reachable", "unused-crate-deps", "deprecation", "pattern/usefulness", "suggestions"]
WORK = Path(os.environ.get("LINT_UI", Path(tempfile.gettempdir()) / ("urc-lint-ui-rustc" if OF_RUSTC else "urc-lint-ui")))
THREADS = int(os.environ.get("LINT_UI_THREADS", "2"))
ENV = {k: v for k, v in os.environ.items() if not k.startswith("CARGO")} | {"RUSTC_BOOTSTRAP": "1"}


def supported():
    table = (ROOT / "crates/urc-lint/src/lint/table.rs").read_text()
    rows = re.findall(r"^    \w+ (\w+) true (\w+),$", table, re.M)
    return {name if group.startswith("Rustc") else f"clippy::{name}": group for group, name in rows}


def run(command, timeout=60, **more):
    try:
        return subprocess.run(["nice"] + [str(c) for c in command], capture_output=True, text=True,
                              errors="replace", env=ENV, timeout=timeout, **more)
    except subprocess.TimeoutExpired:
        return None


def dependencies(registry):
    """Builds `syn` and `quote` for the procedural macros. Returns flags for them."""
    folder = WORK / "deps"
    flags = folder / "flags.json"
    if flags.exists():
        return json.loads(flags.read_text())
    if folder.exists():
        shutil.rmtree(folder)
    folder.mkdir(parents=True)

    def latest(name, major):
        found = [p for p in registry.glob(f"{name}-{major}.*") if re.search(r"-[\d.]+$", p.name)]
        return max(found, key=lambda p: [int(n) for n in p.name.rsplit("-", 1)[1].split(".")])

    built = []
    crates = [("unicode-ident", 1, []), ("proc-macro2", 1, ["proc-macro"]), ("quote", 1, ["proc-macro"]),
              ("syn", 2, ["full", "parsing", "printing", "derive", "clone-impls", "proc-macro", "visit",
                          "visit-mut", "extra-traits"])]
    for name, major, features in crates:
        source = folder / "src" / name
        shutil.copytree(latest(name, major), source)
        crate = name.replace("-", "_")
        cfgs = [f'--cfg=feature="{f}"' for f in features]
        if name == "proc-macro2":
            cfgs += ["--cfg=wrap_proc_macro", "--cfg=span_locations", "--cfg=proc_macro_span_location",
                     "--cfg=proc_macro_span_file"]
        done = run(["rustc", "--crate-name", crate, "--crate-type=rlib", "--edition=2021", "-Copt-level=1",
                    "--cap-lints=allow", source / "src/lib.rs", "--out-dir", folder, f"-L{folder}",
                    *cfgs, *built], timeout=600)
        if done.returncode:
            sys.exit(f"{name}: {done.stderr}")
        built.append(f"--extern={crate}={folder}/lib{crate}.rlib")
    flags.write_text(json.dumps(built + [f"-Ldependency={folder}"]))
    return json.loads(flags.read_text())


class Test:
    def __init__(self, path, root):
        self.path, self.name = path, str(path.relative_to(root))
        text = path.read_text()
        head = re.findall(r"^\s*//@\s*([\w-]+)(?::\s*(.*))?$", text, re.M)
        self.edition, self.flags, self.aux = "2015" if OF_RUSTC else "2024", [], []
        self.skip = None
        for key, value in head:
            if key == "edition":
                self.edition = value.strip().split("..")[0]
            elif key == "compile-flags":
                self.flags += value.split()
            elif key == "aux-build":
                self.aux.append(value.strip())
            elif key in ("revisions", "only-target"):
                self.skip = key

    def arguments(self, aux):
        out = [str(self.path), f"--edition={self.edition}", "--error-format=json", "-Ainternal_features",
               *([] if OF_RUSTC else ["-Dwarnings", "-Aunused"]), "--crate-type=" + ("bin" if self.is_bin() else "lib"),
               "--emit=metadata", f"-L{aux}", *self.flags]
        for name in self.aux:
            stem = name.removeprefix("proc-macro:").removesuffix(".rs")
            for file in aux.glob(f"lib{stem}.*"):
                if file.suffix in (".rlib", ".dylib", ".so"):
                    out.append(f"--extern={stem}={file}")
        return out

    def is_bin(self):
        return re.search(r"^\s*(pub )?(async )?fn main\(", self.path.read_text(), re.M) or \
            "#![no_main]" in self.path.read_text()


def auxiliary(tests, root, compiler, deps):
    """The crates that tests use, as `compiler` builds them."""
    folder = WORK / f"aux-{Path(compiler).name}"
    folder.mkdir(parents=True, exist_ok=True)
    sources = {(t.path.parent if OF_RUSTC else root) / "auxiliary" / name.removeprefix("proc-macro:")
               for t in tests for name in t.aux}
    for source in sorted(sources):
        name = source.name
        if not source.exists():
            continue
        is_macro = "extern crate proc_macro" in source.read_text() or name.startswith("proc_macro")
        stem = source.stem
        if list(folder.glob(f"lib{stem}.*")):
            continue
        if is_macro and compiler != "rustc":
            for file in (WORK / "aux-rustc").glob(f"lib{stem}.*"):
                shutil.copy(file, folder)
            continue
        kind = "proc-macro" if is_macro else "rlib"
        done = run([compiler, source, f"--crate-name={stem}", f"--crate-type={kind}", "--edition=2024",
                    "--cap-lints=allow", "--out-dir", folder, f"-L{folder}", *deps])
        if done is None or done.returncode:
            print(f"aux {name} ({compiler}): {done and done.stderr[:300]}")
    return folder


def findings(done):
    """(lint, line) of each diagnostic, and whether an error isn't of a lint."""
    out, broken = [], None
    for line in done.stderr.splitlines():
        if not line.startswith("{"):
            if line.startswith("error") and "abort" not in line:
                broken = broken or line
            continue
        message = json.loads(line)
        if message.get("$message_type", "diagnostic") != "diagnostic" or "code" not in message:
            continue
        code = (message["code"] or {}).get("code")
        spans = [s for s in message["spans"] if s["is_primary"]]
        if not code or re.fullmatch(r"E\d{4}", code):
            if message["level"] == "error" and "abort" not in message["message"]:
                broken = broken or message["message"]
            continue
        # Of code that a macro made, the line of its outermost call.
        for span in spans[:1]:
            while OF_RUSTC and span["expansion"] and not Path(span["file_name"]).is_relative_to(Path(sys.argv[2])):
                span = span["expansion"]["span"]
            out.append((code, span["line_start"], os.path.basename(span["file_name"])))
    if "panicked at" in done.stderr:
        broken = "panic: " + re.search(r"panicked at .*\n.*", done.stderr)[0]
    return out, broken


def noted(test):
    """What the test itself says, for lints that were changed after the toolchain's clippy."""
    file, out, last = test.path.name, [], 0
    for number, line in enumerate(test.path.read_text().splitlines(), 1):
        if note := re.search(r"//~([\^|v]*)\s+(\w+)$", line):
            up, name = note.groups()
            at = last if up == "|" else number - up.count("^") + up.count("v")
            last = at
            out += [(f"clippy::{name}", at, file), (name, at, file)]
        elif note := re.search(r"//~([\^|v]*)\s+ERROR", line):
            up = note[1]
            last = at = last if up == "|" else number - up.count("^") + up.count("v")
            out.append(("", at, file))
    return out


def expected(test, aux):
    kept = WORK / "expected" / (test.name.replace("/", "__") + ".json")
    if kept.exists():
        data = json.loads(kept.read_text())
        return [tuple(f) for f in data["found"]], data["broken"]
    out = tempfile.mkdtemp(dir=WORK)
    done = run(["rustc" if OF_RUSTC else "clippy-driver", *test.arguments(aux), "--out-dir", out])
    shutil.rmtree(out)
    found, broken = findings(done) if done else ([], "timeout")
    kept.parent.mkdir(exist_ok=True)
    kept.write_text(json.dumps({"found": found, "broken": broken}))
    return found, broken


def actual(test, aux):
    out = tempfile.mkdtemp(dir=WORK)
    done = run([URC, "--urc-lint", *test.arguments(aux), "--out-dir", out])
    shutil.rmtree(out)
    return findings(done) if done else ([], "timeout")


def main():
    arguments = [a for a in sys.argv[1:] if a != "--rustc"]
    verbose = None
    if "-v" in arguments:
        at = arguments.index("-v")
        verbose = arguments[at + 1]
        del arguments[at:at + 2]
    checkout, registry, *filters = arguments
    root = Path(checkout) / "tests/ui"
    WORK.mkdir(parents=True, exist_ok=True)
    roots = [root / folder for folder in FOLDERS] if OF_RUSTC else [root]
    tests = [Test(p, root) for r in roots for p in sorted(r.rglob("*.rs")) if "auxiliary" not in p.parts]
    tests = [t for t in tests if not t.skip and ".fixed" not in t.name]
    lints = {k: v for k, v in supported().items() if v.startswith("Rustc") or not OF_RUSTC}
    if filters:
        tests = [t for t in tests if any(f in t.name for f in filters)]
    deps = dependencies(Path(registry))
    rustc_aux = auxiliary(tests, root, "rustc", deps)
    urc_aux = auxiliary(tests, root, URC, deps)
    # A test is of interest if it's clean, too: that's where false findings show.
    with ThreadPoolExecutor(THREADS) as pool:
        wanted = list(pool.map(lambda t: expected(t, rustc_aux), tests))
        got = list(pool.map(lambda t: actual(t, urc_aux), tests))
    scores = defaultdict(Counter)
    problems = []
    for test, (want, want_broken), (have, have_broken) in zip(tests, wanted, got):
        if want_broken:
            continue
        if have_broken:
            problems.append((test.name, have_broken))
            for lint, *_ in want:
                if lint in lints:
                    scores[lint]["unseen"] += 1
            continue
        want = Counter(f for f in want if f[0] in lints)
        notes = set(noted(test))
        new = {f[0] for f in have} - {f[0] for f in want}
        want |= Counter({f: 1 for f in have if f[0] in lints
                         and (f in notes or f[0] in new and ("", *f[1:]) in notes)})
        have = Counter(f for f in have if f[0] in lints)
        for kind, found in ("matched", want & have), ("missed", want - have), ("false", have - want):
            for (lint, line, file), count in found.items():
                scores[lint][kind] += count
                if kind != "matched" and (verbose == "all" or verbose and verbose in lint):
                    source = test.path.read_text().splitlines()[line - 1:line] if file == test.path.name else [file]
                    print(f"{kind:>7} {lint.removeprefix('clippy::')} {test.name}:{line}: "
                          + "".join(source).strip()[:110])
    total = Counter()
    for lint, score in sorted(scores.items(), key=lambda s: (-s[1]["false"], -s[1]["missed"])):
        total.update(score)
        if score["false"] or score["missed"]:
            print(f"{lint:<48} matched {score['matched']:>4}  missed {score['missed']:>4}  "
                  f"false {score['false']:>4}  unseen {score['unseen']:>3}")
    if verbose:
        for name, problem in problems:
            print(f"  not compiled: {name}: {problem[:150]!r}")
    print(f"{len(tests)} tests, {len(problems)} that urc doesn't compile; {len(lints)} lints: matched "
          f"{total['matched']}, missed {total['missed']}, false {total['false']}, unseen {total['unseen']}")


main()
