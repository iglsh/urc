#!/usr/bin/env python3
"""Run pinned ureq sources against real loopback HTTP peers, using Igel/urc.

Requires a rustc-built Igel host and Python 3. No public network is used by the
generated programs. Use --offline when the locked crates are already cached.
This is an executable compatibility gate, not a benchmark or a TLS test.
"""
import argparse
import hashlib
import http.server
import json
import os
import platform
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile
import threading


def run(command, cwd, env, timeout):
    process = subprocess.Popen(
        command, cwd=cwd, env=env, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, text=True, start_new_session=True,
    )
    timed_out = False
    try:
        stdout, stderr = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        os.killpg(process.pid, signal.SIGKILL)
        stdout, stderr = process.communicate()
    return dict(command=command, exit=process.returncode, timed_out=timed_out,
                stdout=stdout, stderr=stderr)


def digest(path):
    value = hashlib.sha256()
    with open(path, "rb") as binary:
        for chunk in iter(lambda: binary.read(1024 * 1024), b""):
            value.update(chunk)
    return value.hexdigest()


class Peer(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *_args):
        pass

    def setup(self):
        super().setup()
        self.connection.settimeout(5)

    def reply(self, data):
        self.send_response(200)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Connection", "close")
        self.end_headers()
        self.wfile.write(data)
        self.close_connection = True

    def do_GET(self):
        with self.server.records_lock:
            self.server.records.append(("GET", self.path))
        if self.path == "/redirect":
            self.send_response(302)
            self.send_header("Location", "/plain")
            self.send_header("Content-Length", "0")
            self.send_header("Connection", "close")
            self.end_headers()
            self.close_connection = True
        elif self.path == "/chunked":
            self.send_response(200)
            self.send_header("Transfer-Encoding", "chunked")
            self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(b"6\r\nhello \r\n9\r\nfrom host\r\n0\r\n\r\n")
            self.close_connection = True
        elif self.path == "/plain":
            self.reply(b"hello from host")
        else:
            self.send_error(404)

    def do_POST(self):
        data = self.rfile.read(int(self.headers.get("Content-Length", "0")))
        with self.server.records_lock:
            self.server.records.append(("POST", self.path, data.decode("utf-8")))
        self.reply(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--igl", type=Path, required=True)
    parser.add_argument("--urc", type=Path, help="override the embedded compiler")
    parser.add_argument("--sysroot", type=Path, help="prepared upstream std sysroot for urc variants")
    parser.add_argument("--offline", action="store_true")
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    igl = str(args.igl.resolve())
    environment = os.environ.copy()
    for name in ("IGEL_URC_SYSROOT", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"):
        environment.pop(name, None)
    if args.urc:
        environment["URC"] = str(args.urc.resolve())
    else:
        environment.pop("URC", None)
    # Local requests must be independent of the caller's configured HTTP proxy.
    for name in list(environment):
        if name.lower() in ("http_proxy", "https_proxy", "all_proxy"):
            environment.pop(name)
    environment["NO_PROXY"] = "localhost,127.0.0.1,::1"
    fixture = Path(__file__).resolve().parents[1] / "tests/fixtures/http_client"
    identity = dict(system=platform.system(), arch=platform.machine(),
                    igl=igl, igl_sha256=digest(igl))
    if args.urc:
        identity.update(urc=str(args.urc.resolve()), urc_sha256=digest(args.urc))
    if args.sysroot:
        identity["urc_sysroot"] = str(args.sysroot.resolve(strict=True))
    results = []
    with tempfile.TemporaryDirectory(prefix="urc-http-") as temporary:
        project = Path(temporary) / "project"
        shutil.copytree(fixture, project, ignore=shutil.ignore_patterns("target", ".igel"))
        identity["rustc"] = run(["rustc", "-vV"], project, environment, 10)
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Peer)
        server.records = []
        server.records_lock = threading.Lock()
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            for compiler, batches in [("rustc", ["1"]), ("urc", ["1", "0"])]:
                for batch in batches:
                    for profile in ["debug", "release"]:
                        label = f"{compiler}-batch{batch}-{profile}"
                        target = Path(temporary) / label
                        env = dict(environment, IGEL_URC_BATCH=batch)
                        if compiler == "urc" and args.sysroot:
                            env.update(IGEL_URC_SYSROOT=str(args.sysroot.resolve()),
                                       CARGO_ENCODED_RUSTFLAGS="-Cpanic=abort")
                        command = [igl, "build", "--compiler", compiler, "--locked",
                                   "--rebuild-all", "--target-dir", str(target)]
                        if args.offline:
                            command.append("--offline")
                        if profile == "release":
                            command.append("--release")
                        result = dict(label=label, build=run(command, project, env, 120))
                        if result["build"]["exit"] == 0:
                            with server.records_lock:
                                server.records.clear()
                            # localhost also exercises name resolution and address fallback.
                            url = f"http://localhost:{server.server_port}"
                            execute = run([str(target / profile / "urc-http-smoke"), url], project, env, 20)
                            with server.records_lock:
                                requests = list(server.records)
                            expected = [("GET", "/plain"), ("GET", "/chunked"),
                                        ("GET", "/redirect"), ("GET", "/plain"),
                                        ("POST", "/echo", "request body")]
                            result.update(execute=execute, requests=requests)
                            result["ok"] = (execute["exit"] == 0
                                            and execute["stdout"] == "ureq HTTP ok\n"
                                            and not execute["stderr"] and requests == expected)
                        else:
                            result["ok"] = False
                        results.append(result)
                        print(f"{label}: {'PASS' if result['ok'] else 'FAIL'}", flush=True)
        finally:
            server.shutdown()
            server.server_close()
            thread.join(timeout=5)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(dict(
        fixture=str(fixture), identity=identity, lockfile=(fixture / "Cargo.lock").read_text(),
        results=results, ok=all(result["ok"] for result in results),
    ), indent=2) + "\n")
    return 0 if all(result["ok"] for result in results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
