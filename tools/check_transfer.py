#!/usr/bin/env python3
"""Bind raw DLPack request bytes to a kernel-checked Lean verdict."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/dlpack-check"


def unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate JSON key")
    return result


def not_integer(token):
    raise ValueError(f"expected plain integer, got {token}")


def run_native(snapshot, *, emit=False):
    args = [BIN, "--emit-lean", snapshot] if emit else [BIN, snapshot]
    result = subprocess.run(args, cwd=ROOT, capture_output=True)
    expected = (0,) if emit else (0, 1)
    if result.returncode not in expected or result.stderr:
        message = (result.stderr or result.stdout).decode("utf-8", "replace")
        raise ValueError(f"native checker failed ({result.returncode}): {message.strip()}")
    return result


def regenerate(raw):
    # Reject duplicate keys and non-integer spellings before Lean JSON decoding.
    # Pass the same bytes to both native invocations, with no path re-read.
    parsed = json.loads(raw.decode("utf-8"), object_pairs_hook=unique,
                        parse_float=not_integer, parse_constant=not_integer)
    if not isinstance(parsed, dict):
        raise ValueError("expected one JSON object")
    with TemporaryDirectory() as tmp:
        snapshot = Path(tmp) / "request.json"
        snapshot.write_bytes(raw)
        verdict = run_native(snapshot)
        proof = run_native(snapshot, emit=True).stdout
    report = json.loads(verdict.stdout)
    passed = verdict.returncode == 0
    if report.get("valid") is not passed:
        raise ValueError("native verdict and exit code disagree")
    # Only the trusted typed exporter supplies Lean source. Tie the public
    # result to Evidence.verdict even when a valid prefix is disallowed.
    digest = sha256(raw).hexdigest()
    header = f"-- request-sha256 {digest}\n".encode("ascii")
    expected = b"true" if passed else b"false"
    agreement = b"\nexample : Evidence.accepted = " + expected + b" := Evidence.verdict\n"
    report["request_sha256"] = digest
    return verdict.returncode, report, header + proof + agreement


def replay(proof):
    proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                          cwd=ROOT, input=proof, capture_output=True)
    if (proc.returncode or proc.stderr or b"sorryAx" in proc.stdout or
            b"'Evidence.verdict'" not in proc.stdout or b"'Evidence.decision'" not in proc.stdout):
        message = (proc.stdout + proc.stderr).decode("utf-8", "replace")
        raise ValueError(f"Lean replay failed: {message.strip()}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("request", type=Path, help="one JSON document")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--emit-lean", action="store_true", help="write the checked proof")
    mode.add_argument("--verify-lean", type=Path, metavar="FILE",
                      help="compare the entire file, then replay only regenerated source")
    args = parser.parse_args()
    try:
        code, report, proof = regenerate(args.request.read_bytes())
        if args.verify_lean is not None:
            if args.verify_lean.read_bytes() != proof:
                raise ValueError("certificate mismatch: check raw request and proof bytes")
            report["certificate_verified"] = True
        replay(proof)
    except (OSError, TypeError, ValueError, RecursionError) as exc:
        print(f"check_transfer: {exc}", file=sys.stderr)
        return 2
    if args.emit_lean:
        sys.stdout.buffer.write(proof)
    else:
        print(json.dumps(report, separators=(",", ":")))
    return code


if __name__ == "__main__":
    sys.exit(main())
