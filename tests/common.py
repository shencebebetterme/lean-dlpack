"""Exercise the built checker via its public protocol."""

import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake" / "build" / "bin" / "dlpack-check"


def batch(rows):
    data = "".join(json.dumps(row, separators=(",", ":")) + "\n" for row in rows)
    result = subprocess.run([BIN], text=True, capture_output=True, input=data)
    if result.returncode not in (0, 1, 2):
        raise AssertionError((result.returncode, result.stderr, result.stdout[-1000:]))
    parsed = [json.loads(line) for line in result.stdout.splitlines()]
    assert len(parsed) == len(rows), (len(parsed), len(rows), result.stderr)
    expected = max((0 if r["valid"] else 2 if r["error"] == "input" else 1 for r in parsed), default=0)
    assert result.returncode == expected, (result.returncode, expected)
    return parsed


def tensor(shape, strides, *, start=0, ptr=0, code=0, bits=16, lanes=1):
    return {
        "shape": list(shape),
        "strides": list(strides),
        "data_offset": ptr,
        "byte_offset": start - ptr,
        "dtype": {"code": code, "bits": bits, "lanes": lanes},
    }


def inspect(t, cap, indices=()):
    return {"mode": "inspect", "tensor": t, "allocation_bytes": cap, "indices": indices}


def compare(a, b, cap, **args):
    return {"mode": "compare", "source": a, "candidate": b, "allocation_bytes": cap, **args}
