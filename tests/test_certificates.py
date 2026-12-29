"""Replay typed evidence and check that edited byte claims are rejected."""

import json
from pathlib import Path
import subprocess
import tempfile

from common import BIN, ROOT, compare, inspect, tensor


def emit(path):
    code = subprocess.check_output([BIN, "--emit-lean", path], text=True)
    assert code.startswith("import DLPack\n")
    return code


def replay(code):
    return subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                          input=code, capture_output=True, text=True)


def verify(code):
    r = replay(code)
    assert not r.returncode, (r.stdout, r.stderr)
    assert "sorryAx" not in r.stdout and "Evidence.decision" in r.stdout, r.stdout


def main():
    files = sorted((ROOT / "examples").glob("*.json"))
    programs = [emit(file) for file in files]
    scalar = tensor([], [])
    vector = tensor([2], [1])
    extra = [
        inspect(scalar, 2, [[]]), inspect(scalar, 2, [[0]]),
        inspect(tensor([2**63], [0]), 2),
        inspect(tensor([2], [2**63]), 2),
        inspect(tensor([3], [-2**63]), 2**64-1),
        inspect(tensor([1], [-2**63], start=2**64-3), 2**64-1, [[0]]),
        inspect(dict(scalar, byte_offset=2**64), 2),
        inspect(dict(scalar, data_offset=3), 2),
        inspect(scalar, 2**64), inspect(tensor([], [], lanes=0), 2),
        compare(scalar, vector, 4),
        compare(scalar, tensor([], [], code=1), 2),
        compare(scalar, scalar, 2, order=[0]),
        compare(vector, vector, 4, slices=[]),
        compare(scalar, vector, 3), compare(vector, scalar, 3),
        {"mode": "capsule", "events": ["consume"], "has_deleter": False, "allow_prefix": True},
        {"mode": "capsule", "events": ["drop_capsule"], "has_deleter": False},
    ]
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as scratch:
        path = Path(scratch) / "request.json"
        for row in extra:
            path.write_text(json.dumps(row))
            programs.append(emit(path))
        path.write_text('{"mode":"capsule","events":["#eval 1"],"has_deleter":true}')
        err = subprocess.run([BIN, "--emit-lean", path], capture_output=True)
        assert err.returncode == 2 and not err.stdout
        path.write_text(json.dumps({
            "mode": "capsule", "has_deleter": True,
            "events": ["consume", "drop_capsule"] + ["read"]*4092 + ["drop_owner", "deleter"]
        }))
        verify(emit(path))

    # Keep these independent declarations in separate namespaces within one lean process.
    joined = "import DLPack\n"
    for k, program in enumerate(programs):
        joined += f"namespace Sample{k}\n" + program.removeprefix("import DLPack\n")
        joined += f"end Sample{k}\n"
    verify(joined)

    square = emit(ROOT / "examples/square.json")
    modified = square.replace("candidate.view.address atIndex = 6", "candidate.view.address atIndex = 2")
    assert modified != square
    result = replay(modified)
    assert result.returncode and "error:" in result.stdout, (result.stdout, result.stderr)
    assert "decide" in result.stdout and "false" in result.stdout, result.stdout
    print(f"Certificates: {len(programs)+1} replays and one rejected address mutation")


if __name__ == "__main__":
    main()
