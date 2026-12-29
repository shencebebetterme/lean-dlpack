#!/usr/bin/env python3
"""Check one bounded CPU DLPack lifetime recording and replay a Lean certificate."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
SCHEMA = "dlpack.cpu.lifetime.v1"
MAX_BYTES = 256 * 1024
PREAMBLE = """import DLPack.Lifetime

set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
namespace Observed
open DLPack.Lifetime
"""
DIAGNOSE = """
def diagnostic (observed : List Trace) : String :=
  match check observed with
  | none => "ok"
  | some err => s!"{err.session} {err.index} {reprStr err.fault}"

#eval IO.println (diagnostic sample)
end Observed
"""


def unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate JSON key")
    return result


def reject_number(_):
    raise ValueError("expected plain integer")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def number(x):
    require(type(x) is int and 0 <= x <= 65535, "expected integer in [0,65535]")
    return str(x)


def words(xs):
    require(type(xs) is list and 1 <= len(xs) <= 32, "expected 1 to 32 words")
    return "[" + ", ".join(map(number, xs)) + "]"


def handle(value):
    require(type(value) is list and len(value) == 2, "expected [handle, storage]")
    return f"⟨{number(value[0])}, {number(value[1])}⟩"


def event(value):
    # Only fixed constructor names and validated decimal literals enter Lean.
    match value:
        case ["adopt", same] if type(same) is bool:
            return ".adopt " + str(same).lower()
        case ["refused"]:
            return ".refused"
        case ["alias", src, dst]:
            return f".alias {handle(src)} {handle(dst)}"
        case ["copy", src, dst]:
            return f".copy {handle(src)} {handle(dst)}"
        case ["read", key, data]:
            return f".read {handle(key)} {words(data)}"
        case ["drop", key]:
            return ".drop " + handle(key)
        case ["destroy", "dltensor_versioned"]:
            return ".destroy false"
        case ["destroy", "used_dltensor_versioned"]:
            return ".destroy true"
        case ["release"]:
            return ".release"
        case _:
            raise ValueError("unknown event or invalid fields")


def trace(item):
    require(type(item) is dict and item.keys() == {"words", "dtype", "events"},
            "expected words, dtype and events")
    dtype = item["dtype"]
    require(dtype in ("uint16", "bfloat16"), "expected uint16 or bfloat16")
    require(type(item["events"]) is list and len(item["events"]) <= 64, "expected at most 64 events")
    events = ",\n     ".join(map(event, item["events"]))
    return f"⟨.{dtype}, {words(item['words'])},\n    [{events}]⟩"


def decode(raw):
    require(len(raw) <= MAX_BYTES, "recording exceeds 256 KiB")
    data = json.loads(raw.decode("utf-8"), object_pairs_hook=unique,
                      parse_float=reject_number, parse_constant=reject_number)
    require(type(data) is dict and data.keys() == {"schema", "sessions"} and data["schema"] == SCHEMA,
            "expected dlpack.cpu.lifetime.v1 and sessions")
    sessions = data["sessions"]
    require(type(sessions) is list and 1 <= len(sessions) <= 16, "expected 1 to 16 sessions")
    literal = ",\n   ".join(map(trace, sessions))
    require(sum(len(s["events"]) for s in sessions) <= 128, "expected at most 128 events")
    return sessions, literal


def run_lean(source):
    proc = subprocess.run(["lake", "env", "lean", "--trust=0", "-s64000", "-DwarningAsError=true",
                           "--stdin"], input=source, cwd=ROOT, capture_output=True, timeout=180)
    if proc.returncode or proc.stderr:
        message = (proc.stdout + proc.stderr).decode("utf-8", "replace")
        raise ValueError(f"Lean replay failed: {message[-1500:].strip()}")
    return proc.stdout


def metrics(sessions):
    counts = Counter()
    positions = []
    after = mismatches = 0
    for session in sessions:
        released = False
        callbacks = []
        for i, entry in enumerate(session["events"]):
            counts[entry[0]] += 1
            if entry[0] == "release":
                released = True
                callbacks.append(i)
            if entry[0] == "read":
                expected, seen = session["words"], entry[2]
                after += int(released)
                mismatches += abs(len(expected) - len(seen)) + sum(a != b for a, b in zip(expected, seen))
        positions.append(callbacks)
    return dict(sessions=len(sessions), events=sum(counts.values()), adoptions=counts["adopt"],
                refusals=counts["refused"], releases=counts["release"], aliases=counts["alias"],
                copies=counts["copy"], reads=counts["read"], reads_after_release=after,
                word_mismatches=mismatches, callback_indices=positions)


def regenerate(raw):
    sessions, literal = decode(raw)
    digest = sha256(raw).hexdigest()
    base = (PREAMBLE + f"\n-- input-sha256 {digest}\n"
            f"def sample : List Trace :=\n  [{literal}]\n\n")
    # Ask Lean for the diagnostic, then prove the exact same outcome with
    # kernel reduction. A mistake in this first evaluation cannot certify it.
    outcome = run_lean((base + DIAGNOSE).encode()).decode().strip()
    report = dict(valid=outcome == "ok", input_sha256=digest, **metrics(sessions))
    if report["valid"]:
        result = """theorem checked : check sample = none := by decide +kernel

theorem conclusion : SafeBatch sample := DLPack.Lifetime.sound checked
"""
    else:
        parsed = re.fullmatch(r"(\d+) (\d+) DLPack\.Lifetime\.Fault\.([a-z_]+)", outcome)
        require(parsed, "unexpected Lean diagnostic")
        session, index, code = int(parsed[1]), int(parsed[2]), parsed[3]
        report.update(error=code, session=session, index=index)
        result = f"""theorem checked : check sample = some ⟨{session}, {index}, .{code}⟩ :=
  by decide +kernel

theorem rejected : ¬ (check sample = none) := by rw [checked]; decide
"""
        if code == "copy_aliases_parent":
            _, src, dst = sessions[session]["events"][index]
            result += f"""
theorem conclusion : ¬ SafeBatch sample := by
  intro ok
  exact (ok sample[{session}] (List.getElem_mem _)).separate
    {handle(src)} {handle(dst)} (by decide +kernel) rfl
"""
        else:
            result += """
theorem conclusion : ¬ SafeBatch sample :=
  fun safe => rejected ((DLPack.Lifetime.check_iff sample).mpr safe)
"""
    return report, (base + result + "\nend Observed\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("record", type=Path, help="one dlpack.cpu.lifetime.v1 JSON file")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path, metavar="FILE", help="create a fresh Lean certificate")
    mode.add_argument("--verify", type=Path, metavar="FILE", help="compare and recheck a certificate")
    args = parser.parse_args()
    try:
        with args.record.open("rb") as source:
            report, generated = regenerate(source.read(MAX_BYTES + 1))
        if args.verify:
            with args.verify.open("rb") as supplied:
                require(supplied.read(len(generated) + 1) == generated, "certificate mismatch")
        # Only generated bytes are compiled. The proof file is never executed.
        require(not run_lean(generated), "unexpected output from certificate replay")
        if args.write:
            with args.write.open("xb") as target:
                target.write(generated)
    except (OSError, ValueError, RecursionError, subprocess.TimeoutExpired) as exc:
        print(f"check_lifetime: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))
    return 0 if report["valid"] else 1


if __name__ == "__main__":
    sys.exit(main())
