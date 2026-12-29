"""Permute four array drops and shell destruction around a real NumPy handoff."""

from itertools import permutations
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np

from common import ROOT

sys.path.insert(0, str(ROOT / "tools"))
from capture_lifetime import Session, build_producer, capture_set  # noqa: E402
from check_lifetime import PREAMBLE, run_lean, trace  # noqa: E402


# The three operations form a chain. For each possible single swap of
# view() with copy(), predict actual storage ancestry independently.
STORAGE = {
    0: [0, 0, 2, 2],
    1: [0, 1, 2, 2],
    2: [0, 0, 0, 0],
    3: [0, 0, 2, 3],
}


def capture(native, order, fault, words):
    case = Session(native, words=words)
    case.consume()
    for child, kind in enumerate(("alias", "copy", "alias"), 1):
        case.fork(child - 1, child, kind, wrong=child == fault)
    for key in order:
        if key == "shell":
            case.destroy()
        else:
            case.read(key)
            case.drop(key)
    result = case.finish()
    events = result["events"]
    storage = STORAGE[fault]
    expected = [["read", [k, storage[k]], words] for k in order if k != "shell"]
    assert [e for e in events if e[0] == "read"] == expected
    assert events.count(["destroy", "used_dltensor_versioned"]) == 1
    assert events.count(["release"]) == 1
    last = max(events.index(["drop", [k, 0]]) for k, s in enumerate(storage) if s == 0)
    assert events.index(["release"]) == last + 1, (order, fault, events)
    return result


def prove(rows):
    # Check the outcome of every real fixture with reduction in the kernel.
    assertions = []
    for item, fault in rows:
        issue = "copy_aliases_parent" if fault == 2 else "alias_detached"
        want = f"some ⟨0, {fault}, .{issue}⟩" if fault else "none"
        assertions.append(f"example : check [{trace(item)}] = {want} := by decide +kernel")
    proof = PREAMBLE + "\n\n".join(assertions) + "\nend Observed\n"
    result = run_lean(proof.encode())
    assert not result


def main():
    total = wrong = post_release = 0
    with build_producer() as native:
        with TemporaryDirectory() as tmp:
            out = Path(tmp) / "capture"
            capture_set(native, out)
            for suffix in ("", "-alt", "-bad"):
                name = f"numpy{suffix}.json"
                assert (out / name).read_bytes() == (ROOT / "examples/lifetime" / name).read_bytes()
        batch = []
        for index, order in enumerate(permutations(("shell", 0, 1, 2, 3))):
            words = [index, 257 + index, 65535 - index, index * index]
            for fault in STORAGE:
                item = capture(native, order, fault, words)
                batch.append((item, fault))
                total += 1
                wrong += int(bool(fault))
                es = item["events"]
                post_release += sum(e[0] == "read" for e in es[es.index(["release"]) + 1:])
            if len(batch) == 40:
                prove(batch)
                batch.clear()
        if batch:
            prove(batch)
    assert (total, wrong) == (480, 360)
    print(f"NumPy {np.__version__} CPU lifetime proofs: {total}, {wrong} injected adapter faults, "
          f"{total * 4:,} snapshots ({post_release} after callback), {total * 16:,} words matched")


if __name__ == "__main__":
    main()
