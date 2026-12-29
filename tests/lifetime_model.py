"""Compare Lean's prefix scan to a mutable Python model of live CPU handles."""

from itertools import product
import json
import sys

from common import ROOT

sys.path.insert(0, str(ROOT / "tools"))
from check_lifetime import event, run_lean, trace  # noqa: E402


FRESH, USED = "dltensor_versioned", "used_dltensor_versioned"
ROOT_KEY, VIEW, CLONE = [0, 0], [1, 0], [2, 2]
WORDS = [7, 9]
ALPHABET = [
    ["adopt", True], ["refused"], ["destroy", USED], ["destroy", FRESH], ["release"],
    ["drop", ROOT_KEY], ["drop", VIEW], ["drop", CLONE], ["read", ROOT_KEY, WORDS],
    ["alias", ROOT_KEY, VIEW], ["copy", ROOT_KEY, CLONE],
]
EDITS = ALPHABET + [
    ["adopt", False], ["alias", ROOT_KEY, [3, 3]], ["copy", ROOT_KEY, [4, 0]],
    ["copy", ROOT_KEY, [3, 2]], ["read", VIEW, WORDS], ["read", CLONE, WORDS],
    ["read", [0, 2], WORDS], ["read", [3, 2], WORDS], ["copy", VIEW, CLONE],
    ["alias", CLONE, [3, 2]], ["drop", [3, 2]],
]


def diagnose(dtype, words, events):
    adopted = refused = destroyed = released = due = False
    issued, live = set(), set()
    for i, (kind, *args) in enumerate(events):
        if due and kind != "release":
            return i, "missing_release"
        if kind in ("adopt", "refused"):
            if adopted or refused:
                return i, "duplicate_import"
            if destroyed:
                return i, "import_after_destroy"
            if kind == "refused":
                refused = True
            else:
                if not args[0]:
                    return i, "unexpected_copy"
                if dtype != "uint16":
                    return i, "unsupported_adoption"
                adopted = True
                issued.add(0)
                live.add((0, 0))
        elif kind == "destroy":
            if destroyed:
                return i, "duplicate_destroy"
            if (args[0] == USED) != adopted:
                return i, "capsule_name"
            destroyed = True
            due = not adopted
        elif kind == "release":
            if released:
                return i, "duplicate_release"
            if not due:
                return i, "early_release"
            due, released = False, True
        elif kind in ("alias", "copy"):
            src, dst = args
            if tuple(src) not in live:
                return i, "dead_parent"
            if dst[0] in issued:
                return i, "reused_id"
            if kind == "alias" and src[1] != dst[1]:
                return i, "alias_detached"
            if kind == "copy" and dst[1] != dst[0]:
                return i, "copy_aliases_parent" if dst[1] == src[1] else "copy_storage"
            issued.add(dst[0])
            live.add(tuple(dst))
        elif kind == "read":
            if tuple(args[0]) not in live:
                return i, "dead_read"
            if args[1] != words:
                return i, "changed_words"
        else:
            assert kind == "drop"
            if tuple(args[0]) not in live:
                return i, "dead_drop"
            live.remove(tuple(args[0]))
            due = args[0][1] == 0 and all(storage for _, storage in live)
    if due:
        return len(events), "missing_release"
    if not destroyed:
        return len(events), "missing_destroy"
    if live:
        return len(events), "live_handle"
    assert released
    return None


def test_cases(seeds):
    for length in range(5):
        for seq in product(ALPHABET, repeat=length):
            yield "uint16", WORDS, seq
    for t in seeds:
        dtype, words, events = t["dtype"], t["words"], t["events"]
        yield dtype, words, events
        for index in range(len(events) + 1):
            before, after = events[:index], events[index:]
            for replacement in EDITS:
                yield dtype, words, before + [replacement] + after
                if after:
                    yield dtype, words, before + [replacement] + after[1:]
            if after:
                yield dtype, words, before + after[1:]


def main():
    seeds = []
    for path in sorted((ROOT / "examples/lifetime").glob("numpy*.json")):
        seeds.extend(json.loads(path.read_bytes())["sessions"])
    # Generate short words and single-event edits separately in Lean to avoid
    # passing thousands of literal traces through the elaborator.
    source = f"""import DLPack.Lifetime
open DLPack.Lifetime
def alphabet : List Event := [{", ".join(map(event, ALPHABET))}]
def edits : List Event := [{", ".join(map(event, EDITS))}]
def seeds : List Trace := [{", ".join(map(trace, seeds))}]

def histories : Nat → List (List Event)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap fun e => (histories n).map (e :: ·)

def test (t : Trace) : IO Unit := do
  match check [t] with
  | none => IO.println "pass"
  | some issue => IO.println s!"{{issue.index}} {{reprStr issue.fault}}"

#eval do
  for n in [:5] do
    for es in histories n do
      test ⟨.uint16, {WORDS}, es⟩
  for t in seeds do
    test t
    for index in [:t.events.length + 1] do
      let p := t.events.take index
      let q := t.events.drop index
      for e in edits do
        test {{ t with events := p ++ e :: q }}
        if !q.isEmpty then test {{ t with events := p ++ e :: q.tail }}
      if !q.isEmpty then test {{ t with events := p ++ q.tail }}
"""
    results = run_lean(source.encode()).decode().splitlines()
    errors = set()
    for outcome, case in zip(results, test_cases(seeds), strict=True):
        expected = diagnose(*case)
        if expected:
            index, code = expected
            errors.add(code)
            want = f"{index} DLPack.Lifetime.Fault.{code}"
        else:
            want = "pass"
        assert outcome == want, (case, outcome, want)
    assert len(errors) == 19, errors
    short = sum(len(ALPHABET)**i for i in range(5))
    print(f"CPU lifetimes: {short:,} short histories, {len(results) - short:,} captures and edits, "
          f"all {len(errors)} diagnostics and event positions matched")


if __name__ == "__main__":
    main()
