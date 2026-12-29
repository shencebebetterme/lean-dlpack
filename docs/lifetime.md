# CPU borrow and release histories

[中文](lifetime.zh-CN.md) · [Project](../README.md) · [Lean rules](../DLPack/Lifetime.lean) · [Recorded example](../examples/lifetime/numpy.json)

A callback count of one cannot tell you whether a view still needed the buffer at that moment.
For each closed capsule history, `DLPack.Lifetime.sound` derives facts about **where** the callback,
reads, grants and drops occurred. Its premise is the first-error scanner returning `none`.

## Replay and diagnose

Run from the repository root with Python 3.10+ and the pinned Lean toolchain.
No compiler for C or NumPy installation is needed for this replay.

```sh
lake build
out=$(mktemp -d)
p=examples/lifetime
python3 -S tools/check_lifetime.py "$p/numpy.json" --write "$out/Observed.lean"
python3 -S tools/check_lifetime.py "$p/numpy.json" --verify "$out/Observed.lean"
python3 -S tools/check_lifetime.py "$p/numpy-alt.json"
python3 -S tools/check_lifetime.py "$p/numpy-bad.json" --write "$out/Rejected.lean"  # exit 1
python3 -S tools/check_lifetime.py "$p/numpy-bad.json" --verify "$out/Rejected.lean" # exit 1
python3 -S tools/check_lifetime.py "$p/numpy-bad.json" --verify "$out/Observed.lean" # exit 2
```

The [CLI](../tools/check_lifetime.py) prints one JSON result for a well-formed recording.
Session and event indices start at zero. A missing terminal action is reported at the length
of the event list. Metrics summarize the entire recording, including events after the first fault.
`copies` and `aliases` count requests. `callback_indices` lists observed callbacks per session.
`word_mismatches` counts differing or missing words across all snapshots.

| Exit | Meaning |
|---|---|
| 0 | The kernel checked the verdict and derived `SafeBatch`. |
| 1 | The kernel checked the precise failure and proved `¬ SafeBatch sample`. Replaying a refusal retains this exit status. |
| 2 | Malformed input, certificate mismatch, I/O failure or replay error. |

`--write` requires a fresh filename. All modes regenerate typed data using only fixed constructors,
validated integers and booleans. The command obtains a diagnostic from Lean and checks the resulting
proof with `lean --trust=0` and `decide +kernel`. `--verify` compares the complete certificate,
including the SHA-256 digest of the raw JSON. Only regenerated code is passed to Lean.
A different path is fine. An added newline invalidates the old proof.
The digest, JSON decoding and report metrics are external to the theorem.
Regenerate earlier refusal certificates that lack the `conclusion` theorem.

## Event format

Use one UTF-8 JSON object with exactly `schema` equal to `"dlpack.cpu.lifetime.v1"` and
`sessions` containing 1–16 independent objects. Each session starts with one fresh
`dltensor_versioned` capsule, DLPack 1.0, device CPU 0, non-null deleter and one
nonempty contiguous, native-endian array of 16-bit words. Each session has three fields.

* `dtype` is `"uint16"` or `"bfloat16"`. This profile accepts successful imports only for uint16.
* `words` lists 1–32 initial raw words. All access is read-only in this model.
* `events` lists at most 64 actions. A recording allows 128 events and 256 KiB in total.

Numbers must be integers in 0–65535. Duplicate keys, extra fields and unexpected event
arguments fail closed. Every handle is a pair `[id, storage]`. An ID is issued once per session.
Storage 0 is the producer allocation. Each independent allocation carries its creator's ID
for the rest of that session, even if its creator has been dropped. These are logical labels,
so native address reuse across allocations causes no ambiguity.

| Event | Observation or obligation |
|---|---|
| `["adopt",true]` | The consumer returned an array, renamed the capsule and used the producer's pointer. Grants `[0,0]`. A different address is encoded with `false` and rejected. |
| `["refused"]` | A failed import left the capsule fresh. The profile permits at most one import attempt. |
| `["alias",[0,0],[1,0]]` | Request a view of a live source. The result must share its storage. |
| `["copy",[1,0],[2,2]]` | Request a separate whole-array copy. The result must carry its own new storage label. |
| `["read",[2,2],[257,2,4095,65535]]` | Observe every word of a live handle. Its snapshot must match the initial words. |
| `["drop",[1,0]]` | Relinquish one client handle. An underlying array can remain alive through its views. |
| `["destroy","dltensor_versioned"]` | The producer sees the unconsumed shell destroyed. Its callback is due next. |
| `["destroy","used_dltensor_versioned"]` | The renamed shell is destroyed. The consumer owns the callback obligation. |
| `["release"]` | The managed-tensor deleter runs. It follows the last borrowed drop or the fresh shell's destruction immediately. |

This is an application policy with synchronous cleanup. Detached copies and views of copies
may outlive the managed tensor. The [basic capsule mode](protocol.md#capsule) separately
supports incomplete prefixes and null callbacks. The [layout handoff](protocol.md#handoff)
addresses arbitrary strided views and byte positions.

## Why the copy matters

In the [first session](../examples/lifetime/numpy.json), handle 1 outlives the original
consumer handle 0. The producer releases at event 8 after handle 1 is dropped.
The independent copy 2 and its alias 3 are both read safely afterward in the model.
The [alternate](../examples/lifetime/numpy-alt.json) leaves shell destruction until last.

In the [fault run](../examples/lifetime/numpy-bad.json), the adapter calls `.view()`
where it promised `.copy()`. NumPy reports sharing, so event 2 records
`["copy",[1,0],[2,0]]`. The borrowed storage remains live until event 13. Every word
and the total callback count still match. The certificate proves both the diagnosis
`copy_aliases_parent` and `¬ SafeBatch sample`. The adapter is at fault.
No double adoption, stale read or extra deleter call is attempted at runtime.

The [typed control](../tests/test_lifetime.py) instead moves release one step earlier
in the good recording, ahead of the final borrowed drop. The snapshots and callback
count stay identical. The kernel proves `early_release` and contradicts `Safe.noEarly`
using the remaining borrow at that event.

## Reading the proof

In [Lifetime.lean](../DLPack/Lifetime.lean), `Prefix` is preserved at every cut in the
accepted history. Each storage label must come from an issued handle ID. Aliases
inherit that label and copies introduce a fresh one. Once the callback has fired,
a new borrow cannot arise from a live source. The public result covers the following events.

1. `Safe.beforeDestroy` places either import outcome before shell destruction.
   `Safe.rename` requires a used shell exactly when adoption has already occurred.
2. `Safe.access` places the source of every read, copy and alias between a unique grant
   and its future drop. Access to storage 0 lies after adoption and before release.
3. `Safe.once` and `Safe.noEarly` give one callback after every borrowed handle in
   the entire history has been dropped. `Safe.cause` requires the callback to be due
   at that point. Without adoption the fresh shell must already be gone.
   `Safe.prompt` permits no intervening event once release is due.
4. `Safe.copyLabel` identifies the creator of the new allocation. `Safe.fresh`
   separates it from all earlier allocations. `Safe.values` checks each snapshot.

`DLPack.Lifetime.check_iff` proves both directions of
`check ts = none ↔ SafeBatch ts`. For the converse, the proof splits the history
at each event and uses the public properties to justify that step and the final
cleanup. Every one of the 19 diagnostics therefore contradicts `SafeBatch`.
[Lean regressions](../tests/Lifetime.lean) also use the properties directly.
For instance, `[release, destroy false]` has one callback and no outstanding
borrows. It violates `Safe.cause` because the fresh shell still exists at release.

The proof starts at decoded observations. It assumes a complete serial history,
accurate handle and storage identities, full-array aliases or independent copies,
and no writes or unreported holders. It does not authenticate the log, prove that C
actually freed memory, or cover asynchronous callbacks, streams, concurrent access,
partial overlap, failures after adoption or arbitrary foreign capsules.

## Repeat the CPU run

On Linux use CPython 3.13 with matching development headers and `cc` supporting C11.
The checked run used CPython 3.13.2, GCC 11.5 and NumPy 2.2.3.

```sh
python3.13 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-numpy.txt
out=$(mktemp -d)
.venv/bin/python tools/capture_lifetime.py --out "$out"
for f in numpy.json numpy-alt.json numpy-bad.json; do
  cmp "$out/$f" "examples/lifetime/$f"
done
PYTHON=.venv/bin/python scripts/check.sh --numpy
```

The [local C producer](../tools/lifetime_producer.c) owns an aligned allocation.
Its capsule destructor records the observed name. Its non-null managed-tensor
deleter logs the callback and frees that allocation. The [Python recorder](../tools/capture_lifetime.py)
imports via `np.from_dlpack(copy=False)`, checks pointer equality and compares
`np.shares_memory` across live arrays. No native addresses leave the process.
Each file adds a fresh discard and a real NumPy rejection of bfloat16 before adoption.

[480 live checks](../tests/lifetime_differential.py) cover all 120 orders of four drops
and one shell destruction under four variants of a view, copy and view chain.
Each faulty variant substitutes a copy for one view or a view for the copy. All 7,680
sampled words match across 1,920 reads, including 340 reads after release.
The kernel checks 120 acceptances and 360 rejections.
The [offline comparison](../tests/lifetime_model.py) uses a separate mutable handle
table and checks all 19 first-error diagnostics across 16,105 short histories and
2,772 captures and single-event edits.
