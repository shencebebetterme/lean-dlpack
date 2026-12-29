# Lean DLPack

[中文](README.zh-CN.md) · [JSON protocol and assumptions](docs/protocol.md) · [Proof guide](docs/proofs.md) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory)

Verify a DLPack tensor handoff from a producer to a consumer. Lean compares shapes, element types, byte offsets and strides, proves when corresponding coordinates read the same addresses and identifies a mismatching coordinate on failure.

[Replay a proof](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-dlpack)

## What Lean establishes

* [The bounds check](DLPack/Descriptor.lean) is necessary and sufficient for every logical element of a supported descriptor to fit. On failure the access witness is in shape and its bytes extend beyond the allocation. Signed and zero strides, vector lanes, empty arrays and rank-zero tensors are covered.
* [The comparison](DLPack/Compare.lean) is complete for affine address equality. Only the base and strides of axes with more than one element matter for a nonempty view. [Slicing](DLPack/Slice.lean) supports positive and negative steps. [Transposition](DLPack/Transpose.lean) supports arbitrary axis permutations.
* [The ownership model](DLPack/Capsule.lean) allows either destructor order. Valid prefixes permit at most one consumer and one callback. Every closed history invokes a non-null deleter exactly once, with zero callbacks when absent.
* [CPU lifetimes](DLPack/Lifetime.lean) track individual handles through aliases and copies. Every borrowed read precedes release. Every borrowed handle has been dropped by the time the single managed-tensor callback runs.

DLPack carries no allocation length. A trusted host supplies the common base
and extent, CPU device and native-endian interpretation. Two descriptors
sharing an address map may still alias, and the checker gives no permission to
write. Proofs start after metadata or event decoding. They do not verify an
actual pointer, implementation of a destructor, device streams or concurrent use.
See the pinned [DLPack v1.4 header](https://github.com/dmlc/dlpack/blob/v1.4/include/dlpack/dlpack.h)
and [Python capsule protocol](https://dmlc.github.io/dlpack/latest/python_spec.html).

## Verify an actual NumPy handoff

[One DLPack record](examples/numpy/transpose.json) contains the original
array layout, a snapshot of the versioned capsule and the independently
measured NumPy consumer. The producer requests `source[1::2, 5::-2].T`.
In the [fault injection](examples/numpy/stale.json), it offers the slice
before transposition. NumPy faithfully consumes this wrong view. Both
3 × 3 views start at byte 22 and touch [14, 72). At `[1,0]` the intended
address is **18**, the capsule and consumer both read **46**.

```sh
lake build
p=examples/numpy
python3 tools/check_transfer.py --verify-lean "$p/transpose.lean" "$p/transpose.json"
python3 tools/check_transfer.py --verify-lean "$p/stale.lean" "$p/stale.json"  # exit 1
python3 tools/check_transfer.py --emit-lean "$p/transpose.json" > /tmp/Transfer.lean
```

All four modes work with this Python standard-library CLI. Exit 0 means
acceptance, 1 means a proved rejection, and 2 means malformed input,
certificate mismatch or replay failure. It compares the complete proof,
including the raw request digest, and sends only regenerated code to Lean.
Even a trailing newline in the JSON invalidates the previous certificate.

[Handoff.same_reads](DLPack/Handoff.lean) derives agreement of the three
addresses and in-bounds byte reads on any shared memory snapshot.
[Handoff.stale](examples/numpy/stale.lean) proves a wrong export reached
the receiver. `Handoff.changed` diagnoses a separate delivery mismatch.
The [recorder](tools/capture_numpy.py) inspects the live header of the same
capsule NumPy consumes, exclusively for its own local fixtures. Trust the
host's allocation and observations, the JSON adapter and external digest
comparison. The kernel starts at typed descriptors. Capsule renaming alone
does not establish eventual release.

## When can the producer free its buffer?

A [C producer](tools/lifetime_producer.c) exports four 16-bit CPU values. NumPy
borrows the array, makes a view and is asked to copy it. The producer logs
the capsule destructor and the managed-tensor callback separately. The
[recorder](tools/capture_lifetime.py) checks storage sharing with NumPy.

| First session, zero-based events | Callback | Reads after callback | Wrong words |
|---|---:|---:|---:|
| [Copy, shell dropped first](examples/lifetime/numpy.json) | 8 | 2 | 0 |
| [Copy, shell dropped last](examples/lifetime/numpy-alt.json) | 7 | 2 | 0 |
| [Adapter substitutes a view](examples/lifetime/numpy-bad.json) | 13 | 0 | 0 |

The last run retains the borrowed allocation through the final view. All
16 sampled words match. Lean locates the broken copy contract at event 2
and proves the requested separation false. No invalid read is attempted.
Each recording also includes an unused capsule and a real NumPy refusal
of a bfloat16 import, both with cleanup by the fresh capsule.

```sh
lake build
out=$(mktemp -d)
python3 -S tools/check_lifetime.py examples/lifetime/numpy.json --write "$out/Proof.lean"
python3 -S tools/check_lifetime.py examples/lifetime/numpy.json --verify "$out/Proof.lean"
python3 -S tools/check_lifetime.py examples/lifetime/numpy-bad.json  # exit 1, copy_aliases_parent
```

The [offline CLI](tools/check_lifetime.py) kernel-checks every verdict.
It returns 0 on success, 1 on a domain fault and 2 on malformed input,
certificate mismatch or replay error. [Lifetime.check_iff](DLPack/Lifetime.lean)
proves that acceptance is equivalent to `SafeBatch`. All 19 domain faults
therefore give proofs of `¬ SafeBatch`. Even for an unused capsule, the
single callback must follow destruction of the fresh shell immediately.
The profile covers complete serial traces with accurate storage identities, unchanged
whole arrays, a non-null deleter and synchronous cleanup. The recorder,
external byte comparison and native memory safety remain trusted.
See the [event format and replay instructions](docs/lifetime.md).

## A missing transpose

**Both arrays fit in 18 bytes. Did the consumer get the transpose?** A square
matrix can keep its dimensions, buffer and first element while its axes get
mixed up. This Lean 4 checker finds the first active stride disagreement and
prints a coordinate you can check by hand.

| 3 × 3 signed 16-bit tensor | Input | Expected transpose | Faulty export |
|---|---:|---:|---:|
| Strides in elements | (3, 1) | (1, 3) | (3, 1) |
| Touched byte hull | [0, 18) | [0, 18) | [0, 18) |
| Start of element [1, 0] | 6 | **2** | **6** |

## Run the example

Install [Elan](https://github.com/leanprover/elan). Lean 4.35.0 is pinned.
The project has no Lake dependencies outside the toolchain.

```sh
lake build
.lake/build/bin/dlpack-check examples/square.json
# Expected exit 1, address_mismatch at [1,0], expected 2, candidate 6.
.lake/build/bin/dlpack-check examples/sliced-transpose.json
# Exit 0, reverse every other column, select two rows, then transpose.
.lake/build/bin/dlpack-check examples/weights.json
# Exit 0, byte 291 of a four-dimensional uint8 tensor.
```

Four modes work offline using only normalized metadata. The CLI never dereferences pointers.

| Mode | Question | Try |
|---|---|---|
| `inspect` | Does every element fit in the supplied allocation? | [Reversed columns](examples/reverse.json) and a [two-byte underflow](examples/underflow.json) |
| `compare` | Does this candidate map every index to the intended source byte after slicing and permuting axes? | [Correct](examples/sliced-transpose.json) and [wrong](examples/square.json) |
| `handoff` | Do the requested transform, observed versioned capsule and consumer agree? | [Recorded transfer](examples/numpy/transpose.json) and [stale export](examples/numpy/stale.json) |
| `capsule` | Does this one-capsule event stream transfer and discharge its release obligation? | [Read after adoption](examples/adopted.json) and [duplicate callback](examples/duplicate-release.json) |

Pass one file or pipe newline-delimited JSON. The highest exit status wins.
Success is 0, rejection is 1, malformed input is 2.

## Replay a disagreement as a theorem

```sh
.lake/build/bin/dlpack-check --emit-lean examples/square.json | lake env lean --stdin
.lake/build/bin/dlpack-check --emit-lean examples/sliced-transpose.json | lake env lean --stdin
```

The first [certificate](docs/proofs.md#replay-your-own-transfer) proves
two distinct offsets for a legal output index. The second proves equivalence
at **every** index of the transformed view. The native exporter also handles
`inspect`, `handoff` and `capsule`. Use `tools/check_transfer.py --verify-lean`
to verify a supplied certificate against the original bytes. Running foreign
Lean code directly can execute commands and skips the external comparison.


## Reproduce locally

```sh
scripts/check.sh                    # Lean + Python 3.10+, no third-party packages
python3.13 -m venv .venv            # optional real NumPy transfers
.venv/bin/python -m pip install --only-binary=:all: -r requirements-numpy.txt
PYTHON=.venv/bin/python scripts/check.sh --numpy  # Linux, cc and CPython headers
.venv/bin/python tools/capture_numpy.py | cmp - examples/numpy/transpose.json
.venv/bin/python tools/capture_numpy.py --stale | cmp - examples/numpy/stale.json
```

The suite rechecks the library with `leanchecker`, audits theorem dependencies
and tests [5,253 address ranges and 3,366 transformations](tests/test_cli.py).
An [independent event grammar](tests/test_capsules.py) checks 15,624 short trace
configurations. The optional [NumPy comparison](tests/numpy_diff.py) uses
910 real DLPack transfers, 14 dtypes and 10,780 address comparisons. It checks
both capsule names during handoff and the resulting NumPy views. It never
invokes or intercepts the native deleter.

The [versioned handoff test](tests/handoff_differential.py) adds 56 transfers,
28 correct and 28 with the transpose omitted, including read-only sources.
It checks all 504 coordinate pairs and replays all 56 proofs. Even when
all nine Boolean values are true, six coordinates point to different bytes.
See the [handoff protocol](docs/protocol.md#handoff) and [proof guide](docs/proofs.md#5-follow-the-same-capsule).

The [lifetime comparison](tests/lifetime_differential.py) checks all 120
orders of four array drops and one capsule destruction under four adapter
variants. The kernel replays 480 NumPy runs including 360 injected faults.
All 7,680 sampled words agree. The [offline model](tests/lifetime_model.py)
also checks the first failing event and diagnostic on 16,105 short histories
and 2,772 captured histories and edits.
