# Lean DLPack

[中文](README.zh-CN.md) · [JSON protocol and assumptions](docs/protocol.md) · [Proof guide](docs/proofs.md) · [Lean Portfolio](https://github.com/shencebebetterme/lean-portfolio)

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

Three modes work offline using only normalized metadata. The CLI never dereferences pointers.

| Mode | Question | Try |
|---|---|---|
| `inspect` | Does every element fit in the supplied allocation? | [Reversed columns](examples/reverse.json) and a [two-byte underflow](examples/underflow.json) |
| `compare` | Does this candidate map every index to the intended source byte after slicing and permuting axes? | [Correct](examples/sliced-transpose.json) and [wrong](examples/square.json) |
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
at **every** index of the transformed view. The exporter also handles
`inspect` and `capsule`. The kernel checks the typed input literals. Inspect
them separately to confirm they match the intended metadata.

## What Lean establishes

* [The bounds check](DLPack/Descriptor.lean) is necessary and sufficient for every logical element of a supported descriptor to fit. On failure the access witness is in shape and its bytes extend beyond the allocation. Signed and zero strides, vector lanes, empty arrays and rank-zero tensors are covered.
* [The comparison](DLPack/Compare.lean) is complete for affine address equality. Only the base and strides of axes with more than one element matter for a nonempty view. [Slicing](DLPack/Slice.lean) supports positive and negative steps. [Transposition](DLPack/Transpose.lean) supports arbitrary axis permutations.
* [The ownership model](DLPack/Capsule.lean) allows either destructor order. Valid prefixes permit at most one consumer and one callback. Every closed history invokes a non-null deleter exactly once, with zero callbacks when absent.

DLPack carries no allocation length. A trusted host supplies the common base
and extent, CPU device and native-endian interpretation. Two descriptors
sharing an address map may still alias, and the checker gives no permission to
write. Proofs start after metadata or event decoding. They do not verify an
actual pointer, implementation of a destructor, device streams or concurrent use.
See the pinned [DLPack v1.4 header](https://github.com/dmlc/dlpack/blob/v1.4/include/dlpack/dlpack.h)
and [Python capsule protocol](https://dmlc.github.io/dlpack/latest/python_spec.html).

## Reproduce locally

```sh
scripts/check.sh                    # Lean + Python 3.10+, no third-party packages
python3.13 -m venv .venv            # optional real NumPy transfers
.venv/bin/python -m pip install --only-binary=:all: -r requirements-numpy.txt
PYTHON=.venv/bin/python scripts/check.sh --numpy
```

The suite rechecks the library with `leanchecker`, audits theorem dependencies
and tests [5,253 address ranges and 3,366 transformations](tests/test_cli.py).
An [independent event grammar](tests/test_capsules.py) checks 15,624 short trace
configurations. The optional [NumPy comparison](tests/numpy_diff.py) uses
910 real DLPack transfers, 14 dtypes and 10,780 address comparisons. It checks
both capsule names during handoff and the resulting NumPy views. It never
invokes or intercepts the native deleter.
