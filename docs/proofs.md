# How the checker rules out missed coordinates

## 1. Negative strides change which end matters

In the [reversed example](../examples/reverse.json), the first axis
advances by three elements, the second retreats by one and each element
occupies two bytes. At byte offset 4 the sequence of start addresses is
`4, 2, 0, 10, 8, 6`. Reducing the offset to 2 moves the first row's last
element to [−2, 0), even though its starting index and its final index
in row-major order both have valid reads.

[Layout.lean](../DLPack/Layout.lean) chooses the lower and upper corner
index independently for each axis. Signed multiplication preserves order on
nonnegative strides and reverses it on negative ones. `axis_bounds` proves
that step. `corners_bound` adds those bounds over all axes. Both corners
are themselves valid coordinates whenever the tensor is inhabited.
Consequently `View.safe_iff` gives an exact hull test in both directions.
On empty tensors the universal read condition is vacuous, including when the
byte offset would be out of range for any nonempty read.

[Descriptor.lean](../DLPack/Descriptor.lean) connects the internal byte
strides to the external formula in element units. `Tensor.check_iff` gives a
necessary and sufficient criterion for passing under the profile's field
constraints. `Tensor.access_witness` proves that a reported access violation
comes with a valid coordinate extending below zero or beyond capacity.

## 2. Equal spans can hide a transpose

For equal shapes and dtypes on one buffer, compare two address functions
`a(i)` and `b(i)`. Distinct origins provide the all-zero coordinate as a
witness on any nonempty shape. With common origin, changing one axis
stride is observable by putting a one on that axis and zero elsewhere,
provided its extent exceeds one. Every singleton axis contributes zero to
every valid read. This proves exact equivalence with a linear scan of
strides, independent of the number of elements.

[Compare.lean](../DLPack/Compare.lean) proves the witness and completeness
directions separately in `View.difference_witness` and `View.same_iff`.
The latter licenses `View.reads_equal` on an arbitrary read-only memory
snapshot. No property about writes or nonaliasing follows.

## 3. Compose the index transforms

[Slice.lean](../DLPack/Slice.lean) checks start, count and signed step using
the same extremum argument. `Slice.correspondence` relates each in-bounds
target index to a legal source coordinate and its address.
[Transpose.lean](../DLPack/Transpose.lean) pairs each axis with its index
before proving that a permutation preserves the sum. This matters when two
axes have identical lengths and still carry different strides.
`View.crop_transpose_compare` combines both steps with the view checker, so
any accepted candidate agrees with the original at every selected read.

## 4. Track ownership separately

[Capsule.lean](../DLPack/Capsule.lean) models callback obligations after a
destructor explicitly. A prefix can still be waiting for its callback. The
invariant `Counted` counts events independently of the final state.
`Capsule.at_most_once` and `Capsule.closed_iff_counts` derive their guarantees
for all accepted histories. `Capsule.failure_at` proves that the prefix
before a reported failure is valid and that the next event is disallowed.
These are safety properties over supplied histories. They do not force a
program to finish, produce a truthful trace or actually free a buffer.

## 5. Follow the same capsule

[Handoff.check_iff](../DLPack/Handoff.lean) combines a CPU header check
with two independent transfers over a common allocation. One checks the
requested crop and permutation against the recorded DLTensor. The other
compares the DLTensor to the actual received view. `delivery_expected` proves
that the identity comparison indeed leaves the recorded layout unchanged.
`same_reads` composes the two results for each selected coordinate and each
byte of its element on arbitrary shared read-only memory. No sampled values
or address equalities are assumed as premises. The successful concrete
[certificate](../examples/numpy/transpose.lean) discharges the decision.

`stale` proves that a failed transform at the reported index reached the
consumer unchanged. `changed` proves a discrepancy between the DLTensor
and consumer when delivery itself fails. In the [recorded fault](../examples/numpy/stale.lean),
`[1,0]` should select source `[1,3]`, byte 18. Omitting the transpose selects
`[3,5]`, byte 46, in both the capsule and receiver. The injected error belongs
to the producer's choice of view. The NumPy consumer preserved it correctly.

The [recorder](../tools/capture_numpy.py) holds the live NumPy capsule,
validates its version before reading the header, copies shape, strides,
dtype and allocation-relative offsets, and hands that same capsule to
`numpy.from_dlpack(copy=False)`. It never accepts an external pointer,
reads tensor data via ctypes or calls the deleter. This experiment trusts
the local CPython/NumPy ABI, shared allocation and metadata capture.
[56 tests](../tests/handoff_differential.py) check each coordinate against
independent NumPy one-element views, including equal Boolean values at
different addresses. Name observations do not prove release or concurrency
properties.

## Replay your own transfer

Use `python3 tools/check_transfer.py --verify-lean PROOF FILE` for supplied
proofs. The CLI snapshots the input bytes once, computes the external digest,
regenerates typed source and matches the entire supplied file before sending
its own proof to Lean. The final example checks that the native exit status
agrees with `Evidence.verdict`. Trust the parser, typed exporter and digest
comparison. Lean proves arithmetic and policy over the decoded values.
The digest does not authenticate the origin of a record.

The [typed request](../DLPack/Exchange.lean) includes both normalized
descriptors, the common allocation size, a slice per axis and an axis order.
`Exchange.check_iff` connects the actual comparison decision to the
descriptor, slicing, permutation and equivalence requirements.
`Exchange.every_read` and `Exchange.witness` provide positive and negative
evidence. To inspect one report before compiling it, use a fresh directory.

```sh
out=$(mktemp -d)
.lake/build/bin/dlpack-check --emit-lean examples/square.json > "$out/Evidence.lean"
cat "$out/Evidence.lean"
lake env lean -DwarningAsError=true "$out/Evidence.lean"
```

In the last theorem change the claimed candidate address from 6 to 2.
Lean rejects that comparison. The [regression test](../tests/test_certificates.py)
does this automatically and checks that the failed proposition evaluated
to false. It replays 26 reports, including a 4,096-event history.

The [exporter](../DLPack/Export.lean) writes typed numeric literals and
constructor names. It uses `decide +kernel` for concrete facts. Compare
those literals with the intended inputs before relying on the result.
The proof does not authenticate a JSON document or the process that measured
a pointer or emitted an event. Kernel replay of a large report can require
more resources than a normal CLI check.

## Proof checks and external observations

Run `scripts/check.sh` to compile, check [examples](../tests/Examples.lean),
[audit all library and CLI theorem dependencies](../tests/Audit.lean) and
replay the package with `leanchecker`. The audit permits `propext`,
`Classical.choice` and `Quot.sound`. It counts private and automatically
generated theorems alongside named results.

The CLI's JSON parser and adapter are tested separately. The optional
[NumPy test](../tests/numpy_diff.py) calls `__dlpack__` on locally constructed
arrays, checks that `numpy.from_dlpack` changes capsule names for legacy
and versioned transfers, then normalizes NumPy metadata to the profile.
Allocation-relative byte addresses are compared with one-element NumPy views.
For example, a negative stride can use a data pointer in the middle of the
allocation and a zero DLPack byte offset. The test never reads an arbitrary
DLPack header or native buffer contents by pointer, and does not certify the
NumPy implementation.

## Follow the last borrow

The [CPU lifetime proof](lifetime.md#reading-the-proof) derives a read interval
for each handle, fresh storage for each copy and the position of the single
callback relative to every borrowed handle in the closed history.
