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
