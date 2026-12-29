# Input and output contract

All positions are zero-based. All endpoints are exclusive. Use JSON objects
with unique keys and plain integer numbers. Lean's JSON parser decodes the
objects before field validation. Unknown fields, absent required fields and
malformed values are input errors. Use trusted, size-bounded metadata. The CLI
is an offline check on host-provided records and has no process memory access
interface.

## Tensor record

```json
{
  "shape": [2, 3],
  "strides": [3, -1],
  "data_offset": 0,
  "byte_offset": 4,
  "dtype": {"code": 0, "bits": 16, "lanes": 1}
}
```

| Field | Meaning |
|---|---|
| `shape` | Nonnegative signed 64-bit lengths. Use `[]` for a scalar. The CLI accepts up to 256 axes. |
| `strides` | Exactly one signed 64-bit **element** stride per axis, including negative and zero strides. Only rank zero accepts absent or null strides. |
| `data_offset` | Optional nonnegative **byte** distance between a trusted allocation base and the DLTensor data pointer, default zero. It may equal the allocation size. |
| `byte_offset` | Optional DLTensor byte offset relative to data, default zero, must fit uint64. |
| `dtype` | Native-endian bytes. A positive lane count of at most 65,535 is required. |

Use the same allocation base and `allocation_bytes` for the full request.
The latter is an unsigned 64-bit byte count established by the host. Neither
the pointer nor the extent can be recovered from shape and strides. For a null
data pointer on an empty tensor set `data_offset` to 0.

The physical address relative to the allocation base at a valid logical index
`i` is

```text
width = (bits / 8) * lanes
address = data_offset + byte_offset + width * sum(i[k] * strides[k])
```

The implementation uses mathematical integers throughout. The [header](https://github.com/dmlc/dlpack/blob/v1.4/include/dlpack/dlpack.h#L140-L279)
fixes element stride units and byte offsets. Its v1.2+ rule for explicit
strides takes precedence over legacy null-stride shorthand. Older arrays
must first be normalized into explicit element strides. The supported
[code and bit-width pairs](../DLPack/Descriptor.lean) are a local profile.

| Code | Lane widths | Representation |
|---|---|---|
| 0, 1 | 8, 16, 32, 64 | Signed and unsigned integer |
| 2 | 16, 32, 64 | IEEE floating point |
| 4 | 16 | Bfloat |
| 5 | 32, 64, 128 | Complex, total bits per lane |
| 6 | 8 | Boolean |
| 7 through 14 | 8 | FP8 variants |
| 18 | 32 | Bcomplex |

Opaque handles, packed or padded sub-byte types and other code/width pairs
are outside this profile. The adapter assumes CPU memory and the supported
native-endian representation. Only `handoff` checks a separate device,
version and flags record. No mode verifies native alignment.

## Inspect

Pass `mode` equal to `inspect`, `allocation_bytes`, a `tensor`, and an optional
list of `indices` to query. See the [four-axis example](../examples/weights.json).
The checker validates the whole descriptor first. A successful report has
`shape`, `byte_strides`, `element_bytes`, `span`, and `addresses` in query order.
The span is the smallest enclosing byte interval. It can include gaps and is
null for a tensor with any zero extent. A scalar has one element indexed by
`[]`. Queries on empty views fail.

The error `before_allocation` or `past_allocation` gives a legal logical
`index` and its actual `bytes` interval. If both boundaries fail, the lower
one is reported. `bad_index` instead means that a requested coordinate
is outside the logical shape or has the wrong rank.

## Compare

Supply `source` and `candidate` tensor records, `mode` equal to `compare` and
`allocation_bytes`. Both must be valid over the same underlying allocation.
Omit the following fields for the identity transform.

1. `slices` has one object per source axis. Its `first` and `count` are natural numbers. The signed, nonzero `step` is in logical indices. Component `j` selects `first + j * step`. Every selected index must fit. An empty slice permits `first` up to the axis length. No clipping or negative indexing is performed.
2. `order` is a permutation of the source axis numbers. Result axis `j` comes from the sliced axis numbered `order[j]`.

For [the example](../examples/sliced-transpose.json), source axes select
rows 1 and 3 and columns 4, 2 and 0. The result then swaps its axes, becoming
a 3 × 2 view with byte strides −8 and 40. Both byte offsets and signed
strides contribute to the final read.

The checker first enforces identical supported dtypes. It checks each source
slice independently, even when another axis is empty, then validates the
permutation. It compares all read addresses by inspecting the origin and
active strides. A shape mismatch fails even for empty views. Unused strides
on singleton axes and all addresses of an empty view are unobservable.
The `address_mismatch` result provides an output `index` and its
`expected_address` and `candidate_address`.

## Handoff

`mode: "handoff"` uses the fields of `compare` plus an `exported` tensor
and a `header`. Together, `source`, `slices` and `order` describe the intended
transform. `exported` records the DLTensor inside the fresh capsule.
`candidate` is the independently captured consumer layout over the same
allocation. See [the full request](../examples/numpy/transpose.json).

| Header field | Supported values |
|---|---|
| `before`, `after` | `dltensor_versioned` followed by `used_dltensor_versioned` |
| `version` | `[1,0]` for this fixed NumPy DLPack 1.0 profile |
| `device` | `[1,0]` for CPU device 0 |
| `flags` | 0 or 1, allowing read-only views and refusing copied or unknown flags |

Three checks determine the reported failure `stage`, in order.

1. `header` checks the observations above. Unsupported version, device,
   flag or name transition produces `unsupported_header`. An unknown name
   outside the two-name vocabulary fails parsing.
2. `delivery` compares the capsule and receiver with an identity transform.
   It validates both descriptors over `allocation_bytes`. On address
   mismatch, `expected_address` refers to the capsule.
3. `plan` compares the intended transform with the observed capsule. An
   address mismatch includes `expected_address`, `exported_address` and
   `candidate_address`. Successful delivery guarantees that the latter two
   agree, even when singleton-axis strides differ.

This profile records a versioned CPU handoff. The general `compare` mode
also accepts normalized legacy layouts. Ownership histories have their own
`capsule` mode.

## Capsule

Use `mode` equal to `capsule`, a Boolean `has_deleter` and an `events` array.
Each trace starts with one fresh managed tensor after an export. The event
alphabet models a serialized observation of the
[Python protocol](https://dmlc.github.io/dlpack/latest/python_spec.html#implementation).

| Event | Assumption |
|---|---|
| `consume` | Adoption and rename to the used capsule name happen together. |
| `read` | The consumer reads while it owns the managed-tensor reference. |
| `drop_capsule` | Release the capsule. If still fresh, this discharges the release obligation. |
| `drop_owner` | Release the consumer's last reference after adoption. |
| `deleter` | Observe a non-null callback immediately after a releasing destructor. No callback is expected for a null function pointer. |

Renamed capsule destruction and owner destruction may occur in either order.
An unconsumed capsule can be destroyed. The CLI accepts up to 4,096 events.
The default requires a closed trace. `allow_prefix: true` permits unfinished
valid histories, identifiable by `complete: false`. The first invalid
transition reports its `event_index`, `event` and preceding `phase`.
The producer may retain its underlying array. Only the managed reference's
release obligation is modeled.

## Exporting a proof

The alternative invocation `dlpack-check --emit-lean FILE` emits Lean source
on standard output. Exit 0 means the source was generated, even for an
invalid layout. A malformed request produces exit 2 and no source. The
generated program proves both the underlying decision and the Boolean
verdict, including `allow_prefix` and the validity of inspection queries.

For a single raw document use `python3 tools/check_transfer.py FILE`.
This standard-library wrapper checks the proof even when returning JSON.
`--emit-lean` returns the deterministic proof, `--verify-lean PROOF` compares
the complete supplied bytes and replays only regenerated code. Both flags
preserve verdict exits 0 and 1. Malformed input, duplicate keys, noninteger
numbers, certificate mismatch or replay failure return 2 with a diagnostic
on stderr and empty stdout. A SHA-256 header binds exact request bytes
through the external verifier. Whitespace changes invalidate the binding.
See the [replay guide](proofs.md#replay-your-own-transfer).

## Exit status

A file argument is read as one JSON document. With no argument, each
nonblank input line produces exactly one JSON response. The exit status
is the maximum over all requests.

| Exit | Meaning |
|---|---|
| 0 | All requests succeeded. Also used by `--help` and an empty input stream. |
| 1 | At least one rejected request, no input errors. |
| 2 | Malformed input, command usage or file I/O error. |

## Observed CPU lifetimes

For distinct borrowed handles, views and copies, use the separate
[`dlpack.cpu.lifetime.v1` event format](lifetime.md). This path binds the
producer's actual callback observations to the complete handoff history.
