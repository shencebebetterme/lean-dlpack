"""Consume genuine NumPy DLPack capsules, then compare normalized array views.

Only array fixtures created here are used. PyCapsule_GetName checks a public
name without accessing the managed tensor pointer. Offsets come from NumPy.
"""

from ctypes import c_char_p, py_object, pythonapi
from itertools import permutations

import numpy as np

from common import batch, compare, inspect, tensor

get_name = pythonapi.PyCapsule_GetName
get_name.restype = c_char_p
get_name.argtypes = [py_object]


class Producer:
    def __init__(self, array, legacy):
        self.array = array
        self.legacy = legacy
        self.name = b"dltensor" if legacy else b"dltensor_versioned"

    def __dlpack_device__(self):
        return self.array.__dlpack_device__()

    def __dlpack__(self, *args, **kwargs):
        if self.legacy:
            self.capsule = self.array.__dlpack__()
        else:
            self.capsule = self.array.__dlpack__(*args, **kwargs)
        assert get_name(self.capsule) == self.name
        return self.capsule


def describe(base, a):
    ptr = a.ctypes.data - base.ctypes.data
    assert all(s % a.itemsize == 0 for s in a.strides)
    code = {"i": 0, "u": 1, "f": 2, "c": 5, "b": 6}[a.dtype.kind]
    return tensor(a.shape, [s // a.itemsize for s in a.strides], ptr=ptr, start=ptr,
                  code=code, bits=8*a.itemsize)


def expected_offset(base, array, ix):
    # A one-element NumPy view retains the address. Indexing a scalar would copy.
    cell = array[tuple(slice(i, i + 1) for i in ix)] if ix else array
    return cell.ctypes.data - base.ctypes.data


def shapes(base):
    yield base.reshape(() if base.size == 1 else base.shape)
    if not base.shape:
        return
    cube = base.reshape(2, 3, 4)
    for order in permutations(range(3)):
        for part in [cube, cube[:, 1:, ::-2], cube[::-1, ::-1], cube[:1, :1, ::3],
                     cube.reshape(3, 4, 2)[:, 0:0, :]]:
            yield part.transpose(order)
    # A zero-stride array created without arbitrary pointer arithmetic.
    yield np.broadcast_arrays(base[:1], base, subok=True)[0].view()


def main():
    rows, expected = [], []
    views = reads = 0
    types = [np.uint8, np.uint16, np.uint32, np.uint64, np.int8, np.int16, np.int32, np.int64,
             np.float16, np.float32, np.float64, np.complex64, np.complex128, np.bool_]
    for dtype in types:
        for base in [np.array(1, dtype=dtype), np.arange(24).astype(dtype)]:
            for a in shapes(base):
                if 0 in a.strides and a.size:
                    # NumPy broadcast views are becoming read-only. The fixture
                    # never writes through this view.
                    a.flags.writeable = False
                for legacy in (False, True):
                    if legacy and not a.flags.writeable:
                        continue
                    tap = Producer(a, legacy)
                    b = np.from_dlpack(tap)
                    assert get_name(tap.capsule) == b"used_" + tap.name
                    assert a.shape == b.shape and a.dtype == b.dtype
                    assert not a.size or np.shares_memory(a, b)
                    assert np.array_equal(a, b)
                    desc = describe(base, b)
                    coords = list(np.ndindex(a.shape))
                    refs = [expected_offset(base, a, ix) for ix in coords]
                    span = [x-base.ctypes.data for x in np.lib.array_utils.byte_bounds(b)] if b.size else None
                    rows.extend([compare(describe(base, a), desc, base.nbytes),
                                 inspect(desc, base.nbytes, coords)])
                    expected.extend([{}, {"addresses": refs, "span": span}])
                    reads += len(coords)
                    views += 1
    for req, ref, actual in zip(rows, expected, batch(rows), strict=True):
        assert actual["valid"], (req, actual)
        for field, value in ref.items():
            assert actual[field] == value, (req, actual, ref)
    print(f"NumPy {np.__version__}: {views:,} actual capsule transfers, "
          f"{len(types)} dtypes, {reads:,} independent addresses")


if __name__ == "__main__":
    main()
