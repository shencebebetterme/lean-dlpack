#!/usr/bin/env python3
"""Record a versioned NumPy CPU transfer. Only local, owned fixtures are used."""

import argparse
import ctypes as ct
import json
import sys

import numpy as np


class Version(ct.Structure):
    _fields_ = [("major", ct.c_uint32), ("minor", ct.c_uint32)]


class Device(ct.Structure):
    _fields_ = [("kind", ct.c_int32), ("index", ct.c_int32)]


class DType(ct.Structure):
    _fields_ = [("code", ct.c_uint8), ("bits", ct.c_uint8), ("lanes", ct.c_uint16)]


class Tensor(ct.Structure):
    _fields_ = [("data", ct.c_void_p), ("device", Device), ("ndim", ct.c_int32),
                ("dtype", DType), ("shape", ct.POINTER(ct.c_int64)),
                ("strides", ct.POINTER(ct.c_int64)), ("byte_offset", ct.c_uint64)]


class Versioned(ct.Structure):
    _fields_ = [("version", Version), ("manager_ctx", ct.c_void_p),
                ("deleter", ct.c_void_p), ("flags", ct.c_uint64), ("tensor", Tensor)]


get_name = ct.pythonapi.PyCapsule_GetName
get_name.argtypes, get_name.restype = [ct.py_object], ct.c_char_p
get_pointer = ct.pythonapi.PyCapsule_GetPointer
get_pointer.argtypes, get_pointer.restype = [ct.py_object, ct.c_char_p], ct.c_void_p


def describe(base, view):
    if not view.dtype.isnative or any(n % view.itemsize for n in view.strides):
        raise ValueError("expected native-endian, integral element strides")
    code = {"i": 0, "u": 1, "f": 2, "c": 5, "b": 6}[view.dtype.kind]
    return dict(shape=list(view.shape), strides=[n // view.itemsize for n in view.strides],
                data_offset=view.ctypes.data - base.ctypes.data, byte_offset=0,
                dtype=dict(code=code, bits=8 * view.itemsize, lanes=1))


class Producer:
    """Observe the *same* fresh capsule NumPy will consume, before adoption."""

    def __init__(self, base, offered):
        self.base, self.offered = base, offered

    def __dlpack_device__(self):
        return self.offered.__dlpack_device__()

    def __dlpack__(self, *args, **kwargs):
        self.capsule = self.offered.__dlpack__(*args, **kwargs)
        before = get_name(self.capsule)
        if before != b"dltensor_versioned":
            raise ValueError("expected a fresh versioned NumPy capsule")
        ptr = get_pointer(self.capsule, before)
        version = Version.from_address(ptr)
        if (version.major, version.minor) != (1, 0):
            raise ValueError("this fixture requires DLPack 1.0")
        managed = Versioned.from_address(ptr)
        t = managed.tensor
        if t.ndim != self.offered.ndim or not t.shape or not t.strides:
            raise ValueError("expected an explicit shape and strides")
        if t.device.kind != 1 or t.device.index != 0 or t.data is None:
            raise ValueError("expected a nonempty CPU tensor on device 0")
        # Copy the descriptor while the managed tensor is live. Never dereference
        # t.data or call the deleter. No native address leaves this process.
        self.header = dict(before=before.decode(), version=[version.major, version.minor],
                           device=[t.device.kind, t.device.index], flags=managed.flags)
        self.exported = dict(shape=t.shape[:t.ndim], strides=t.strides[:t.ndim],
                             data_offset=t.data - self.base.ctypes.data, byte_offset=t.byte_offset,
                             dtype=dict(code=t.dtype.code, bits=t.dtype.bits, lanes=t.dtype.lanes))
        return self.capsule


def observe(stale=False, *, dtype=np.int16, readonly=False):
    base = np.arange(36).astype(dtype)
    source = base.reshape(6, 6)
    sliced = source[1::2, 5::-2]
    expected = sliced.T
    offered = sliced if stale else expected
    if readonly:
        offered.flags.writeable = False
    tap = Producer(base, offered)
    received = np.from_dlpack(tap, copy=False)
    tap.header["after"] = get_name(tap.capsule).decode()
    if not np.shares_memory(base, received):
        raise ValueError("expected a shared allocation")
    request = dict(mode="handoff", allocation_bytes=base.nbytes, header=tap.header,
                   source=describe(base, source), exported=tap.exported,
                   candidate=describe(base, received),
                   slices=[dict(first=1, count=3, step=2), dict(first=5, count=3, step=-2)],
                   order=[1, 0])
    return request, base, expected, received


def encode(request):
    return (json.dumps(request, indent=2) + "\n").encode("utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stale", action="store_true", help="offer the untransposed slice")
    sys.stdout.buffer.write(encode(observe(parser.parse_args().stale)[0]))
