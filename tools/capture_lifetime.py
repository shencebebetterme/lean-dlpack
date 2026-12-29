#!/usr/bin/env python3
"""Record real CPU capsule destruction, managed-tensor release and NumPy aliasing."""

import argparse
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import sysconfig
from tempfile import TemporaryDirectory

import numpy as np


FRESH = "dltensor_versioned"
USED = "used_dltensor_versioned"
WORDS = [257, 2, 4095, 65535]


@contextmanager
def build_producer():
    """Compile only the local C fixture. Accept no input paths or compiler flags."""
    source = Path(__file__).resolve().with_name("lifetime_producer.c")
    with TemporaryDirectory() as tmp:
        name = "_lifetime_producer"
        library = Path(tmp) / (name + sysconfig.get_config_var("EXT_SUFFIX"))
        subprocess.run(["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
                        "-I", sysconfig.get_path("include"), source, "-o", library], check=True)
        spec = importlib.util.spec_from_file_location(name, library)
        native = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(native)
        yield native


class Session:
    """Hold the shell separately from every distinct live array handle."""

    def __init__(self, native, dtype="uint16", words=WORDS):
        if (dtype not in ("uint16", "bfloat16") or len(words) != 4
                or any(type(w) is not int or not 0 <= w < 65536 for w in words)):
            raise ValueError("fixture requires four native 16-bit words")
        self.native = native
        self.session = dict(dtype=dtype, words=words, events=[])
        self.events = self.session["events"]
        self.handles = {}
        self.cap = native.make(dtype == "bfloat16", words)
        self.offered = False
        if native.name(self.cap) != FRESH or not native.address():
            raise RuntimeError("expected a fresh CPU capsule with storage")

    def __dlpack_device__(self):
        return 1, 0

    def __dlpack__(self, *, stream=None, max_version=None, copy=None, dl_device=None):
        if (stream is not None or copy is not False or dl_device not in (None, (1, 0))
                or max_version is None or max_version < (1, 0) or self.offered):
            raise RuntimeError("expected one versioned zero-copy CPU request")
        self.offered = True
        return self.cap

    def drain(self):
        for code in self.native.drain():
            if code in "FU":
                self.events.append(["destroy", FRESH if code == "F" else USED])
            elif code == "R":
                self.events.append(["release"])
            else:
                raise RuntimeError("unexpected native event or duplicate release")
        # Never dereference borrowed memory once its deleter has fired.
        if not self.native.address() and any(space == 0 for space, _ in self.handles.values()):
            raise RuntimeError("consumer retained an array after release")

    def consume(self):
        array = np.from_dlpack(self, copy=False)
        if (not self.offered or self.native.name(self.cap) != USED
                or array.shape != (4,) or array.dtype != np.uint16 or array.strides != (2,)):
            raise RuntimeError("unexpected consumer or rename")
        self.events.append(["adopt", array.ctypes.data == self.native.address()])
        self.handles[0] = (0, array)
        self.drain()

    def refuse(self):
        try:
            np.from_dlpack(self, copy=False)
        except RuntimeError as exc:
            if (not self.offered or self.native.name(self.cap) != FRESH
                    or "Unsupported dtype" not in str(exc)):
                raise
        else:
            raise RuntimeError("expected NumPy to reject bfloat16 before adoption")
        self.events.append(["refused"])
        self.drain()

    def destroy(self):
        del self.cap
        self.drain()

    def fork(self, parent, child, kind, *, wrong=False):
        space, source = self.handles[parent]
        result = source.copy() if (kind == "copy") != wrong else source.view()
        observed = space if np.shares_memory(result, source) else child
        if observed == child and not result.flags.owndata:
            raise RuntimeError("expected an owning independent copy")
        for label, array in self.handles.values():
            if np.shares_memory(result, array) != (label == observed):
                raise RuntimeError("inconsistent whole-array storage identities")
        self.events.append([kind, [parent, space], [child, observed]])
        self.handles[child] = (observed, result)
        self.drain()

    def read(self, handle):
        space, array = self.handles[handle]
        self.events.append(["read", [handle, space], array.tolist()])
        self.drain()

    def drop(self, handle):
        self.events.append(["drop", [handle, self.handles[handle][0]]])
        del self.handles[handle]
        self.drain()

    def finish(self):
        self.drain()
        if self.handles or hasattr(self, "cap") or self.native.address():
            raise RuntimeError("export not fully disposed")
        return self.session


def observe(native, *, alt=False, bad=False):
    case = Session(native)
    case.consume()
    case.fork(0, 1, "alias")
    case.fork(1, 2, "copy", wrong=bad)
    case.read(0)
    if not alt:
        case.destroy()
    case.drop(0)
    case.read(1)
    case.drop(1)
    case.read(2)
    case.fork(2, 3, "alias")
    case.drop(2)
    case.read(3)
    case.drop(3)
    if alt:
        case.destroy()
    accepted = case.finish()

    unused = Session(native)
    unused.destroy()
    discarded = unused.finish()

    unsupported = Session(native, "bfloat16")
    unsupported.refuse()
    unsupported.destroy()
    refused = unsupported.finish()
    return dict(schema="dlpack.cpu.lifetime.v1", sessions=[accepted, discarded, refused])


def encode(record):
    return (json.dumps(record, separators=(",", ":")) + "\n").encode()


def capture_set(native, directory):
    directory.mkdir(parents=True, exist_ok=True)
    if directory.is_symlink() or any(directory.iterdir()):
        raise ValueError("expected an empty capture directory")
    for suffix in ("", "-alt", "-bad"):
        record = observe(native, alt=suffix == "-alt", bad=suffix == "-bad")
        with (directory / f"numpy{suffix}.json").open("xb") as output:
            output.write(encode(record))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--alt", action="store_true", help="retain the renamed shell until last")
    mode.add_argument("--bad", action="store_true", help="substitute view() for the requested copy()")
    mode.add_argument("--out", type=Path, help="write all three recordings to an empty or new directory")
    args = parser.parse_args()
    with build_producer() as producer:
        if args.out is not None:
            try:
                capture_set(producer, args.out)
            except (ValueError, OSError) as exc:
                parser.error(str(exc))
        else:
            sys.stdout.buffer.write(encode(observe(producer, alt=args.alt, bad=args.bad)))
