"""Cross-check the capsule snapshot, NumPy consumer and intended transform."""

from itertools import product
import subprocess
import sys

import numpy as np

from common import ROOT
from numpy_diff import expected_offset

sys.path.insert(0, str(ROOT / "tools"))
from capture_numpy import encode, observe  # noqa: E402
from check_transfer import regenerate  # noqa: E402


def main():
    types = (np.uint8, np.uint16, np.uint32, np.uint64, np.int8, np.int16, np.int32, np.int64,
             np.float16, np.float32, np.float64, np.complex64, np.complex128, np.bool_)
    proofs = [b"import DLPack\n"]
    reads = mismatches = 0
    for index, (dtype, readonly, stale) in enumerate(product(types, (False, True), (False, True))):
        request, base, expected, actual = observe(stale, dtype=dtype, readonly=readonly)
        assert request["header"]["flags"] == int(readonly)
        assert request["header"]["after"] == "used_dltensor_versioned"
        assert request["exported"] == request["candidate"]
        assert np.shares_memory(actual, base) and not actual.flags.writeable
        raw = encode(request)
        code, report, certificate = regenerate(raw)
        assert code == int(stale), (request, report)
        if dtype == np.int16 and not readonly:
            name = "stale" if stale else "transpose"
            assert raw == (ROOT / f"examples/numpy/{name}.json").read_bytes()
            assert certificate == (ROOT / f"examples/numpy/{name}.lean").read_bytes()
        differences = {}
        for ix in np.ndindex(expected.shape):
            left, right = (expected_offset(base, view, ix) for view in (expected, actual))
            if left != right:
                differences[ix] = left, right
            reads += 1
        assert len(differences) == (6 if stale else 0)
        mismatches += len(differences)
        if stale:
            assert report["stage"] == "plan" and report["error"] == "address_mismatch"
            assert differences[tuple(report["index"])] == (
                report["expected_address"], report["candidate_address"])
            assert report["exported_address"] == report["candidate_address"]
            if dtype == np.bool_:
                # All selected values are true. A value-only check misses this fault.
                np.testing.assert_array_equal(expected, actual, strict=True)
            else:
                assert not np.array_equal(expected, actual)
        else:
            np.testing.assert_array_equal(expected, actual, strict=True)
        body = certificate.split(b"import DLPack\n", 1)[1]
        proofs.append(f"namespace Transfer{index}\n".encode() + body +
                      f"end Transfer{index}\n".encode())
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            input=b"".join(proofs), capture_output=True, cwd=ROOT)
    assert not result.returncode and not result.stderr, (result.stdout, result.stderr)
    assert result.stdout.count(b"Evidence.verdict'") == len(proofs) - 1
    print(f"NumPy {np.__version__}: {len(proofs)-1} versioned handoff proofs, "
          f"{reads} independent address pairs, {mismatches} different pairs")


if __name__ == "__main__":
    main()
