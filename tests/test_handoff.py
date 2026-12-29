"""Verify raw byte bindings, typed acceptance and failing handoff stages offline."""

import copy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from common import ROOT


FIX = ROOT / "examples/numpy"
CHECK = ROOT / "tools/check_transfer.py"


class HandoffTests(unittest.TestCase):
    def invoke(self, expected, *args, diagnostic=None):
        result = subprocess.run([sys.executable, CHECK, *args], capture_output=True)
        self.assertEqual(result.returncode, expected, (result.stdout, result.stderr))
        if expected == 2:
            self.assertEqual(result.stdout, b"")
            self.assertTrue(result.stderr)
        else:
            self.assertEqual(result.stderr, b"")
        if diagnostic:
            self.assertIn(diagnostic, result.stderr)
        return result.stdout

    def test_fixtures(self):
        for name, status in (("transpose", 0), ("stale", 1)):
            request = FIX / f"{name}.json"
            proof = FIX / f"{name}.lean"
            self.assertEqual(self.invoke(status, "--emit-lean", request), proof.read_bytes())
            report = json.loads(self.invoke(status, "--verify-lean", proof, request))
            self.assertEqual(report["request_sha256"], sha256(request.read_bytes()).hexdigest())
            self.assertTrue(report["certificate_verified"])
            for field in ("expected", "exported", "candidate"):
                self.assertEqual(report[field]["span"], [14, 72])
            if status:
                self.assertEqual((report["stage"], report["error"]), ("plan", "address_mismatch"))
                self.assertEqual(report["index"], [1, 0])
                self.assertEqual(report["expected_address"], 18)
                self.assertEqual(report["exported_address"], 46)
                self.assertEqual(report["candidate_address"], 46)

    def test_stale_or_unsafe_certificate(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "request.json"
            proof = Path(tmp) / "certificate.lean"
            marker = Path(tmp) / "unexpected-execution"
            good = FIX / "transpose.lean"
            request = FIX / "transpose.json"
            mismatch = b"certificate mismatch"
            path.write_bytes(request.read_bytes() + b"\n")
            self.invoke(2, "--verify-lean", good, path, diagnostic=mismatch)
            self.invoke(2, "--verify-lean", FIX / "stale.lean", request, diagnostic=mismatch)
            for extra in (b"\n", f'#eval IO.FS.writeFile "{marker}" "ran"\n'.encode()):
                proof.write_bytes(good.read_bytes() + extra)
                self.invoke(2, "--verify-lean", proof, request, diagnostic=mismatch)
                self.assertFalse(marker.exists())
            # Copying a good digest onto another valid proof must not suffice.
            proof.write_bytes(good.read_bytes().split(b"\n", 1)[0] + b"\n" +
                              (FIX / "stale.lean").read_bytes().split(b"\n", 1)[1])
            self.invoke(2, "--verify-lean", proof, request, diagnostic=mismatch)
            for old, new in ((b'"flags": 0', b'"flags": 0, "flags": 0'),
                             (b'"flags": 0', b'"flags": 0.0'),
                             (b'dltensor_versioned', b'unknown')):
                path.write_bytes(request.read_bytes().replace(old, new, 1))
                self.invoke(2, "--emit-lean", path)
            self.invoke(2, "--emit-lean", "--verify-lean", good, request)

    def test_diagnose_the_correct_stage(self):
        request = json.loads((FIX / "transpose.json").read_bytes())
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "case.json"
            for section, changes, stage, error in [
                ("header", {"before": "used_dltensor_versioned"}, "header", "unsupported_header"),
                ("header", {"after": "dltensor_versioned"}, "header", "unsupported_header"),
                ("header", {"device": [2, 0]}, "header", "unsupported_header"),
                ("header", {"version": [2, 0]}, "header", "unsupported_header"),
                ("header", {"flags": 2}, "header", "unsupported_header"),
                ("exported", {"strides": [12, -2]}, "delivery", "address_mismatch"),
                ("candidate", {"strides": [12, -2]}, "delivery", "address_mismatch"),
                ("candidate", {"shape": [2, 3]}, "delivery", "shape_mismatch"),
                ("exported", {"byte_offset": 2}, "delivery", "past_allocation"),
                ("source", {"strides": [7, 1]}, "plan", "past_allocation"),
            ]:
                data = copy.deepcopy(request)
                data[section].update(changes)
                path.write_text(json.dumps(data))
                report = json.loads(self.invoke(1, path))
                self.assertEqual((report["stage"], report["error"]), (stage, error))
            # A different split between the two offsets is observationally identical.
            request["exported"].update(data_offset=0, byte_offset=22)
            path.write_text(json.dumps(request))
            self.invoke(0, path)

    def test_acceptance_includes_inspection_queries_and_prefix_policy(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "case.json"
            trace = dict(mode="capsule", has_deleter=True, events=["consume"])
            for allow in (True, False):
                path.write_text(json.dumps(dict(trace, allow_prefix=allow)))
                proof = self.invoke(int(not allow), "--emit-lean", path)
                self.assertIn(f"def allowPrefix : Bool := {str(allow).lower()}".encode(), proof)
            inspect = json.loads((ROOT / "examples/reverse.json").read_bytes())
            inspect["indices"] = [[99, 0]]
            path.write_text(json.dumps(inspect))
            self.assertEqual(json.loads(self.invoke(1, path))["error"], "bad_index")
            self.invoke(1, ROOT / "examples/square.json")
            self.invoke(0, ROOT / "examples/sliced-transpose.json")


if __name__ == "__main__":
    unittest.main()
