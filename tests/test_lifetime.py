"""Exercise the offline lifetime CLI, input binding and semantic counterexamples."""

from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from common import ROOT

sys.path.insert(0, str(ROOT / "tools"))
from check_lifetime import MAX_BYTES, decode, regenerate, run_lean  # noqa: E402


FIX = ROOT / "examples/lifetime"
CHECK = ROOT / "tools/check_lifetime.py"
GOOD, ALT, BAD = (FIX / f"numpy{s}.json" for s in ("", "-alt", "-bad"))


class LifetimeTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)

    def invoke(self, status, *args, mismatch=False):
        result = subprocess.run([sys.executable, "-S", CHECK, *args], cwd=self.tmp,
                                capture_output=True, timeout=180)
        self.assertEqual(result.returncode, status, (result.stdout, result.stderr))
        if status == 2:
            self.assertEqual(result.stdout, b"")
            self.assertTrue(result.stderr)
            if mismatch:
                self.assertIn(b"certificate mismatch", result.stderr)
            return None
        self.assertEqual(result.stderr, b"")
        return json.loads(result.stdout)

    def test_captures(self):
        proofs = {}
        for path, callback in ((GOOD, 8), (ALT, 7), (BAD, 13)):
            proof = self.tmp / f"{path.stem}.lean"
            status = int(path == BAD)
            report = self.invoke(status, path, "--write", proof)
            proofs[path] = proof
            self.assertEqual(report, self.invoke(status, path, "--verify", proof))
            want = dict(adoptions=1, aliases=2, callback_indices=[[callback], [1], [2]], copies=1,
                        events=19, input_sha256=sha256(path.read_bytes()).hexdigest(), reads=4,
                        reads_after_release=0 if status else 2, refusals=1, releases=3,
                        sessions=3, valid=not status, word_mismatches=0)
            if status:
                want.update(error="copy_aliases_parent", index=2, session=0)
                self.assertIn("theorem conclusion : ¬ SafeBatch sample", proof.read_text())
            self.assertEqual(report, want)
            self.assertIn(want["input_sha256"], proof.read_text())
            self.assertNotIn(str(self.tmp), proof.read_text())
        for path, other in permutations(proofs, 2):
            self.invoke(2, path, "--verify", proofs[other], mismatch=True)

    def test_byte_binding(self):
        src = self.tmp / "moved.json"
        proof = self.tmp / "original.lean"
        marker = self.tmp / "should-not-exist"
        self.invoke(0, GOOD, "--write", proof)
        original = proof.read_bytes()
        src.write_bytes(GOOD.read_bytes())
        self.invoke(0, src, "--verify", proof)
        src.write_bytes(GOOD.read_bytes() + b"\n")
        self.invoke(2, src, "--verify", proof, mismatch=True)
        variant = self.tmp / "variant.lean"
        self.invoke(0, src, "--write", variant)
        self.assertNotEqual(variant.read_bytes(), original)
        self.invoke(2, GOOD, "--verify", variant, mismatch=True)
        self.invoke(2, src, "--write", proof)
        self.assertEqual(proof.read_bytes(), original)
        for edit in (original[:-1], original + f'\n#eval IO.FS.writeFile "{marker}" "ran"\n'.encode()):
            proof.write_bytes(edit)
            self.invoke(2, GOOD, "--verify", proof, mismatch=True)
            self.assertEqual(proof.read_bytes(), edit)
            self.assertFalse(marker.exists())

    def test_malformed(self):
        good = GOOD.read_bytes()
        malformed = [b"\xff", b"null", good + good, b" " * (MAX_BYTES + 1)]
        for old, new in ((b'"words":', b'"words":[],"words":'), (b'257', b'257.0'), (b'257', b'NaN'),
                         (b'257', b'65536'), (b'257', b'-1'), (b'257', b'true'), (b'true', b'1'),
                         (b'"schema"', b'"other":0,"schema"'), (b'uint16', b'uint32'),
                         (b'used_dltensor_versioned', b'unknown'), (b'"alias"', b'"alias", 1'),
                         (b'"copy"', b'"#eval"'), (b'[1,0]', b'[1,null]'),
                         (b'[1,0]', b'[1]'), (b'[1,0]', b'[1,2,3]')):
            self.assertIn(old, good)
            malformed.append(good.replace(old, new, 1))
        base = json.loads(good)
        first = base["sessions"][0]
        for items in ([], [first] * 17, [first] * 10, [dict(first, extra=False)],
                      [dict(first, words=[])], [dict(first, words=[0] * 33)],
                      [dict(first, events=[["release"]] * 65)]):
            malformed.append(json.dumps(dict(base, sessions=items)).encode())
        for raw in malformed:
            with self.assertRaises(ValueError, msg=raw[:100]):
                decode(raw)
        path, proof = self.tmp / "input.json", self.tmp / "proof.lean"
        path.write_bytes(malformed[4])
        self.invoke(2, path, "--write", proof)
        self.assertFalse(proof.exists())

    def test_limits_and_late_error(self):
        # Exercise the maximum input dimensions together and then corrupt
        # only the second handoff. Handles and obligations reset per capsule.
        words = list(range(65535, 65503, -1))
        events = ([["adopt", True]] + [["read", [0, 0], words]] * 60 +
                  [["drop", [0, 0]], ["release"], ["destroy", "used_dltensor_versioned"]])
        case = dict(schema="dlpack.cpu.lifetime.v1",
                    sessions=[dict(dtype="uint16", words=words, events=list(events)) for _ in range(2)])
        path = self.tmp / "input.json"
        path.write_text(json.dumps(case))
        self.assertEqual(self.invoke(0, path)["events"], 128)
        case["sessions"][1]["events"][60] = ["read", [0, 0], [0] + words[1:]]
        path.write_text(json.dumps(case))
        result = self.invoke(1, path)
        self.assertEqual((result["session"], result["index"], result["error"], result["word_mismatches"]),
                         (1, 60, "changed_words", 1))

    def test_premature_callback_with_unchanged_readings(self):
        # Refute both the scanner verdict and the independently stated safety
        # property with a typed edit. No affected pointer is touched.
        _, source = regenerate(GOOD.read_bytes())
        control = """
namespace Control
open DLPack.Lifetime

def early := Observed.sample.modify 0 fun t =>
  { t with events := t.events.take 7 ++ [.release, .drop ⟨1, 0⟩] ++ t.events.drop 9 }

def snapshots (t : Trace) :=
  t.events.filterMap (fun | .read h ws => some (h, ws) | _ => none)

example : snapshots early[0] = snapshots Observed.sample[0] := by decide +kernel
example : early[0].events.count .release = 1 := by decide +kernel
example : check early = some ⟨0, 7, .early_release⟩ := by decide +kernel

example : ¬ SafeBatch early := by
  intro h
  have dropped := (h early[0] (List.getElem_mem _)).noEarly
    (early[0].events.take 7) (early[0].events.drop 8) (by decide +kernel)
    ⟨1, 0⟩ (by decide +kernel) rfl
  exact absurd dropped (by decide +kernel)
end Control
"""
        self.assertEqual(run_lean(source + control.encode()), b"")

    def test_unused_capsule_released_before_destruction(self):
        # This history has no borrow to violate Safe.noEarly. It still
        # contradicts Safe.cause, and the CLI must issue a semantic refusal.
        record = json.loads(GOOD.read_bytes())
        record["sessions"][1]["events"].reverse()
        path, proof = self.tmp / "reversed.json", self.tmp / "Reversed.lean"
        path.write_text(json.dumps(record))
        report = self.invoke(1, path, "--write", proof)
        self.assertEqual((report["session"], report["index"], report["error"]),
                         (1, 0, "early_release"))
        self.assertEqual((report["releases"], report["word_mismatches"]), (3, 0))
        self.assertIn("theorem conclusion : ¬ SafeBatch sample", proof.read_text())
        self.assertEqual(report, self.invoke(1, path, "--verify", proof))
        self.invoke(2, GOOD, "--verify", proof, mismatch=True)


if __name__ == "__main__":
    unittest.main()
