"""Independent, deterministic checks. Enumerate actual reads on small shapes."""

from itertools import product, permutations
import json
import random
import subprocess

from common import BIN, ROOT, batch, compare, inspect, tensor


def positions(shape):
    return list(product(*(range(n) for n in shape)))


def byte_offset(t, ix):
    dtype = t["dtype"]
    w = dtype["bits"] * dtype["lanes"] // 8
    s = sum(i * stride for i, stride in zip(ix, t["strides"], strict=True))
    return t["data_offset"] + t["byte_offset"] + w * s


def test_layouts():
    cases, refs = [], []
    for rank in range(4):
        for shape in product(range(3), repeat=rank):
            coords = positions(shape)
            for strides in product(range(-2, 3), repeat=rank):
                # Alternate vector widths. Compute the allocation from every actual read.
                lanes = 3 if sum(strides) % 2 == 0 else 1
                width = 2 * lanes
                raw = tensor(shape, strides, lanes=lanes)
                baseline = [byte_offset(raw, ix) for ix in coords]
                start = -min(baseline, default=0)
                capacity = start + max(baseline) + width if coords else 0
                variants = [(start, capacity)]
                if coords:
                    variants.append((start, capacity - 1))
                if start:
                    variants.append((start - 1, capacity))
                for base, cap in variants:
                    t = tensor(shape, strides, start=base, ptr=base // 2, lanes=lanes)
                    row = inspect(t, cap, coords)
                    reads = [a + base for a in baseline]
                    span = [min(reads), max(reads) + width] if reads else None
                    cases.append(row)
                    refs.append((span, reads, width))
    for req, obj, (span, reads, width) in zip(cases, batch(cases), refs, strict=True):
        cap = req["allocation_bytes"]
        safe = all(0 <= addr and addr + width <= cap for addr in reads)
        assert obj["valid"] == safe, (req, obj)
        assert obj["span"] == span, (req, obj)
        if safe:
            assert obj["addresses"] == reads, (req, obj)
            assert obj["element_bytes"] == width
            assert obj["byte_strides"] == [s * width for s in req["tensor"]["strides"]]
        else:
            coord = tuple(obj["index"])
            assert coord in req["indices"]
            address = byte_offset(req["tensor"], coord)
            assert obj["bytes"] == [address, address + width]
            assert address < 0 or address + width > cap
            expected = "before_allocation" if address < 0 else "past_allocation"
            assert obj["error"] == expected
    print(f"Layouts: {len(cases):,} bounds and witness checks, rank 0 through 3")


def test_transforms():
    randomizer = random.Random(514)
    cases, refs = [], []
    for rank in range(5):
        for _ in range(18):
            shape = [randomizer.randrange(1, 5) for _ in range(rank)]
            strides = [randomizer.randrange(-4, 5) for _ in shape]
            src = tensor(shape, strides, start=1000)
            slices = []
            for extent in shape:
                step = randomizer.choice([-2, -1, 1, 2])
                first = randomizer.randrange(extent)
                seq = list(range(first, extent if step > 0 else -1, step))
                count = randomizer.randint(1, len(seq))
                if randomizer.randrange(20) == 0:
                    count = 0
                slices.append({"first": first, "step": step, "count": count})
            for p in permutations(range(rank)):
                out = [slices[i]["count"] for i in p]
                start = byte_offset(src, [s["first"] for s in slices])
                steps = [strides[i] * slices[i]["step"] for i in p]
                correct = tensor(out, steps, start=start, ptr=start // 2)
                variants = [correct, tensor(out, steps, start=start + 2)]
                for i in range(rank):
                    changed = list(steps)
                    changed[i] += 1
                    variants.append(tensor(out, changed, start=start))
                for cand in variants:
                    bad = {}
                    for coord in positions(out):
                        before = [s["first"] + s["step"] * coord[p.index(i)]
                                  for i, s in enumerate(slices)]
                        expected, actual = byte_offset(src, before), byte_offset(cand, coord)
                        if expected != actual:
                            bad[coord] = expected, actual
                    cases.append(compare(src, cand, 2048, slices=slices, order=p))
                    refs.append(bad)
    for req, obj, bad in zip(cases, batch(cases), refs, strict=True):
        assert obj["valid"] == (not bad), (req, obj, bad)
        if bad:
            assert obj["error"] == "address_mismatch", (req, obj)
            assert bad[tuple(obj["index"])] == (obj["expected_address"], obj["candidate_address"])
    print(f"Transforms: {len(cases):,} sliced/permuted views and altered descriptors")


def test_edges():
    scalar = tensor([], [])
    legal = [
        inspect(scalar, 2, [[]]),
        inspect(dict(scalar, strides=None), 2),
        inspect({k: v for k, v in scalar.items() if k != "strides"}, 2),
        inspect(tensor([2**63-1], [0]), 2, [[2**63-2]]),
        inspect(tensor([2, 0, 2**63-1], [-2**63, 0, 2**63-1], start=2**64-1), 0),
        inspect(tensor([1], [-2**63], start=2**64-3), 2**64-1, [[0]]),
        inspect(tensor([2], [1], lanes=65535), 65535 * 4),
        compare(tensor([1], [0]), tensor([1], [-1]), 2),
        compare(tensor([0], [1]), tensor([0], [-1], start=100), 0),
    ]
    for code, widths in [(0, [8, 16, 32, 64]), (1, [8, 16, 32, 64]), (2, [16, 32, 64]),
                         (4, [16]), (5, [32, 64, 128]), (6, [8]), (18, [32])]:
        for bits in widths:
            legal.append(inspect(tensor([], [], code=code, bits=bits), bits // 8))
    for code in range(7, 15):
        legal.append(inspect(tensor([], [], code=code, bits=8), 1))
    bad = [
        (inspect(scalar, 1), "past_allocation"),
        (inspect(tensor([2**63], [0]), 2), "extent_not_int64"),
        (inspect(tensor([2], [2**63]), 2), "stride_not_int64"),
        (inspect(tensor([2], [-2**63-1]), 2), "stride_not_int64"),
        (inspect(tensor([2**63-1], [2**63-1]), 2**64-1), "past_allocation"),
        (inspect(tensor([3], [-2**63]), 2**64-1), "before_allocation"),
        (inspect(dict(scalar, byte_offset=2**64), 2), "offset_not_uint64"),
        (inspect(dict(scalar, data_offset=3), 2), "data_past_allocation"),
        (inspect(scalar, 2**64), "allocation_not_uint64"),
        (inspect(tensor([1], [1]), 2, [[1]]), "bad_index"),
        (inspect(tensor([1], [1]), 2, [[]]), "bad_index"),
        (inspect(scalar, 2, [[0]]), "bad_index"),
        (inspect(tensor([0], [1]), 0, [[0]]), "bad_index"),
        (inspect(tensor([], [], lanes=0), 100), "unsupported_dtype"),
        (inspect(tensor([], [], lanes=65536), 2**40), "unsupported_dtype"),
        (compare(scalar, tensor([1], [1]), 2), "shape_mismatch"),
        (compare(scalar, tensor([], [], code=1), 2), "dtype_mismatch"),
        (compare(scalar, scalar, 2, order=[0]), "invalid_permutation"),
        (compare(scalar, scalar, 2, slices=[{"first": 0, "step": 1, "count": 0}]), "invalid_slice"),
    ]
    for code, bits in [(0, 1), (3, 32), (4, 32), (6, 1), (15, 6), (16, 6), (17, 4),
                       (17, 8), (19, 8), (255, 8)]:
        bad.append((inspect(tensor([], [], code=code, bits=bits), 8), "unsupported_dtype"))
    matrix = tensor([2, 3], [3, 1])
    for p in [[0, 0], [1, 1], [0, 2], [0], []]:
        bad.append((compare(matrix, matrix, 12, order=p), "invalid_permutation"))
    for first, count, step in [(1, 3, 1), (0, 3, -1), (0, 0, 0), (4, 0, 1), (0, 2, 0)]:
        sl = [{"first": 0, "count": 2, "step": 1},
              {"first": first, "count": count, "step": step}]
        bad.append((compare(matrix, matrix, 12, slices=sl), "invalid_slice"))
    malformed = [
        {}, {"mode": "unknown"}, inspect(tensor([2], []), 16),
        inspect(tensor([-1], [1]), 16), inspect(tensor([1.5], [1]), 16),
        inspect(tensor([1], [True]), 16), inspect(dict(matrix, strides=None), 12),
        inspect(tensor([0]*257, [0]*257), 1),
        inspect(dict(matrix, byte_offsets=2), 12),
        inspect(dict(matrix, byte_offset=-1), 12),
        {"mode": "capsule", "has_deleter": True, "events": ["bogus"]},
        {"mode": "capsule", "has_deleter": False, "events": ["read"]*4097},
    ]
    for obj in batch(legal):
        assert obj["valid"], obj
    for (req, expected), obj in zip(bad, batch([r for r, _ in bad]), strict=True):
        assert not obj["valid"] and obj["error"] == expected, (req, obj)
    for req, obj in zip(malformed, batch(malformed), strict=True):
        assert obj["error"] == "input", (req, obj)
    assert subprocess.run([BIN, "--help"], capture_output=True).returncode == 0
    raw = subprocess.run([BIN], input="{\n\n", text=True, capture_output=True)
    assert raw.returncode == 2 and json.loads(raw.stdout)["error"] == "input"
    print(f"Edges: {len(legal)} accepted, {len(bad)} rejected, {len(malformed)} malformed")


def test_examples():
    failures = {"duplicate-release": "invalid_transition", "square": "address_mismatch",
                "underflow": "before_allocation"}
    examples = sorted((ROOT / "examples").glob("*.json"))
    assert len(examples) >= 7
    for path in examples:
        rec = subprocess.run([BIN, path], capture_output=True, text=True)
        obj = json.loads(rec.stdout)
        assert obj.get("error") == failures.get(path.stem), (path, obj)
        assert rec.returncode == int(path.stem in failures), (path, obj)
        if path.stem == "weights":
            assert obj["addresses"] == [291]
        if path.stem == "square":
            assert obj["candidate_address"] == 6 and obj["expected_address"] == 2
    print(f"Files: {len(examples)} examples reproduced")


if __name__ == "__main__":
    test_examples()
    test_edges()
    test_layouts()
    test_transforms()
