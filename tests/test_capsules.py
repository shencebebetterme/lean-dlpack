"""Generate all short traces as words over an independent lifecycle grammar."""

from itertools import product

from common import batch


def complete_words(depth, has_callback):
    callback = ("deleter",) if has_callback else ()
    yield ("drop_capsule",) + callback
    for reads in range(depth + 1):
        # The renamed capsule may go away between any two reads...
        for k in range(reads + 1):
            yield (("consume",) + ("read",)*k + ("drop_capsule",)
                   + ("read",)*(reads-k) + ("drop_owner",) + callback)
        # ...or after the consumer destructor has completed.
        yield ("consume",) + ("read",)*reads + ("drop_owner",) + callback + ("drop_capsule",)


def check_words():
    alphabet = ["consume", "read", "drop_owner", "drop_capsule", "deleter"]
    depth = 5
    size = 0
    for has_callback in [False, True]:
        complete = set(complete_words(depth, has_callback))
        prefixes = {word[:i] for word in complete for i in range(len(word)+1)}
        for allow in [False, True]:
            rows = [{"mode": "capsule", "has_deleter": has_callback, "allow_prefix": allow,
                     "events": seq} for n in range(depth+1) for seq in product(alphabet, repeat=n)]
            for req, result in zip(rows, batch(rows), strict=True):
                seq = req["events"]
                assert result["valid"] == (seq in (prefixes if allow else complete)), (req, result)
                if seq not in prefixes:
                    at = next(k for k in range(len(seq)) if seq[:k+1] not in prefixes)
                    assert result["error"] == "invalid_transition", (req, result)
                    assert result["event_index"] == at and result["event"] == seq[at], (req, result)
                else:
                    assert result["complete"] == (seq in complete), (req, result)
                    if not result["valid"]:
                        assert result["error"] == "unfinished"
                    assert result["deleter_calls"] == seq.count("deleter")
                    assert result["releases"] == seq.count("drop_owner")
                    assert result["consumes"] == seq.count("consume")
            size += len(rows)
    long = ["consume", "drop_capsule"] + ["read"]*4092 + ["drop_owner", "deleter"]
    assert batch([{"mode": "capsule", "has_deleter": True, "events": long}])[0]["complete"]
    print(f"Capsules: {size:,} combinations through {depth} events and a 4,096-event trace")


if __name__ == "__main__":
    check_words()
