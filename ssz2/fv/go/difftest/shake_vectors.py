#!/usr/bin/env python3
"""Generate JSON-lines SHAKE256 vectors for the Lean conformance executable."""

import argparse
import hashlib
import json
from pathlib import Path
import random


def fields(path):
    pairs = []
    for line in path.read_text().splitlines():
        key, separator, value = line.partition(" = ")
        if separator and not key.startswith(("#", "[")):
            pairs.append((key.strip(), value.strip()))
    return pairs


def messages(path):
    entries = fields(path)
    assert [key for key, _ in entries] == ["Len", "Msg", "Output"] * (len(entries) // 3)
    for index in range(0, len(entries), 3):
        bits = int(entries[index][1])
        assert bits % 8 == 0
        message = bytes.fromhex(entries[index + 1][1])[: bits // 8]
        output = bytes.fromhex(entries[index + 2][1])
        yield f"{path.stem}/{index // 3}", message, output


def variable(path):
    entries = fields(path)
    keys = ["COUNT", "Outputlen", "Msg", "Output"]
    assert [key for key, _ in entries] == keys * (len(entries) // 4)
    for index in range(0, len(entries), 4):
        assert int(entries[index][1]) == index // 4
        output = bytes.fromhex(entries[index + 3][1])
        assert int(entries[index + 1][1]) == 8 * len(output)
        yield f"{path.stem}/{index // 4}", bytes.fromhex(entries[index + 2][1]), output


def write_vectors(path, kind, vectors):
    count = 0
    with path.open("w") as output:
        for name, message, expected in vectors:
            assert hashlib.shake_256(message).digest(len(expected)) == expected
            record = {
                "id": name,
                "kind": kind,
                "msg": message.hex(),
                "outlen": len(expected),
                "root": expected.hex(),
            }
            output.write(json.dumps(record, separators=(",", ":")) + "\n")
            count += 1
    return count


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("cavp", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--seed", type=int, default=8526)
    parser.add_argument("--random-cases", type=int, default=4096)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)

    total = 0
    for filename in ("SHAKE256ShortMsg.rsp", "SHAKE256LongMsg.rsp"):
        count = write_vectors(args.out / f"{filename}.jsonl", "ethlib", messages(args.cavp / filename))
        print(f"{filename}: {count} vectors")
        total += count
    count = write_vectors(
        args.out / "SHAKE256VariableOut.rsp.jsonl",
        "ethlib",
        variable(args.cavp / "SHAKE256VariableOut.rsp"),
    )
    print(f"SHAKE256VariableOut.rsp: {count} vectors")
    total += count

    rng = random.Random(args.seed)
    lengths = list(range(301))
    lengths += [rng.randrange(301) for _ in range(args.random_cases - len(lengths))]

    def random_vectors():
        for index, length in enumerate(lengths):
            message = bytes(rng.getrandbits(8) for _ in range(length))
            yield f"hashlib/seed{args.seed}/{index}/len{length}", message, hashlib.shake_256(message).digest(40)

    count = write_vectors(args.out / "hashlib.jsonl", "spec", random_vectors())
    print(f"hashlib seed {args.seed}: {count} vectors")
    total += count
    print(f"total: {total} vectors")


if __name__ == "__main__":
    main()
