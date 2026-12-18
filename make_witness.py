#!/usr/bin/env python3
"""Regenerate the 1768-word residue-0 lower-bound witness from its definition.

A word is a tuple (c_0,...,c_10) of nonnegative integers with sum 7 and
checksum sum(i*c_i for i in range(11)) == 0 (mod 11). Words are emitted in
lexicographic order and serialized as compact JSON with a trailing newline.

    python3 make_witness.py > witness_1768.json
    python3 make_witness.py --output witness_1768.json

This is an independent regeneration from the mathematical definition; no
third-party data file is copied or redistributed.
"""
import argparse
import hashlib
import json
import sys

ALPHABET = 11
DEGREE = 7


def generate_words():
    words = []

    def rec(pos, remaining, cur):
        if pos == ALPHABET - 1:
            w = tuple(cur + [remaining])
            if sum(i * w[i] for i in range(ALPHABET)) % ALPHABET == 0:
                words.append(list(w))
            return
        for c in range(remaining + 1):
            cur.append(c)
            rec(pos + 1, remaining - c, cur)
            cur.pop()

    rec(0, DEGREE, [])
    return words


def canonical_bytes():
    words = generate_words()
    return (json.dumps({"words": words}, separators=(",", ":")) + "\n").encode("utf-8")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=str, default=None,
                        help="write JSON to this path instead of stdout")
    args = parser.parse_args(argv)
    raw = canonical_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if args.output:
        with open(args.output, "wb") as f:
            f.write(raw)
        print(f"WITNESS_GENERATED words={len(generate_words())} sha256={digest}")
    else:
        sys.stdout.buffer.write(raw)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
