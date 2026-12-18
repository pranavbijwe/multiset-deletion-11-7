#!/usr/bin/env python3
"""Exact verifier for a lower-bound witness for M(11,7) >= 1768.

Standard library only. Checks:
  * JSON object has only the key "words";
  * every word is 11 nonnegative integers summing to 7;
  * words are distinct;
  * all single-deletion shadows are pairwise disjoint;
  * the shadows are exactly all 8008 length-11 multisets of size 6.

Usage: python3 verify_witness.py witness_1768.json
"""
import hashlib
import json
import sys
from itertools import combinations_with_replacement

ALPHABET = 11
DEGREE = 7
SHADOW_COUNT = 8008  # C(11+6-1, 6) = C(16, 6)


def all_shadows():
    expected = set()
    for positions in combinations_with_replacement(range(ALPHABET), DEGREE - 1):
        vec = [0] * ALPHABET
        for i in positions:
            vec[i] += 1
        expected.add(tuple(vec))
    assert len(expected) == SHADOW_COUNT
    return expected


def check_object(obj):
    if not isinstance(obj, dict) or set(obj) != {"words"}:
        raise ValueError("expected a JSON object with exactly one key 'words'")
    words = obj["words"]
    if not isinstance(words, list):
        raise ValueError("'words' must be a list")
    seen_words = set()
    tuples = []
    for word in words:
        if (not isinstance(word, list) or len(word) != ALPHABET
                or any(type(c) is not int or c < 0 or c > DEGREE for c in word)
                or sum(word) != DEGREE):
            raise ValueError(f"invalid word: {word!r}")
        t = tuple(word)
        if t in seen_words:
            raise ValueError(f"duplicate word: {t}")
        seen_words.add(t)
        tuples.append(t)

    shadows = {}
    for t in tuples:
        for i, c in enumerate(t):
            if c:
                shadow = t[:i] + (c - 1,) + t[i + 1:]
                if shadow in shadows:
                    raise ValueError(f"shared shadow: {shadow}")
                shadows[shadow] = t
    expected = all_shadows()
    if set(shadows) != expected:
        raise ValueError(
            f"shadow set mismatch: got {len(shadows)}, expected {SHADOW_COUNT}")
    return len(tuples), len(shadows)


def main(argv):
    if len(argv) != 1:
        print("usage: python3 verify_witness.py WITNESS.json", file=sys.stderr)
        return 2
    with open(argv[0], "rb") as f:
        raw = f.read()
    obj = json.loads(raw.decode("utf-8"))
    n_words, n_shadows = check_object(obj)
    print("LOWER_WITNESS_OK words=%d shadows=%d sha256=%s"
          % (n_words, n_shadows, hashlib.sha256(raw).hexdigest()))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
