#!/usr/bin/env python3
"""Unit tests for the exact certificate and the regenerated lower witness."""
import hashlib
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import make_witness  # noqa: E402
import verify  # noqa: E402
import verify_witness  # noqa: E402


class TestUpperCertificate(unittest.TestCase):
    def test_rows_and_dual(self):
        p7, A, B, W, coeffs = verify.check_upper()
        self.assertEqual(len(A), 16)
        self.assertEqual(len(p7), 15)
        self.assertEqual(sum(B[:11]), 8008)
        self.assertEqual(verify.dot(W, B), 372240)
        self.assertEqual(210 * 1773 - 372240, 90)

    def test_coefficient_order(self):
        _, _, _, _, coeffs = verify.check_upper()
        self.assertEqual(coeffs[:3], [210, 262, 218])
        self.assertEqual(coeffs[3:], [210] * 12)
        # x1 is type (6,1), x2 is type (5,2).
        p7 = list(verify.parts(7))
        self.assertEqual(p7[0], (7,))
        self.assertEqual(p7[1], (6, 1))
        self.assertEqual(p7[2], (5, 2))
        self.assertEqual(p7[6], (4, 1, 1, 1))
        self.assertEqual(p7[9], (3, 2, 1, 1))
        self.assertEqual(p7[10], (3, 1, 1, 1, 1))

    def test_lean_source_matches_packaged_file(self):
        packaged = (ROOT / "Check.lean").read_text()
        self.assertEqual(verify.emit_lean(), packaged)
        for forbidden in ("sorry", "native_decide", "axiom "):
            self.assertNotIn(forbidden, packaged)


class TestLowerWitness(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = make_witness.canonical_bytes()
        cls.obj = json.loads(cls.raw.decode("utf-8"))

    def test_regenerated_witness_is_valid_and_complete(self):
        n_words, n_shadows = verify_witness.check_object(self.obj)
        self.assertEqual(n_words, 1768)
        self.assertEqual(n_shadows, 8008)
        self.assertEqual(len(self.obj["words"]), 1768)
        self.assertEqual(
            hashlib.sha256(self.raw).hexdigest(),
            "8182a7768ea4f904a82b30414213d30090652e770e15ec922e8ac3c2421b6d45",
        )

    def test_checksum_definition(self):
        for w in self.obj["words"]:
            self.assertEqual(sum(i * w[i] for i in range(11)) % 11, 0)

    def test_negative_controls(self):
        # Duplicate a word.
        bad = {"words": [self.obj["words"][0], self.obj["words"][0]]}
        with self.assertRaises(ValueError):
            verify_witness.check_object(bad)
        # Wrong sum.
        bad_word = list(self.obj["words"][0])
        bad_word[0] += 1
        with self.assertRaises(ValueError):
            verify_witness.check_object({"words": [bad_word]})
        # Boolean is not an integer multiplicity.
        bool_word = list(self.obj["words"][0])
        bool_word[0] = True
        with self.assertRaises(ValueError):
            verify_witness.check_object({"words": [bool_word]})


if __name__ == "__main__":
    unittest.main()
