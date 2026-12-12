import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path

from mixed_tsp.__main__ import _verify
from mixed_tsp.exact import dump_json, load_json, ratio_text
from mixed_tsp.model import parse_instance, rational
from mixed_tsp.tour import sample, solve


class ExactIoTests(unittest.TestCase):
    def test_large_lcm_and_rational_certificate_roundtrip(self):
        original_limit = sys.get_int_max_str_digits()
        # Ten pairwise-coprime denominators in the same small metric.
        # Each entry is short enough for int, but the LCM has > 4300 digits.
        from math import factorial

        base = factorial(10) * 10**440
        matrix: list[list[int | str]] = [[0] * 5 for _ in range(5)]
        index = 0
        for i in range(5):
            for j in range(i):
                index += 1
                d = index * base + 1
                matrix[i][j] = matrix[j][i] = f"{d + 1}/{d}"
        data = json.loads((Path(__file__).parents[1] / "examples/k5.json").read_text())
        x = parse_instance({**data, "cost": matrix})
        self.assertGreater(x.scale, 10**4300)
        self.assertEqual(rational(ratio_text(x.x_cost)), x.x_cost)
        for original in [solve(x), sample(x, seed=2)]:
            encoded = dump_json(original)
            self.assertEqual(load_json(encoded), original)
            verified = _verify(x, load_json(encoded))
            self.assertTrue(verified["verified"])
            self.assertEqual(load_json(dump_json(verified)), verified)
        self.assertEqual(sys.get_int_max_str_digits(), original_limit)

    def test_long_input_numbers(self):
        huge = "1" + "0" * 5000
        self.assertEqual(load_json(huge), 10**5000)
        self.assertEqual(rational(huge + "/3"), Fraction(10**5000, 3))
        self.assertEqual(rational(huge + ".5"), 10**5000 + Fraction(1, 2))
        with self.assertRaisesRegex(ValueError, "duplicate"):
            load_json('{"n":5,"n":6}')
