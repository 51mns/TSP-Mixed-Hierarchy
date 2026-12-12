import json
import subprocess
import sys
import tempfile
import unittest
from copy import deepcopy
from fractions import Fraction
from pathlib import Path

from mixed_tsp.__main__ import _verify
from mixed_tsp.model import InputError, load_instance, parse_instance
from mixed_tsp.tour import euler_shortcut, sample, solve
from mixed_tsp.verify import CertificateError, verify

BASE = Path(__file__).resolve().parents[1]
EXAMPLES = BASE / "examples"


class InputTests(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((EXAMPLES / "k5.json").read_text())

    def test_rational_and_zero_costs(self):
        self.data["cost"] = [[f"{c}/7" for c in row] for row in self.data["cost"]]
        x = parse_instance(self.data)
        self.assertEqual(x.scale, 7)
        self.assertEqual(x.x_cost, Fraction(8, 7))
        self.assertEqual(verify(x, solve(x))["tour_cost"], "1")
        self.data["cost"] = [[0] * 5 for _ in range(5)]
        zero = parse_instance(self.data)
        self.assertEqual(verify(zero, solve(zero))["tour_cost"], "0")

    def test_json_decimal_read_exactly(self):
        for row in self.data["cost"]:
            for i, val in enumerate(row):
                row[i] = val / 10
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "decimal.json"
            path.write_text(json.dumps(self.data))
            x = load_instance(path)
        self.assertEqual(x.x_cost, Fraction(4, 5))
        self.assertEqual(verify(x, solve(x))["tour_cost"], "7/10")

    def test_bad_point_and_matrix(self):
        bad = []
        for row in (
            [0, 0, 1],
            [0, 2, 1],
            [0, 1, "1/3"],
            [True, 1, 1],
            [0, 1, "1/0"],
            [0, 1, -1],
            [0, 1],
            [10, 1, 1],
            [0, 1, 0],
        ):
            data = deepcopy(self.data)
            data["x"][0] = row
            bad.append(data)
        for u, v, val, symmetric in [
            (0, 2, -1, True),
            (0, 1, 10, True),
            (0, 2, 3, False),
            (0, 0, 1, True),
            (0, 1, "NaN", True),
        ]:
            data = deepcopy(self.data)
            data["cost"][u][v] = val
            if symmetric:
                data["cost"][v][u] = val
            bad.append(data)
        bad.extend([None, [], {"n": 2}, {**self.data, "cost": []}, {**self.data, "edges": []}])
        for index, data in enumerate(bad):
            with self.subTest(index=index), self.assertRaises(InputError):
                parse_instance(data)

    def test_bad_root_or_walk(self):
        x = parse_instance(self.data)
        for r in (-1, 5, True, 1.0):
            with self.assertRaises(InputError):
                solve(x, r)  # type: ignore[arg-type]  # Invalid types are deliberate here.
        for mult in ([0] * 10, [1] * 9, [3] * 10, [1] + [0] * 9):
            with self.assertRaises(ValueError):
                euler_shortcut(x, 0, mult)


class CertificateTests(unittest.TestCase):
    def test_tampered_results(self):
        x = load_instance(EXAMPLES / "witness22.json")
        ref = solve(x)
        alterations = [
            ("root", 1),
            ("method", "other"),
            ("euler_cost", "0"),
            ("tour_cost", "0"),
            ("x_cost", "34"),
            ("bound_4_3", "45"),
            ("multiplicities", [0] * len(x.edges)),
            ("euler_edge_ids", list(reversed(ref["euler_edge_ids"]))),
            ("tour", [0] * 23),
            ("euler", []),
            ("bellman", {}),
            ("hierarchy", {}),
            ("tour", None),
        ]
        for key, value in alterations:
            with self.subTest(key=key), self.assertRaises(CertificateError):
                verify(x, {**ref, key: value})
        for key, value in [("scale", 2), ("masks", [0] * 8), ("lower", [])]:
            bad = deepcopy(ref)
            bad["bellman"][key] = value
            with self.assertRaises(CertificateError):
                verify(x, bad)
        for row in (0, 21, 23, -1):
            bad = deepcopy(ref)
            bad["bellman"]["lower"][row][0] += 1
            with self.assertRaises(CertificateError):
                verify(x, bad)

    def test_valid_but_suboptimal_reconstruction_below_bound(self):
        x = load_instance(EXAMPLES / "witness22.json")
        draw = sample(x, seed=42)
        self.assertTrue(Fraction(draw["euler_cost"]) < x.bound)
        self.assertGreater(Fraction(draw["euler_cost"]), 34)
        fake = {**draw, "method": "dp", "bellman": solve(x)["bellman"]}
        with self.assertRaisesRegex(CertificateError, "root lower bound"):
            verify(x, fake)
        with self.assertRaisesRegex(CertificateError, "seeded sample"):
            verify(x, {**draw, "seed": 101})
        with self.assertRaises(CertificateError):
            verify(x, {**draw, "expected_euler_cost": "0"})

    def test_all_roots_checks_order_and_selection(self):
        x = load_instance(EXAMPLES / "k5.json")
        reports = [solve(x, r) for r in range(5)]
        report = {"method": "all_roots", "best_root": 0, "results": reports}
        self.assertTrue(_verify(x, report)["verified"])
        with self.assertRaises(CertificateError):
            _verify(x, {**report, "best_root": 2})
        with self.assertRaises(CertificateError):
            _verify(x, {**report, "results": [reports[0]] * 5})


class CLITests(unittest.TestCase):
    def run_cli(self, *args):
        return subprocess.run(
            [sys.executable, "-m", "mixed_tsp", *map(str, args)],
            cwd=BASE,
            capture_output=True,
            text=True,
            check=False,
        )

    def test_cli_smoke_and_input_protection(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "input.json"
            source.write_bytes((EXAMPLES / "mixed6.json").read_bytes())
            result = Path(tmp) / "proof.json"
            for method, options in (("solve", ["--root", "all"]), ("sample", ["--seed", 2])):
                run = self.run_cli(method, source, *options, "-o", result)
                self.assertEqual(run.returncode, 0, run.stderr)
                checked = self.run_cli("verify", source, result)
                self.assertEqual(checked.returncode, 0, checked.stderr)
                self.assertTrue(json.loads(checked.stdout)["verified"])
            summary = self.run_cli("inspect", source)
            self.assertEqual(json.loads(summary.stdout)["hierarchy"]["k5"], 1)
            before = source.read_bytes()
            run = self.run_cli("solve", source, "-o", source)
            self.assertEqual(run.returncode, 2)
            self.assertEqual(source.read_bytes(), before)
            run = self.run_cli("solve", source, "--root", 90)
            self.assertEqual(run.returncode, 2)
            self.assertNotIn("Traceback", run.stderr)
