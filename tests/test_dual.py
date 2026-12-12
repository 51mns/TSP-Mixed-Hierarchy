import json
import unittest
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random

from mixed_tsp.__main__ import demo
from mixed_tsp.dual import _tight_potentials, certificate, lower_bound
from mixed_tsp.model import Instance, load_instance
from mixed_tsp.tour import solve
from mixed_tsp.verify import verify
from tests.test_recognition import regular
from tools.instances import doubled

BASE = Path(__file__).resolve().parents[1]


class DualTests(unittest.TestCase):
    def test_bundled_demo(self):
        self.assertEqual(
            json.loads((BASE / "examples/witness22.json").read_text()),
            json.loads((BASE / "mixed_tsp/data/witness22.json").read_text()),
        )
        result = demo()
        self.assertEqual((result["roots_verified"], result["roots_at_best_cost"]), (22, 22))
        self.assertEqual(result["x_optimal"], "proved")
        self.assertEqual(result["held_karp_lower_bound"], "33")
        self.assertEqual(result["tour_cost"], "34")
        x = load_instance(BASE / "examples/witness22.json")
        self.assertEqual(lower_bound(x, [2] * 22), 33)
        self.assertEqual(verify(x, solve(x))["tour_4_3_vs_opt"], "proved")

    def test_fractional_star_metric_forces_signed_solution(self):
        p = [1, 3, 8, 2, 11]
        cost = [[Fraction(a + b, 7) if u != v else 0 for v, b in enumerate(p)] for u, a in enumerate(p)]
        x = Instance.from_edges(5, combinations(range(5), 2), cost)
        self.assertLess(
            lower_bound(x, [a + sorted(p[:u] + p[u + 1 :])[1] for u, a in enumerate(p)]), x.x_cost
        )
        proof = certificate(x)
        self.assertEqual(proof["x_optimal"], "proved")
        self.assertEqual(proof["potential_denominator"], 14)
        self.assertEqual(proof["potential_numerators"], [2 * a for a in p])
        self.assertEqual(lower_bound(x, proof["potential_numerators"]), x.x_cost)

    def test_gap_in_degree_relaxation_is_inconclusive(self):
        # Two cheap triangles. The tour has the subtour LP optimum, as the cut
        # requires two costly crossings. Degree equations alone allow two cycles.
        cost = [[int(u != v) + int((u < 3) != (v < 3)) for v in range(6)] for u in range(6)]
        x = Instance.from_edges(6, doubled(6), cost)
        self.assertEqual(x.x_cost, 8)
        self.assertEqual(certificate(x)["lower_bound"], "6")
        self.assertEqual(certificate(x)["x_optimal"], "unknown")
        self.assertIsNone(_tight_potentials(x))

    def test_nonoptimal_input_never_claims_ratio(self):
        n = 5
        edges = doubled(n)
        graph = {tuple(sorted(e)) for e in edges}
        cost = [[int(u != v) + int(tuple(sorted((u, v))) in graph) for v in range(n)] for u in range(n)]
        x = Instance.from_edges(n, edges, cost)
        proof = verify(x, solve(x))
        self.assertEqual(proof["held_karp"]["lower_bound"], "5")
        self.assertEqual(proof["held_karp"]["x_optimal"], "unknown")
        self.assertEqual(proof["tour_4_3_vs_opt"], "unknown")
        self.assertEqual(proof["tour_cost"], "10")

    def test_difference_constraints_against_small_exact_minima(self):
        rng = Random(5611)
        for n in range(3, 6):
            points = list(regular(n))
            for _ in range(20):
                cost = [[0] * n for _ in range(n)]
                for u, v in combinations(range(n), 2):
                    cost[u][v] = cost[v][u] = rng.randrange(10, 21)
                values = [Fraction(sum(cost[u][v] for u, v in es), 2) for es in points]
                optimum = min(values)
                for edges, value in zip(points, values):
                    x = Instance.from_edges(n, edges, cost)
                    q = _tight_potentials(x)
                    self.assertEqual(q is not None, value == optimum)
                    if q is not None:
                        self.assertEqual(lower_bound(x, q), value)
                    self.assertLessEqual(Fraction(certificate(x)["lower_bound"]), optimum)
        with self.assertRaises(ValueError):
            lower_bound(x, [1, 2, 3])
