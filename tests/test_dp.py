"""Slow oracles never used by the solver."""

import unittest
from fractions import Fraction
from itertools import combinations, pairwise, permutations, product
from pathlib import Path
from random import Random

from mixed_tsp.dp import EVEN, chain_dp, minimize
from mixed_tsp.hierarchy import recognize
from mixed_tsp.model import load_instance, parse_instance
from mixed_tsp.tour import sample, solve
from mixed_tsp.verify import verify
from tests.test_recognition import all_shores, direct_family
from tools.instances import doubled, generated

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
PHYSICAL = tuple(p for p in product(range(3), repeat=2) if sum(p) > 0)


def exhaustive_chain(rows, prices, mask):
    left, right = mask & 3, mask >> 2
    best = None
    for assignment in product(PHYSICAL, repeat=len(prices)):
        states = [left] + [a % 2 + 2 * (b % 2) for a, b in assignment] + [right]
        masks = [a + 4 * b for a, b in pairwise(states)]
        if not all(m in row for row, m in zip(rows, masks)):
            continue
        total = sum(c * a + d * b for (c, d), (a, b) in zip(prices, assignment))
        total += sum(row[m] for row, m in zip(rows, masks))
        if best is None or total < best:
            best = total
    return best


def exhaustive_global(x, root):
    """Test induced connectivity inside every critical shore on original vertices."""
    ts = all_shores(x.n, x.edges, root)
    critical = direct_family(x.n, x.edges, ts)
    boundary = ts[((1 << x.n) - 1) ^ (1 << root)]
    free = tuple(e for e in range(len(x.edges)) if e not in boundary)
    best = None
    costs = x.edge_costs
    for pair in combinations(boundary, 2):
        for assignment in product(range(3), repeat=len(free)):
            counts = [0] * len(x.edges)
            for e in pair:
                counts[e] = 1
            for e, m in zip(free, assignment):
                counts[e] = m
            value = sum(w * m for w, m in zip(costs, counts))
            if best is not None and value >= best:
                continue
            deg = [0] * x.n
            adj = [0] * x.n
            for (u, v), m in zip(x.edges, counts):
                if m:
                    deg[u] += m
                    deg[v] += m
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            if any(d == 0 or d % 2 for d in deg):
                continue
            for s in critical:
                seen = todo = s & -s
                while todo:
                    b = todo & -todo
                    todo ^= b
                    new = adj[b.bit_length() - 1] & s & ~seen
                    todo |= new
                    seen |= new
                if seen != s:
                    break
            else:
                best = value
    return best


class PathTests(unittest.TestCase):
    def test_320_physical_exhaustive_comparisons(self):
        rng = Random(143)
        count = 0
        for k in range(2, 6):
            for index in range(10):
                rows = [
                    {m: rng.randrange(40) for m in EVEN if index < 6 or rng.randrange(5)}
                    for _ in range(k)
                ]
                prices = [(rng.randrange(10), rng.randrange(10)) for _ in range(k - 1)]
                answer = chain_dp(rows, prices)
                for mask in EVEN:
                    expected = exhaustive_chain(rows, prices, mask)
                    count += 1
                    if expected is None:
                        self.assertNotIn(mask, answer)
                        continue
                    got = answer[mask]
                    self.assertEqual(got.value, expected)
                    links = list(zip(got.internal[::2], got.internal[1::2]))
                    self.assertTrue(all(link in PHYSICAL for link in links))
                    states = [mask & 3] + [a % 2 + 2 * (b % 2) for a, b in links] + [mask >> 2]
                    self.assertEqual(got.child_masks, tuple(a + 4 * b for a, b in pairwise(states)))
                    self.assertEqual(
                        expected,
                        sum(row[m] for row, m in zip(rows, got.child_masks))
                        + sum(c * a + d * b for (c, d), (a, b) in zip(prices, links)),
                    )
        self.assertEqual(count, 320)

    def test_empty_missing_and_00(self):
        self.assertEqual(chain_dp([{}], []), {})
        self.assertEqual(chain_dp([{0: 0}, {0: 0}], [(9, 4)])[0].internal, (0, 2))
        self.assertEqual(chain_dp([{0: 0}, {0: 0}], [(9, 4)])[0].value, 8)
        with self.assertRaises(ValueError):
            chain_dp([{1: 0}], [])
        with self.assertRaises(ValueError):
            chain_dp([], [])

    def test_ten_thousand_children(self):
        # Full hierarchy and reconstruction, no dense 10001^2 cost matrix.
        n = 10001
        h = recognize(n, doubled(n), root=n // 2)
        self.assertEqual(len(h.nodes[-1].children), 10000)
        optimum = minimize(h, [1] * (2 * n))
        self.assertEqual(optimum.value, n)
        self.assertEqual(sum(optimum.multiplicities), n)
        self.assertEqual(len(optimum.tables[-1]), 8)


class GlobalTests(unittest.TestCase):
    def test_global_minimum_by_full_original_id_enumeration(self):
        for name in ("k5", "mixed6", "cycle6"):
            x = load_instance(EXAMPLES / (name + ".json"))
            for root in range(x.n):
                output = solve(x, root)
                self.assertEqual(Fraction(output["euler_cost"]) * x.scale, exhaustive_global(x, root))
                self.assertTrue(verify(x, output)["minimum_in_dp_domain"])

    def test_all_roots_22(self):
        x = load_instance(EXAMPLES / "witness22.json")
        self.assertEqual((x.x_cost, x.bound), (33, 44))
        for root in range(22):
            out = solve(x, root)
            self.assertEqual(out["tour_cost"], "34")
            self.assertEqual(out["euler_cost"], "34")
            self.assertTrue(verify(x, out)["verified"])

    def test_generated_hierarchies(self):
        for seed in range(28):
            x = parse_instance(generated(seed, 1 + seed % 6))
            root = seed % x.n
            out = solve(x, root)
            self.assertGreater(out["hierarchy"]["k5"], 0)
            self.assertGreater(out["hierarchy"]["cycle"], 0)
            self.assertTrue(verify(x, out)["within_bound"])
            draw = sample(x, root, seed)
            self.assertTrue(verify(x, draw)["seeded_replay"])
            self.assertLessEqual(Fraction(out["euler_cost"]), Fraction(draw["expected_euler_cost"]))
            self.assertLessEqual(Fraction(out["euler_cost"]), Fraction(draw["euler_cost"]))

    def test_randomized_bound_is_in_expectation(self):
        x = load_instance(EXAMPLES / "mixed6.json")
        draw = sample(x, seed=2)
        self.assertEqual(draw["tour_cost"], "368")
        self.assertLessEqual(Fraction(draw["expected_euler_cost"]), x.bound)
        self.assertFalse(verify(x, draw)["within_bound"])
        self.assertTrue(verify(x, solve(x))["within_bound"])

    def test_nonoptimal_x_does_not_imply_ratio_to_opt(self):
        n = 5
        cost = [[0 if i == j else 2 if (i - j) % n in (1, 4) else 1 for j in range(n)] for i in range(n)]
        x = parse_instance({"n": n, "edges": doubled(n), "cost": cost})
        opt = min(x.walk_cost((0, *p, 0)) for p in permutations(range(1, n)))
        result = solve(x)
        self.assertEqual((opt, x.x_cost, result["tour_cost"]), (5, 10, "10"))
        self.assertTrue(verify(x, result)["within_bound"])
        self.assertGreater(Fraction(result["tour_cost"]), Fraction(4, 3) * opt)
