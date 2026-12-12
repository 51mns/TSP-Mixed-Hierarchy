import random
import unittest
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from unittest.mock import patch

from mixed_tsp.sampling import (
    EVEN,
    PAIRS,
    VERTICES,
    Sampler,
    barycentric,
    certificates,
    check_law,
    child_mask,
    class_law,
    cycle_rate,
    decode,
    endpoint_mixture,
    k5_masks,
)

ROOT = Path(__file__).resolve().parents[1]


class CertificateTests(unittest.TestCase):
    def test_all_243_keys_and_independent_integer_checks(self):
        table = certificates()
        self.assertEqual(set(table), set(product(range(3), product(range(3), repeat=4))))
        edges = tuple(combinations(range(4), 2))
        for (root, labels), cert in table.items():
            denominator = cert["denominator"]
            self.assertEqual(sum(w for _, w in cert["terms"]), denominator)
            self.assertEqual(denominator % 6, 0)
            laws = [[0] * 16 for _ in range(5)]
            use = [0] * 6
            for mult, weight in cert["terms"]:
                self.assertGreater(weight, 0)
                self.assertEqual(len(mult), 6)
                self.assertTrue(all(m in (0, 1, 2) for m in mult))
                for cut in range(1, 15):
                    self.assertTrue(
                        any(m and ((cut >> u) & 1) != ((cut >> v) & 1) for (u, v), m in zip(edges, mult))
                    )
                degrees = [sum(m for (u, v), m in zip(edges, mult) if x in (u, v)) for x in range(4)]
                masks = [sum((degree % 2) << i for i, degree in enumerate(degrees))]
                for x in range(4):
                    bits = [degrees[x] % 2]
                    bits.extend(mult[edges.index(tuple(sorted((x, y))))] % 2 for y in range(4) if y != x)
                    masks.append(sum(bit << i for i, bit in enumerate(bits)))
                self.assertEqual((masks[0], tuple(masks[1:])), k5_masks(mult))
                for v, mask in enumerate(masks):
                    self.assertEqual(mask.bit_count() % 2, 0)
                    laws[v][mask] += weight
                for e, m in enumerate(mult):
                    use[e] += weight * m
            self.assertTrue(all(3 * value <= 2 * denominator for value in use))
            for cls, pair in enumerate(PAIRS):
                count = (
                    (1 if cls < 3 else 0)
                    if root == 0
                    else (
                        (2 if cls == 1 else 1 if cls == 3 else 0)
                        if root == 1
                        else (2 if cls == 0 else 1 if cls == 3 else 0)
                    )
                )
                for mask in pair:
                    self.assertEqual(6 * laws[0][mask], denominator * count)
            for v, label in enumerate(labels, 1):
                law = {m: F(laws[v][m], denominator) for m in EVEN}
                check_law(law, label)

    def test_barycentric_vertices_and_interior(self):
        for distinguished in (0, 2):
            for weights in (
                (F(1), F(0), F(0)),
                (F(0), F(1), F(0)),
                (F(0), F(0), F(1)),
                (F(1, 5), F(3, 10), F(1, 2)),
            ):
                masses = [sum(weights[v] * VERTICES[v][i] for v in range(3)) for i in range(4)]
                if distinguished == 0:
                    masses[0], masses[2] = masses[2], masses[0]
                self.assertEqual(barycentric(class_law(masses), distinguished), weights)

    def test_189_cycle_length_vertex_laws(self):
        # 63 lengths times 3 vertices. Count actual shifted intervals, independently
        # of the production analytic audit; inspect every child's marginal.
        laws_checked = 0
        for k in range(2, 65):
            for vertex in range(3):
                v = VERTICES[vertex]
                law = class_law((v[2], v[1], v[0], v[3]))
                childlaws = [dict.fromkeys(EVEN, F(0)) for _ in range(k)]
                edge_mean = F(0)
                sampled_edge_means = [F(0)] * (k - 1)
                for mask, p in law.items():
                    if not p:
                        continue
                    mode, left, right = decode(mask)
                    rate = cycle_rate(k, vertex, mask)
                    lo, hi, upper = endpoint_mixture(k, left != right, rate)
                    flip_counts = [F(0)] * k
                    for cardinal, chance in ((lo, 1 - upper), (hi, upper)):
                        if not chance:
                            continue
                        counts = [[0] * 16 for _ in range(k)]
                        flip_hits = [0] * k
                        for shift in range(k):
                            flips = {(shift + offset) % k for offset in range(cardinal)}
                            state = left
                            for i in range(k):
                                before = state
                                state ^= i in flips
                                cm = child_mask(mode, before, state)
                                counts[i][cm] += 1
                                flip_hits[i] += i in flips
                            self.assertEqual(state, right)
                        for i in range(k):
                            flip_counts[i] += chance * F(flip_hits[i], k)
                            for m in EVEN:
                                childlaws[i][m] += p * chance * F(counts[i][m], k)
                            if i < k - 1:
                                top_uses = sum(counts[i][m] for m in EVEN if m & 4) if mode else k
                                sampled_edge_means[i] += p * chance * F(top_uses, k)
                    self.assertEqual(flip_counts, [rate] * k)
                    edge_mean += p * (F(1, 2) if mode else F(1))
                for childlaw in childlaws:
                    check_law(childlaw, 1)
                self.assertEqual(edge_mean, F(2, 3))
                self.assertEqual(sampled_edge_means, [F(2, 3)] * (k - 1))
                laws_checked += 1
        self.assertEqual(laws_checked, 189)


class HierarchySamplingTests(unittest.TestCase):
    def assert_tour(self, n, edges, mult):
        self.assertEqual(len(edges), len(mult))
        degree = [0] * n
        adjacency: list[set[int]] = [set() for _ in range(n)]
        for (u, v), count in zip(edges, mult):
            self.assertIn(count, (0, 1, 2))
            degree[u] += count
            degree[v] += count
            if count:
                adjacency[u].add(v)
                adjacency[v].add(u)
        self.assertTrue(all(d > 0 and d % 2 == 0 for d in degree))
        seen, todo = {0}, [0]
        while todo:
            for v in adjacency[todo.pop()] - seen:
                seen.add(v)
                todo.append(v)
        self.assertEqual(len(seen), n)

    def audit_graph(self, n, edges, kinds=None):
        from mixed_tsp.hierarchy import recognize

        hierarchy = recognize(n, tuple(edges), root=0)
        sampler = Sampler(hierarchy)
        self.assertTrue(all(isinstance(p, F) and p <= F(2, 3) for p in sampler.expected))
        if kinds:
            self.assertTrue(set(kinds) <= {node.kind for node in hierarchy.nodes})
        rng = random.Random(314159)
        for _ in range(150):
            self.assert_tour(n, edges, sampler.sample(rng))
        self.assertEqual(sampler.sample(random.Random(5)), sampler.sample(random.Random(5)))
        return hierarchy

    def test_examples(self):
        from mixed_tsp.model import load_instance

        for name in ("cycle6", "k5", "witness22"):
            with self.subTest(name=name):
                x = load_instance(ROOT / "examples" / (name + ".json"))
                self.audit_graph(x.n, x.edges)

    def test_chart_permutations_and_exterior_roots(self):
        from mixed_tsp.hierarchy import recognize
        from mixed_tsp.model import load_instance

        x = load_instance(ROOT / "examples" / "witness22.json")
        edges = list(x.edges)
        random.Random(71).shuffle(edges)
        edges = [(v, u) if i % 2 else (u, v) for i, (u, v) in enumerate(edges)]
        for root in range(x.n):
            sampler = Sampler(recognize(x.n, tuple(edges), root=root))
            for seed in range(5):
                self.assert_tour(x.n, edges, sampler.sample(random.Random(seed)))

    def test_exhaustive_production_sample_branches(self):
        from mixed_tsp.hierarchy import recognize
        from mixed_tsp.sampling import transport

        class PendingChoice(Exception):
            def __init__(self, choices):
                self.choices = choices

        class ReplayRandom:
            # Force every random operation in the real sampler through the same
            # exact branching mechanism, including the root pair, shift and coin.
            def __init__(self, prefix):
                self.prefix = prefix
                self.position = 0

            def choose(self, rng, weighted):
                choices = [(value, F(weight)) for value, weight in weighted if weight]
                self_total = sum(weight for _, weight in choices)
                if self_total <= 0 or any(weight < 0 for _, weight in choices):
                    raise AssertionError("Invalid production sampling branch")
                choices = [(value, weight / self_total) for value, weight in choices]
                if self.position == len(self.prefix):
                    raise PendingChoice(choices)
                value = self.prefix[self.position]
                self.position += 1
                if value not in [choice for choice, _ in choices]:
                    raise AssertionError("Replay diverged from production choices")
                return value

            def sample(self, population, k):
                # Ordering the chosen root pair has no effect on sample(); every
                # unordered k-subset has equal probability under Random.sample.
                return self.choose(self, ((value, F(1)) for value in combinations(population, k)))

            def randrange(self, stop):
                return self.choose(self, ((value, F(1)) for value in range(stop)))

        def doubled_cycle(n):
            return [(i, (i + 1) % n) for i in range(n) for _ in range(2)]

        def expand_to_k4(n, edges, vertex):
            incident = [e for e, pair in enumerate(edges) if vertex in pair]
            vertices = [vertex, n, n + 1, n + 2]
            result = list(edges)
            for e, child in zip(incident, vertices):
                result[e] = tuple(child if x == vertex else x for x in result[e])
            result.extend(combinations(vertices, 2))
            return n + 3, result

        cases: list[tuple[str, int, list[tuple[int, int]], str, str | None]] = [
            ("even-child-cycle", 5, doubled_cycle(5), "cycle", None),
            ("odd-child-cycle", 6, doubled_cycle(6), "cycle", None),
            ("k5", 5, list(combinations(range(5), 2)), "k5", None),
        ]
        n, edges = self.expand_vertex(4, doubled_cycle(4), 2)
        cases.append(("cycle-to-cycle", n, edges, "cycle", "cycle"))
        n, edges = self.expand_vertex(5, list(combinations(range(5), 2)), 2)
        cases.append(("k5-to-cycle", n, edges, "k5", "cycle"))
        n, edges = expand_to_k4(3, doubled_cycle(3), 1)
        cases.append(("cycle-to-k5-interior", n, edges, "cycle", "k5"))
        total_branches = 0
        for name, n, edges, parent_kind, child_kind in cases:
            with self.subTest(name=name):
                hierarchy = recognize(n, tuple(edges), root=0)
                sampler = Sampler(hierarchy)
                self.assertEqual(hierarchy.nodes[-1].kind, parent_kind)
                if child_kind:
                    self.assertTrue(
                        any(
                            node.kind == parent_kind
                            and any(hierarchy.nodes[cid].kind == child_kind for cid in node.children)
                            for node in hierarchy.nodes
                        )
                    )
                if name == "cycle-to-k5-interior":
                    # This nonvertex K5 input produces a strictly interior child
                    # boundary law; the exhaustive audit below includes that law.
                    interior = False
                    nonvertex_input = False
                    for nid, node in enumerate(hierarchy.nodes):
                        if node.kind != "cycle":
                            masses = check_law(sampler.laws[nid], 1)
                            masses[1], masses[2] = masses[2], masses[1]
                            interior |= min(barycentric(class_law(masses), 2)) > 0
                        if node.kind == "k5":
                            spokes, _, _ = sampler.kernels[nid]
                            law = {
                                transport(m, sampler.ports[nid], spokes): p
                                for m, p in sampler.laws[nid].items()
                            }
                            nonvertex_input |= sum(weight > 0 for weight in barycentric(law, 2)) > 1
                    self.assertTrue(interior, "Fixture must produce a strict interior boundary law")
                    self.assertTrue(nonvertex_input, "Fixture must mix multiple K5 certificates")
                frontier: list[tuple[tuple[object, ...], F]] = [((), F(1))]
                means = [F(0)] * len(edges)
                laws = [dict.fromkeys(EVEN, F(0)) for _ in hierarchy.nodes]
                mass = F(0)
                branches = 0
                while frontier:
                    prefix, probability = frontier.pop()
                    rng = ReplayRandom(prefix)
                    try:
                        with patch("mixed_tsp.sampling.choose", rng.choose):
                            mult = sampler.sample(rng)
                    except PendingChoice as pending:
                        frontier.extend(
                            (prefix + (value,), probability * weight)
                            for value, weight in pending.choices
                        )
                        continue
                    self.assertEqual(rng.position, len(prefix))
                    self.assert_tour(n, edges, mult)
                    mass += probability
                    branches += 1
                    for e, value in enumerate(mult):
                        means[e] += probability * value
                    for nid, ports in enumerate(sampler.ports):
                        mask = sum((mult[e] % 2) << i for i, e in enumerate(ports))
                        laws[nid][mask] += probability
                self.assertGreater(branches, 0)
                self.assertEqual(mass, F(1))
                self.assertEqual(tuple(means), sampler.expected)
                self.assertEqual(laws, sampler.laws)
                total_branches += branches
        self.assertGreater(total_branches, 500)

    @staticmethod
    def expand_vertex(n, edges, vertex):
        # Split each external two-edge parent link across the child's two ends.
        incident = [e for e, pair in enumerate(edges) if vertex in pair]
        result = list(edges)
        for e in (incident[1], incident[3]):
            result[e] = tuple(n if x == vertex else x for x in result[e])
        result += [(vertex, n), (vertex, n)]
        return n + 1, result

    def test_nested_cycle_to_cycle(self):
        edges = [(i, (i + 1) % 4) for i in range(4) for _ in range(2)]
        n, edges = self.expand_vertex(4, edges, 2)
        hierarchy = self.audit_graph(n, edges, ("cycle",))
        self.assertGreaterEqual(sum(node.kind == "cycle" for node in hierarchy.nodes), 2)

    def test_nested_k5_to_cycle(self):
        edges = list(combinations(range(5), 2))
        n, edges = self.expand_vertex(5, edges, 2)
        self.audit_graph(n, edges, ("k5", "cycle"))


if __name__ == "__main__":
    unittest.main()
