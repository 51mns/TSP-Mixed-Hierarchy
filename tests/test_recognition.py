"""An exponential vertex-shore oracle, used only on tiny graphs."""

import unittest
from collections import Counter
from itertools import combinations
from pathlib import Path

from mixed_tsp.hierarchy import recognize, tight_cuts
from mixed_tsp.model import InputError, UnsupportedQuotient, load_instance


def regular(n):
    """All labelled loopless 4-regular multigraphs with pair multiplicity <= 2."""
    degree = [4] * n
    edges: list[tuple[int, int]] = []

    def row(v):
        if v == n:
            yield tuple(edges)
            return

        def fill(u, remaining):
            if u == n:
                if remaining == 0:
                    yield from row(v + 1)
                return
            if remaining > 2 * (n - u):
                return
            for m in range(min(2, remaining, degree[u]) + 1):
                degree[u] -= m
                edges.extend([(v, u)] * m)
                yield from fill(u + 1, remaining - m)
                if m:
                    del edges[-m:]
                degree[u] += m

        yield from fill(v + 1, degree[v])

    yield from row(0)


def all_shores(n, edges, root):
    ts = {}
    for s in range(1, 1 << n):
        if s & (1 << root):
            continue
        cut = tuple(i for i, (u, v) in enumerate(edges) if (s >> u ^ s >> v) & 1)
        if len(cut) < 4:
            return None
        if len(cut) == 4:
            ts[s] = cut
    return ts


def direct_family(n, edges, ts):
    critical = {s for s in ts if not any(0 < (s & t) < min(s, t) for t in ts)}
    out: dict[int, tuple[str, frozenset[int]]] = {}
    for s in critical:
        if s.bit_count() == 1:
            out[s] = ("leaf", frozenset())
            continue
        smaller = [t for t in critical if t != s and t & s == t]
        children = [t for t in smaller if not any(u != t and t & u == t for u in smaller)]
        blocks = children + [((1 << n) - 1) ^ s]
        adj: dict[int, set[int]] = {a: set() for a in blocks}
        counts = []
        for a, b in combinations(blocks, 2):
            count = sum(bool((a >> u & b >> v & 1) or (a >> v & b >> u & 1)) for u, v in edges)
            if count:
                adj[a].add(b)
                adj[b].add(a)
                counts.append(count)
        if len(blocks) == 5 and counts == [1] * 10:
            kind = "k5"
        elif len(blocks) >= 3 and set(counts) == {2} and all(len(row) == 2 for row in adj.values()):
            # The original graph is connected, hence so is its quotient.
            kind = "cycle"
        else:
            return None
        out[s] = (kind, frozenset(children))
    return out


class RecognitionTests(unittest.TestCase):
    def test_all_1770_small_graphs(self):
        totals: Counter[str] = Counter()
        for n in range(3, 7):
            for edges in regular(n):
                root = n - 1
                ts = all_shores(n, edges, root)
                if ts is None:
                    with self.assertRaises(InputError):
                        recognize(n, edges, root)
                    totals["invalid"] += 1
                    continue
                self.assertEqual(tight_cuts(n, edges, root), ts)
                oracle = direct_family(n, edges, ts)
                if oracle is None:
                    with self.assertRaises(UnsupportedQuotient):
                        recognize(n, edges, root)
                    totals["other"] += 1
                    continue
                h = recognize(n, edges, root)
                self.assertEqual(h.tight_count, len(ts))
                self.assertEqual(
                    {
                        node.members: (node.kind, frozenset(h.nodes[i].members for i in node.children))
                        for node in h.nodes
                    },
                    oracle,
                )
                for node in h.nodes:
                    self.assertEqual(node.boundary, ts[node.members])
                totals["mixed"] += 1
        self.assertEqual(totals, {"invalid": 190, "other": 15, "mixed": 1565})

    def test_crossing_tight_cuts(self):
        from tools.instances import doubled

        for n in range(3, 12):
            for r in range(n):
                edges = doubled(n)
                self.assertEqual(tight_cuts(n, edges, r), all_shores(n, edges, r))
                h = recognize(n, edges, r)
                self.assertEqual(h.tight_count, n * (n - 1) // 2)
                self.assertEqual(len(h.nodes), n)
                self.assertEqual(h.summary()["cycle"], 1)

    def test_outside_class_octahedron(self):
        edges = [e for e in combinations(range(6), 2) if e not in ((0, 1), (2, 3), (4, 5))]
        self.assertEqual(len(tight_cuts(6, edges)), 6)
        with self.assertRaisesRegex(UnsupportedQuotient, "6 blocks"):
            recognize(6, edges)

    def test_disconnected_and_small_cut(self):
        from tools.instances import doubled

        two = doubled(3) + [(u + 3, v + 3) for u, v in doubled(3)]
        with self.assertRaisesRegex(InputError, "disconnected"):
            recognize(6, two)
        two[0], two[6] = (0, 3), (1, 4)
        with self.assertRaisesRegex(InputError, "below 4"):
            recognize(6, two)

    def test_frozen_22_all_roots(self):
        x = load_instance(Path(__file__).resolve().parents[1] / "examples/witness22.json")
        cuts = tight_cuts(x.n, x.edges)
        self.assertEqual(len(cuts), 35)
        for r in range(x.n):
            h = recognize(x.n, x.edges, r)
            self.assertEqual(h.summary()["k5"], 3)
            self.assertEqual(h.summary()["cycle"], 11)
            self.assertTrue(all(len(node.children) == 2 for node in h.nodes if node.kind == "cycle"))
            self.assertEqual(
                {node.members: node.boundary for node in h.nodes},
                {s ^ (((1 << x.n) - 1) if s & (1 << r) else 0): cut for s, cut in cuts.items()},
            )
