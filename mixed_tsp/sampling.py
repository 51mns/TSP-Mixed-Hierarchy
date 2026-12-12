"""Exact conditional kernels for recognized mixed critical hierarchies."""

from __future__ import annotations

import json
from fractions import Fraction as F
from functools import lru_cache
from importlib.resources import files
from itertools import combinations, permutations, product
from math import lcm
from typing import Protocol

from .hierarchy import Hierarchy

EVEN = (0, 3, 5, 6, 9, 10, 12, 15)
PAIRS = ((3, 12), (5, 10), (6, 9), (0, 15))
K4 = tuple(combinations(range(4), 2))
VERTICES = (
    (F(1, 3), F(1, 3), F(1, 3), F(0)),
    (F(0), F(2, 3), F(0), F(1, 3)),
    (F(2, 3), F(0), F(0), F(1, 3)),
)


def mask_class(mask):
    return next(i for i, pair in enumerate(PAIRS) if mask in pair)


def transport(mask, source, target):
    """Rename a parity mask between two edge-ID charts."""
    return sum(((mask >> source.index(edge)) & 1) << i for i, edge in enumerate(target))


def class_law(masses):
    return {mask: masses[i] / 2 for i, pair in enumerate(PAIRS) for mask in pair}


def check_law(law, distinguished):
    if set(law) - set(EVEN) or any(p < 0 for p in law.values()) or sum(law.values()) != 1:
        raise ValueError("Invalid even-mask probability law")
    if any(law.get(m, 0) != law.get(15 ^ m, 0) for m in EVEN):
        raise ValueError("Mask law is not complement balanced")
    masses = [sum(law.get(m, 0) for m in pair) for pair in PAIRS]
    if masses[distinguished] + masses[3] != F(1, 3):
        raise ValueError("Distinguished-class invariant failed")
    if any(masses[i] + masses[3] < F(1, 3) for i in range(3)):
        raise ValueError("Invariant triangle failed")
    return masses


def barycentric(law, distinguished):
    masses = check_law(law, distinguished)
    # Cycle charts swap canonical classes 0 and 2.
    if distinguished == 0:
        masses[0], masses[2] = masses[2], masses[0]
    elif distinguished != 2:
        raise ValueError("Expected canonical K5 or cycle chart")
    a = 3 * masses[2]
    result = (a, (3 * masses[1] - a) / 2, (3 * masses[0] - a) / 2)
    if min(result) < 0 or sum(result) != 1:
        raise ValueError("Invalid barycentric coordinates")
    return result


def cycle_rate(k, vertex, mask):
    mode, left, right = decode(mask)
    cls = (0 if mode else 2) if left != right else (1 if mode else 3)
    return (
        F(2, 3)
        if k % 2
        else (
            (F(1, 2), F(1), F(1, 2), F(1)),
            (F(1, 2), F(1, 2), F(1, 2), F(1)),
            (F(1, 2), F(0), F(1, 2), F(1)),
        )[vertex][cls]
    )


def decode(mask):
    mode = bool((mask & 1) ^ ((mask >> 1) & 1))
    return mode, bool(mask & 1), bool(mask & 4)


def pair_mask(mode, state):
    return (1 if state else 2) if mode else (3 if state else 0)


def child_mask(mode, left, right):
    return pair_mask(mode, left) | (pair_mask(mode, right) << 2)


def endpoint_mixture(k, parity, rate):
    """Return (lower cardinality, upper cardinality, upper probability)."""
    low = int(parity)
    high = k if k % 2 == low else k - 1
    if not F(low, k) <= rate <= F(high, k):
        raise ValueError("Unattainable cycle flip rate")
    return low, high, F(0) if high == low else (k * rate - low) / (high - low)


def choose(rng, weighted):
    """Exact finite rational choice using integer randrange, with no floats."""
    weighted = [(value, F(weight)) for value, weight in weighted if weight]
    if not weighted or any(weight < 0 for _, weight in weighted):
        raise ValueError("Empty or negative sampling law")
    denominator = lcm(*(weight.denominator for _, weight in weighted))
    weights = [int(weight * denominator) for _, weight in weighted]
    ticket = rng.randrange(sum(weights))
    for (value, _), weight in zip(weighted, weights):
        if ticket < weight:
            return value
        ticket -= weight
    raise AssertionError("Unreachable integer sampling branch")


def k5_masks(multiplicities):
    degree = [sum(multiplicities[e] for e, pair in enumerate(K4) if v in pair) for v in range(4)]
    root = sum((degree[v] % 2) << v for v in range(4))
    children = []
    for v in range(4):
        bits = [degree[v] % 2] + [
            multiplicities[K4.index(tuple(sorted((v, u))))] % 2 for u in range(4) if u != v
        ]
        children.append(sum(bit << i for i, bit in enumerate(bits)))
    return root, tuple(children)


@lru_cache(maxsize=1)
def certificates():
    data = json.loads(files(__package__).joinpath("data", "k5.json").read_text(encoding="utf-8"))
    result = {}
    for entry in data["certificates"]:
        key = (entry["root"], tuple(entry["labels"]))
        if key in result:
            raise ValueError("Duplicate certificate key")
        result[key] = entry
    if set(result) != {(v, labels) for v in range(3) for labels in product(range(3), repeat=4)}:
        raise ValueError("Incomplete K5 certificate table")
    return result


Law = dict[int, F]
K5Kernel = tuple[tuple[int, ...], tuple[int, ...], dict[int, list[tuple[tuple[int, ...], F]]]]


class RandomSource(Protocol):
    """The two random choices used by sampling or its exhaustive replay."""

    def sample(self, population: list[int], k: int, /) -> list[int]: ...

    def randrange(self, stop: int, /) -> int: ...


class Sampler:
    """Audit exact marginals once, then sample in linear hierarchy traversal time.

    Input must be a recognized hierarchy. Node IDs are bottom-up and top is last.
    `laws` uses the public edge-ID charts in `ports`; all numbers are Fractions.
    """

    def __init__(self, hierarchy: Hierarchy):
        self.hierarchy = hierarchy
        nodes = hierarchy.nodes
        self.links = {}
        # Align adjacent cycle tracks using the endpoint partition of cycle children.
        for nid, node in enumerate(nodes):
            if node.kind != "cycle":
                continue
            links = [tuple(sorted(pair)) for pair in node.links]
            for i, cid in enumerate(node.children):
                child = nodes[cid]
                if child.kind != "cycle":
                    continue
                side = set(child.links[0])
                if any(len(set(pair) & side) != 1 for pair in (links[i], links[i + 1])):
                    raise ValueError("Nontransversal nested cycle endpoint partition")
                if (links[i][0] in side) != (links[i + 1][0] in side):
                    links[i + 1] = links[i + 1][::-1]
            self.links[nid] = tuple(links)
        self.ports = [tuple(node.boundary) for node in nodes]
        for nid, node in enumerate(nodes):
            if node.kind == "cycle":
                self.ports[nid] = self.links[nid][0] + self.links[nid][-1]
        for nid, node in enumerate(nodes):
            if node.kind == "cycle":
                for i, cid in enumerate(node.children):
                    if nodes[cid].kind != "cycle":
                        self.ports[cid] = self.links[nid][i] + self.links[nid][i + 1]
        self.laws: list[Law] = [{} for _ in nodes]
        self.kernels: dict[int, K5Kernel] = {}
        self.rates: dict[int, Law] = {}
        top = len(nodes) - 1
        self.laws[top] = {m: F(1, 6) if m.bit_count() == 2 else F(0) for m in EVEN}
        expected: list[F | None] = [None] * len(hierarchy.edges)
        for edge in nodes[top].boundary:
            expected[edge] = F(1, 2)
        for nid in reversed(range(len(nodes))):
            node = nodes[nid]
            law = self.laws[nid]
            if not law:
                raise ValueError("Unreachable hierarchy node")
            distinguished = 0 if node.kind == "cycle" else 1
            check_law(law, distinguished)
            if node.kind == "leaf":
                continue
            if node.kind == "cycle":
                self._cycle(nid, law, expected)
            elif node.kind == "k5":
                self._k5(nid, law, expected)
            else:
                raise ValueError("Unknown hierarchy node kind")
        if any(p is None or p < 0 or p > F(2, 3) for p in expected):
            raise ValueError("Unowned edge or 2/3 marginal budget failure")
        self.expected = tuple(p for p in expected if p is not None)

    def _assign(self, cid, law, source):
        if self.laws[cid]:
            raise ValueError("Hierarchy child has multiple parents")
        target = self.ports[cid]
        self.laws[cid] = {transport(m, source, target): p for m, p in law.items()}

    @staticmethod
    def _own(expected, edge, value):
        if expected[edge] is not None:
            raise ValueError("Hierarchy edge has multiple owners")
        expected[edge] = value

    def _cycle(self, nid, law, expected):
        node = self.hierarchy.nodes[nid]
        k = len(node.children)
        if k < 2:
            raise ValueError("Cycle requires at least two children")
        mix = barycentric(law, 0)
        rates = {}
        childlaw = dict.fromkeys(EVEN, F(0))
        vertex_laws = [class_law((v[2], v[1], v[0], v[3])) for v in VERTICES]
        for m, p in law.items():
            if not p:
                continue
            # Bayes conditioning of the three input-vertex joint laws.
            rate = sum(mix[v] * vertex_laws[v][m] * cycle_rate(k, v, m) for v in range(3)) / p
            mode, left, right = decode(m)
            endpoint_mixture(k, left != right, rate)
            rates[m] = rate
            # Complement balance makes each resulting complementary pair equiprobable.
            for flip, chance in ((False, 1 - rate), (True, rate)):
                cm = child_mask(mode, left, left != flip)
                childlaw[cm] += p * chance / 2
                childlaw[15 ^ cm] += p * chance / 2
        check_law(childlaw, 1)
        self.rates[nid] = rates
        for i, cid in enumerate(node.children):
            self._assign(cid, childlaw, self.links[nid][i] + self.links[nid][i + 1])
        # Complemented masks have opposite track states with the same flip kernel;
        # even-mode ties average to one and odd-mode states to one half per edge.
        edge_mean = sum(p * (F(1, 2) if decode(m)[0] else F(1)) for m, p in law.items())
        for pair in self.links[nid][1:-1]:
            for edge in pair:
                self._own(expected, edge, edge_mean)

    def _k5(self, nid, law, expected):
        node = self.hierarchy.nodes[nid]
        # Relabel K4 children so the parent's distinguished partition is canonical 2.
        own = self.ports[nid]
        representative = PAIRS[1][0]
        order = next(
            p
            for p in permutations(range(4))
            if mask_class(transport(representative, own, tuple(node.spokes[i] for i in p))) == 2
        )
        spokes = tuple(node.spokes[i] for i in order)
        edges = tuple(node.internal[K4.index(tuple(sorted((order[a], order[b]))))] for a, b in K4)
        children = tuple(node.children[i] for i in order)
        childports = [
            tuple([spokes[v]] + [edges[K4.index(tuple(sorted((v, u))))] for u in range(4) if u != v])
            for v in range(4)
        ]
        labels = tuple(
            mask_class(
                transport(
                    PAIRS[0 if self.hierarchy.nodes[cid].kind == "cycle" else 1][0],
                    self.ports[cid],
                    childports[v],
                )
            )
            for v, cid in enumerate(children)
        )
        plaw = {transport(m, own, spokes): p for m, p in law.items()}
        mix = barycentric(plaw, 2)
        joint = []
        for v in range(3):
            cert = certificates()[v, labels]
            for mult, weight in cert["terms"]:
                probability = mix[v] * F(weight, cert["denominator"])
                if probability:
                    joint.append((tuple(mult), probability))
        rootlaw = dict.fromkeys(EVEN, F(0))
        childlaws = [dict.fromkeys(EVEN, F(0)) for _ in children]
        kernels: dict[int, list[tuple[tuple[int, ...], F]]] = {m: [] for m in EVEN}
        means = [F(0)] * 6
        for mult, p in joint:
            rootmask, masks = k5_masks(mult)
            rootlaw[rootmask] += p
            kernels[rootmask].append((mult, p))
            for v, m in enumerate(masks):
                childlaws[v][m] += p
            for e in range(6):
                means[e] += p * mult[e]
        if rootlaw != plaw:
            raise ValueError("K5 parent marginal mismatch")
        for v, cid in enumerate(children):
            check_law(childlaws[v], labels[v])
            self._assign(cid, childlaws[v], childports[v])
        for edge, value in zip(edges, means):
            self._own(expected, edge, value)
        self.kernels[nid] = (spokes, edges, kernels)

    def sample(self, rng: RandomSource) -> tuple[int, ...]:
        nodes = self.hierarchy.nodes
        result = [0] * len(self.hierarchy.edges)
        top = len(nodes) - 1
        for edge in rng.sample(list(nodes[top].boundary), 2):
            result[edge] = 1
        for nid in reversed(range(len(nodes))):
            node = nodes[nid]
            if node.kind == "leaf":
                continue
            ports = self.ports[nid]
            mask = sum((result[e] % 2) << i for i, e in enumerate(ports))
            if node.kind == "k5":
                spokes, edges, kernel = self.kernels[nid]
                m = transport(mask, ports, spokes)
                mult = choose(rng, kernel[m])
                for edge, count in zip(edges, mult):
                    result[edge] = count
            else:
                k = len(node.children)
                mode, state, right = decode(mask)
                low, high, upper = endpoint_mixture(k, state != right, self.rates[nid][mask])
                count = choose(rng, ((low, 1 - upper), (high, upper)))
                start = rng.randrange(k)
                coin = bool(rng.randrange(2))
                for i in range(k):
                    if (i - start) % k < count:
                        state = not state
                    if i < k - 1:
                        for track, edge in enumerate(self.links[nid][i + 1]):
                            top_track = track == 0
                            result[edge] = (
                                int(top_track == state)
                                if mode
                                else (1 if state else 2 * int(top_track == coin))
                            )
                if state != right:
                    raise AssertionError("Cycle endpoint parity mismatch")
        return tuple(result)
