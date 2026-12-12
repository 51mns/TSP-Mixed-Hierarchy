"""Reconstruct a labelled Euler circuit, then shortcut at first visits."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from random import Random, SystemRandom

from .dp import EVEN, minimize
from .exact import ratio_text
from .hierarchy import Hierarchy, recognize
from .model import Instance


@dataclass(frozen=True, slots=True)
class Tour:
    root: int
    multiplicities: tuple[int, ...]
    euler: tuple[int, ...]
    edge_order: tuple[int, ...]
    tour: tuple[int, ...]
    euler_cost: Fraction
    tour_cost: Fraction

    def report(self, x: Instance, h: Hierarchy) -> dict:
        return {
            "n": x.n,
            "root": self.root,
            "hierarchy": h.summary(),
            "x_cost": ratio_text(x.x_cost),
            "bound_4_3": ratio_text(x.bound),
            "euler_cost": ratio_text(self.euler_cost),
            "tour_cost": ratio_text(self.tour_cost),
            "tour": list(self.tour),
            "euler": list(self.euler),
            "euler_edge_ids": list(self.edge_order),
            "multiplicities": list(self.multiplicities),
        }


def euler_shortcut(x: Instance, root: int, multiplicities: Sequence[int]) -> Tour:
    """Hierholzer with one residual count per ID, including parallel IDs."""
    if len(multiplicities) != len(x.edges) or any(
        type(m) is not int or not 0 <= m <= 2 for m in multiplicities
    ):
        raise ValueError("invalid multiplicities")
    adj: list[list[tuple[int, int]]] = [[] for _ in range(x.n)]
    left = list(multiplicities)
    for e, (u, v) in enumerate(x.edges):
        if left[e]:
            adj[u].append((v, e))
            adj[v].append((u, e))
    stack = [(root, -1)]
    walk, used = [], []
    while stack:
        u = stack[-1][0]
        while adj[u] and left[adj[u][-1][1]] == 0:
            adj[u].pop()
        if adj[u]:
            v, e = adj[u][-1]
            left[e] -= 1
            stack.append((v, e))
        else:
            v, e = stack.pop()
            walk.append(v)
            if e != -1:
                used.append(e)
    walk.reverse()
    used.reverse()
    if (
        any(left)
        or walk[0] != walk[-1]
        or any(x.edges[e] != (min(u, v), max(u, v)) for u, v, e in zip(walk, walk[1:], used))
    ):
        raise ValueError("multiplicities do not yield a single Euler circuit")
    tour = tuple(dict.fromkeys(walk)) + (root,)
    if len(tour) != x.n + 1:
        raise ValueError("Euler circuit is not spanning")
    euler_cost, tour_cost = x.walk_cost(walk), x.walk_cost(tour)
    if tour_cost > euler_cost:
        raise RuntimeError("metric shortcut increased the cost")
    return Tour(root, tuple(multiplicities), tuple(walk), tuple(used), tour, euler_cost, tour_cost)


def solve(x: Instance, root: int = 0) -> dict:
    """Return the deterministic tour and an independently checkable lower bound."""
    h = recognize(x.n, x.edges, root)
    optimum = minimize(h, x.edge_costs)
    result = euler_shortcut(x, root, optimum.multiplicities)
    if result.euler_cost != Fraction(optimum.value, x.scale) or result.euler_cost > x.bound:
        raise RuntimeError("reconstructed cost violates the DP value or the 4/3 bound")
    return {
        "method": "dp",
        **result.report(x, h),
        "bellman": {
            "scale": x.scale,
            "masks": list(EVEN),
            "lower": [[row[m].value for m in EVEN] for row in optimum.tables],
        },
    }


def sample(x: Instance, root: int = 0, seed: int | None = None) -> dict:
    """Return one draw. A seed is useful for demonstrations and reproducible tests."""
    from .sampling import Sampler

    h = recognize(x.n, x.edges, root)
    sampler = Sampler(h)
    mult = sampler.sample(SystemRandom() if seed is None else Random(seed))
    result = euler_shortcut(x, root, mult)
    expected = sum((w * p for w, p in zip(x.edge_costs, sampler.expected)), Fraction()) / x.scale
    if expected > x.bound:
        raise RuntimeError("expected cost violates the 4/3 bound")
    return {
        "method": "sample",
        **result.report(x, h),
        "expected_euler_cost": ratio_text(expected),
        "expected_multiplicities": list(map(ratio_text, sampler.expected)),
        "seed": seed,
    }
