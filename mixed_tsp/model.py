"""Small, exact input format. All optimization is on scaled integers."""

from __future__ import annotations

import math
import re
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from itertools import pairwise
from pathlib import Path

from .exact import integer, load_json

Edge = tuple[int, int]
Cost = int | str | Fraction | Decimal


class InputError(ValueError):
    """Invalid input or a failed hypothesis. No approximation is certified."""


class UnsupportedQuotient(InputError):
    """The rooted critical hierarchy is outside the mixed class."""


def rational(value: object) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, str, Decimal, Fraction)):
        raise InputError("use an integer, decimal, or rational string such as '3/2'")
    try:
        if isinstance(value, str) and len(value) > 600:
            s = value.strip()
            if re.fullmatch(r"[+-]?[0-9]+(/[0-9]+)?", s):
                a, _, b = s.partition("/")
                return Fraction(integer(a), integer(b or "1"))
            if re.fullmatch(r"[+-]?(?:[0-9]+(?:[.][0-9]*)?|[.][0-9]+)(?:[eE][+-]?[0-9]+)?", s):
                return Fraction(Decimal(s))
        return Fraction(value)
    except (ValueError, ZeroDivisionError, OverflowError) as exc:
        raise InputError(f"invalid rational number {value!r}") from exc


def vertex(value: object, n: int) -> int:
    if type(value) is not int or not 0 <= value < n:
        raise InputError(f"vertex {value!r} is outside 0..{n - 1}")
    return value


def check_n(n: object) -> int:
    if type(n) is not int or n < 3:
        raise InputError("n must be an integer at least 3")
    return n


def edge_ids(n: int, edges: Iterable[Sequence[int]]) -> tuple[Edge, ...]:
    """Normalize endpoints while preserving the order of the labelled copies."""
    check_n(n)
    result: list[Edge] = []
    degree = [0] * n
    for pair in edges:
        if not isinstance(pair, (list, tuple)) or len(pair) != 2:
            raise InputError("each labelled edge must be [u,v]")
        u, v = sorted(vertex(x, n) for x in pair)
        if u == v:
            raise InputError(f"loop at vertex {u}")
        degree[u] += 1
        degree[v] += 1
        result.append((u, v))
    for v, d in enumerate(degree):
        if d != 4:
            raise InputError(f"degree at vertex {v} is {d}, expected 4 labelled copies")
    return tuple(result)


def expand_x(n: int, rows: Sequence[Sequence[object]]) -> tuple[Edge, ...]:
    """Expand sparse x into the edge IDs of 2x. Missing pairs have value 0."""
    check_n(n)
    expanded: list[Edge] = []
    seen: set[Edge] = set()
    for row in rows:
        if not isinstance(row, (list, tuple)) or len(row) != 3:
            raise InputError("each x entry must be [u,v,value]")
        u, v = sorted((vertex(row[0], n), vertex(row[1], n)))
        if (u, v) in seen or u == v:
            raise InputError(f"repeated pair or loop in x at {(u, v)}")
        seen.add((u, v))
        twice = 2 * rational(row[2])
        if twice not in (0, 1, 2):
            raise InputError(f"x[{u},{v}] must be 0, 1/2 or 1")
        expanded.extend([(u, v)] * int(twice))
    return edge_ids(n, expanded)


def _metric(n: int, raw: Sequence[Sequence[Cost]]) -> tuple[tuple[tuple[int, ...], ...], int]:
    if len(raw) != n or any(not isinstance(row, (list, tuple)) or len(row) != n for row in raw):
        raise InputError(f"cost must be a {n} by {n} matrix")
    rows = [[rational(x) for x in row] for row in raw]
    scale = 1
    for raw_row in rows:
        for raw_value in raw_row:
            scale = math.lcm(scale, raw_value.denominator)
    cost = tuple(tuple(c.numerator * (scale // c.denominator) for c in row) for row in rows)
    low, high = cost[0][1], 0
    for u, row in enumerate(cost):
        if row[u] != 0:
            raise InputError("cost diagonal must be zero")
        for v in range(u):
            if row[v] < 0 or row[v] != cost[v][u]:
                raise InputError(f"cost must be nonnegative and symmetric at {(u, v)}")
            low, high = min(low, row[v]), max(high, row[v])
    # The common [1,2] family needs no cubic check. Otherwise check each triple once.
    if high > 2 * low:
        for i in range(2, n):
            row = cost[i]
            for j in range(1, i):
                other = cost[j]
                a = row[j]
                for k in range(j):
                    b, c = row[k], other[k]
                    if a > b + c or b > a + c or c > a + b:
                        raise InputError(f"triangle inequality fails at vertices {(i, j, k)}")
    return cost, scale


@dataclass(frozen=True, slots=True)
class Instance:
    """Validated metric and degree data. Four-edge connectivity is checked by recognize."""

    n: int
    edges: tuple[Edge, ...]
    cost: tuple[tuple[int, ...], ...]
    scale: int

    @classmethod
    def from_edges(
        cls, n: int, edges: Iterable[Sequence[int]], cost: Sequence[Sequence[Cost]]
    ) -> Instance:
        ids = edge_ids(n, edges)
        return cls(n, ids, *_metric(n, cost))

    @property
    def edge_costs(self) -> tuple[int, ...]:
        return tuple(self.cost[u][v] for u, v in self.edges)

    @property
    def x_cost(self) -> Fraction:
        return Fraction(sum(self.edge_costs), 2 * self.scale)

    @property
    def bound(self) -> Fraction:
        return self.x_cost * Fraction(4, 3)

    def walk_cost(self, walk: Sequence[int]) -> Fraction:
        return Fraction(sum(self.cost[u][v] for u, v in pairwise(walk)), self.scale)


def parse_instance(data: object) -> Instance:
    if not isinstance(data, dict):
        raise InputError("input must be a JSON object")
    n = check_n(data.get("n"))
    if ("x" in data) == ("edges" in data):
        raise InputError("provide exactly one of x or edges")
    rows = data.get("x", data.get("edges"))
    if not isinstance(rows, (list, tuple)) or not isinstance(data.get("cost"), (list, tuple)):
        raise InputError("edge data and cost must be arrays")
    if len(data["cost"]) != n:
        raise InputError("expected n rows in the cost matrix")
    ids = expand_x(n, rows) if "x" in data else edge_ids(n, rows)
    return Instance(n, ids, *_metric(n, data["cost"]))


def load_instance(path: str | Path) -> Instance:
    return parse_instance(load_json(Path(path).read_text(encoding="utf-8")))
