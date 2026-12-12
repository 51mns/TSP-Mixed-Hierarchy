"""Deterministic minimum over the support-compatible connected subgraphs.

A table entry excludes the price of its four boundary IDs. Each child sees
the actual parities of its own IDs; a bit never refers to an unlabelled pair.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, pairwise, product

from .hierarchy import Hierarchy, Node

EVEN = (0, 3, 5, 6, 9, 10, 12, 15)
ROOT_PAIRS = (3, 5, 6, 9, 10, 12)
K4 = tuple(combinations(range(4), 2))


@dataclass(frozen=True, slots=True)
class Entry:
    value: int
    internal: tuple[int, ...] = ()
    child_masks: tuple[int, ...] = ()


@dataclass(frozen=True, slots=True)
class Optimum:
    value: int
    multiplicities: tuple[int, ...]
    masks: tuple[int, ...]
    tables: tuple[dict[int, Entry], ...]


def _rename(order: tuple[int, ...], boundary: tuple[int, ...]) -> dict[int, int]:
    """Tabulate canonical local mask -> sorted boundary mask."""
    bits = tuple(1 << boundary.index(e) for e in order)
    return {m: sum(b for j, b in enumerate(bits) if m & (1 << j)) for m in EVEN}


def _connected(m: tuple[int, ...]) -> bool:
    reached = {0}
    for _ in range(3):
        for (a, b), x in zip(K4, m):
            if x and (a in reached or b in reached):
                reached.update((a, b))
    return len(reached) == 4


@lru_cache(maxsize=1)
def _k4_patterns() -> tuple[tuple[int, tuple[int, ...], tuple[int, ...]], ...]:
    """Each connected K4 assignment determines all four spoke bits by parity."""
    patterns = []
    for m in product(range(3), repeat=6):
        if not _connected(m):
            continue
        parent = 0
        masks = []
        for v in range(4):
            bits = [x & 1 for uv, x in zip(K4, m) if v in uv]
            spoke = sum(bits) & 1
            parent |= spoke << v
            masks.append(spoke | sum(x << (1 + i) for i, x in enumerate(bits)))
        patterns.append((parent, tuple(masks), m))
    return tuple(patterns)


def _k5(
    node: Node, h: Hierarchy, tables: list[dict[int, Entry]], costs: Sequence[int]
) -> dict[int, Entry]:
    parent = _rename(node.spokes, node.boundary)
    charts = []
    for v, cid in enumerate(node.children):
        ports = (node.spokes[v],) + tuple(e for uv, e in zip(K4, node.internal) if v in uv)
        charts.append(_rename(ports, h.nodes[cid].boundary))
    w = tuple(costs[e] for e in node.internal)
    out: dict[int, Entry] = {}
    for spoke_bits, bits, m in _k4_patterns():
        p = parent[spoke_bits]
        cm = tuple(chart[b] for chart, b in zip(charts, bits))
        value = sum(c * x for c, x in zip(w, m))
        value += sum(tables[c][mask].value for c, mask in zip(node.children, cm))
        if p not in out or value < out[p].value:
            out[p] = Entry(value, m, cm)
    return out


def _link(a: int, b: int) -> tuple[tuple[int, tuple[int, int]], ...]:
    """Cheapest *positive* pair per parity. State 00 cannot use (0,0)."""
    even = (2 * a, (2, 0)) if a < b else (2 * b, (0, 2))
    return (even, (a, (1, 0)), (b, (0, 1)), (a + b, (1, 1)))


def chain_dp(children: Sequence[dict[int, int]], links: Sequence[tuple[int, int]]) -> dict[int, Entry]:
    """All endpoint values of a doubled path, including reconstructible minima.

    Children use local bit order (incoming pair, outgoing pair). A missing
    mask denotes an unreachable state. Links are the k-1 *internal* pairs.
    """
    if not children or len(links) != len(children) - 1:
        raise ValueError("a nonempty chain of k children needs k-1 internal pairs")
    if any(a < 0 or b < 0 for a, b in links):
        raise ValueError("negative link cost")
    if any(m not in EVEN for row in children for m in row):
        raise ValueError("odd child mask")
    best = [_link(a, b) for a, b in links]
    out: dict[int, Entry] = {}
    for left in range(4):
        current = {left: 0}
        back: list[dict[int, int]] = []
        for i, row in enumerate(children):
            nxt: dict[int, int] = {}
            prev: dict[int, int] = {}
            for a, prefix in current.items():
                for b in range(4):
                    mask = a | (b << 2)
                    if mask not in row:
                        continue
                    candidate = prefix + row[mask] + (best[i][b][0] if i < len(best) else 0)
                    if b not in nxt or candidate < nxt[b]:
                        nxt[b], prev[b] = candidate, a
            back.append(prev)
            current = nxt
        for right, value in current.items():
            states = [right]
            for prev in reversed(back):
                states.append(prev[states[-1]])
            states.reverse()
            child_masks = tuple(a | (b << 2) for a, b in pairwise(states))
            internal = tuple(x for i, b in enumerate(states[1:-1]) for x in best[i][b][1])
            out[left | (right << 2)] = Entry(value, internal, child_masks)
    return out


def _cycle(
    node: Node, h: Hierarchy, tables: list[dict[int, Entry]], costs: Sequence[int]
) -> dict[int, Entry]:
    charts = []
    rows = []
    for i, cid in enumerate(node.children):
        chart = _rename(node.links[i] + node.links[i + 1], h.nodes[cid].boundary)
        charts.append(chart)
        rows.append({m: tables[cid][chart[m]].value for m in EVEN})
    links = [(costs[a], costs[b]) for a, b in node.links[1:-1]]
    parent = _rename(node.links[0] + node.links[-1], node.boundary)
    return {
        parent[m]: Entry(
            row.value, row.internal, tuple(chart[cm] for chart, cm in zip(charts, row.child_masks))
        )
        for m, row in chain_dp(rows, links).items()
    }


def minimize(h: Hierarchy, costs: Sequence[int]) -> Optimum:
    """Solve the finite feasible set, given a recognized hierarchy and ID costs."""
    if len(costs) != len(h.edges) or any(type(w) is not int or w < 0 for w in costs):
        raise ValueError("one nonnegative scaled integer cost per edge ID is required")
    tables: list[dict[int, Entry]] = []
    for node in h.nodes:
        if node.kind == "leaf":
            table = {mask: Entry(0) for mask in EVEN}
        elif node.kind == "cycle":
            table = _cycle(node, h, tables, costs)
        elif node.kind == "k5":
            table = _k5(node, h, tables, costs)
        else:
            raise ValueError(f"unsupported node kind {node.kind}")
        if set(table) != set(EVEN):
            raise RuntimeError("incomplete DP table")
        tables.append(table)
    top = h.nodes[-1]
    value, root_mask = min(
        (tables[-1][m].value + sum(costs[e] for i, e in enumerate(top.boundary) if m & (1 << i)), m)
        for m in ROOT_PAIRS
    )
    mult = [-1] * len(costs)
    for i, e in enumerate(top.boundary):
        mult[e] = (root_mask >> i) & 1
    masks = [-1] * len(h.nodes)
    masks[-1] = root_mask
    for i in reversed(range(len(h.nodes))):
        node = h.nodes[i]
        row = tables[i][masks[i]]
        for e, count in zip(node.internal, row.internal, strict=True):
            if mult[e] != -1:
                raise RuntimeError("duplicate DP edge owner")
            mult[e] = count
        for child, cm in zip(node.children, row.child_masks, strict=True):
            masks[child] = cm
    if min(mult) < 0 or value != sum(w * x for w, x in zip(costs, mult)):
        raise RuntimeError("DP reconstruction failed")
    return Optimum(value, tuple(mult), tuple(masks), tuple(tables))
