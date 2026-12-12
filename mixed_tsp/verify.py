"""Check the certificate without importing the optimizer or trusting its totals.

The hierarchy is reconstructed. The lower-bound checker uses all K4 choices
and a backwards path scan over *all* eight positive link assignments.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Sequence
from fractions import Fraction
from itertools import combinations, product
from random import Random

from .dual import certificate
from .exact import ratio_text
from .hierarchy import Hierarchy, Node, recognize, recognize_by_cuts
from .model import Instance, rational, vertex

MASKS = tuple(m for m in range(16) if m.bit_count() % 2 == 0)
PAIRS = ((0, 0), (0, 1), (1, 0), (1, 1))
POSITIVE = tuple(m for m in product(range(3), repeat=2) if sum(m))


class CertificateError(ValueError):
    """A check failed. The supplied result is not certified."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise CertificateError(message)


def _ints(values: object, length: int, low: int, high: int) -> bool:
    return (
        isinstance(values, list)
        and len(values) == length
        and all(type(i) is int and low <= i <= high for i in values)
    )


def _mask(ports: tuple[int, ...], values: dict[int, int]) -> int:
    return sum((values[e] % 2) << i for i, e in enumerate(ports))


def _connected_k4(node: Node, counts: Sequence[int]) -> bool:
    # Every nontrivial cut of the four child blocks must have a positive crossing.
    for s in range(1, 8):
        if not any(
            x and ((s >> u ^ s >> v) & 1)
            for (u, v), x in zip(combinations(range(len(node.children)), 2), counts)
        ):
            return False
    return True


def _k5_lower(
    node: Node, h: Hierarchy, costs: tuple[int, ...], rows: list[dict[int, int]], lower: dict[int, int]
) -> None:
    # Each child's unique exterior spoke must correct its internal degree.
    for counts in product(range(3), repeat=6):
        if not _connected_k4(node, counts):
            continue
        use = dict(zip(node.internal, counts))
        price = sum(costs[e] * use[e] for e in node.internal)
        for c, spoke in zip(node.children, node.spokes):
            ports = h.nodes[c].boundary
            use[spoke] = sum(use[e] for e in ports if e != spoke) % 2
            price += rows[c][_mask(ports, use)]
        require(lower[_mask(node.boundary, use)] <= price, "K5 Bellman inequality failed")


def _cycle_lower(
    node: Node, h: Hierarchy, costs: tuple[int, ...], rows: list[dict[int, int]], lower: dict[int, int]
) -> None:
    # Hold the right endpoint fixed. Suffix values exclude their left link.
    for right in PAIRS:
        suffix = {right: 0}
        for j in reversed(range(len(node.children))):
            c = node.children[j]
            left_ids, right_ids = node.links[j], node.links[j + 1]
            extended: dict[tuple[int, int], int] = {}
            for outgoing in (right,) if j == len(node.children) - 1 else POSITIVE:
                state = (outgoing[0] % 2, outgoing[1] % 2)
                if state not in suffix:
                    continue
                extra = suffix[state]
                if j < len(node.children) - 1:
                    extra += sum(costs[e] * m for e, m in zip(right_ids, outgoing))
                for incoming in PAIRS:
                    used = dict(zip(left_ids + right_ids, incoming + outgoing))
                    mask = _mask(h.nodes[c].boundary, used)
                    if mask in rows[c]:
                        val = extra + rows[c][mask]
                        if incoming not in extended or val < extended[incoming]:
                            extended[incoming] = val
            suffix = extended
        for left, price in suffix.items():
            used = dict(zip(node.links[0] + node.links[-1], left + right))
            require(lower[_mask(node.boundary, used)] <= price, "cycle Bellman inequality failed")


def _bellman(x: Instance, h: Hierarchy, certificate: object, target: int) -> None:
    if not isinstance(certificate, dict):
        raise CertificateError("missing Bellman certificate")
    require(
        type(certificate.get("scale")) is int and certificate["scale"] == x.scale, "incorrect cost scale"
    )
    require(
        _ints(certificate.get("masks"), 8, 0, 15) and certificate["masks"] == list(MASKS),
        "wrong mask order",
    )
    data = certificate.get("lower")
    costs = x.edge_costs
    if not isinstance(data, list) or len(data) != len(h.nodes):
        raise CertificateError("wrong number of tables")
    rows: list[dict[int, int]] = []
    maximum = 2 * sum(costs)
    for node, row in zip(h.nodes, data):
        require(_ints(row, 8, 0, maximum), "invalid lower-bound row")
        lower = dict(zip(MASKS, row))
        if node.kind == "leaf":
            require(not any(row), "nonzero leaf potential")
        elif node.kind == "k5":
            _k5_lower(node, h, costs, rows, lower)
        else:
            _cycle_lower(node, h, costs, rows, lower)
        rows.append(lower)
    top = h.nodes[-1].boundary
    for a, b in combinations(top, 2):
        m = (1 << top.index(a)) | (1 << top.index(b))
        require(target <= costs[a] + costs[b] + rows[-1][m], "root lower bound insufficient")


def add_lp_bound(x: Instance, result: dict, tour_cost: Fraction) -> None:
    """Add a single dual witness for this metric, even when all roots were tried."""
    hk = certificate(x)
    result["held_karp"] = hk
    result["tour_4_3_vs_opt"] = (
        "proved" if 3 * tour_cost <= 4 * rational(hk["lower_bound"]) else "unknown"
    )


def verify(x: Instance, report: object, *, all_cuts: bool | None = None, with_lp: bool = True) -> dict:
    """Validate a result against the input; report exactly what was certified."""
    if not isinstance(report, dict):
        raise CertificateError("result must be an object")
    root = vertex(report.get("root"), x.n)
    # Use the independent cut-space construction for ordinary-sized inputs.
    # For very large instances the opt-in check can cost quadratic numbers of bitsets.
    if all_cuts is None:
        all_cuts = x.n <= 256
    h = (recognize_by_cuts if all_cuts else recognize)(x.n, x.edges, root)
    require(type(report.get("n")) is int and report["n"] == x.n, "wrong vertex count")
    counts = report.get("hierarchy")
    require(
        isinstance(counts, dict)
        and all(type(v) is int for v in counts.values())
        and counts == h.summary(),
        "hierarchy summary mismatch",
    )
    method = report.get("method")
    require(method in ("dp", "sample"), "unknown method")
    mult, walk, ids, tour = (
        report.get(k, []) for k in ("multiplicities", "euler", "euler_edge_ids", "tour")
    )
    require(_ints(mult, len(x.edges), 0, 2), "invalid edge multiplicities")
    size = sum(mult)
    require(_ints(walk, size + 1, 0, x.n - 1) and walk[0] == walk[-1] == root, "bad Euler circuit")
    require(_ints(ids, size, 0, len(x.edges) - 1), "bad edge ID sequence")
    require(Counter(ids) == Counter(dict(enumerate(mult))), "Euler multiplicities disagree")
    for u, v, e in zip(walk, walk[1:], ids):
        require(x.edges[e] == tuple(sorted((u, v))), "Euler edge endpoints disagree")
    require(
        _ints(tour, x.n + 1, 0, x.n - 1) and tour == list(dict.fromkeys(walk)) + [root],
        "invalid Hamiltonian shortcut",
    )
    roots = [mult[e] for e in h.nodes[-1].boundary]
    require(sorted(roots) == [0, 0, 1, 1], "root must use two distinct edge IDs")
    for node in h.nodes:
        require(sum(mult[e] for e in node.boundary) % 2 == 0, "odd boundary")
        if node.kind == "cycle":
            require(all(mult[e] + mult[f] for e, f in node.links[1:-1]), "empty cycle link")
        elif node.kind == "k5":
            require(_connected_k4(node, [mult[e] for e in node.internal]), "disconnected K4")
    euler_cost, tour_cost = x.walk_cost(walk), x.walk_cost(tour)
    require(tour_cost <= euler_cost, "shortcut cost increased")
    for name, cost in (
        ("x_cost", x.x_cost),
        ("bound_4_3", x.bound),
        ("tour_cost", tour_cost),
        ("euler_cost", euler_cost),
    ):
        require(report.get(name) == ratio_text(cost), f"incorrect {name}")
    summary: dict[str, object] = {
        "verified": True,
        "recognition": "cuts" if all_cuts else "contraction",
        "method": method,
        "root": root,
        "tour_cost": ratio_text(tour_cost),
        "bound_4_3": ratio_text(x.bound),
        "within_bound": tour_cost <= x.bound,
    }
    if method == "dp":
        require(euler_cost <= x.bound, "deterministic 4/3 bound failed")
        _bellman(x, h, report.get("bellman"), sum(w * m for w, m in zip(x.edge_costs, mult)))
        summary["minimum_in_dp_domain"] = True
    else:
        from .sampling import Sampler

        sampler = Sampler(h)
        expected = sum((w * p for w, p in zip(x.edge_costs, sampler.expected)), Fraction()) / x.scale
        require(
            report.get("expected_multiplicities") == list(map(ratio_text, sampler.expected)),
            "bad expected multiplicities",
        )
        require(
            report.get("expected_euler_cost") == ratio_text(expected) and expected <= x.bound,
            "expected Euler cost mismatch or above bound",
        )
        seed = report.get("seed")
        if seed is not None:
            require(
                type(seed) is int and tuple(mult) == sampler.sample(Random(seed)),
                "seeded sample does not replay",
            )
        summary.update(expected_euler_cost=ratio_text(expected), seeded_replay=seed is not None)
    if with_lp:
        add_lp_bound(x, summary, tour_cost)
    return summary
