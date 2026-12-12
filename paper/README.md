# Programs accompanying the paper

[Integrated paper](tsp.pdf) · [Single-file source](tsp.tex) · [Reproduction](../REPLAY.md) · [Formal scope](../REVIEW.md#formal-boundary)

Run the commands below from the repository root with Python 3.11 or later. Use a fresh output directory.

## Width-six support optimization

```sh
python3 -B paper/support_dp.py
python3 -B paper/test_dp.py
```

[The solver](support_dp.py) uses one ID per position in the edge list. A repeated endpoint pair creates another labelled copy. Its command-line example runs on [the text witness](instance.txt) with pair cost three minus copy count off the diagonal. [tour.json](tour.json) records the root-zero result. The general function takes a complete rational metric of integers or `fractions.Fraction` entries.

```python
from paper.support_dp import solve

edges = [(0, 1), (1, 2), (2, 0)] * 2
cost = [[0, 1, 2], [1, 0, 1], [2, 1, 0]]
assert solve(3, edges, cost, root=0)["tour_cost"] == 4
```

Leave `known_cuts` unset on new input. It reuses cuts already computed for the identical graph. For connected spanning even assignments the boundary multiplicities and a partition of active IDs encode how the exterior can complete partial components. The six refers to the maximum number of boundary IDs.

## Eight-mask optimization and verification

```sh
out="$(mktemp -d)"
python3 -B -m mixed_tsp inspect examples/witness22.json --root 0 -o "$out/tree.json"
python3 -B -m mixed_tsp solve examples/witness22.json --root 0 -o "$out/answer.json"
python3 -B -m mixed_tsp verify examples/witness22.json "$out/answer.json" --all-cuts
python3 -B -m mixed_tsp solve examples/witness22.json --root all -o "$out/roots.json"
python3 -B -m mixed_tsp verify examples/witness22.json "$out/roots.json" --all-cuts
```

Use a JSON object with integer `n` at least three, the complete `cost` matrix, and **one** of the following.

- `x` is a list of distinct `[u, v, value]` triples for the subtour point. Allowed values are 0, `"1/2"` and 1. Omitted pairs have value zero. See [examples/k5.json](../examples/k5.json).
- `edges` lists exactly $2n$ endpoint pairs, one per ID. The number of copies of a pair is twice its fractional value. See [examples/witness22.json](../examples/witness22.json).

Vertices are numbered from 0. Costs may be integers, exact finite decimals or rational strings such as `"7/3"`. They must be nonnegative and symmetric with a zero diagonal and satisfy the triangle inequality. Bit complexity uses the expanded binary lengths of rational numerators and denominators. An approximate floating-point LP solution is insufficient.

The eight masks encode parity at four ports. Every critical set is connected internally. Each table is checked as a family of lower bounds by the [verifier](../mixed_tsp/verify.py), including a reverse scan of physical link choices on cycles. A feasible Euler solution at that lower bound certifies the DP minimum. The verifier checks the walk, shortcut and costs. It uses the cut-space recognizer by default through 256 vertices. `--all-cuts` requests it at any size. Both recognizers share the local quotient representation. The all-roots option compares tour cost, then Euler cost, then vertex ID.

The reported vertex-price certificate is a sufficient LP lower bound. An `unknown` status is inconclusive. The splice proof also uses cut prices in [tools/near_bound.py](../tools/near_bound.py). The 22-vertex example has several optimal tours. The paper displays the eight-mask root-zero tour, which permits the specified splice. The width-six example records another.

## Fixed lower-bound family

```sh
out="$(mktemp -d)"
python3 -B -m tools.near_bound --instance 4 > "$out/metric.json"
python3 -B -m mixed_tsp solve "$out/metric.json" --root all -o "$out/tours.json"
python3 -B -m mixed_tsp verify "$out/metric.json" "$out/tours.json" --all-cuts
python3 -B -m tools.near_bound
```

For $k=4$ the generator gives 35 vertices and 49 support pairs. The exact LP optimum is 593 and the optimal tour costs 699. Running without `--instance` checks the nine published family members, including the dual prices, the attaining tours and the formula for the defect. For $k=4$ both hierarchy recognizers are checked at all 35 roots. Other family records use root zero.

## Optional exact conditional sampling

```sh
out="$(mktemp -d)"
python3 -B -m mixed_tsp sample examples/witness22.json --seed 17 -o "$out/draw.json"
python3 -B -m mixed_tsp verify examples/witness22.json "$out/draw.json" --all-cuts
```

The sampling kernels use exact rational arithmetic. The probabilistic analysis assumes uniform random choices. The seed makes a pseudorandom run repeatable within a given Python environment. The bound for this method is in expectation. A single draw can exceed it. Verification of a particular draw checks feasibility and costs, without certifying its probability. The deterministic routines need no random choices.

[check_k5.py](check_k5.py) checks the 243 weighted rows of [k5.txt](k5.txt). The full replay also matches these rows and the [sampler data](../mixed_tsp/data/k5.json) against [K5Data.lean](../K5Data.lean).
