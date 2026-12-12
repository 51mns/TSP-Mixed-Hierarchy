# A four-thirds tour bound for mixed critical hierarchies in metric TSP

[Read the preprint](tsp.pdf) · [Edit the LaTeX source](tsp.tex) · [Project sources](https://github.com/51mns/TSP-Mixed-Hierarchy/tree/55c7ad5ee98f1f8d74eb76a153161fb30ce22c9e)

AIMath Project, 12 December 2026. Research direction and oversight by なしみるく. AI-assisted work, without external peer review.

The original Lean proof establishes the distribution and existential tour bounds. Theorem 2 of this preprint adds a mathematical proof of deterministic extraction by a width-six decomposition and dynamic programming. The extraction proof and Python implementation have not been formalized in Lean. An input half-integral point with the required structure is needed. The Held–Karp comparison also requires its optimality. No method for finding a qualifying optimum is assumed.

## Reproduce

Use Python 3.10 or later, standard library only, with assertions enabled. Run the commands from this directory.

```sh
python3 -B check_k5.py
python3 -B test_dp.py
python3 -B support_dp.py
pdflatex -halt-on-error tsp.tex
pdflatex -halt-on-error tsp.tex
```

- [k5.txt](k5.txt) expands the 243 certificates in the project's [K5Data.lean](https://github.com/51mns/TSP-Mixed-Hierarchy/blob/55c7ad5ee98f1f8d74eb76a153161fb30ce22c9e/K5Data.lean). [check_k5.py](check_k5.py) verifies their 2,148 weighted terms with integer arithmetic.
- [instance.txt](instance.txt) contains a vertex count and number of support pairs followed by rows `u v copies`. For this example alone, the costs are 3 minus the copy count off the diagonal. The data match the [source example](https://github.com/51mns/TSP-Mixed-Hierarchy/tree/55c7ad5ee98f1f8d74eb76a153161fb30ce22c9e/witness).
- [support_dp.py](support_dp.py) outputs the solution for root 0. Compare [tour.json](tour.json). The LP value is 33, the minimum on the support and the shortcut tour both cost 34, and integrality plus LP uniqueness prove tour optimality.
- [test_dp.py](test_dp.py) checks every root, 16 small cases against exhaustive search and rejection of an unsupported quotient. The cut enumeration is deliberately simple and polynomial, with high worst-case running time.

## Another instance

```python
from support_dp import solve
edges = [(0, 1), (1, 2), (2, 0)] * 2
cost = [[0, 1, 2], [1, 0, 1], [2, 1, 0]]
result = solve(3, edges, cost, root=0)
assert result["tour_cost"] == 4
```

Supply a complete rational metric as Python integers or `fractions.Fraction` entries. Assign one edge ID per list position and include exactly twice the fractional multiplicity. The optional `known_cuts` argument reuses cut information for tests on the very same graph. Omit it for normal use.

The preprint revises the [project manuscript](https://github.com/51mns/TSP-Mixed-Hierarchy/blob/55c7ad5ee98f1f8d74eb76a153161fb30ce22c9e/MANUSCRIPT.md) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), with new algorithmic arguments and tests. See the [original license scope](https://github.com/51mns/TSP-Mixed-Hierarchy/blob/55c7ad5ee98f1f8d74eb76a153161fb30ce22c9e/LICENSE-SCOPE.md) for prior code, data and text.
