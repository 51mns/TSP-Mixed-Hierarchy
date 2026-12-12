# A sharp four-thirds bound for mixed critical hierarchies in metric TSP

**Preprint · v1.0.0 · 12 December 2026 · Not peer reviewed**

[Paper (PDF)](paper/tsp.pdf) · [LaTeX](paper/tsp.tex) · [Frozen release](https://github.com/51mns/TSP-Mixed-Hierarchy/releases/tag/v1.0.0) · [Reproduction](REPLAY.md) · [Review and limitations](REVIEW.md)

For rational metric costs $c$ and a **supplied half-integral feasible subtour point** $x$ satisfying the mixed condition, a deterministic polynomial-time algorithm returns a tour of cost at most $\frac{4}{3}c^\top x$.

## Mixed condition

Start from the supplied point $x$. Replace each pair $uv$ by $2x_{uv}$ labelled copies. In this four-regular graph a critical shore has four outgoing copies and crosses no other such tight cut. Root the family at one vertex. For every nonleaf, contract each child and the exterior to a block and drop loops. We require a doubled cycle or a simple $K_5$ at every quotient, in arbitrary order and depth.

## Three results

1. **Distribution.** There is a finite rational distribution on connected spanning even multigraphs. Each labelled copy has expected multiplicity at most $2/3$. The proof includes [243 integer certificates](paper/k5.txt) with 2,148 positive terms.
2. **Deterministic extraction.** In polynomial time for rational costs, recognize this condition and return a Hamiltonian tour of cost at most $\frac43 c^\top x$. If $x$ is optimal this is at most $\frac43\mathrm{HK}(c)$, hence at most $\frac43\mathrm{OPT}(c)$. The algorithm does not find a qualifying LP optimum for a general metric.
3. **Sharpness.** For every $k\ge4$ there is an integer metric on $n=3k+23$ vertices whose unique LP optimum is half-integral, has $n+14$ positive pairs, and yields exactly three $K_5$ quotients at **every** root. The exact values are

$$
H_k=n(3k+4)+33,\qquad O_k=n(4k+3)+34,\qquad 4H_k-3O_k=7n+30 .
$$

Thus the supremum of the tour optimum divided by the LP optimum is $4/3$ even with these unavoidable $K_5$ quotients. This is an LP-gap statement. The worst-case performance of a particular implementation relative to the tour optimum could be better.

## Run the example

Use Python 3.11 or later from the repository root. The solvers and checkers use the standard library.

```sh
python3 -B -m mixed_tsp demo
python3 -B paper/support_dp.py
python3 -B -m tools.replay --hashes
```

The [22-vertex instance](examples/witness22.json) has LP optimum 33 and tour optimum 34. Both implementations return cost 34 at every root. Its three $K_5$ quotients and unique support of size $n+11$ separate it from the all-cycle and $n+8$ hypotheses. It lies within [Wang's stated $n+11$ result](https://doi.org/10.5281/zenodo.24630526).

| Deterministic implementation | What the table records | Minimization before shortcutting |
|---|---|---|
| [Width six](paper/support_dp.py) | Multiplicities on at most six IDs and a partition of active IDs | All connected spanning even support assignments with 0, 1 or 2 uses per ID |
| [Eight masks](mixed_tsp/dp.py) | Eight even four-bit boundary masks, four parity states per cycle link | The subfamily connecting each quotient internally and using two distinct root IDs once |

On [the 35-vertex member](evidence/sharp35-comparison.json) these two minima are 702 and 739. Each implementation attains the tour optimum of 699 at some root. See [program interfaces](paper/README.md) for the input format, exact sampler, and separately checked reconstruction.

## Proofs and review

- [MixedTheorem.lean](MixedTheorem.lean) concludes the fixed 65-module proof of the distribution and existential bounds. The conventional TSP statements here use at least three vertices.
- The 16 additional algorithm modules include [Compressed.lean](lean/Compressed.lean) and [AllMasks.lean](lean/AllMasks.lean). They prove the eight-mask equations, their attained minimum on the restricted family and the tour guarantee.
- Six further Lean modules prove parts of the sharpness argument. The [scope table](REVIEW.md#formal-boundary) separates formal statements, the all-parameter mathematical proof and finite checks. The full lower-bound construction, width-six algorithm and Python code have no end-to-end Lean verification.
- The results apply to the mixed class. The unrestricted metric TSP conjecture and priority questions remain open here.

## Related work

The paper develops the [cycle-cut approach of Jin, Klein and Williamson](https://arxiv.org/abs/2211.04639v2). Earlier work already treats [$K_5$ in half-integral rounding](https://doi.org/10.1007/s10107-024-02065-4) and gives [three-path lower bounds](https://arxiv.org/abs/1104.3090). The [comparison and source notes](REVIEW.md#comparison-with-prior-work) explain which claims follow from earlier results and which combination is proved here.

## Sources and attribution

[Provenance and acknowledgements](SOURCE-PROVENANCE.md) · [License scope](LICENSE-SCOPE.md) · [Third-party notices](THIRD_PARTY_NOTICES.md) · [AIMath Research](https://github.com/51mns/AIMath-Research)
