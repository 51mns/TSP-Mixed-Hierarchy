# A 4/3 tour bound for mixed doubled-cycle and K₅ hierarchies

This repository contains a Lean 4 proof of a tour-existence bound for a restricted class of symmetric metric traveling salesman instances. The critical-cut hierarchy may contain both doubled-cycle and simple K₅ quotients. A separate exact 22-vertex example illustrates the scope of the result. This is an AI-assisted research note, not a peer-reviewed paper.

[Read the English research note](MANUSCRIPT.md) · [Reproduce the checks](REPLAY.md) · [License scope](LICENSE-SCOPE.md)

## Constructive preprint

[Read the PDF](paper/tsp.pdf) · [LaTeX](paper/tsp.tex) · [Algorithm and checks](paper/README.md) · [Witness tour](paper/tour.json)

Theorem 2 adds deterministic polynomial-time extraction for a **given qualifying half-integral point** and rational metric. The algorithm builds the critical hierarchy, refines it to cuts of at most six labelled IDs and minimizes the cost of a connected spanning even multigraph on the support. Its bound is relative to the input point. Comparing with the Held–Karp optimum requires this point to be optimal.

The [implementation](paper/support_dp.py) and mathematical proof of extraction are separate from the existing 65-module Lean proof. The [regression tests](paper/test_dp.py) check the witness for every root and compare 16 small inputs against exhaustive search. The witness has tour optimum 34 and LP optimum 33. The preprint has not received external peer review.

## Theorem

Let \(G=(V,E)\) be a finite loopless multigraph. Parallel edge copies have distinct labels. Every vertex must have degree four, and every nonempty proper vertex set must have at least four edges leaving it.

Fix a root \(r\in V\). A set is *tight* if exactly four edges leave it. A set is *critical* if it is tight and no tight set crosses it. Two sets cross when their intersection, their two differences and the complement of their union are all nonempty. Keep the critical sets that do not contain \(r\).

For each such set \(S\) with at least two vertices, form the quotient on its maximal proper rooted critical subsets and the exterior \(V\setminus S\), counting edges between blocks with multiplicity. Assume each quotient is either a cycle of length at least three with each edge doubled, or a simple \(K_5\). This is a hypothesis for the chosen root; the theorem does not require it for every root.

The three terminal declarations in [MixedTheorem.lean](MixedTheorem.lean) state:

1. **mixed_spanning_even.** There is a finite rational distribution over connected spanning even multigraphs. Every original edge label is used zero, one or two times per outcome, and at most \(2/3\) times in expectation.
2. **mixed_four_thirds_halfCopy.** For nonnegative symmetric costs satisfying the triangle inequality on the complete vertex set, there is a tour of cost at most \((4/3)c^\top x\), where \(x_{\{u,v\}}=m_G(u,v)/2\). Here \(m_G(u,v)\) counts the original edge copies joining \(u,v\); \(x\) is indexed by unordered endpoint pairs.
3. **mixed_four_thirds_heldKarp.** If this particular half-copy point is optimal for the subtour LP, then \(\mathrm{OPT}(c)\le (4/3)\mathrm{HK}(c)\). This LP has nonnegative pair variables, zero diagonal, degree two at every vertex, and cut value at least two at every nonempty proper set.

Declarations are in the AIMath.TSP namespace. Lean's tour and LP statements are parameterized by a nontrivial vertex type (\(|V|\ge2\)). The conventional metric TSP and Held–Karp result discussed here is for \(|V|\ge3\); the two-vertex Lean endpoint is not a separate claim about the standard TSP.

The half-copy comparison follows by taking an outcome of cost no greater than the expected cost, traversing an Euler tour and shortcutting. LP feasibility alone does not justify replacing \(c^\top x\) by the LP minimum. The original Lean proof establishes existence. The separate preprint adds deterministic extraction on supplied qualifying inputs. The general 4/3 conjecture and priority questions remain outside these results.

## A scope example

The [22-vertex example](witness/REPORT.md) has two disjoint odd cycles of lengths 9 and 13, and a doubled perfect matching. It has 44 labelled edge copies on 33 unordered pairs. The exact checks cover all 2,097,151 unoriented nontrivial cuts and give minimum cut four. For every root there are 35 rooted critical sets, including 21 singletons. The 14 non-leaf sets give three simple K₅ and eleven doubled-triangle quotients.

Give matching pairs cost 1, cycle pairs cost 2, and off-support pairs cost 3. The example's half-copy point is the unique subtour-LP optimum, with value 33. The example satisfies neither of two compared sufficient conditions: no root has an all-cycle hierarchy, and no optimum has support size at most \(n+8=30\). It is not presented as a separation from every published result or as a lower-bound example for the 4/3 ratio.

The example uses exact Python and C++ checks plus an analytic LP argument. It is not a Lean instantiation of the example. The general theorem and the finite example have separate verification steps in [REPLAY.md](REPLAY.md).

## Related work

- B. Jin, N. Klein and D. P. Williamson, [A 4/3-Approximation Algorithm for Half-Integral Cycle Cut Instances of the TSP](https://arxiv.org/abs/2211.04639v2), 2023 preprint revision; [journal DOI](https://doi.org/10.1007/s10107-025-02193-5). Their all-cycle result includes an algorithm. Section 4 of the new preprint gives a support-based algorithm for the mixed condition.
- A. Gupta, E. Lee, J. Li, M. Mucha, H. Newman and S. Sarkar, [Matroid-based TSP rounding for half-integral solutions](https://doi.org/10.1007/s10107-024-02065-4), *Mathematical Programming* 206, 541–576 (2024). See Lemma 6.5 and the separate analysis of K₅ degree quotients. The use of K₅ quotients is not itself new.
- T. Villa, E. Vercesi, J. Barta and M. Mastrolilli, [The Integrality Gap of the Traveling Salesman Problem is 4/3 if the LP Solution Has at Most n+8 Non-Zero Components](https://optimization-online.org/?p=36472), preprint, updated 31 August 2026.
- B. Jin, N. Klein and D. P. Williamson, [Maximum Entropy is a 10/7-Approximation Algorithm for the TSP on Half-Integral Cycle Cut Instances](https://arxiv.org/abs/2607.01536v2), 2026 preprint revision. This is a distinct algorithmic guarantee, not an all-cycle integrality-gap improvement.

## Provenance

AIMath Project. Research direction and oversight: なしみるく. AI tools assisted proof development, formalization and checking. This source is a versioned reconstruction of earlier project work; byte identity with the earlier archive is not asserted. See [SOURCE-PROVENANCE.md](SOURCE-PROVENANCE.md) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
