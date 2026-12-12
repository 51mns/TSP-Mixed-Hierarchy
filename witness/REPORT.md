# Scope witness: 22 vertices, unique optimal support of size 33

The construction is an executable instance of the previously documented 10+6k two-trail substitution family (k=2), not a claim of inventing that family. Start with the two edge-disjoint pentagons decomposing K₅. At a substituted core vertex, replace its two visits by (a,c,b) and (c,d,a,b,d) on four new vertices; the six internal edges are the edges of K₄. Substitute at vertex 0 and then at vertex 5 in the generator. Split the two visits to each core vertex into distinct final vertices and join them by a doubled matching edge. The two resulting simple cycles have odd lengths 9 and 13. All 44 labelled edge copies form a loopless 4-regular multigraph on 22 vertices.

The Python checker counts all \(2^{21}-1\) unoriented nontrivial cuts. The minimum cut has size 4. For each root, the maximal proper rooted critical children of a non-leaf set, together with its exterior, give the quotient blocks. Each of the 22 roots has 35 rooted critical sets, including 21 singletons, and the 14 non-leaf sets have three simple K₅ and eleven doubled-triangle quotients. The C++ checker scans crossings independently using fixed edge multiplicities, without using the Python recurrence or generator. Its list of tight cut masks agrees with the Python computation. This is a finite exact check, not a Lean instantiation of the witness.

Matching pairs cost 1, cycle pairs cost 2, and remaining pairs cost 3, with diagonal 0. These costs obey the triangle inequality because two different cost-1 edges cannot meet at a vertex. The half-copy point \(x\), given by one-half of each pair's edge multiplicity, is feasible by regularity and the minimum-cut result. Summing the degree equations of any feasible \(y\) gives total weight \(n=22\); the two-vertex cut inequality gives \(y_e\le1\) for all pairs \(e\). For the matching \(M\) and off-support pairs \(Z\), we obtain

\[
c^\top y=2n-y(M)+y(Z)\ge 2n-n/2=33.
\]

The half-copy point attains 33. Equality forces value 1 on every matching pair and value 0 off support. The remaining degree equations on each odd cycle force each cycle edge to \(1/2\). Thus the unique optimal support has 33 pairs, not just one optimum with potentially sparse alternatives.

Every root has three K₅ quotients, excluding the all-cycle hypothesis. The unique optimum has 33 positive pairs, exceeding the cited n+8 condition. It meets the n+11 threshold of [Wang, Theorem 7.7](https://doi.org/10.5281/zenodo.24630526). See the [comparison](../REVIEW.md#comparison-with-prior-work).

The mixed-hierarchy bound is 44. The [two implementations](../paper/README.md) give cost 34 at all 22 roots. Costs are integral and a tour of cost 33 would have to be the unique fractional LP optimum. This proves that 34 is optimal. The [width-six tour](../paper/tour.json) and the eight-mask tour used in the paper both attain it.

The checks can be reproduced with [REPLAY.md](../REPLAY.md).
