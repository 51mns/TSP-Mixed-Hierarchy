# Scope witness: 22 vertices, unique optimal support of size 33

The construction is an executable instance of the previously documented 10+6k two-trail substitution family (k=2), not a claim of inventing that family. Start with the two edge-disjoint pentagons decomposing K₅. At a substituted core vertex, replace its two visits by (a,c,b) and (c,d,a,b,d) on four new vertices; the six internal edges are the edges of K₄. Substitute at vertex 0 and then at vertex 5 in the generator. Split the two visits to each core vertex into distinct final vertices and join them by a doubled matching edge. The two resulting simple cycles have odd lengths 9 and 13. All 44 labelled edge copies form a loopless 4-regular multigraph on 22 vertices.

The Python checker counts all \(2^{21}-1\) unoriented nontrivial cuts. The minimum cut has size 4. For each root, the maximal proper rooted critical children of a non-leaf set, together with its exterior, give the quotient blocks. Each of the 22 roots has 35 rooted critical sets, including 21 singletons, and the 14 non-leaf sets have three simple K₅ and eleven doubled-triangle quotients. The C++ checker scans crossings independently using fixed edge multiplicities, without using the Python recurrence or generator. Its list of tight cut masks agrees with the Python computation. This is a finite exact check, not a Lean instantiation of the witness.

Matching pairs cost 1, cycle pairs cost 2, and remaining pairs cost 3, with diagonal 0. These costs obey the triangle inequality because two different cost-1 edges cannot meet at a vertex. The half-copy point \(x\), given by one-half of each pair's edge multiplicity, is feasible by regularity and the minimum-cut result. Summing the degree equations of any feasible \(y\) gives total weight \(n=22\); the two-vertex cut inequality gives \(y_e\le1\) for all pairs \(e\). For the matching \(M\) and off-support pairs \(Z\), we obtain

\[
c^\top y=2n-y(M)+y(Z)\ge 2n-n/2=33.
\]

The half-copy point attains 33. Equality forces value 1 on every matching pair and value 0 off support. The remaining degree equations on each odd cycle force each cycle edge to \(1/2\). Thus the unique optimal support has 33 pairs, not just one optimum with potentially sparse alternatives.

Every root has K₅ quotients, so the example falls outside the all-cycle-cut hypothesis. The unique optimum has \(33>22+8\) nonzero components, so it also falls outside the cited \(n+8\) condition. See the [related work](../README.md#related-work). These comparisons do not exclude all known bounds or make a novelty or runtime claim. The mixed-hierarchy theorem guarantees a tour of cost at most 44 for this example.

The checks can be reproduced with [REPLAY.md](../REPLAY.md).
