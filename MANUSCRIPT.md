# A four-thirds tour bound for mixed doubled-cycle and K₅ critical hierarchies

**AIMath Project** · 12 December 2026

Research direction and oversight: なしみるく. AI tools assisted proof development, formalization and checking. This is an unrefereed research note.

## Abstract

We give a computer-assisted proof of a restricted four-thirds bound for the symmetric metric traveling salesman problem. Let a half-integral subtour point be represented by a loopless 4-regular, 4-edge-connected multigraph. Suppose that every internal quotient in its rooted hierarchy of critical tight sets is either a doubled cycle of length at least three or a simple K5. There exists a finite rational distribution on connected spanning even multigraphs whose expected multiplicity of every original edge copy is at most two thirds. Euler traversal and metric shortcutting yield a Hamiltonian tour of cost at most four thirds of the half-integral point's cost. When the point is optimal, the same bound holds against the Held–Karp optimum. The proof comprises 65 Lean modules with exact finite K5 certificates. A 22-vertex metric instance has a unique optimum supported on 33 edges and satisfies the mixed hypothesis for every root. It lies outside the compared all-cycle and n+8-support hypotheses. The artifact establishes an existence result. Complexity and priority require separate assessment.

## 1. Definitions and statement

Let V be a finite vertex set with |V| at least three. An undirected multigraph G is represented by a finite set E of edge IDs with endpoint maps `src,dst`. Distinct IDs may have equal endpoints. Every edge is loopless. Assume degree four at every vertex and at least four crossing edge IDs for every nonempty proper vertex subset. Define the half-copy point on unordered distinct pairs by

\[
x_{uv}=\frac12|\{e\in E:\{\operatorname{src}(e),\operatorname{dst}(e)\}=\{u,v\}\}|.
\]

A set S is tight when its edge boundary has cardinality four. Two sets cross when their intersection, both differences, and the exterior of their union are all nonempty. A tight set is critical when it crosses no tight set. Fix a root r and orient critical sets away from r. The children of S are its maximal proper rooted critical subsets. Singletons are leaves. At an internal set S, contract its children and its exterior to obtain the quotient on those blocks. The mixed hypothesis requires each such quotient, including the exterior block, to be a doubled cycle on at least three blocks or a simple K5. All edges of these quotients retain their original edge IDs.

For a complete metric cost c, let HK(c) be the minimum of c·y subject to y nonnegative, singleton boundary sums two, and every nonempty proper cut sum at least two. Diagonal coordinates are fixed to zero. For |V| at least three, these constraints imply y_uv at most one by adding the degree equations for u,v and applying the cut constraint to {u,v}. Thus this formulation agrees with the usual subtour LP. The formal endpoint allows two vertices, so the conventional TSP interpretation in this manuscript explicitly uses |V| at least three.

**Theorem 1.** Under the graph and mixed-hierarchy hypotheses, there is a finite rational probability space and multiplicities m_e in {0,1,2} such that every positive-probability outcome is connected, spans V, has even degree at every vertex, and E[m_e] is at most 2/3 for every e in E.

**Theorem 2.** For every nonnegative symmetric cost obeying the triangle inequality, there is a Hamiltonian tour T with c(T) at most (4/3)c·x. If x minimizes the subtour LP, then c(T) is at most (4/3)HK(c).

## 2. Local probability invariant

At a four-edge boundary record the parity mask of the selected multiplicities. The eight even masks form four complementary pairs. Three pairs encode the three partitions into two pairs of ports. The fourth pair consists of the empty and full masks. Write their total probabilities as a_0,a_1,a_2,z. Within every complementary pair require equal probabilities. For a designated partition d impose

\[
a_d+z=1/3,\qquad a_i+z\ge 1/3\quad(i\ne d),
\]

along with nonnegativity and total mass one. This is `GoodMaskLaw`. In coordinates (the other two classes, the designated class, the empty/full class), its class-mass triangle has vertices

\[
(1/3,1/3,1/3,0),\quad(0,2/3,0,1/3),\quad(2/3,0,0,1/3).
\]

The barycentric identity is proved in `PortInvariant.admissible_barycentric`. Complement balance specifies each individual mask probability from the class masses.

**Local transfer lemma.** Each supported quotient maps every rational good parent law to a joint law on the parent mask and the internal edge multiplicities. Its parent marginal equals the prescribed law. Every positive outcome connects the child blocks and has the required parity compatibility. Every child has a good boundary law with its designated partition. Each internal original edge ID has expected multiplicity at most 2/3.

For K5 there are four children and six internal edges. The parent law has three triangle vertices and each child has three designated partitions. The complete table therefore has 3·3^4=243 keys. Each row supplies positive integer weights and a positive denominator. The checked identities give total mass, exact parent mask probabilities, complement balance and the three inequalities at each child, connectivity of the selected internal four-vertex graph, and six edge budgets. There are 2,148 weighted terms. `K5Certificate` proves complete key coverage and every integer check by kernel reduction. `K5Local`, `K5ActualMask`, and `K5GraphTransfer` identify these arithmetic predicates with the actual quotient graph and boundary parity. Convex combination treats every parent law. `K5Rechart` and `K5PortTransfer` handle every port order and child partition choice.

For a doubled cycle, remove the exterior block to obtain the chain of children. `CycleLocal` constructs a finite law of flip subsets with the required parity and flip rate by taking a suitable cardinality and uniformly rotating a fixed subset. At the required triangle-vertex input laws, `CycleRateSelection` proves that the chosen rate is in the allowed interval. Mixture extends this construction to the entire invariant triangle. Internal links with a zero-zero state use one common fair bit to select the doubled edge. `CycleMaskBalance`, `CycleEdgeBudget`, and `CycleOutcomeGraph` prove complement balance, the exact 2/3 edge expectations, connectivity, and equality of the predicted and actual masks. `CycleExactFlow` supplies the transfer for every cycle length allowed in the statement. This is an arbitrary-length proof, without inference from a finite list of lengths.

The preceding lemmas are part of the supplied formal proof. The finite certificate table and the definitions of its predicates are essential proof data. The manuscript's statements should be reviewed together with that artifact.

## 3. Global composition and proof of the theorems

Rooted critical sets are laminar. Every nonroot vertex is eventually a singleton child, and every edge away from the root boundary belongs to a unique internal quotient. `CriticalHierarchy`, `CriticalOrder`, and `ScheduleFromOrder` prove these facts and construct a parent-before-child schedule. `MixedCharts` chooses port charts and designated partitions simultaneously. In particular, choices made at different levels of doubled-cycle quotients are compatible. `MixedHierarchy.mixed_node_transfers` then provides all local transfers in one common mask system.

Initialize the root boundary by selecting each unordered pair of its four edge IDs with probability 1/6. The root has degree two, each root edge has expected multiplicity 1/2, and the boundary mask law is good for every designated partition.

Process an internal set using its actual incoming boundary mask. If the global history h has probability q(h), the parent mask is M(h), its marginal is p, and a local joint law is w(m,o), the extension uses q(h)w(M(h),o)/p(M(h)) whenever p(M(h)) is positive. Zero-mass rows use a harmless default. The row identity sum_o w(m,o)=p(m) preserves every old observable. The local observable identity realizes exactly the desired joint law. This conditional extension permits correlations between different frontier masks. `Gluing` and `FrontierGluing` prove normalization, nonnegativity, old expectation preservation, child marginal realization, and the positive-support invariant.

At each stage write only the edges uniquely owned by that quotient. Consequently every finished edge retains its multiplicity and expectation. The global support invariant records the actual masks, connectivity of processed quotients, and root degree two. At termination all nonroot frontier blocks are singletons. Their good even-mask laws force even degree in every positive-probability outcome. Connectivity of all processed quotients and one selected root edge imply global connectivity. Each selected multiplicity is at most two, and every edge has the asserted expectation. This proves Theorem 1 through `GlobalDistribution`, `CriticalDistribution`, and `MixedTheorem.mixed_spanning_even`.

For Theorem 2, linearity and nonnegative edge costs give

\[
\mathbb E\left[\sum_e c_e m_e\right]\le\frac23\sum_e c_e
=\frac43 c\mathbin\cdot x.
\]

Some positive-probability outcome has cost at most this expectation. A connected even finite multigraph has an Euler traversal. The supplied proof constructs a maximal bounded labelled closed walk and splices residual closed walks until each edge ID occurs exactly its prescribed multiplicity. `EulerExistence.exists_labelled_euler_walk` supplies this exact traversal. Metric shortcutting removes repeated vertices while preserving the root and increasing no cost. `DistributionTour` and `CostBridge` prove the expectation selection and shortcut inequalities. Finally, degree four and the four-edge cut lower bound prove feasibility of x. If x is optimal its objective equals HK(c), giving the second conclusion. `HeldKarp` makes the optimality assumption explicit.

## 4. An exact instance beyond two sufficient hypotheses

The frozen witness consists of two vertex-disjoint odd cycles of lengths nine and thirteen, together with an eleven-edge perfect matching. Cycle edges have multiplicity one and matching edges multiplicity two. It has 22 vertices, 33 support pairs, and 44 edge IDs. Its exact edge list is `witness/instance.json`.

The finite verification checks every 2^21−1 unoriented nontrivial cut and obtains minimum cut four. For each root the tight-set calculation gives 35 critical sets, comprising 21 singletons and 14 internal sets. Their quotients comprise three K5s and eleven doubled triangles. An independent C++ direct crossing sum reproduces all 35 tight masks for the fixed orientation.

Assign cost one to matching pairs, two to cycle pairs, and three to other distinct pairs. These costs are metric since two distinct matching edges cannot form a two-edge path. For every feasible y, summing degree equations gives sum y_e=22 and the two-vertex cut argument gives y_e at most one. With M the matching and Z the off-support pairs,

\[
c\mathbin\cdot y=44-y(M)+y(Z)\ge44-11=33.
\]

The half-copy point attains 33. Equality forces every matching coordinate to one and every off-support coordinate to zero. Remaining degree equations have incident cycle sum one. Alternation around each odd cycle forces all its coordinates to one half. Hence the optimum is unique. The theorem gives tour cost at most 44. The artifact does not compute the optimal tour value.

Every root has K5 quotients and 33 exceeds 22+8. The example therefore supplies strict separation from these two sufficient hypotheses, including the possibility of choosing another optimum or another root.

## 5. Prior work and limits

Jin, Klein, and Williamson give a randomized 4/3 algorithm for the hierarchy in which all internal quotients are cycle cuts. Their boundary-pattern approach provides the direct conceptual setting for the present extension. The mixed hypothesis admits the all-cycle case, while the fixed witness verifies additional inputs. [Jin–Klein–Williamson, 2025](https://link.springer.com/article/10.1007/s10107-025-02193-5), [open preprint](https://arxiv.org/abs/2211.04639).

Gupta, Lee, Li, Mucha, Newman, and Sarkar give a polynomial-time randomized bound of 1.5−0.001695 for arbitrary half-integral solutions. Their hierarchy analysis includes special K5 handling. The present restricted 4/3 theorem has a smaller domain and a stronger factor on that domain. This comparison gives no priority claim for the local K5 idea. [Gupta et al., 2024](https://link.springer.com/article/10.1007/s10107-024-02065-4).

Villa, Vercesi, Barta, and Mastrolilli prove the 4/3 bound when an optimum has at most n+8 support pairs. The current manuscript uses the August 2026 n+8 preprint. Their earlier n+6 title is a different checkpoint. The witness's unique 33-edge optimum lies outside the n+8 condition. [Villa et al., 2026](https://optimization-online.org/wp-content/uploads/2026/08/n_plus_8.pdf).

The July 2026 Jin–Klein–Williamson preprint analyzes maximum-entropy rounding on cycle-cut inputs with factor 10/7 and explicitly observes that K5 with every coordinate one half is outside that class. Klein and Taziki improve the general half-integral algorithmic bound to 1.49776 through dual charging. Neither cited theorem supplies a 4/3 theorem for the mixed class stated here. The bounded literature pass establishes these comparisons. Priority across all existing special classes remains open. [Jin–Klein–Williamson, 2026](https://arxiv.org/abs/2607.01536), [Klein–Taziki, 2025](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.21).

The verified conclusion is the existence of a finite rational law and a tour. A polynomial running-time bound would require analysis of representation sizes, hierarchy recognition, rational sampling, and implementation. Formal proofs use classical choice. The general TSP four-thirds conjecture remains open. This package is an explicitly versioned reconstruction because byte identity with the earlier complete source bundle has not been established. These limits govern every use of the result.

## 6. Reproduction

The 65 frozen Lean modules and 22-vertex example are included here. See [REPLAY.md](REPLAY.md) for the pinned toolchain, checksum verification and separate proof and example commands. See [SOURCE-PROVENANCE.md](SOURCE-PROVENANCE.md) for their lineage.
