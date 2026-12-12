import CycleVertexTransfer
import CycleExactFlow

namespace AIMath.TSP

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Mixed doubled-cycle and K5 critical quotients admit a single finite
    rational law on connected spanning even subgraphs. Each original edge
    is used at most twice per outcome and at most 2/3 in expectation. -/
theorem mixed_spanning_even (src dst : E → V) (r : V)
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r) :
    ∃ N, Nonempty (SpanningEvenDistribution src dst
      (TSPFrontierGluing.Hist RootDistribution.Pair (Multiplicities E) N)) :=
  mixed_spanning_even_of_cycle_transfer src dst r loopless regular minCut mixed
    cycle_transfer_available

/-- The tour bound holds against the cost of the given half-copy point. -/
theorem mixed_four_thirds_halfCopy [Nontrivial V] (src dst : E → V) (r : V)
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r)
    (cost : V → V → ℝ)
    (symmetric : ∀ u v, cost u v = cost v u)
    (triangle : ∀ u v w, cost u w ≤ cost u v + cost v w)
    (nonnegative : ∀ u v, 0 ≤ cost u v) :
    ∃ tail : List V, (r :: tail).Nodup ∧ (∀ v, v ∈ r :: tail) ∧
      TSPCostBridge.routeCost cost r tail r ≤ (4 / 3 : ℝ) *
        hkObjective (Sym2.lift ⟨cost, symmetric⟩)
          (TSPCostBridge.halfCopySolution (edgePair src dst)) := by
  obtain ⟨_, ⟨dist⟩⟩ := mixed_spanning_even src dst r loopless regular minCut mixed
  exact dist.tour_four_thirds_halfCopy r cost symmetric triangle nonnegative

/-- The mixed-hierarchy four-thirds theorem for an optimal half-copy
    Held–Karp solution. -/
theorem mixed_four_thirds_heldKarp [Nontrivial V] (src dst : E → V) (r : V)
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r)
    (cost : V → V → ℝ)
    (symmetric : ∀ u v, cost u v = cost v u)
    (triangle : ∀ u v w, cost u w ≤ cost u v + cost v w)
    (nonnegative : ∀ u v, 0 ≤ cost u v) (HK : ℝ)
    (hHK : IsLeast
      {z : ℝ | ∃ x, SubtourFeasible x ∧
        hkObjective (Sym2.lift ⟨cost, symmetric⟩) x = z} HK)
    (optimal : ∀ x, SubtourFeasible x →
      hkObjective (Sym2.lift ⟨cost, symmetric⟩)
        (TSPCostBridge.halfCopySolution (edgePair src dst)) ≤
        hkObjective (Sym2.lift ⟨cost, symmetric⟩) x) :
    ∃ tail : List V, (r :: tail).Nodup ∧ (∀ v, v ∈ r :: tail) ∧
      TSPCostBridge.routeCost cost r tail r ≤ (4 / 3 : ℝ) * HK :=
  mixed_four_thirds_of_cycle_transfer src dst r loopless regular minCut mixed cycle_transfer_available
    cost symmetric triangle nonnegative HK hHK optimal

end AIMath.TSP

#print axioms AIMath.TSP.mixed_spanning_even
#print axioms AIMath.TSP.mixed_four_thirds_halfCopy
#print axioms AIMath.TSP.mixed_four_thirds_heldKarp
