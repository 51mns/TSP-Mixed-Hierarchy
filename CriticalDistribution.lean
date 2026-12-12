import ScheduleFromOrder
import CriticalOrder
import DistributionTour

namespace AIMath.TSP

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

/-- The schedule is derived from actual rooted critical cuts. The only
    witness supplied by the quotient types is the per-node transfer law. -/
theorem critical_spanning_even_of_transfers (src dst : E → V) (r : V)
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (ports : CriticalPorts src dst r) (distinguished : Finset V → Fin 3)
    (available : HasNodeTransfer src dst r
      (fun v => singleton_tight_of_degree_four src dst loopless v (regular v))
      ports distinguished) :
    ∃ N, Nonempty (SpanningEvenDistribution src dst
      (TSPFrontierGluing.Hist RootDistribution.Pair (Multiplicities E) N)) := by
  let tight := fun v => singleton_tight_of_degree_four src dst loopless v (regular v)
  have parent (C : Finset V) (hC : RootedCritical src dst r C) (hne : C ≠ exterior {r}) :
      ∃ S, RootedCritical src dst r S ∧ CriticalChild src dst r S C :=
    (critical_parent_exists_unique src dst r tight hC hne).exists
  obtain ⟨N, order, monotone⟩ := exists_criticalOrder_enumeration src dst r
  have earlier (i j : Fin N) (h : (order j).val ⊂ (order i).val) : i < j := by
    have ho := monotone (order j).property.1 (order i).property.1
      (order j).property.2 (order i).property.2 h
    simpa using ho
  let schedule := scheduleOfOrdering src dst r (tight r) tight parent order earlier
  exact ⟨N, spanning_even_of_node_transfers src dst r tight loopless ports distinguished
    available schedule⟩

/-- Complete conditional pipeline from the mixed-hierarchy local transfer
    interface to the Held–Karp approximation bound. -/
theorem critical_four_thirds_of_transfers [Nontrivial V] (src dst : E → V) (r : V)
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : ∀ S : Finset V, S.Nonempty → (∃ v, v ∉ S) → 4 ≤ (cutEdges src dst S).card)
    (ports : CriticalPorts src dst r) (distinguished : Finset V → Fin 3)
    (available : HasNodeTransfer src dst r
      (fun v => singleton_tight_of_degree_four src dst loopless v (regular v))
      ports distinguished)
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
      TSPCostBridge.routeCost cost r tail r ≤ (4 / 3 : ℝ) * HK := by
  obtain ⟨_, ⟨dist⟩⟩ :=
    critical_spanning_even_of_transfers src dst r loopless regular ports distinguished available
  exact dist.tour_four_thirds r cost symmetric triangle nonnegative HK hHK
    (halfCopy_subtourFeasible src dst loopless regular minCut) optimal

end AIMath.TSP

#print axioms AIMath.TSP.critical_spanning_even_of_transfers
#print axioms AIMath.TSP.critical_four_thirds_of_transfers
