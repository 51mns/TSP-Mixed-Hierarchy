import MixedCycleTransfer
import K5PortTransfer
import CriticalDistribution

namespace AIMath.TSP
open MixedCharts

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Every nonleaf cluster of the actual critical-cut tree has one of
    the two supported types of quotient. -/
def MixedCriticalQuotients (src dst : E → V) (r : V) : Prop :=
  ∀ S, RootedCritical src dst r S → 2 ≤ S.card →
    (∃ k : ℕ, Nonempty (DoubledCycleQuotient src dst r S (k + 1))) ∨
      Nonempty (K5Quotient src dst r S)

def CycleTransferAvailability : Prop :=
  ∀ k, 2 ≤ k → ∀ p : MaskLaw, GoodMaskLaw 0 p →
    Nonempty (LocalTransferLaw p (fun _ : Fin k => 1) cyclePatternChildMask
      (fun (m : CycleVector k) e => (m e).val) cyclePatternLegal)

/-- Assign one chart and one pairing law to each cluster simultaneously.
    The choice at a node with a cycle cannot conflict with that at another
    cycle higher or lower in the hierarchy. -/
theorem mixed_node_transfers (src dst : E → V) (r : V)
    (tight : ∀ v, Tight src dst {v}) (minCut : CutSizeAssumption src dst)
    (mixed : MixedCriticalQuotients src dst r) (cycle : CycleTransferAvailability) :
    ∃ ports designated, HasNodeTransfer src dst r tight ports designated := by
  classical
  let isCycle S := ∃ k, Nonempty (DoubledCycleQuotient src dst r S (k + 1))
  let charts : CycleCharts src dst r := fun S =>
    if h : isCycle S then some ⟨h.choose, Classical.choice h.choose_spec⟩ else none
  refine ⟨globalPorts charts minCut, globalClass charts, ?_⟩
  intro S hS size p hp
  by_cases hc : isCycle S
  · let k := hc.choose
    let q := Classical.choice hc.choose_spec
    have hq : charts S = some ⟨k, q⟩ := by simp only [charts, dif_pos hc, k, q]
    have hk : 2 ≤ k := by have := q.length; omega
    have hp0 : GoodMaskLaw 0 p := by simpa [globalClass, hq] using hp
    obtain ⟨w⟩ := cycle k hk p hp0
    exact cycleTransferForGlobalPorts charts minCut tight hS size q hq w
  · have hq : Nonempty (K5Quotient src dst r S) := (mixed S hS size).resolve_left hc
    obtain ⟨q⟩ := hq
    exact q.transfer tight size (globalPorts charts minCut) (fun C => globalClass charts C.val) hp

theorem mixed_spanning_even_of_cycle_transfer (src dst : E → V) (r : V)
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r)
    (cycle : CycleTransferAvailability) :
    ∃ N, Nonempty (SpanningEvenDistribution src dst
      (TSPFrontierGluing.Hist RootDistribution.Pair (Multiplicities E) N)) := by
  let tight := fun v => singleton_tight_of_degree_four src dst loopless v (regular v)
  obtain ⟨ports, designated, transfer⟩ := mixed_node_transfers src dst r tight minCut mixed cycle
  exact critical_spanning_even_of_transfers src dst r loopless regular ports designated transfer

theorem mixed_four_thirds_of_cycle_transfer [Nontrivial V] (src dst : E → V) (r : V)
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r)
    (cycle : CycleTransferAvailability) (cost : V → V → ℝ)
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
  let tight := fun v => singleton_tight_of_degree_four src dst loopless v (regular v)
  obtain ⟨ports, designated, transfer⟩ := mixed_node_transfers src dst r tight minCut mixed cycle
  exact critical_four_thirds_of_transfers src dst r loopless regular minCut ports designated transfer
    cost symmetric triangle nonnegative HK hHK optimal

end AIMath.TSP

#print axioms AIMath.TSP.mixed_node_transfers
#print axioms AIMath.TSP.mixed_spanning_even_of_cycle_transfer
#print axioms AIMath.TSP.mixed_four_thirds_of_cycle_transfer
