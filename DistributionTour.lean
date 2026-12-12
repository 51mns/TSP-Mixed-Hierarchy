import GlobalDistribution
import EulerExistence
import HeldKarp

namespace AIMath.TSP
open Relation
open scoped BigOperators

variable {V E H : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype H]

omit [Fintype V] [DecidableEq E] in
theorem SpanningEvenDistribution.positive_degree [Nontrivial V] {src dst : E → V}
    (dist : SpanningEvenDistribution src dst H) {h : H} (hh : 0 < dist.law.weight h)
    (v : V) : 0 < degree src dst (dist.mult h) v := by
  by_contra! hzero
  have zero : degree src dst (dist.mult h) v = 0 := by omega
  have noIncident (u : V) : ¬ selectedEdge src dst (dist.mult h) v u := by
    rintro ⟨e, he, hends⟩
    have endpoint : src e = v ∨ dst e = v :=
      hends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hb := incident_multiplicity_le_degree src dst (dist.mult h) e v endpoint
    omega
  obtain ⟨u, hu⟩ := exists_ne v
  have onlySelf (z : V) (p : ReflTransGen (selectedEdge src dst (dist.mult h)) v z) :
      z = v := by
    induction p with
    | refl => rfl
    | @tail a b _ edge ih =>
      exact (noIncident b (ih ▸ edge)).elim
  exact hu (onlySelf u (dist.connected h hh v u))

/-- The Euler/shortcut argument bounds the tour by the cost of the
    particular half-copy LP point before invoking its optimality. -/
theorem SpanningEvenDistribution.tour_four_thirds_halfCopy [Nontrivial V]
    {src dst : E → V} (dist : SpanningEvenDistribution src dst H)
    (r : V) (cost : V → V → ℝ)
    (symmetric : ∀ u v, cost u v = cost v u)
    (triangle : ∀ u v w, cost u w ≤ cost u v + cost v w)
    (nonnegative : ∀ u v, 0 ≤ cost u v) :
    ∃ tail : List V, (r :: tail).Nodup ∧ (∀ v, v ∈ r :: tail) ∧
      TSPCostBridge.routeCost cost r tail r ≤ (4 / 3 : ℝ) *
        hkObjective (Sym2.lift ⟨cost, symmetric⟩)
          (TSPCostBridge.halfCopySolution (edgePair src dst)) := by
  letI : Fintype (Sym2 V) :=
    Fintype.ofSurjective Sym2.mk (Sym2.ind fun u v => ⟨(u, v), rfl⟩)
  let pairCost := Sym2.lift ⟨cost, symmetric⟩
  have hnonnegative (p : Sym2 V) : 0 ≤ pairCost p :=
    Sym2.ind (fun u v => nonnegative u v) p
  apply TSPCostBridge.tour_four_thirds_of_spanning_walk (edgePair src dst) pairCost cost r
    dist.law.weight dist.mult dist.law.nonneg dist.law.normalized hnonnegative triangle
    (TSPCostBridge.rational_multiplicity_budget_cast _ _ dist.budget)
  intro h hh
  simpa [pairCost, edgePair] using
    spanning_walk_of_connected_even src dst (dist.mult h) r cost symmetric
      (dist.positive_degree hh) (dist.even h hh) (dist.connected h hh r)

/-- A distribution from the mixed-hierarchy construction can be turned
    into a single tour via the labelled Euler existence theorem. -/
theorem SpanningEvenDistribution.tour_four_thirds [Nontrivial V]
    {src dst : E → V} (dist : SpanningEvenDistribution src dst H)
    (r : V) (cost : V → V → ℝ)
    (symmetric : ∀ u v, cost u v = cost v u)
    (triangle : ∀ u v w, cost u w ≤ cost u v + cost v w)
    (nonnegative : ∀ u v, 0 ≤ cost u v)
    (HK : ℝ)
    (hHK : IsLeast
      {z : ℝ | ∃ x, SubtourFeasible x ∧
        hkObjective (Sym2.lift ⟨cost, symmetric⟩) x = z} HK)
    (feasible : SubtourFeasible (TSPCostBridge.halfCopySolution (edgePair src dst)))
    (optimal : ∀ x, SubtourFeasible x →
      hkObjective (Sym2.lift ⟨cost, symmetric⟩)
        (TSPCostBridge.halfCopySolution (edgePair src dst)) ≤
        hkObjective (Sym2.lift ⟨cost, symmetric⟩) x) :
    ∃ tail : List V, (r :: tail).Nodup ∧ (∀ v, v ∈ r :: tail) ∧
      TSPCostBridge.routeCost cost r tail r ≤ (4 / 3 : ℝ) * HK := by
  apply tour_four_thirds_of_heldKarp src dst cost r symmetric triangle nonnegative
    dist.law.weight dist.mult dist.law.nonneg dist.law.normalized dist.budget _ HK hHK feasible optimal
  intro h hh
  exact spanning_walk_of_connected_even src dst (dist.mult h) r cost symmetric
    (dist.positive_degree hh) (dist.even h hh) (dist.connected h hh r)

end AIMath.TSP

#print axioms AIMath.TSP.SpanningEvenDistribution.positive_degree
#print axioms AIMath.TSP.SpanningEvenDistribution.tour_four_thirds
