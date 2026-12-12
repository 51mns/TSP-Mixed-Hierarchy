import CostBridge
import DegreeParity
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Tauto

namespace AIMath.TSP

open scoped BigOperators
open TSPCostBridge

variable {V E H : Type*} [DecidableEq V] [Fintype V] [Fintype E]

local instance : Fintype (Sym2 V) :=
  Fintype.ofSurjective Sym2.mk (Sym2.ind fun u v => ⟨(u, v), rfl⟩)

def edgePair (src dst : E → V) (e : E) : Sym2 V :=
  s(src e, dst e)

def pairCrosses (S : Finset V) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v => (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S),
    fun _ _ => propext or_comm⟩

noncomputable def fractionalCut (x : Sym2 V → ℝ) (S : Finset V) : ℝ := by
  classical
  exact ∑ p, if pairCrosses S p then x p else 0

/-- Subtour LP on unordered endpoint pairs. The diagonal is fixed at zero. -/
def SubtourFeasible (x : Sym2 V → ℝ) : Prop :=
  (∀ p, 0 ≤ x p) ∧ (∀ v, x (Sym2.diag v) = 0) ∧
    (∀ v, fractionalCut x {v} = 2) ∧
    ∀ S : Finset V, S.Nonempty → (∃ v, v ∉ S) → 2 ≤ fractionalCut x S

noncomputable def hkObjective (cost : Sym2 V → ℝ) (x : Sym2 V → ℝ) : ℝ :=
  ∑ p, cost p * x p

theorem halfCopy_fractionalCut (src dst : E → V) (S : Finset V) :
    fractionalCut (halfCopySolution (edgePair src dst)) S =
      (cutEdges src dst S).card / 2 := by
  classical
  unfold fractionalCut
  let indicator : Sym2 V → ℝ := fun p => if pairCrosses S p then 1 else 0
  have h := half_copy_cost_identity (edgePair src dst) indicator
  change (∑ p, (if pairCrosses S p then (1 : ℝ) else 0) *
      halfCopySolution (edgePair src dst) p) = _ at h
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [h]
  have count : (∑ e, indicator (edgePair src dst e)) =
      ((cutEdges src dst S).card : ℝ) := by
    unfold cutEdges
    rw [← Finset.sum_boole (R := ℝ) (crossesBoundary src dst S) Finset.univ]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : crossesBoundary src dst S e <;>
      simp [indicator, edgePair, pairCrosses, crossesBoundary] at he ⊢
  rw [count]
  ring

theorem halfCopy_subtourFeasible (src dst : E → V)
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : ∀ S : Finset V, S.Nonempty → (∃ v, v ∉ S) →
      4 ≤ (cutEdges src dst S).card) :
    SubtourFeasible (halfCopySolution (edgePair src dst)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    unfold halfCopySolution
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (by norm_num)
  · intro v
    have neq (e : E) : edgePair src dst e ≠ Sym2.diag v := by
      intro he
      have hd : (edgePair src dst e).IsDiag := he ▸ Sym2.diag_isDiag v
      exact loopless e (Sym2.mk_isDiag_iff.mp hd)
    simp [halfCopySolution, neq]
  · intro v
    have h : (cutEdges src dst {v}).card = 4 :=
      singleton_tight_of_degree_four src dst loopless v (regular v)
    rw [halfCopy_fractionalCut, h]
    norm_num
  · intro S hs ht
    rw [halfCopy_fractionalCut]
    have h : (4 : ℝ) ≤ (cutEdges src dst S).card := by exact_mod_cast minCut S hs ht
    linarith

/-- A spanning walk at the multiplicity cost gives the 4/3 Held–Karp
    guarantee whenever the half-copy point minimizes the subtour LP. -/
theorem tour_four_thirds_of_heldKarp [Fintype H]
    (src dst : E → V) (cost : V → V → ℝ) (root : V)
    (symmetric : ∀ u v, cost u v = cost v u)
    (triangle : ∀ u v w, cost u w ≤ cost u v + cost v w)
    (nonnegative : ∀ u v, 0 ≤ cost u v)
    (w : H → ℚ) (mult : H → E → ℕ)
    (hw : ∀ h, 0 ≤ w h) (hnorm : ∑ h, w h = 1)
    (budget : ∀ e, (∑ h, w h * (mult h e : ℚ)) ≤ 2 / 3)
    (walk : ∀ h, 0 < w h → ∃ tail : List V,
      (∀ v, v = root ∨ v ∈ tail) ∧
      routeCost cost root tail root ≤ ∑ e, cost (src e) (dst e) * (mult h e : ℝ))
    (HK : ℝ)
    (hHK : IsLeast
      {z : ℝ | ∃ x, SubtourFeasible x ∧
        hkObjective (Sym2.lift ⟨cost, symmetric⟩) x = z} HK)
    (feasible : SubtourFeasible (halfCopySolution (edgePair src dst)))
    (optimal : ∀ x, SubtourFeasible x →
      hkObjective (Sym2.lift ⟨cost, symmetric⟩) (halfCopySolution (edgePair src dst)) ≤
        hkObjective (Sym2.lift ⟨cost, symmetric⟩) x) :
    ∃ tail : List V, (root :: tail).Nodup ∧ (∀ v, v ∈ root :: tail) ∧
      routeCost cost root tail root ≤ (4 / 3 : ℝ) * HK := by
  let pairCost := Sym2.lift ⟨cost, symmetric⟩
  let opt := halfCopySolution (edgePair src dst)
  have hvalue : hkObjective pairCost opt = HK := by
    apply le_antisymm _ (hHK.2 ⟨opt, feasible, rfl⟩)
    obtain ⟨x, hx, hval⟩ := hHK.1
    exact (optimal x hx).trans_eq hval
  have hnonnegative (p : Sym2 V) : 0 ≤ pairCost p :=
    Sym2.ind (fun u v => nonnegative u v) p
  have hwalk (h : H) (hh : 0 < w h) := walk h hh
  obtain ⟨tail, hd, hs, hb⟩ := tour_four_thirds_of_spanning_walk
    (edgePair src dst) pairCost cost root w mult hw hnorm hnonnegative triangle
    (rational_multiplicity_budget_cast w mult budget)
    (fun h hh => by simpa [pairCost, edgePair] using hwalk h hh)
  change routeCost cost root tail root ≤ (4 / 3 : ℝ) * hkObjective pairCost opt at hb
  exact ⟨tail, hd, hs, hvalue ▸ hb⟩

end AIMath.TSP

#print axioms AIMath.TSP.halfCopy_subtourFeasible
#print axioms AIMath.TSP.tour_four_thirds_of_heldKarp
