import Realization

/-!
An optional exact lower certificate for the subtour objective. Vertex
potentials of either sign are allowed. The upper capacities are consequences
of the original subtour constraints whenever at least three vertices exist.
-/
namespace AIMath.TSP.Bellman
open scoped BigOperators
open TSPCostBridge
open Classical
variable {V E : Type} [DecidableEq V] [Fintype V]
local instance : Fintype (Sym2 V) :=
  Fintype.ofSurjective Sym2.mk (Sym2.ind fun u v => ⟨(u, v), rfl⟩)
noncomputable section

theorem two_vertex_identity (x : Sym2 V → ℝ) {u v : V} (ne : u ≠ v) :
    fractionalCut x {u} + fractionalCut x {v} = fractionalCut x {u, v} + 2 * x s(u,v) := by
  have hit : 2 * x s(u,v) = ∑ p, if p = s(u,v) then 2 * x p else 0 := by simp
  unfold fractionalCut
  rw [hit, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  induction p using Sym2.ind with
  | _ a b =>
    simp only [pairCrosses, Sym2.lift_mk, Finset.mem_singleton, Finset.mem_insert, Sym2.eq_iff]
    by_cases h1 : a = u <;> by_cases h2 : a = v <;> by_cases h3 : b = u <;> by_cases h4 : b = v <;>
      simp_all [Ne.symm ne] <;> ring

theorem subtour_unit_bound (size : 3 ≤ Fintype.card V) {x : Sym2 V → ℝ}
    (feasible : SubtourFeasible x) (p : Sym2 V) : x p ≤ 1 := by
  induction p using Sym2.ind with
  | _ u v =>
    by_cases ne : u = v
    · subst v
      change x (Sym2.diag u) ≤ 1
      rw [feasible.2.1 u]
      norm_num
    have lt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_pair ne, Finset.card_univ]
      exact size
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    have cut := feasible.2.2.2 {u, v} (by simp) ⟨w,hw⟩
    have eq := two_vertex_identity x ne
    rw [feasible.2.2.1, feasible.2.2.1] at eq
    linarith

def vertexCharge (π : V → ℝ) (p : Sym2 V) : ℝ :=
  ∑ v, if pairCrosses {v} p then π v else 0

theorem vertexCharge_mk (π : V → ℝ) (u v : V) :
    vertexCharge π s(u,v) = if u = v then 0 else π u + π v := by
  unfold vertexCharge
  by_cases ne : u = v
  · subst v
    simp [pairCrosses]
  · rw [if_neg ne]
    have localSum (i : V) :
        (if pairCrosses {i} s(u,v) then π i else 0) =
          (if i = u then π i else 0) + (if i = v then π i else 0) := by
      by_cases h : i = u
      · subst i
        simp [pairCrosses, Ne.symm ne, ne]
      by_cases g : i = v
      · subst i
        simp [pairCrosses, Ne.symm ne, ne]
      simp [pairCrosses, h, g, Ne.symm h, Ne.symm g]
    simp_rw [localSum]
    simp [Finset.sum_add_distrib]

def dualBound (cost : Sym2 V → ℝ) (π : V → ℝ) :=
  (∑ v, π v * 2) - ∑ p, max (vertexCharge π p - cost p) 0

theorem vertex_balance {x : Sym2 V → ℝ} (feasible : SubtourFeasible x) (π : V → ℝ) :
    ∑ p, vertexCharge π p * x p = ∑ v, π v * 2 := by
  unfold vertexCharge
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← feasible.2.2.1 i, fractionalCut, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : pairCrosses {i} p <;> simp [h]

theorem lower_bound (size : 3 ≤ Fintype.card V) (cost : Sym2 V → ℝ) (π : V → ℝ)
    {x : Sym2 V → ℝ} (feasible : SubtourFeasible x) :
    dualBound cost π ≤ hkObjective cost x := by
  unfold dualBound hkObjective
  rw [← vertex_balance feasible, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p _
  have cap := subtour_unit_bound size feasible p
  have nn := feasible.1 p
  rcases le_total (vertexCharge π p - cost p) 0 with neg | pos
  · rw [max_eq_right neg]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg neg nn]
  · rw [max_eq_left pos]
    nlinarith [mul_nonneg pos (sub_nonneg.mpr cap)]

theorem optimum_of_dual (size : 3 ≤ Fintype.card V) (cost : Sym2 V → ℝ) (π : V → ℝ)
    {x : Sym2 V → ℝ} (feasible : SubtourFeasible x)
    (tight : hkObjective cost x = dualBound cost π) :
    IsLeast {z : ℝ | ∃ y, SubtourFeasible y ∧ hkObjective cost y = z} (hkObjective cost x) := by
  refine ⟨⟨x, feasible, rfl⟩, ?_⟩
  rintro z ⟨y, hy, rfl⟩
  exact tight.trans_le (lower_bound size cost π hy)

variable [Fintype E] [DecidableEq E] [Nontrivial V] (src dst : E → V) (r : V)

/-- Given a tight, explicitly checkable vertex certificate, no separate LP
    optimality premise is needed to relate the Bellman answer to Held–Karp. -/
theorem mixed_bellman_dual (size : 3 ≤ Fintype.card V)
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r)
    (cost : V → V → ℝ) (symmetric : ∀ u v, cost u v = cost v u)
    (triangle : ∀ u v z, cost u z ≤ cost u v + cost v z)
    (nonnegative : ∀ u v, 0 ≤ cost u v) (π : V → ℝ)
    (tight : hkObjective (Sym2.lift ⟨cost, symmetric⟩) (halfCopySolution (edgePair src dst)) =
      dualBound (Sym2.lift ⟨cost, symmetric⟩) π) :
    let C := Sym2.lift ⟨cost, symmetric⟩
    let hk := dualBound C π
    IsLeast {z : ℝ | ∃ y, SubtourFeasible y ∧ hkObjective C y = z} hk ∧
      ∃ tail : List V, (r :: tail).Nodup ∧ (∀ v, v ∈ r :: tail) ∧
        routeCost cost r tail r ≤ output src dst r (fun e => cost (src e) (dst e)) ∧
        output src dst r (fun e => cost (src e) (dst e)) ≤ (4 / 3 : ℝ) * hk := by
  have hx := halfCopy_subtourFeasible src dst loopless regular minCut
  have optimal := optimum_of_dual size _ π hx tight
  rw [tight] at optimal
  obtain ⟨_, _, _, _, tail, nodup, visits, short, upper⟩ :=
    mixed_bellman_four_thirds src dst r loopless regular minCut mixed cost symmetric triangle nonnegative
  rw [tight] at upper
  exact ⟨optimal, tail, nodup, visits, short, upper⟩

end
end AIMath.TSP.Bellman

#print axioms AIMath.TSP.Bellman.subtour_unit_bound
#print axioms AIMath.TSP.Bellman.vertexCharge_mk
#print axioms AIMath.TSP.Bellman.lower_bound
#print axioms AIMath.TSP.Bellman.optimum_of_dual
#print axioms AIMath.TSP.Bellman.mixed_bellman_dual
