import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace TSPCostBridge

variable {H E P T : Type*} [Fintype H] [Fintype E] [Fintype P]

/-- Cost of travelling from `start` through the listed intermediate vertices
and then to `finish`. In particular `routeCost c root l root` is closed. -/
noncomputable def routeCost {V : Type*} (cost : V → V → ℝ)
    (start : V) : List V → V → ℝ
  | [], finish => cost start finish
  | next :: rest, finish => cost start next + routeCost cost next rest finish

theorem route_cost_split_at_visit {V : Type*} (cost : V → V → ℝ)
    (start via finish : V) (left right : List V) :
    routeCost cost start (left ++ via :: right) finish =
      routeCost cost start left via + routeCost cost via right finish := by
  induction left generalizing start with
  | nil => rfl
  | cons next rest ih =>
    simp only [List.cons_append, routeCost, ih]
    ring

/-- The cost identity used when splicing a closed subwalk into a walk at an
existing visit. Each traversal keeps its own cost contribution. -/
theorem closed_walk_splice_cost {V : Type*} (cost : V → V → ℝ)
    (start via finish : V) (left cycle right : List V) :
    routeCost cost start (left ++ via :: (cycle ++ via :: right)) finish =
      routeCost cost start (left ++ via :: right) finish +
        routeCost cost via cycle via := by
  rw [route_cost_split_at_visit, route_cost_split_at_visit,
    route_cost_split_at_visit]
  ring

theorem closed_walk_splice_visits {V : Type*}
    (via vertex : V) (left cycle right : List V) :
    vertex ∈ left ++ via :: (cycle ++ via :: right) ↔
      vertex ∈ left ++ via :: right ∨ vertex ∈ cycle := by
  simp only [List.mem_append, List.mem_cons]
  tauto

theorem route_cost_change_start {V : Type*} (cost : V → V → ℝ)
    (htriangle : ∀ a b c, cost a c ≤ cost a b + cost b c)
    (start via finish : V) (route : List V) :
    routeCost cost start route finish ≤
      cost start via + routeCost cost via route finish := by
  cases route with
  | nil => exact htriangle start via finish
  | cons next rest =>
    simp only [routeCost]
    have h := htriangle start via next
    linarith

/-- Deleting intermediate visits cannot increase a route's metric cost. -/
theorem route_cost_le_of_sublist {V : Type*} (cost : V → V → ℝ)
    (htriangle : ∀ a b c, cost a c ≤ cost a b + cost b c)
    {short long : List V} (hsub : short.Sublist long) (start finish : V) :
    routeCost cost start short finish ≤ routeCost cost start long finish := by
  induction hsub generalizing start with
  | slnil => exact le_rfl
  | @cons short long next hsub ih =>
    exact (route_cost_change_start cost htriangle start next finish short).trans
      (add_le_add_left (ih next) _)
  | @cons₂ short long next hsub ih =>
    exact add_le_add_left (ih next) _

/-- A spanning closed vertex walk admits a visit-once tour of no greater cost.
The returned list records every vertex exactly once, with `root` first.
Closure is represented by the final `root` argument of `routeCost`. -/
theorem metric_shortcut {V : Type*} [DecidableEq V]
    (cost : V → V → ℝ)
    (htriangle : ∀ a b c, cost a c ≤ cost a b + cost b c)
    (root : V) (walk : List V)
    (hspanning : ∀ v, v = root ∨ v ∈ walk) :
    ∃ tourTail : List V, (root :: tourTail).Nodup ∧
      (∀ v, v ∈ root :: tourTail) ∧
      routeCost cost root tourTail root ≤ routeCost cost root walk root := by
  let tourTail := (walk.filter (fun v => decide (v ≠ root))).dedup
  refine ⟨tourTail, ?_, ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨by simp [tourTail], List.nodup_dedup _⟩
  · intro v
    rcases hspanning v with heq | hmem
    · simp [heq]
    · by_cases heq : v = root
      · simp [heq]
      · simp [tourTail, hmem, heq]
  · apply route_cost_le_of_sublist cost htriangle
    exact (List.dedup_sublist _).trans List.filter_sublist

/-- A finite normalized law has a positive-mass outcome whose cost is at most
any upper bound on its expected cost. Zero-mass outcomes are excluded. -/
theorem positive_outcome_le_expectation_bound
    (w value : H → ℝ) (bound : ℝ)
    (hw : ∀ h, 0 ≤ w h) (hnorm : ∑ h, w h = 1)
    (hexpect : ∑ h, w h * value h ≤ bound) :
    ∃ h, 0 < w h ∧ value h ≤ bound := by
  have hpositive : ∃ h, 0 < w h := by
    by_contra! hnone
    have hsum : (∑ h, w h) ≤ 0 := Finset.sum_nonpos (fun h _ => hnone h)
    linarith
  by_contra! hnone
  obtain ⟨h₀, hh₀⟩ := hpositive
  have hpoint : ∀ h, w h * bound ≤ w h * value h := by
    intro h
    by_cases hp : 0 < w h
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hnone h hp)) (hw h)
    · have hz : w h = 0 := le_antisymm (le_of_not_gt hp) (hw h)
      simp [hz]
  have hstrict : (∑ h, w h * bound) < ∑ h, w h * value h := by
    apply Finset.sum_lt_sum (fun h _ => hpoint h)
    exact ⟨h₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hnone h₀ hh₀) hh₀⟩
  rw [← Finset.sum_mul, hnorm, one_mul] at hstrict
  linarith

/-- Coordinatewise expected multiplicity bounds imply a cost bound for
nonnegative costs on labelled edge copies. Parallel copies remain distinct. -/
theorem expected_cost_le
    (w : H → ℝ) (multiplicity : H → E → ℕ) (cost : E → ℝ) (budget : ℝ)
    (hcost : ∀ e, 0 ≤ cost e)
    (hbudget : ∀ e, (∑ h, w h * (multiplicity h e : ℝ)) ≤ budget) :
    (∑ h, w h * ∑ e, cost e * (multiplicity h e : ℝ)) ≤
      budget * ∑ e, cost e := by
  calc
    _ = ∑ e, cost e * ∑ h, w h * (multiplicity h e : ℝ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ ≤ ∑ e, cost e * budget := by
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_left (hbudget e) (hcost e)
    _ = budget * ∑ e, cost e := by rw [Finset.mul_sum]; congr 1; funext e; ring

omit [Fintype E] in
theorem rational_multiplicity_budget_cast (w : H → ℚ)
    (multiplicity : H → E → ℕ)
    (hbudget : ∀ e, (∑ h, w h * (multiplicity h e : ℚ)) ≤ 2 / 3) :
    ∀ e, (∑ h, (w h : ℝ) * (multiplicity h e : ℝ)) ≤ 2 / 3 := by
  intro e
  have hcast := (Rat.cast_le (K := ℝ)).mpr (hbudget e)
  push_cast at hcast
  exact hcast

/-- Aggregate half a unit per labelled copy onto the unordered endpoint-pair
index. No injectivity assumption is imposed on `pair`. -/
noncomputable def halfCopySolution [DecidableEq P] (pair : E → P) (p : P) : ℝ :=
  (∑ e, if pair e = p then (1 : ℝ) else 0) / 2

theorem half_copy_cost_identity [DecidableEq P] (pair : E → P) (cost : P → ℝ) :
    (∑ p, cost p * halfCopySolution pair p) =
      (1 / 2 : ℝ) * ∑ e, cost (pair e) := by
  have hsum : (∑ p, cost p * ∑ e, if pair e = p then (1 : ℝ) else 0) =
      ∑ e, cost (pair e) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [eq_comm]
  simp only [halfCopySolution, ← mul_div_assoc]
  rw [← Finset.sum_div, hsum]
  ring

/-- The algebraic final step for the restricted TSP theorem. `TourRealization`
must supply Euler traversal and metric shortcutting for every positive-mass
outcome. This theorem records that dependency explicitly. -/
theorem tour_four_thirds_of_realization [DecidableEq P]
    (pair : E → P) (cost : P → ℝ)
    (w : H → ℚ) (multiplicity : H → E → ℕ)
    (tourCost : T → ℝ)
    (hw : ∀ h, 0 ≤ w h) (hnorm : ∑ h, w h = 1)
    (hcost : ∀ p, 0 ≤ cost p)
    (hbudget : ∀ e, (∑ h, (w h : ℝ) * (multiplicity h e : ℝ)) ≤ 2 / 3)
    (hrealizeTour : ∀ h, 0 < w h →
      ∃ t, tourCost t ≤ ∑ e, cost (pair e) * (multiplicity h e : ℝ)) :
    ∃ t, tourCost t ≤ (4 / 3 : ℝ) *
      ∑ p, cost p * halfCopySolution pair p := by
  have hwreal : ∀ h, 0 ≤ (w h : ℝ) := fun h => by exact_mod_cast hw h
  have hnormreal : (∑ h, (w h : ℝ)) = 1 := by exact_mod_cast hnorm
  have hidentity := half_copy_cost_identity pair cost
  have hbound := expected_cost_le (fun h => (w h : ℝ)) multiplicity
    (fun e => cost (pair e)) (2 / 3) (fun e => hcost (pair e)) hbudget
  have hfinal : (∑ h, (w h : ℝ) * ∑ e, cost (pair e) * (multiplicity h e : ℝ)) ≤
      (4 / 3 : ℝ) * ∑ p, cost p * halfCopySolution pair p := by
    rw [hidentity]
    linarith
  obtain ⟨h, hpositive, hle⟩ := positive_outcome_le_expectation_bound
    (fun h => (w h : ℝ))
    (fun h => ∑ e, cost (pair e) * (multiplicity h e : ℝ)) _
    hwreal hnormreal hfinal
  have hpositiveRat : 0 < w h := by exact_mod_cast hpositive
  obtain ⟨t, ht⟩ := hrealizeTour h hpositiveRat
  exact ⟨t, ht.trans hle⟩

/-- Metric shortcutting discharges tour realization from a spanning closed
walk. The remaining graph-theoretic obligation is to produce this walk with
the labelled multiplicity cost, for example by an Euler traversal. -/
theorem tour_four_thirds_of_spanning_walk
    {V : Type*} [DecidableEq V] [DecidableEq P]
    (pair : E → P) (cost : P → ℝ) (metricCost : V → V → ℝ) (root : V)
    (w : H → ℚ) (multiplicity : H → E → ℕ)
    (hw : ∀ h, 0 ≤ w h) (hnorm : ∑ h, w h = 1)
    (hcost : ∀ p, 0 ≤ cost p)
    (htriangle : ∀ a b c, metricCost a c ≤ metricCost a b + metricCost b c)
    (hbudget : ∀ e, (∑ h, (w h : ℝ) * (multiplicity h e : ℝ)) ≤ 2 / 3)
    (hwalk : ∀ h, 0 < w h → ∃ walk : List V,
      (∀ v, v = root ∨ v ∈ walk) ∧
      routeCost metricCost root walk root ≤
        ∑ e, cost (pair e) * (multiplicity h e : ℝ)) :
    ∃ tourTail : List V, (root :: tourTail).Nodup ∧
      (∀ v, v ∈ root :: tourTail) ∧
      routeCost metricCost root tourTail root ≤ (4 / 3 : ℝ) *
        ∑ p, cost p * halfCopySolution pair p := by
  let TourTail := {tail : List V //
    (root :: tail).Nodup ∧ ∀ v, v ∈ root :: tail}
  have hrealize : ∀ h, 0 < w h → ∃ t : TourTail,
      routeCost metricCost root t.val root ≤
        ∑ e, cost (pair e) * (multiplicity h e : ℝ) := by
    intro h hp
    obtain ⟨walk, hspan, hwalkCost⟩ := hwalk h hp
    obtain ⟨tail, hnodup, hcover, hshortcut⟩ :=
      metric_shortcut metricCost htriangle root walk hspan
    exact ⟨⟨tail, hnodup, hcover⟩, hshortcut.trans hwalkCost⟩
  obtain ⟨t, ht⟩ := tour_four_thirds_of_realization pair cost w multiplicity
    (fun t : TourTail => routeCost metricCost root t.val root)
    hw hnorm hcost hbudget hrealize
  exact ⟨t.val, t.property.1, t.property.2, ht⟩

#print axioms positive_outcome_le_expectation_bound
#print axioms metric_shortcut
#print axioms closed_walk_splice_cost
#print axioms closed_walk_splice_visits
#print axioms expected_cost_le
#print axioms rational_multiplicity_budget_cast
#print axioms half_copy_cost_identity
#print axioms tour_four_thirds_of_realization
#print axioms tour_four_thirds_of_spanning_walk

end TSPCostBridge
