import HeldKarp
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace AIMath.TSP

open scoped BigOperators
open TSPCostBridge

universe u v

/-- A nonempty walk on labelled undirected edges. Reversal changes the
direction of traversal while preserving its edge ID. The append constructor
also records the common endpoint, allowing closed-walk splicing. -/
inductive LabelledWalk {V : Type u} {E : Type v} (src dst : E → V) :
    V → V → Type (max u v) where
  | forward (e : E) : LabelledWalk src dst (src e) (dst e)
  | backward (e : E) : LabelledWalk src dst (dst e) (src e)
  | append {u v z : V} : LabelledWalk src dst u v →
      LabelledWalk src dst v z → LabelledWalk src dst u z

namespace LabelledWalk

variable {V E : Type*} {src dst : E → V}

def labels {u v : V} : LabelledWalk src dst u v → List E
  | .forward e => [e]
  | .backward e => [e]
  | .append left right => left.labels ++ right.labels

/-- The start and final endpoint are excluded. This convention avoids an
extra diagonal-cost term when converting a closed walk to `routeCost`. -/
def interior {u v : V} : LabelledWalk src dst u v → List V
  | .forward _ => []
  | .backward _ => []
  | @append _ _ _ _ _ middle _ left right =>
      left.interior ++ middle :: right.interior

def Visits {u v : V} (walk : LabelledWalk src dst u v) (vertex : V) : Prop :=
  vertex = u ∨ vertex = v ∨ vertex ∈ walk.interior

theorem visits_append {u v z vertex : V}
    (left : LabelledWalk src dst u v) (right : LabelledWalk src dst v z) :
    (left.append right).Visits vertex ↔ left.Visits vertex ∨ right.Visits vertex := by
  simp only [Visits, interior, List.mem_append, List.mem_cons]
  tauto

theorem endpoints_visited {u v : V} (walk : LabelledWalk src dst u v)
    {e : E} (he : e ∈ walk.labels) : walk.Visits (src e) ∧ walk.Visits (dst e) := by
  induction walk with
  | forward f =>
    have hef : e = f := by simpa [labels] using he
    subst e
    simp [Visits, interior]
  | backward f =>
    have hef : e = f := by simpa [labels] using he
    subst e
    simp [Visits, interior]
  | append left right ihleft ihright =>
    rcases List.mem_append.mp he with hleft | hright
    · obtain ⟨hs, hd⟩ := ihleft hleft
      exact ⟨(visits_append left right).mpr (Or.inl hs),
        (visits_append left right).mpr (Or.inl hd)⟩
    · obtain ⟨hs, hd⟩ := ihright hright
      exact ⟨(visits_append left right).mpr (Or.inr hs),
        (visits_append left right).mpr (Or.inr hd)⟩

theorem route_cost_eq_label_sum (cost : V → V → ℝ)
    (symmetric : ∀ u v, cost u v = cost v u)
    {u v : V} (walk : LabelledWalk src dst u v) :
    routeCost cost u walk.interior v =
      (walk.labels.map (fun e => cost (src e) (dst e))).sum := by
  induction walk with
  | forward e => simp [interior, labels, routeCost]
  | backward e => simpa [interior, labels, routeCost] using symmetric (dst e) (src e)
  | append left right ihleft ihright =>
    simp only [interior, labels, List.map_append, List.sum_append]
    rw [route_cost_split_at_visit, ihleft, ihright]

theorem count_append [DecidableEq E] {u v z : V}
    (left : LabelledWalk src dst u v) (right : LabelledWalk src dst v z) (e : E) :
    (left.append right).labels.count e = left.labels.count e + right.labels.count e := by
  simp [labels]

/-- Reversing a walk preserves edge identities and reverses its endpoints. -/
def reverse {u v : V} : LabelledWalk src dst u v → LabelledWalk src dst v u
  | .forward e => .backward e
  | .backward e => .forward e
  | .append left right => .append right.reverse left.reverse

theorem labels_reverse {u v : V} (walk : LabelledWalk src dst u v) :
    walk.reverse.labels = walk.labels.reverse := by
  induction walk with
  | forward e => simp [reverse, labels]
  | backward e => simp [reverse, labels]
  | append left right ihleft ihright => simp [reverse, labels, ihleft, ihright]

theorem sum_counts [Fintype E] [DecidableEq E] (labelList : List E) (cost : E → ℝ) :
    (∑ e, cost e * (labelList.count e : ℝ)) = (labelList.map cost).sum := by
  induction labelList with
  | nil => simp
  | cons edge rest ih =>
    simp only [List.count_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    rw [ih]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero]
    simp only [beq_iff_eq, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      List.map_cons, List.sum_cons]
    ring

theorem route_cost_eq_multiplicity_cost [Fintype E] [DecidableEq E]
    (cost : V → V → ℝ) (symmetric : ∀ u v, cost u v = cost v u)
    {u v : V} (walk : LabelledWalk src dst u v) (mult : E → ℕ)
    (counts : ∀ e, walk.labels.count e = mult e) :
    routeCost cost u walk.interior v = ∑ e, cost (src e) (dst e) * (mult e : ℝ) := by
  rw [route_cost_eq_label_sum cost symmetric walk, ← sum_counts]
  simp_rw [counts]

theorem visits_iff_endpoint {u v vertex : V} (walk : LabelledWalk src dst u v) :
    walk.Visits vertex ↔ ∃ e ∈ walk.labels, src e = vertex ∨ dst e = vertex := by
  induction walk with
  | forward e => simp [Visits, labels, interior, eq_comm]
  | backward e => simp [Visits, labels, interior, eq_comm, or_comm]
  | append left right ihleft ihright =>
    rw [visits_append, ihleft, ihright]
    simp only [labels, List.mem_append]
    aesop

theorem split_at_interior {u v vertex : V} (walk : LabelledWalk src dst u v)
    (hvisit : vertex ∈ walk.interior) :
    ∃ left : LabelledWalk src dst u vertex,
      ∃ right : LabelledWalk src dst vertex v,
        walk.labels = left.labels ++ right.labels := by
  induction walk with
  | forward e => simp [interior] at hvisit
  | backward e => simp [interior] at hvisit
  | @append u middle v left right ihleft ihright =>
    simp only [interior, List.mem_append, List.mem_cons] at hvisit
    rcases hvisit with hleft | hmiddle | hright
    · obtain ⟨first, second, hlabels⟩ := ihleft hleft
      refine ⟨first, second.append right, ?_⟩
      simp only [labels, hlabels, List.append_assoc]
    · subst vertex
      exact ⟨left, right, rfl⟩
    · obtain ⟨first, second, hlabels⟩ := ihright hright
      refine ⟨left.append first, second, ?_⟩
      simp only [labels, hlabels, List.append_assoc]

/-- Two closed walks meeting at a visited vertex can be spliced. Edge-ID
counts add exactly, including repetitions and parallel copies. -/
theorem splice_cycle [DecidableEq E] {root vertex : V}
    (walk : LabelledWalk src dst root root) (cycle : LabelledWalk src dst vertex vertex)
    (hvisit : walk.Visits vertex) :
    ∃ combined : LabelledWalk src dst root root,
      ∀ e, combined.labels.count e = walk.labels.count e + cycle.labels.count e := by
  rcases hvisit with hroot | hroot | hinside
  · subst vertex
    exact ⟨walk.append cycle, fun e => count_append walk cycle e⟩
  · subst vertex
    exact ⟨walk.append cycle, fun e => count_append walk cycle e⟩
  · obtain ⟨left, right, hlabels⟩ := walk.split_at_interior hinside
    refine ⟨left.append (cycle.append right), ?_⟩
    intro e
    simp only [labels, List.count_append, hlabels]
    omega

theorem visits_of_count_add [DecidableEq E]
    {u v a b r s vertex : V}
    (combined : LabelledWalk src dst u v)
    (left : LabelledWalk src dst a b) (right : LabelledWalk src dst r s)
    (counts : ∀ e, combined.labels.count e = left.labels.count e + right.labels.count e) :
    combined.Visits vertex ↔ left.Visits vertex ∨ right.Visits vertex := by
  have hmem (e : E) : e ∈ combined.labels ↔ e ∈ left.labels ∨ e ∈ right.labels := by
    simp only [← List.count_pos_iff]
    rw [counts]
    omega
  simp only [visits_iff_endpoint, hmem]
  aesop

theorem cost_of_count_add [Fintype E] [DecidableEq E]
    (cost : V → V → ℝ) (symmetric : ∀ u v, cost u v = cost v u)
    {u v a b r s : V}
    (combined : LabelledWalk src dst u v)
    (left : LabelledWalk src dst a b) (right : LabelledWalk src dst r s)
    (counts : ∀ e, combined.labels.count e = left.labels.count e + right.labels.count e) :
    routeCost cost u combined.interior v =
      routeCost cost a left.interior b + routeCost cost r right.interior s := by
  rw [route_cost_eq_multiplicity_cost cost symmetric combined
      (fun e => left.labels.count e + right.labels.count e) counts,
    route_cost_eq_multiplicity_cost cost symmetric left (fun e => left.labels.count e)
      (fun _ => rfl),
    route_cost_eq_multiplicity_cost cost symmetric right (fun e => right.labels.count e)
      (fun _ => rfl)]
  simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib]

end LabelledWalk

theorem positive_degree_has_selected_incident_edge
    {V E : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) (mult : E → ℕ) (v : V)
    (positive : 0 < degree src dst mult v) :
    ∃ e, 0 < mult e ∧ (src e = v ∨ dst e = v) := by
  classical
  by_contra! hnone
  have hzero : degree src dst mult v = 0 := by
    unfold degree
    apply Finset.sum_eq_zero
    intro e _
    by_cases hp : 0 < mult e
    · obtain ⟨hs, hd⟩ := hnone e hp
      simp [hs, hd]
    · have he : mult e = 0 := Nat.eq_zero_of_not_pos hp
      simp [he]
  omega

/-- An exact labelled Euler-walk certificate discharges the spanning-walk
input to the Held–Karp theorem. Positive degree supplies vertex coverage.
The construction of such a certificate from connectivity and even degree
is a separate remaining graph-theoretic obligation. -/
theorem spanning_walk_of_labelled_euler_certificate
    {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src dst : E → V) (mult : E → ℕ) (root : V)
    (cost : V → V → ℝ) (symmetric : ∀ u v, cost u v = cost v u)
    (positive : ∀ v, 0 < degree src dst mult v)
    (walk : LabelledWalk src dst root root)
    (counts : ∀ e, walk.labels.count e = mult e) :
    ∃ tail : List V, (∀ v, v = root ∨ v ∈ tail) ∧
      routeCost cost root tail root ≤ ∑ e, cost (src e) (dst e) * (mult e : ℝ) := by
  refine ⟨walk.interior, ?_, ?_⟩
  · intro v
    obtain ⟨e, hp, hs | hd⟩ :=
      positive_degree_has_selected_incident_edge src dst mult v (positive v)
    · have hmem : e ∈ walk.labels := List.count_pos_iff.mp (by simpa [counts] using hp)
      have hv := (walk.endpoints_visited hmem).1
      rw [hs] at hv
      simpa [LabelledWalk.Visits, or_self_left] using hv
    · have hmem : e ∈ walk.labels := List.count_pos_iff.mp (by simpa [counts] using hp)
      have hv := (walk.endpoints_visited hmem).2
      rw [hd] at hv
      simpa [LabelledWalk.Visits, or_self_left] using hv
  · exact le_of_eq (walk.route_cost_eq_multiplicity_cost cost symmetric mult counts)

end AIMath.TSP

#print axioms AIMath.TSP.LabelledWalk.route_cost_eq_multiplicity_cost
#print axioms AIMath.TSP.LabelledWalk.splice_cycle
#print axioms AIMath.TSP.LabelledWalk.visits_of_count_add
#print axioms AIMath.TSP.LabelledWalk.cost_of_count_add
#print axioms AIMath.TSP.spanning_walk_of_labelled_euler_certificate
