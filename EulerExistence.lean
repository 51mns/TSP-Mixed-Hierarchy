import EulerWalk
import Mathlib.Data.Nat.Find
import SelectedConnectivity

namespace AIMath.TSP

open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem degree_add (src dst : E → V) (left right : E → ℕ) (v : V) :
    degree src dst (fun e => left e + right e) v =
      degree src dst left v + degree src dst right v := by
  unfold degree
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : src e = v <;> by_cases hd : dst e = v <;>
    simp [hs, hd, Nat.add_left_comm, Nat.add_comm]

theorem degree_single (src dst : E → V) (edge : E) (v : V) :
    degree src dst (fun e => if e = edge then 1 else 0) v =
      (if src edge = v then 1 else 0) + (if dst edge = v then 1 else 0) := by
  classical
  unfold degree
  rw [Finset.sum_add_distrib]
  have hs (f : E → V) :
      (∑ e, if f e = v then (if e = edge then (1 : ℕ) else 0) else 0) =
        if f edge = v then 1 else 0 := by
    calc
      _ = ∑ e, if e = edge then (if f e = v then 1 else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e = edge <;> by_cases hv : f e = v <;> simp [he, hv]
      _ = _ := by simp
  rw [hs src, hs dst]

namespace LabelledWalk

theorem degree_count_parity {src dst : E → V} {start finish : V}
    (walk : LabelledWalk src dst start finish) (v : V) :
    degree src dst (fun e => walk.labels.count e) v % 2 =
      ((if start = v then 1 else 0) + (if finish = v then 1 else 0)) % 2 := by
  induction walk with
  | forward e =>
    have hfun : (fun f => ([e] : List E).count f) =
        (fun f => if f = e then 1 else 0) := by
      funext f
      by_cases h : f = e
      · subst f
        simp
      · have hrev : e ≠ f := Ne.symm h
        simp only [List.count_cons, List.count_nil, beq_iff_eq, Nat.zero_add,
          h, hrev, ite_false]
    simpa only [labels, hfun] using congrArg (fun n => n % 2) (degree_single src dst e v)
  | backward e =>
    have hfun : (fun f => ([e] : List E).count f) =
        (fun f => if f = e then 1 else 0) := by
      funext f
      by_cases h : f = e
      · subst f
        simp
      · have hrev : e ≠ f := Ne.symm h
        simp only [List.count_cons, List.count_nil, beq_iff_eq, Nat.zero_add,
          h, hrev, ite_false]
    simp only [labels, hfun, degree_single]
    omega
  | @append start middle finish left right ihleft ihright =>
    simp only [labels, List.count_append, degree_add]
    by_cases hs : start = v <;> by_cases hm : middle = v <;>
      by_cases hf : finish = v <;> simp [hs, hm, hf] at ihleft ihright ⊢ <;> omega

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem labels_nonempty {src dst : E → V} {u v : V} (walk : LabelledWalk src dst u v) :
    walk.labels ≠ [] := by
  induction walk with
  | forward e => simp [labels]
  | backward e => simp [labels]
  | append left right ihleft ihright => simp [labels, ihleft]

theorem sum_count_nat (labelList : List E) :
    (∑ e, labelList.count e) = labelList.length := by
  induction labelList with
  | nil => simp
  | cons edge rest ih =>
    simp only [List.count_cons, Finset.sum_add_distrib]
    rw [ih]
    simp

omit [DecidableEq V] in
theorem length_le_budget {src dst : E → V} {u v : V}
    (walk : LabelledWalk src dst u v) (mult : E → ℕ)
    (bounded : ∀ e, walk.labels.count e ≤ mult e) :
    walk.labels.length ≤ ∑ e, mult e := by
  rw [← sum_count_nat]
  exact Finset.sum_le_sum (fun e _ => bounded e)

end LabelledWalk

omit [DecidableEq E] in
theorem residual_degree_add (src dst : E → V) (mult used : E → ℕ)
    (bounded : ∀ e, used e ≤ mult e) (v : V) :
    degree src dst used v + degree src dst (fun e => mult e - used e) v =
      degree src dst mult v := by
  rw [← degree_add]
  congr 1
  funext e
  exact Nat.add_sub_of_le (bounded e)

theorem residual_even_of_closed_walk (src dst : E → V) (mult : E → ℕ)
    (even : ∀ v, degree src dst mult v % 2 = 0)
    {root : V} (walk : LabelledWalk src dst root root)
    (bounded : ∀ e, walk.labels.count e ≤ mult e) :
    ∀ v, degree src dst (fun e => mult e - walk.labels.count e) v % 2 = 0 := by
  intro v
  have hdegree := residual_degree_add src dst mult (fun e => walk.labels.count e) bounded v
  have hwalk := walk.degree_count_parity v
  by_cases hv : root = v <;> simp [hv] at hwalk <;> have := even v <;> omega

omit [Fintype E] in
theorem count_singleton_le (edge : E) (mult : E → ℕ) (positive : 0 < mult edge) :
    ∀ e, ([edge] : List E).count e ≤ mult e := by
  intro e
  by_cases he : e = edge
  · subst e
    simpa using positive
  · have hrev : edge ≠ e := Ne.symm he
    simp only [List.count_cons, List.count_nil, beq_iff_eq, hrev, ite_false,
      Nat.add_zero]
    exact Nat.zero_le _

theorem exists_bounded_walk_from_positive_degree (src dst : E → V)
    (mult : E → ℕ) (root : V) (positive : 0 < degree src dst mult root) :
    ∃ finish, ∃ walk : LabelledWalk src dst root finish,
      ∀ e, walk.labels.count e ≤ mult e := by
  obtain ⟨e, hp, hs | hd⟩ :=
    positive_degree_has_selected_incident_edge src dst mult root positive
  · subst root
    exact ⟨dst e, .forward e, count_singleton_le e mult hp⟩
  · subst root
    exact ⟨src e, .backward e, count_singleton_le e mult hp⟩

theorem extend_bounded_walk (src dst : E → V) (mult : E → ℕ)
    {root finish : V} (walk : LabelledWalk src dst root finish)
    (bounded : ∀ e, walk.labels.count e ≤ mult e)
    (positive : 0 < degree src dst (fun e => mult e - walk.labels.count e) finish) :
    ∃ next, ∃ extended : LabelledWalk src dst root next,
      (∀ e, extended.labels.count e ≤ mult e) ∧
      extended.labels.length = walk.labels.length + 1 := by
  obtain ⟨edge, hp, hs | hd⟩ := positive_degree_has_selected_incident_edge
    src dst (fun e => mult e - walk.labels.count e) finish positive
  · subst finish
    refine ⟨dst edge, walk.append (.forward edge), ?_, ?_⟩
    · intro e
      simp only [LabelledWalk.labels, List.count_append]
      by_cases he : e = edge
      · subst e
        simp only [List.count_cons_self, List.count_nil]
        omega
      · have hrev : edge ≠ e := Ne.symm he
        simpa only [List.count_cons, List.count_nil, beq_iff_eq, hrev, ite_false,
          Nat.add_zero] using bounded e
    · simp [LabelledWalk.labels]
  · subst finish
    refine ⟨src edge, walk.append (.backward edge), ?_, ?_⟩
    · intro e
      simp only [LabelledWalk.labels, List.count_append]
      by_cases he : e = edge
      · subst e
        simp only [List.count_cons_self, List.count_nil]
        omega
      · have hrev : edge ≠ e := Ne.symm he
        simpa only [List.count_cons, List.count_nil, beq_iff_eq, hrev, ite_false,
          Nat.add_zero] using bounded e
    · simp [LabelledWalk.labels]

theorem exists_maximal_bounded_walk (src dst : E → V) (mult : E → ℕ)
    (root : V) (positive : 0 < degree src dst mult root) :
    ∃ finish, ∃ walk : LabelledWalk src dst root finish,
      (∀ e, walk.labels.count e ≤ mult e) ∧
      ∀ next (other : LabelledWalk src dst root next),
        (∀ e, other.labels.count e ≤ mult e) → other.labels.length ≤ walk.labels.length := by
  classical
  let P (n : ℕ) := ∃ finish, ∃ walk : LabelledWalk src dst root finish,
    (∀ e, walk.labels.count e ≤ mult e) ∧ walk.labels.length = n
  obtain ⟨finish₀, initial, hinitial⟩ :=
    exists_bounded_walk_from_positive_degree src dst mult root positive
  have hP : P initial.labels.length := ⟨finish₀, initial, hinitial, rfl⟩
  have hspec := Nat.findGreatest_spec
    (initial.length_le_budget mult hinitial) hP
  obtain ⟨finish, walk, hbound, hlength⟩ := hspec
  refine ⟨finish, walk, hbound, ?_⟩
  intro next other hother
  rw [hlength]
  exact Nat.le_findGreatest (other.length_le_budget mult hother)
    (show P other.labels.length from ⟨next, other, hother, rfl⟩)

/-- A finite even multigraph with a positive degree at `root` contains a
nonempty closed labelled walk within the prescribed multiplicities. -/
theorem exists_bounded_closed_walk (src dst : E → V) (mult : E → ℕ)
    (even : ∀ v, degree src dst mult v % 2 = 0)
    (root : V) (positive : 0 < degree src dst mult root) :
    ∃ walk : LabelledWalk src dst root root,
      ∀ e, walk.labels.count e ≤ mult e := by
  obtain ⟨finish, walk, bounded, maximal⟩ :=
    exists_maximal_bounded_walk src dst mult root positive
  have hclosed : finish = root := by
    by_contra hneq
    have hparity := walk.degree_count_parity finish
    have hroot : root ≠ finish := Ne.symm hneq
    simp only [hroot, ite_false, ite_true, zero_add, Nat.one_mod] at hparity
    have hdegree := residual_degree_add src dst mult (fun e => walk.labels.count e)
      bounded finish
    have heven := even finish
    have hpositive : 0 < degree src dst (fun e => mult e - walk.labels.count e) finish := by
      omega
    obtain ⟨next, extended, hbound, hlength⟩ :=
      extend_bounded_walk src dst mult walk bounded hpositive
    have hmax := maximal next extended hbound
    omega
  subst finish
  exact ⟨walk, bounded⟩

theorem exists_maximal_bounded_closed_walk (src dst : E → V) (mult : E → ℕ)
    (even : ∀ v, degree src dst mult v % 2 = 0)
    (root : V) (positive : 0 < degree src dst mult root) :
    ∃ walk : LabelledWalk src dst root root,
      (∀ e, walk.labels.count e ≤ mult e) ∧
      ∀ other : LabelledWalk src dst root root,
        (∀ e, other.labels.count e ≤ mult e) → other.labels.length ≤ walk.labels.length := by
  classical
  let P (n : ℕ) := ∃ walk : LabelledWalk src dst root root,
    (∀ e, walk.labels.count e ≤ mult e) ∧ walk.labels.length = n
  obtain ⟨initial, hinitial⟩ := exists_bounded_closed_walk src dst mult even root positive
  have hP : P initial.labels.length := ⟨initial, hinitial, rfl⟩
  have hspec := Nat.findGreatest_spec
    (initial.length_le_budget mult hinitial) hP
  obtain ⟨walk, hbound, hlength⟩ := hspec
  refine ⟨walk, hbound, ?_⟩
  intro other hother
  rw [hlength]
  exact Nat.le_findGreatest (other.length_le_budget mult hother)
    (show P other.labels.length from ⟨other, hother, rfl⟩)

omit [DecidableEq E] in
theorem incident_multiplicity_le_degree (src dst : E → V) (mult : E → ℕ)
    (edge : E) (v : V) (incident : src edge = v ∨ dst edge = v) :
    mult edge ≤ degree src dst mult v := by
  unfold degree
  have hterm : mult edge ≤
      (if src edge = v then mult edge else 0) +
      (if dst edge = v then mult edge else 0) := by
    rcases incident with hs | hd
    · simp only [hs, ite_true]
      omega
    · simp only [hd, ite_true]
      omega
  exact hterm.trans (Finset.single_le_sum
    (f := fun e => (if src e = v then mult e else 0) +
      (if dst e = v then mult e else 0))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ edge))

theorem maximal_closed_walk_residual_zero_at_visits (src dst : E → V)
    (mult : E → ℕ) (even : ∀ v, degree src dst mult v % 2 = 0)
    {root : V} (walk : LabelledWalk src dst root root)
    (bounded : ∀ e, walk.labels.count e ≤ mult e)
    (maximal : ∀ other : LabelledWalk src dst root root,
      (∀ e, other.labels.count e ≤ mult e) → other.labels.length ≤ walk.labels.length) :
    ∀ v, walk.Visits v → degree src dst (fun e => mult e - walk.labels.count e) v = 0 := by
  intro v hv
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨cycle, hcycle⟩ := exists_bounded_closed_walk src dst
    (fun e => mult e - walk.labels.count e)
    (residual_even_of_closed_walk src dst mult even walk bounded) v hp
  obtain ⟨combined, hcounts⟩ := walk.splice_cycle cycle hv
  have hcombined : ∀ e, combined.labels.count e ≤ mult e := by
    intro e
    rw [hcounts]
    have hc := hcycle e
    have hb := bounded e
    omega
  have hlength : combined.labels.length = walk.labels.length + cycle.labels.length := by
    rw [← LabelledWalk.sum_count_nat combined.labels]
    simp_rw [hcounts]
    rw [Finset.sum_add_distrib, LabelledWalk.sum_count_nat, LabelledWalk.sum_count_nat]
  have hcyclepos : 0 < cycle.labels.length := List.length_pos_iff.mpr cycle.labels_nonempty
  have hmax := maximal combined hcombined
  omega

/-- Every finite connected undirected labelled multigraph of even degree,
with positive root degree, has an exact Euler traversal. Edge IDs may share
endpoints, and an edge may have arbitrary natural multiplicity. -/
theorem exists_labelled_euler_walk (src dst : E → V) (mult : E → ℕ)
    (even : ∀ v, degree src dst mult v % 2 = 0)
    (root : V) (positive : 0 < degree src dst mult root)
    (connected : ∀ v, Relation.ReflTransGen (selectedEdge src dst mult) root v) :
    ∃ walk : LabelledWalk src dst root root,
      ∀ e, walk.labels.count e = mult e := by
  obtain ⟨walk, bounded, maximal⟩ :=
    exists_maximal_bounded_closed_walk src dst mult even root positive
  have hzero := maximal_closed_walk_residual_zero_at_visits src dst mult even walk bounded maximal
  have hall : ∀ v, walk.Visits v := by
    intro v
    have path := connected v
    induction path with
    | refl => exact Or.inl rfl
    | @tail u v path hedge ih =>
      obtain ⟨e, he, ⟨hs, hd⟩ | ⟨hd, hs⟩⟩ := hedge
      · have hres := incident_multiplicity_le_degree src dst
          (fun e => mult e - walk.labels.count e) e u (Or.inl hs)
        rw [hzero u ih] at hres
        dsimp only at hres
        have hused : 0 < walk.labels.count e := by omega
        have hvisited := (walk.endpoints_visited (List.count_pos_iff.mp hused)).2
        rwa [hd] at hvisited
      · have hres := incident_multiplicity_le_degree src dst
          (fun e => mult e - walk.labels.count e) e u (Or.inr hd)
        rw [hzero u ih] at hres
        dsimp only at hres
        have hused : 0 < walk.labels.count e := by omega
        have hvisited := (walk.endpoints_visited (List.count_pos_iff.mp hused)).1
        rwa [hs] at hvisited
  refine ⟨walk, ?_⟩
  intro e
  have hres := incident_multiplicity_le_degree src dst
    (fun e => mult e - walk.labels.count e) e (src e) (Or.inl rfl)
  rw [hzero (src e) (hall (src e))] at hres
  dsimp only at hres
  have hb := bounded e
  omega

/-- Connectivity and positive even degrees now supply the spanning-walk
interface required by `tour_four_thirds_of_heldKarp`. -/
theorem spanning_walk_of_connected_even (src dst : E → V) (mult : E → ℕ)
    (root : V) (cost : V → V → ℝ)
    (symmetric : ∀ u v, cost u v = cost v u)
    (positive : ∀ v, 0 < degree src dst mult v)
    (even : ∀ v, degree src dst mult v % 2 = 0)
    (connected : ∀ v, Relation.ReflTransGen (selectedEdge src dst mult) root v) :
    ∃ tail : List V, (∀ v, v = root ∨ v ∈ tail) ∧
      TSPCostBridge.routeCost cost root tail root ≤
        ∑ e, cost (src e) (dst e) * (mult e : ℝ) := by
  obtain ⟨walk, hcounts⟩ := exists_labelled_euler_walk src dst mult even root
    (positive root) connected
  exact spanning_walk_of_labelled_euler_certificate src dst mult root cost symmetric
    positive walk hcounts

end AIMath.TSP

#print axioms AIMath.TSP.LabelledWalk.degree_count_parity
#print axioms AIMath.TSP.residual_even_of_closed_walk
#print axioms AIMath.TSP.exists_bounded_closed_walk
#print axioms AIMath.TSP.exists_labelled_euler_walk
#print axioms AIMath.TSP.spanning_walk_of_connected_even
