import RecursiveGluing

/-!
Finite conditional sampling with explicit frontier replacement and edge updates.
A stage witness supplies a local joint law for the actual parent-mask marginal.
The construction derives the next probability law, child marginals and edge
budgets. No independence between histories or frontier masks is assumed.
-/
set_option linter.unusedSectionVars false
namespace TSPFrontierGluing
open scoped BigOperators

structure Law (H : Type*) [Fintype H] where
  weight : H → ℚ
  nonneg : ∀ h, 0 ≤ weight h
  normalized : (∑ h, weight h) = 1

variable {H P M I E : Type*}
variable [Fintype H] [Fintype P] [Fintype M] [Fintype I] [Fintype E]
variable [DecidableEq P] [DecidableEq M] [DecidableEq I] [DecidableEq E]

structure Stage (I E P M : Type*) [DecidableEq I] [DecidableEq E] where
  parent : I
  children : Finset I
  newEdges : Finset E
  childMask : I → P → M → P
  edgeUse : P → M → E → ℕ
  legal : P → M → Prop

/-- The finite local result required of a cycle or K5 node. -/
structure Transfer (stage : Stage I E P M) (input : P → ℚ)
    (Admissible : I → (P → ℚ) → Prop) where
  joint : P → M → ℚ
  nonneg : ∀ p m, 0 ≤ joint p m
  row : ∀ p, (∑ m, joint p m) = input p
  child_admissible : ∀ i ∈ stage.children, Admissible i
    (fun p => ∑ q, ∑ m, if stage.childMask i q m = p then joint q m else 0)
  edge_budget : ∀ e ∈ stage.newEdges,
    (∑ p, ∑ m, joint p m * (stage.edgeUse p m e : ℚ)) ≤ 2 / 3
  edge_bound : ∀ p m, 0 < joint p m →
    ∀ e ∈ stage.newEdges, stage.edgeUse p m e ≤ 2
  support_legal : ∀ p m, 0 < joint p m → stage.legal p m

structure Frame (H I E P : Type*) [Fintype H] where
  law : Law H
  assignment : H → E → ℕ
  masks : H → I → P

def Frame.Valid (frame : Frame H I E P) (active : Finset I)
    (Admissible : I → (P → ℚ) → Prop) : Prop :=
  (∀ i ∈ active, Admissible i (TSPGluing.marginal frame.law.weight (fun h => frame.masks h i))) ∧
  (∀ e, (∑ h, frame.law.weight h * (frame.assignment h e : ℚ)) ≤ 2 / 3) ∧
  (∀ h, 0 < frame.law.weight h → ∀ e, frame.assignment h e ≤ 2)

def nextFrontier (active : Finset I) (stage : Stage I E P M) : Finset I :=
  active.erase stage.parent ∪ stage.children

noncomputable def extend (frame : Frame H I E P) (stage : Stage I E P M)
    (Admissible : I → (P → ℚ) → Prop)
    (transfer : Transfer stage
      (TSPGluing.marginal frame.law.weight (fun h => frame.masks h stage.parent)) Admissible)
    (default : M) : Frame (H × M) I E P where
  law := {
    weight := fun h => TSPGluing.extension frame.law.weight
      (fun h => frame.masks h stage.parent) transfer.joint default h.1 h.2
    nonneg := fun h => TSPGluing.extension_nonneg _ _ _ _
      frame.law.nonneg transfer.nonneg h.1 h.2
    normalized := by
      rw [Fintype.sum_prod_type,
        TSPGluing.total_mass_preserved _ _ _ _ transfer.row, frame.law.normalized]
  }
  assignment := fun h e =>
    if e ∈ stage.newEdges then stage.edgeUse (frame.masks h.1 stage.parent) h.2 e
    else frame.assignment h.1 e
  masks := fun h i =>
    if i ∈ stage.children then stage.childMask i (frame.masks h.1 stage.parent) h.2
    else frame.masks h.1 i

section Replacement
variable (frame : Frame H I E P) (stage : Stage I E P M)
variable (Admissible : I → (P → ℚ) → Prop)
variable (transfer : Transfer stage
  (TSPGluing.marginal frame.law.weight (fun h => frame.masks h stage.parent)) Admissible)
variable (default : M)

theorem old_observable_preserved (g : H → ℚ) :
    (∑ h, (extend frame stage Admissible transfer default).law.weight h * g h.1) =
      ∑ h, frame.law.weight h * g h := by
  rw [Fintype.sum_prod_type]
  exact TSPGluing.old_expectation_preserved _ _ _ _ transfer.row g

theorem local_observable_realized (g : P → M → ℚ) :
    (∑ h, (extend frame stage Admissible transfer default).law.weight h *
      g (frame.masks h.1 stage.parent) h.2) =
      ∑ p, ∑ m, transfer.joint p m * g p m := by
  rw [Fintype.sum_prod_type]
  exact TSPGluing.new_expectation_realized _ _ _ _ transfer.nonneg transfer.row g

theorem child_marginal_realized (i : I) (hi : i ∈ stage.children) (p : P) :
    TSPGluing.marginal (extend frame stage Admissible transfer default).law.weight
      (fun h => (extend frame stage Admissible transfer default).masks h i) p =
      ∑ q, ∑ m, if stage.childMask i q m = p then transfer.joint q m else 0 := by
  have h := local_observable_realized frame stage Admissible transfer default
    (fun q m => if stage.childMask i q m = p then 1 else 0)
  simpa [TSPGluing.marginal, extend, hi, mul_ite] using h

theorem retained_marginal_preserved (i : I) (hi : i ∉ stage.children) (p : P) :
    TSPGluing.marginal (extend frame stage Admissible transfer default).law.weight
      (fun h => (extend frame stage Admissible transfer default).masks h i) p =
      TSPGluing.marginal frame.law.weight (fun h => frame.masks h i) p := by
  have h := old_observable_preserved frame stage Admissible transfer default
    (fun h => if frame.masks h i = p then 1 else 0)
  simpa [TSPGluing.marginal, extend, hi, mul_ite] using h

theorem old_edge_expectation_preserved (e : E) (he : e ∉ stage.newEdges) :
    (∑ h, (extend frame stage Admissible transfer default).law.weight h *
      ((extend frame stage Admissible transfer default).assignment h e : ℚ)) =
      ∑ h, frame.law.weight h * (frame.assignment h e : ℚ) := by
  have h := old_observable_preserved frame stage Admissible transfer default
    (fun h => (frame.assignment h e : ℚ))
  simpa [extend, he] using h

theorem new_edge_expectation_realized (e : E) (he : e ∈ stage.newEdges) :
    (∑ h, (extend frame stage Admissible transfer default).law.weight h *
      ((extend frame stage Admissible transfer default).assignment h e : ℚ)) =
      ∑ p, ∑ m, transfer.joint p m * (stage.edgeUse p m e : ℚ) := by
  have h := local_observable_realized frame stage Admissible transfer default
    (fun p m => (stage.edgeUse p m e : ℚ))
  simpa [extend, he] using h

theorem positive_extension (h : H × M)
    (hp : 0 < (extend frame stage Admissible transfer default).law.weight h) :
    0 < frame.law.weight h.1 ∧
      0 < transfer.joint (frame.masks h.1 stage.parent) h.2 ∧
      stage.legal (frame.masks h.1 stage.parent) h.2 := by
  obtain ⟨hold, hnew⟩ := TSPGluing.positive_extension_support _ _ _ _
    frame.law.nonneg transfer.nonneg h.1 h.2 hp
  exact ⟨hold, hnew, transfer.support_legal _ _ hnew⟩

theorem valid_extension {active : Finset I} (hvalid : frame.Valid active Admissible) :
    (extend frame stage Admissible transfer default).Valid (nextFrontier active stage) Admissible := by
  rcases hvalid with ⟨hfrontier, hbudget, hbound⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_cases hchild : i ∈ stage.children
    · have heq :
        TSPGluing.marginal (extend frame stage Admissible transfer default).law.weight
          (fun h => (extend frame stage Admissible transfer default).masks h i) =
          (fun p => ∑ q, ∑ m, if stage.childMask i q m = p then transfer.joint q m else 0) := by
        funext p
        exact child_marginal_realized frame stage Admissible transfer default i hchild p
      rw [heq]
      exact transfer.child_admissible i hchild
    · have hiold : i ∈ active := by
        rcases Finset.mem_union.mp hi with hi | hi
        · exact (Finset.mem_erase.mp hi).2
        · exact False.elim (hchild hi)
      have heq :
        TSPGluing.marginal (extend frame stage Admissible transfer default).law.weight
          (fun h => (extend frame stage Admissible transfer default).masks h i) =
          TSPGluing.marginal frame.law.weight (fun h => frame.masks h i) := by
        funext p
        exact retained_marginal_preserved frame stage Admissible transfer default i hchild p
      rw [heq]
      exact hfrontier i hiold
  · intro e
    by_cases he : e ∈ stage.newEdges
    · rw [new_edge_expectation_realized frame stage Admissible transfer default e he]
      exact transfer.edge_budget e he
    · rw [old_edge_expectation_preserved frame stage Admissible transfer default e he]
      exact hbudget e
  · intro h hp e
    obtain ⟨hold, hnew, _⟩ := positive_extension frame stage Admissible transfer default h hp
    change (if e ∈ stage.newEdges then stage.edgeUse (frame.masks h.1 stage.parent) h.2 e
      else frame.assignment h.1 e) ≤ 2
    split_ifs with he
    · exact transfer.edge_bound _ _ hnew e he
    · exact hbound h.1 hold e

end Replacement

section FiniteSequence
universe u
variable {Root I E P M : Type u}
variable [Fintype Root] [Fintype I] [Fintype E] [Fintype P] [Fintype M]
variable [DecidableEq I] [DecidableEq E] [DecidableEq P] [DecidableEq M]

abbrev Hist (Root M : Type u) (n : ℕ) :=
  TSPRecursiveGluing.History Root (fun _ => M) n

/-- Reachability records the concrete conditional extensions used in a run. -/
inductive Reachable (initial : Frame Root I E P) (stages : ℕ → Stage I E P M)
    (Admissible : I → (P → ℚ) → Prop) (default : M) :
    (n : ℕ) → Frame (Hist Root M n) I E P → Prop where
  | initial : Reachable initial stages Admissible default 0 initial
  | next {n : ℕ} {frame : Frame (Hist Root M n) I E P}
      (before : Reachable initial stages Admissible default n frame)
      (transfer : Transfer (stages n)
        (TSPGluing.marginal frame.law.weight (fun h => frame.masks h (stages n).parent)) Admissible) :
      Reachable initial stages Admissible default (n + 1)
        (extend frame (stages n) Admissible transfer default)

/-- A supportwise invariant can depend on the complete current edge
    assignment and frontier masks through the frame argument. -/
theorem reachable_support_invariant
    (initial : Frame Root I E P) (stages : ℕ → Stage I E P M)
    (Admissible : I → (P → ℚ) → Prop) (default : M)
    (Good : (n : ℕ) → Frame (Hist Root M n) I E P → Hist Root M n → Prop)
    (hbase : ∀ h, 0 < initial.law.weight h → Good 0 initial h)
    (hstep : ∀ n (frame : Frame (Hist Root M n) I E P)
      (transfer : Transfer (stages n)
        (TSPGluing.marginal frame.law.weight (fun h => frame.masks h (stages n).parent)) Admissible)
      (h : Hist Root M n) (m : M),
      0 < frame.law.weight h → (stages n).legal (frame.masks h (stages n).parent) m →
      Good n frame h →
      Good (n + 1) (extend frame (stages n) Admissible transfer default) (h, m))
    {n : ℕ} {frame : Frame (Hist Root M n) I E P}
    (run : Reachable initial stages Admissible default n frame) :
    ∀ h, 0 < frame.law.weight h → Good n frame h := by
  induction run with
  | initial => exact hbase
  | @next n frame before transfer ih =>
    intro h hp
    obtain ⟨hold, _, hlegal⟩ := positive_extension frame (stages n) Admissible transfer default h hp
    exact hstep n frame transfer h.1 h.2 hold hlegal (ih h.1 hold)

/-- Per-node witness existence constructs normalized laws through any finite
    stage sequence. Only stages below the requested horizon require witnesses.
    Frontier admissibility and every edge budget are derived at each extension. -/
theorem exists_finite_run (initial : Frame Root I E P)
    (stages : ℕ → Stage I E P M) (Admissible : I → (P → ℚ) → Prop) (default : M)
    (active : ℕ → Finset I) (N : ℕ)
    (hactive : ∀ n, n < N → active (n + 1) = nextFrontier (active n) (stages n))
    (hinitial : initial.Valid (active 0) Admissible)
    (hparent : ∀ n, n < N → (stages n).parent ∈ active n)
    (witnesses : ∀ n, n < N → ∀ input : P → ℚ, Admissible (stages n).parent input →
      Nonempty (Transfer (stages n) input Admissible)) :
    ∃ frame : Frame (Hist Root M N) I E P,
      Reachable initial stages Admissible default N frame ∧
      frame.Valid (active N) Admissible := by
  induction N with
  | zero => exact ⟨initial, Reachable.initial, hinitial⟩
  | succ N ih =>
    obtain ⟨frame, hreach, hvalid⟩ := ih
      (fun n hn => hactive n (by omega))
      (fun n hn => hparent n (by omega))
      (fun n hn => witnesses n (by omega))
    have hinput := hvalid.1 (stages N).parent (hparent N (by omega))
    obtain ⟨transfer⟩ := witnesses N (by omega) _ hinput
    refine ⟨extend frame (stages N) Admissible transfer default,
      Reachable.next hreach transfer, ?_⟩
    rw [hactive N (by omega)]
    exact valid_extension frame (stages N) Admissible transfer default hvalid

end FiniteSequence
end TSPFrontierGluing

#print axioms TSPFrontierGluing.valid_extension
#print axioms TSPFrontierGluing.positive_extension
#print axioms TSPFrontierGluing.reachable_support_invariant
#print axioms TSPFrontierGluing.exists_finite_run
