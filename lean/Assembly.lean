import Recurrence

/-!
Gluing locally attaining choices. The parent sees two uses and zero uses as
the same parity bit. Boundary edge costs stay with the ancestor that owns
them. Selected connectivity holds internally at every quotient.
-/
namespace AIMath.TSP.Bellman
open scoped BigOperators
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
variable (src dst : E → V) (r : V)

structure Region (S : Finset V) (m : E → ℕ) : Prop where
  bounded : ∀ e, m e ≤ 2
  even : ∀ v ∈ S, degree src dst m v % 2 = 0
  connected : ∀ T, T ⊆ S → RootedCritical src dst r T → 2 ≤ T.card →
    QuotientConnected src dst r m T

/-- External values, not just their parities, are preserved. -/
def Fills (S : Finset V) (old z : E → ℕ) (w : E → ℝ) (price : ℝ) : Prop :=
  (∀ e, e ∉ inner src dst S → z e = old e) ∧ Region src dst r S z ∧
    charge w z (inner src dst S) = price

omit [DecidableEq E] [Fintype V] in
theorem parity_of_state_eq {S : Finset V} {a b : E → ℕ}
    (h : state src dst S a = state src dst S b) {e : E} (he : e ∈ cutEdges src dst S) :
    a e % 2 = b e % 2 := by
  have heq : e ∈ state src dst S a ↔ e ∈ state src dst S b := by rw [h]
  simp [state, he] at heq
  omega

omit [DecidableEq E] [Fintype V] in
theorem boundary_parity_congr {S : Finset V} {a b : E → ℕ}
    (h : ∀ e ∈ cutEdges src dst S, a e % 2 = b e % 2) :
    boundaryDegree src dst a S % 2 = boundaryDegree src dst b S % 2 := by
  unfold boundaryDegree
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := b)]
  exact congrArg (· % 2) (Finset.sum_congr rfl h)

omit [DecidableEq E] [Fintype V] in
theorem not_inner_of_cut {S : Finset V} {e : E} (he : e ∈ cutEdges src dst S) :
    e ∉ inner src dst S := by
  rw [mem_inner]
  rintro ⟨hx, hy⟩
  rcases (Finset.mem_filter.mp he).2 with h | h
  · exact h.2 hy
  · exact h.2 hx

theorem glue (loopless : ∀ e, src e ≠ dst e) (tight : ∀ v, Tight src dst {v})
    {S : Finset V} (hs : RootedCritical src dst r S) (size : 2 ≤ S.card)
    (old y : E → ℕ) (hOld : ∀ e, old e ≤ 2) (hy : ∀ e, y e ≤ 2)
    (same : state src dst S y = state src dst S old)
    (connected : QuotientConnected src dst r y S) (w : E → ℝ) (F : Table V E)
    (pieces : ∀ C ∈ childSet src dst r S, ∃ z, Fills src dst r C y z w
      (F C (state src dst C y))) :
    ∃ z, Fills src dst r S old z w (score src dst r w F S y) := by
  classical
  let K := childSet src dst r S
  let piece (C : Finset V) := if hc : C ∈ K then (pieces C hc).choose else y
  have hp (C : Finset V) (hc : C ∈ K) :
      Fills src dst r C y (piece C) w (F C (state src dst C y)) := by
    simp only [piece, dif_pos hc]
    exact (pieces C hc).choose_spec
  let buried (e : E) := ∃ C ∈ K, e ∈ inner src dst C
  let z (e : E) := if h : buried e then piece h.choose e
    else if e ∈ inner src dst S then y e else old e
  have outside (e : E) (he : e ∉ inner src dst S) : z e = old e := by
    have hn : ¬ buried e := by
      rintro ⟨C, hc, hi⟩
      exact he (inner_mono src dst ((mem_childSet src dst r).mp hc).2.1.1 hi)
    simp only [z, dif_neg hn, if_neg he]
  have owned (e : E) (he : Interchild src dst r S e) : z e = y e := by
    have hn : ¬ buried e := by
      rintro ⟨C, hc, hi⟩
      exact child_inner_not_owned src dst r ((mem_childSet src dst r).mp hc) hi he
    have hin := (mem_inner src dst).mpr (interchild_in_cluster src dst r he)
    simp only [z, dif_neg hn, if_pos hin]
  have within (C : Finset V) (hc : C ∈ K) (e : E) (he : e ∈ inner src dst C) :
      z e = piece C e := by
    have h : buried e := ⟨C, hc, he⟩
    have eq : h.choose = C := criticalChildren_eq_of_intersect src dst r
      ((mem_childSet src dst r).mp h.choose_spec.1) ((mem_childSet src dst r).mp hc)
      ((mem_inner src dst).mp h.choose_spec.2).1 ((mem_inner src dst).mp he).1
    simp only [z, dif_pos h, eq]
  have across (C : Finset V) (hc : C ∈ K) (e : E) (he : e ∈ cutEdges src dst C) :
      z e % 2 = piece C e % 2 := by
    rw [(hp C hc).1 e (not_inner_of_cut src dst he)]
    have hc' := (mem_childSet src dst r).mp hc
    rcases child_cut_from_parent_or_interchild src dst r tight hs size ⟨C, hc'⟩ he with h | h
    · rw [outside e (not_inner_of_cut src dst h)]
      exact parity_of_state_eq src dst same.symm h
    · rw [owned e h]
  refine ⟨z, outside, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e
    unfold z
    split_ifs with h hin
    · exact (hp _ h.choose_spec.1).2.1.bounded e
    · exact hy e
    · exact hOld e
  · intro v hv
    obtain ⟨C, ⟨hc, hvC⟩, _⟩ := criticalChild_partition src dst r tight hs size hv
    have hcK : C ∈ K := (mem_childSet src dst r).mpr hc
    rw [← singleton_boundary_degree src dst z loopless v]
    refine (boundary_parity_congr src dst (b := piece C) ?_).trans ?_
    · intro e he
      by_cases hin : e ∈ inner src dst C
      · rw [within C hcK e hin]
      · apply across C hcK
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (Finset.mem_filter.mp he).2 with h | h
        · have hx : src e ∈ C := (Finset.mem_singleton.mp h.1).symm ▸ hvC
          exact Or.inl ⟨hx, fun hy' => hin ((mem_inner src dst).mpr ⟨hx, hy'⟩)⟩
        · have hy' : dst e ∈ C := (Finset.mem_singleton.mp h.1).symm ▸ hvC
          exact Or.inr ⟨hy', fun hx => hin ((mem_inner src dst).mpr ⟨hx, hy'⟩)⟩
    · rw [singleton_boundary_degree src dst (piece C) loopless v]
      exact (hp C hcK).2.1.even v hvC
  · intro T ht hT sizeT
    by_cases eq : T = S
    · subst T
      exact quotientConnected_congr src dst r owned connected
    · obtain ⟨v, hv⟩ := tight_nonempty src dst hT.2.1
      obtain ⟨C, ⟨hc, hvC⟩, _⟩ := criticalChild_partition src dst r tight hs size (ht hv)
      have hcK : C ∈ K := (mem_childSet src dst r).mpr hc
      have sub := rootedCritical_subset_child src dst r hT
        (Finset.ssubset_iff_subset_ne.mpr ⟨ht, eq⟩) hc hv hvC
      refine quotientConnected_congr src dst r ?_ ((hp C hcK).2.1.connected T sub hT sizeT)
      intro e he
      exact within C hcK e (inner_mono src dst sub
        ((mem_inner src dst).mpr (interchild_in_cluster src dst r he)))
  · rw [split_charge src dst r tight hs size, score]
    apply congrArg₂ (· + ·)
    · exact Finset.sum_congr rfl (fun e he => by rw [owned e ((mem_ownedEdges src dst r).mp he)])
    · apply Finset.sum_congr rfl
      intro C hc
      rw [← (hp C hc).2.2]
      exact Finset.sum_congr rfl (fun e he => by rw [within C hc e he])

end AIMath.TSP.Bellman
#print axioms AIMath.TSP.Bellman.glue
