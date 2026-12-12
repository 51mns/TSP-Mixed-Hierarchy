import Locality

/-!
The path represented by a doubled-cycle quotient.  The graph connectivity
test is equivalent to positivity of each internal link.  Costs decompose
by original edge ID, and each child sees just its two adjacent parity pairs.
-/
namespace AIMath.TSP.DoubledCycleQuotient
open Bellman
open scoped BigOperators
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
variable {src dst : E → V} {r : V} {S : Finset V} {k : ℕ}
variable (q : DoubledCycleQuotient src dst r S (k + 1))
noncomputable section

theorem edge_at_split (m : E → ℕ) (j : Fin (k + 1))
    {A B : GraphChild src dst r S} (adj : graphChildAdj src dst r m A B)
    (a : (q.pathChildren.symm A).val < j.val) (b : j.val ≤ (q.pathChildren.symm B).val) :
    ∃ e ∈ q.pathLink j, 0 < m e := by
  obtain ⟨ne, e, pos, joins⟩ := adj
  have cuts : e ∈ cutEdges src dst A.val ∧ e ∈ cutEdges src dst B.val := by
    have sep {v} (ha : v ∈ A.val) (hb : v ∈ B.val) : False :=
      ne (GraphChild.eq_of_common_vertex src dst r ha hb)
    simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, crossesBoundary]
    rcases joins with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨Or.inl ⟨ha, fun h => sep h hb⟩, Or.inr ⟨hb, sep ha⟩⟩
    · exact ⟨Or.inr ⟨ha, fun h => sep h hb⟩, Or.inl ⟨hb, sep ha⟩⟩
  have incident (C : GraphChild src dst r S) (h : e ∈ cutEdges src dst C.val) :
      ∃ i : Fin (k + 1), e ∈ q.pathLink i ∧
        (q.pathChildren.symm C).val ≤ i.val ∧ i.val ≤ (q.pathChildren.symm C).val + 1 := by
    let t := q.pathChildren.symm C
    have eq : q.pathBlock t.succ = C.val :=
      congrArg Subtype.val (q.pathChildren.apply_symm_apply C)
    rw [← eq, q.child_boundary_eq_links, Finset.mem_union] at h
    rcases h with h | h
    · exact ⟨t.castSucc, h, le_rfl, Nat.le_succ _⟩
    · exact ⟨t.succ, h, Nat.le_succ _, le_rfl⟩
  obtain ⟨i, hi, _, upper⟩ := incident A cuts.1
  obtain ⟨l, hl, lower, _⟩ := incident B cuts.2
  have unique := q.pathLink_unique hi hl
  subst l
  have equal : i = j := Fin.ext (by omega)
  exact ⟨e, equal ▸ hi, pos⟩

theorem connected_iff_links (m : E → ℕ) :
    QuotientConnected src dst r m S ↔
      ∀ j : Fin (k + 1), j ≠ 0 → j ≠ Fin.last k → ∃ e ∈ q.pathLink j, 0 < m e := by
  refine ⟨?_, q.quotientConnected_of_positive_internal_links m⟩
  intro conn j h0 hk
  have lower : 0 < j.val := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
  have upper : j.val < k := by
    have hne : j.val ≠ k := fun h => hk (Fin.ext h)
    omega
  let first : Fin k := ⟨0, by omega⟩
  let past : Fin k := ⟨j.val, upper⟩
  by_contra bad
  have stays (C : GraphChild src dst r S)
      (p : Relation.ReflTransGen (graphChildAdj src dst r m) (q.pathChildren first) C) :
      (q.pathChildren.symm C).val < j.val := by
    induction p with
    | refl => simpa only [Equiv.symm_apply_apply, first] using lower
    | tail _ step ih =>
      by_contra! other
      exact bad (q.edge_at_split m j step ih other)
  have h := stays (q.pathChildren past) (conn _ _)
  rw [Equiv.symm_apply_apply] at h
  exact (lt_irrefl _ h)

variable (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))

theorem score_by_links (w : E → ℝ) (F : Table V E) (m : E → ℕ) :
    score src dst r w F S m =
      (∑ i : Fin (k - 1), ∑ t : Fin 2,
        w (labels (internalLinkIndex i) t).val * (m (labels (internalLinkIndex i) t).val : ℝ)) +
      ∑ i : Fin k, F (q.pathBlock i.succ) (state src dst (q.pathBlock i.succ) m) := by
  let edges : (Fin (k - 1) × Fin 2) ≃ ↥(ownedEdges src dst r S) :=
    (q.ownedPathEdgeEquiv labels).trans
      (Equiv.subtypeEquivRight fun _ => (mem_ownedEdges src dst r).symm)
  let children : Fin k ≃ ↥(childSet src dst r S) :=
    q.pathChildren.trans (Equiv.subtypeEquivRight fun _ => (mem_childSet src dst r).symm)
  unfold score charge
  apply congrArg₂ (· + ·)
  · rw [← Finset.sum_coe_sort, ← edges.sum_comp, Fintype.sum_prod_type]
    rfl
  · rw [← Finset.sum_coe_sort, ← children.sum_comp]
    rfl

def pairState (m : E → ℕ) (j : Fin (k + 1)) (t : Fin 2) : Fin 2 :=
  ⟨m (labels j t).val % 2, Nat.mod_lt _ (by decide)⟩

omit [DecidableEq E] in
theorem parity_at_link {m n : E → ℕ} {j : Fin (k + 1)}
    (same : q.pairState labels m j = q.pairState labels n j)
    {e : E} (mem : e ∈ q.pathLink j) : m e % 2 = n e % 2 := by
  obtain ⟨t, ht⟩ := (labels j).surjective ⟨e, mem⟩
  have eq : (labels j t).val = e := congrArg Subtype.val ht
  rw [← eq]
  exact congrArg Fin.val (congrFun same t)

theorem child_depends_on_adjacent (i : Fin k) {m n : E → ℕ}
    (left : q.pairState labels m i.castSucc = q.pairState labels n i.castSucc)
    (right : q.pairState labels m i.succ = q.pairState labels n i.succ) :
    state src dst (q.pathBlock i.succ) m = state src dst (q.pathBlock i.succ) n ∧
    boundaryDegree src dst m (q.pathBlock i.succ) % 2 =
      boundaryDegree src dst n (q.pathBlock i.succ) % 2 := by
  have h (e) (he : e ∈ cutEdges src dst (q.pathBlock i.succ)) : m e % 2 = n e % 2 := by
    rw [q.child_boundary_eq_links, Finset.mem_union] at he
    exact he.elim (q.parity_at_link labels left) (q.parity_at_link labels right)
  exact ⟨state_eq_of_parity src dst h, boundary_parity_congr src dst h⟩

theorem parent_depends_on_ends (tight : Tight src dst S) {m n : E → ℕ}
    (left : q.pairState labels m 0 = q.pairState labels n 0)
    (right : q.pairState labels m (Fin.last k) = q.pairState labels n (Fin.last k)) :
    state src dst S m = state src dst S n ∧
    boundaryDegree src dst m S % 2 = boundaryDegree src dst n S % 2 := by
  have h (e) (he : e ∈ cutEdges src dst S) : m e % 2 = n e % 2 := by
    rw [q.parent_boundary_eq_end_links tight, Finset.mem_union] at he
    exact he.elim (q.parity_at_link labels left) (q.parity_at_link labels right)
  exact ⟨state_eq_of_parity src dst h, boundary_parity_congr src dst h⟩

theorem all_pairs_realized (a : Fin (k + 1) → Fin 2 → Fin 3) :
    ∃ m : E → ℕ, (∀ e, m e ≤ 2) ∧ ∀ j t, m (labels j t).val = (a j t).val := by
  refine ⟨q.allLinkAssignment labels (fun j t => (a j t).val), ?_, ?_⟩
  · intro e
    unfold allLinkAssignment
    split
    · exact Nat.le_of_lt_succ (Fin.isLt _)
    · decide
  · intro j t
    exact q.allLinkAssignment_at labels _ j t

end
end AIMath.TSP.DoubledCycleQuotient

#print axioms AIMath.TSP.DoubledCycleQuotient.connected_iff_links
#print axioms AIMath.TSP.DoubledCycleQuotient.score_by_links
#print axioms AIMath.TSP.DoubledCycleQuotient.child_depends_on_adjacent
#print axioms AIMath.TSP.DoubledCycleQuotient.parent_depends_on_ends
#print axioms AIMath.TSP.DoubledCycleQuotient.all_pairs_realized
