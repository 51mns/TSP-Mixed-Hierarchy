import CyclePathChart

namespace AIMath.TSP

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {src dst : E → V} {r : V} {S : Finset V} {k : ℕ}

private noncomputable def twoLinkPorts {C : Finset V} {L R : Finset E}
    (hlr : cutEdges src dst C = L ∪ R) (disjoint : Disjoint L R)
    (left : Fin 2 ≃ ↥L) (right : Fin 2 ≃ ↥R) :
    Fin 4 ≃ ↥(cutEdges src dst C) := by
  let f (i : Fin 4) : ↥(cutEdges src dst C) :=
    if h : i.val < 2 then
      let e := left ⟨i.val, h⟩
      ⟨e.val, hlr.symm ▸ Finset.mem_union_left R e.property⟩
    else
      let e := right ⟨i.val - 2, by have := i.isLt; omega⟩
      ⟨e.val, hlr.symm ▸ Finset.mem_union_right L e.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b he
    have av := a.isLt
    have bv := b.isLt
    have hh := congrArg (fun e : ↥(cutEdges src dst C) => e.val) he
    by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2
    · simp only [f, dif_pos ha, dif_pos hb] at hh
      have h := congrArg Fin.val (left.injective (Subtype.ext hh))
      exact Fin.ext h
    · simp only [f, dif_pos ha, dif_neg hb] at hh
      have ha' := (left ⟨a.val, ha⟩).property
      have hb' := (right ⟨b.val - 2, by omega⟩).property
      exact (Finset.disjoint_left.mp disjoint (hh ▸ ha') hb').elim
    · simp only [f, dif_neg ha, dif_pos hb] at hh
      have ha' := (right ⟨a.val - 2, by omega⟩).property
      have hb' := (left ⟨b.val, hb⟩).property
      exact (Finset.disjoint_left.mp disjoint (hh.symm ▸ hb') ha').elim
    · simp only [f, dif_neg ha, dif_neg hb] at hh
      have h := congrArg Fin.val (right.injective (Subtype.ext hh))
      change a.val - 2 = b.val - 2 at h
      exact Fin.ext (by omega)
  · intro e
    have he : e.val ∈ L ∪ R := hlr ▸ e.property
    rcases Finset.mem_union.mp he with hl | hr
    · let i := left.symm ⟨e.val, hl⟩
      have hi := i.isLt
      refine ⟨⟨i.val, by omega⟩, Subtype.ext ?_⟩
      simp [f, hi, i]
    · let i := right.symm ⟨e.val, hr⟩
      have hi := i.isLt
      have hlt : ¬ i.val + 2 < 2 := by omega
      refine ⟨⟨i.val + 2, by omega⟩, Subtype.ext ?_⟩
      simp [f, hlt, i]

namespace DoubledCycleQuotient

variable (q : DoubledCycleQuotient src dst r S (k + 1))

/-- Shared track labels induce the left/right ordered ports used by the
    doubled-cycle probability formula. -/
noncomputable def pathChildPorts
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j)) (i : Fin k) :
    Fin 4 ≃ ↥(cutEdges src dst (q.pathBlock i.succ)) :=
  twoLinkPorts (q.child_boundary_eq_links i)
    (Finset.disjoint_left.mpr fun _ hl hr => by
      have h := congrArg Fin.val (q.pathLink_unique hl hr)
      change i.val = i.val + 1 at h
      omega)
    (labels i.castSucc) (labels i.succ)

noncomputable def pathParentPorts (hS : Tight src dst S)
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j)) :
    Fin 4 ≃ ↥(cutEdges src dst S) :=
  twoLinkPorts (q.parent_boundary_eq_end_links hS)
    (Finset.disjoint_left.mpr (fun _ hl hr => by
      have hi : (0 : Fin (k + 1)) = Fin.last k := q.pathLink_unique hl hr
      have hk := q.length
      have h := congrArg Fin.val hi
      change 0 = k at h
      omega))
    (labels 0) (labels (Fin.last k))

theorem pathChildPorts_at_left (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (i : Fin k) (t : Fin 2) :
    (q.pathChildPorts labels i ⟨t.val, by have := t.isLt; omega⟩).val =
      (labels i.castSucc t).val := by
  simp [pathChildPorts, twoLinkPorts, t.isLt]

theorem pathChildPorts_at_right (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (i : Fin k) (t : Fin 2) :
    (q.pathChildPorts labels i ⟨t.val + 2, by have := t.isLt; omega⟩).val =
      (labels i.succ t).val := by
  have hn : ¬ t.val + 2 < 2 := by omega
  simp [pathChildPorts, twoLinkPorts, hn]

theorem pathParentPorts_at_left (hS : Tight src dst S)
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j)) (t : Fin 2) :
    (q.pathParentPorts hS labels ⟨t.val, by have := t.isLt; omega⟩).val =
      (labels 0 t).val := by
  simp [pathParentPorts, twoLinkPorts, t.isLt]

theorem pathParentPorts_at_right (hS : Tight src dst S)
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j)) (t : Fin 2) :
    (q.pathParentPorts hS labels ⟨t.val + 2, by have := t.isLt; omega⟩).val =
      (labels (Fin.last k) t).val := by
  have hn : ¬ t.val + 2 < 2 := by omega
  simp [pathParentPorts, twoLinkPorts, hn]

noncomputable def cycleGraphVector
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (use : Fin (k - 1) × Fin 2 → Fin 3) : Multiplicities E :=
  embedOwned src dst r S (fun e => use ((q.ownedPathEdgeEquiv labels).symm e))

theorem cycleGraphVector_at
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (use : Fin (k - 1) × Fin 2 → Fin 3) (i : Fin (k - 1)) (t : Fin 2) :
    q.cycleGraphVector labels use (labels (internalLinkIndex i) t).val = use (i, t) := by
  rw [← q.ownedPathEdgeEquiv_at labels i t]
  simp [cycleGraphVector]

theorem cycleGraphVector_connected
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (use : Fin (k - 1) × Fin 2 → Fin 3)
    (positive : ∀ i, ∃ t, 0 < (use (i, t)).val) :
    QuotientConnected src dst r (fun e => (q.cycleGraphVector labels use e).val) S := by
  apply q.quotientConnected_of_positive_internal_links
  intro j h0 hl
  obtain ⟨i, hi⟩ := internalLinkIndex_exists h0 hl
  subst j
  obtain ⟨t, ht⟩ := positive i
  exact ⟨(labels (internalLinkIndex i) t).val, (labels (internalLinkIndex i) t).property,
    by simpa only [q.cycleGraphVector_at] using ht⟩

/-- Choose common tracks throughout a parent cycle. At a cycle child, the
    two same-track ports fall in the same designated inner end block.
    Children without a cycle chart impose no pairing constraint here. -/
theorem chooseTracksForCycleChildren
    (minCut : ∀ T : Finset V, T.Nonempty → (∃ v, v ∉ T) →
      4 ≤ (cutEdges src dst T).card) (hS : RootedCritical src dst r S)
    (inner : (i : Fin k) → Option (Σ m, DoubledCycleQuotient src dst r (q.pathBlock i.succ) m)) :
    ∃ labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j),
      ∀ i chart, inner i = some chart →
        ∃ rows : Equiv.Perm (Fin 2),
          ∃ p : (Fin 2 × Fin 2) ≃ ↥(cutEdges src dst (q.pathBlock i.succ)),
            (∀ t, (labels i.castSucc t).val = (p (rows t, 0)).val ∧
              (labels i.succ t).val = (p (rows t, 1)).val) ∧
            ∀ a b, (p (a, b)).val ∈ blockEdges src dst
              (chart.2.blocks (adjacentBlock chart.2.outer a)).val
              (q.blocks (adjacentBlock (q.fromExterior i.succ) b)).val := by
  classical
  have localOrders (i : Fin k) :
      ∃ l : Fin 2 ≃ ↥(q.pathLink i.castSucc), ∃ rr : Fin 2 ≃ ↥(q.pathLink i.succ),
        ∀ chart, inner i = some chart →
          ∃ p : (Fin 2 × Fin 2) ≃ ↥(cutEdges src dst (q.pathBlock i.succ)),
            (∀ t, (l t).val = (p (t, 0)).val ∧ (rr t).val = (p (t, 1)).val) ∧
            ∀ a b, (p (a, b)).val ∈ blockEdges src dst
              (chart.2.blocks (adjacentBlock chart.2.outer a)).val
              (q.blocks (adjacentBlock (q.fromExterior i.succ) b)).val := by
    cases h : inner i with
    | none =>
      refine ⟨q.orderedPathLink _, q.orderedPathLink _, ?_⟩
      intro chart hc
      contradiction
    | some chart =>
      obtain ⟨p, l, rr, hp, he⟩ := q.cycle_child_link_orderings minCut hS i chart.2
      refine ⟨l, rr, ?_⟩
      intro actual hactual
      have eq : chart = actual := Option.some.inj hactual
      subst actual
      exact ⟨p, hp, he⟩
  let l (i : Fin k) := (localOrders i).choose
  let rr (i : Fin k) := (localOrders i).choose_spec.choose
  obtain ⟨labels, rows, _, htracks⟩ :=
    simultaneous_path_track_orderings (fun j => ↥(q.pathLink j)) l rr (q.orderedPathLink 0)
  refine ⟨labels, ?_⟩
  intro i chart hchart
  obtain ⟨p, hp, hmembership⟩ := (localOrders i).choose_spec.choose_spec chart hchart
  refine ⟨rows i, p, ?_, hmembership⟩
  intro t
  exact ⟨(congrArg Subtype.val (htracks i t).1).trans (hp (rows i t)).1,
    (congrArg Subtype.val (htracks i t).2).trans (hp (rows i t)).2⟩

end DoubledCycleQuotient
end AIMath.TSP

#print axioms AIMath.TSP.DoubledCycleQuotient.pathChildPorts
#print axioms AIMath.TSP.DoubledCycleQuotient.cycleGraphVector_connected
#print axioms AIMath.TSP.DoubledCycleQuotient.chooseTracksForCycleChildren
