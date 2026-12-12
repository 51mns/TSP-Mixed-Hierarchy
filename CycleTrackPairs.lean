import CycleGraphPorts

namespace AIMath.TSP
namespace DoubledCycleQuotient

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {src dst : E → V} {r : V} {S : Finset V} {k : ℕ}
variable (q : DoubledCycleQuotient src dst r S (k + 1))

theorem pathParentPorts_half_iff_first_link (hS : Tight src dst S)
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (e : ↥(cutEdges src dst S)) :
    ((q.pathParentPorts hS labels).symm e).val < 2 ↔ e.val ∈ q.pathLink 0 := by
  let j := (q.pathParentPorts hS labels).symm e
  have hback : (q.pathParentPorts hS labels j).val = e.val :=
    congrArg Subtype.val ((q.pathParentPorts hS labels).apply_symm_apply e)
  change j.val < 2 ↔ _
  constructor
  · intro hj
    let t : Fin 2 := ⟨j.val, hj⟩
    have hjt : j = ⟨t.val, by have := t.isLt; omega⟩ := Fin.ext rfl
    have h := q.pathParentPorts_at_left hS labels t
    rw [hjt] at hback
    rw [h] at hback
    exact hback ▸ (labels 0 t).property
  · intro he
    by_contra hj
    have hjge : 2 ≤ j.val := by omega
    let t : Fin 2 := ⟨j.val - 2, by have := j.isLt; omega⟩
    have hjt : j = ⟨t.val + 2, by have := t.isLt; omega⟩ := Fin.ext (by dsimp [t]; omega)
    have h := q.pathParentPorts_at_right hS labels t
    rw [hjt, h] at hback
    have hlast : e.val ∈ q.pathLink (Fin.last k) := hback ▸ (labels (Fin.last k) t).property
    have hz : (0 : Fin (k + 1)) = Fin.last k := q.pathLink_unique he hlast
    have hv := congrArg Fin.val hz
    have hk := q.length
    simp at hv
    omega

omit [DecidableEq E] in
theorem path_first_link_eq_end :
    q.pathLink 0 = blockEdges src dst (q.blocks (adjacentBlock q.outer 1)).val (exterior S) := by
  rw [pathLink, q.pathBlock_zero, blockEdges_symm]
  simp only [pathBlock, q.fromExterior_next, q.fromExterior_zero, adjacentBlock,
    if_neg (by decide : (1 : Fin 2) ≠ 0)]

omit [DecidableEq E] in
theorem path_last_link_eq_end :
    q.pathLink (Fin.last k) = blockEdges src dst (q.blocks (adjacentBlock q.outer 0)).val (exterior S) := by
  rw [q.lastLink_edges]
  have hlast : q.fromExterior (Fin.last k) = prevBlock q.outer := by
    apply (finRotate (k + 1)).injective
    rw [← nextBlock_eq_rotate, ← nextBlock_eq_rotate, next_prevBlock,
      ← q.fromExterior_next, nextBlock_last, q.fromExterior_zero]
  simp [pathBlock, hlast, adjacentBlock]


theorem pathParentPorts_half_iff_end_side (hS : Tight src dst S)
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (row : Fin 2) (e : ↥(cutEdges src dst S))
    (he : e.val ∈ blockEdges src dst (q.blocks (adjacentBlock q.outer row)).val (exterior S)) :
    ((q.pathParentPorts hS labels).symm e).val < 2 ↔ row ≠ 0 := by
  rw [q.pathParentPorts_half_iff_first_link hS labels e]
  fin_cases row
  · change e.val ∈ blockEdges src dst (q.blocks (adjacentBlock q.outer 0)).val (exterior S) at he
    change e.val ∈ q.pathLink 0 ↔ (0 : Fin 2) ≠ 0
    rw [← q.path_last_link_eq_end] at he
    have hn : e.val ∉ q.pathLink 0 := by
      intro hf
      have hz : (0 : Fin (k + 1)) = Fin.last k := q.pathLink_unique hf he
      have hv := congrArg Fin.val hz
      have hk := q.length
      simp at hv
      omega
    simp [hn]
  · change e.val ∈ blockEdges src dst (q.blocks (adjacentBlock q.outer 1)).val (exterior S) at he
    change e.val ∈ q.pathLink 0 ↔ (1 : Fin 2) ≠ 0
    rw [← q.path_first_link_eq_end] at he
    simp [he]

omit [DecidableEq E] in
private theorem cut_edge_in_end_exterior {A C D : Finset V}
    (hAC : A ⊆ C) (e : ↥(cutEdges src dst C))
    (he : e.val ∈ blockEdges src dst A D) :
    e.val ∈ blockEdges src dst A (exterior C) := by
  have hc := (Finset.mem_filter.mp e.property).2
  have hj := (Finset.mem_filter.mp he).2
  simp only [blockEdges, Finset.mem_filter, Finset.mem_univ, true_and, joinsBlocks, mem_exterior]
  have hs : src e.val ∈ A → src e.val ∈ C := fun h => hAC h
  have hd : dst e.val ∈ A → dst e.val ∈ C := fun h => hAC h
  unfold crossesBoundary at hc
  unfold joinsBlocks at hj
  tauto

theorem pathChild_track_pair_same_half (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (i : Fin k) {l : ℕ}
    (inner : DoubledCycleQuotient src dst r (q.pathBlock i.succ) (l + 1))
    (hT : Tight src dst (q.pathBlock i.succ))
    (innerLabels : (j : Fin (l + 1)) → Fin 2 ≃ ↥(inner.pathLink j))
    (chosen : ∃ rows : Equiv.Perm (Fin 2),
      ∃ p : (Fin 2 × Fin 2) ≃ ↥(cutEdges src dst (q.pathBlock i.succ)),
        (∀ t, (labels i.castSucc t).val = (p (rows t, 0)).val ∧
          (labels i.succ t).val = (p (rows t, 1)).val) ∧
        ∀ a b, (p (a, b)).val ∈ blockEdges src dst
          (inner.blocks (adjacentBlock inner.outer a)).val
          (q.blocks (adjacentBlock (q.fromExterior i.succ) b)).val) :
    (((q.pathChildPorts labels i).trans (inner.pathParentPorts hT innerLabels).symm) 0).val < 2 ↔
      (((q.pathChildPorts labels i).trans (inner.pathParentPorts hT innerLabels).symm) 2).val < 2 := by
  obtain ⟨rows, p, htracks, hmembership⟩ := chosen
  let row := rows 0
  have hAC : (inner.blocks (adjacentBlock inner.outer row)).val ⊆ q.pathBlock i.succ :=
    (Finset.ssubset_iff_subset_ne.mp
      (inner.child (adjacentBlock_ne inner.length inner.outer row)).2.1).1
  have hleft : (q.pathChildPorts labels i 0).val ∈ blockEdges src dst
      (inner.blocks (adjacentBlock inner.outer row)).val (exterior (q.pathBlock i.succ)) := by
    apply cut_edge_in_end_exterior hAC (q.pathChildPorts labels i 0)
    have he := q.pathChildPorts_at_left labels i 0
    change (q.pathChildPorts labels i 0).val = (labels i.castSucc 0).val at he
    rw [he, (htracks 0).1]
    exact hmembership row 0
  have hright : (q.pathChildPorts labels i 2).val ∈ blockEdges src dst
      (inner.blocks (adjacentBlock inner.outer row)).val (exterior (q.pathBlock i.succ)) := by
    apply cut_edge_in_end_exterior hAC (q.pathChildPorts labels i 2)
    have he := q.pathChildPorts_at_right labels i 0
    change (q.pathChildPorts labels i 2).val = (labels i.succ 0).val at he
    rw [he, (htracks 0).2]
    exact hmembership row 1
  exact (inner.pathParentPorts_half_iff_end_side hT innerLabels row _ hleft).trans
    (inner.pathParentPorts_half_iff_end_side hT innerLabels row _ hright).symm


/-- Common path tracks preserve the designated end partition at every cycle
child, even when that child's own two-edge link orders are chosen independently. -/
theorem chooseTracks_cycle_child_pairings
    (minCut : ∀ T : Finset V, T.Nonempty → (∃ v, v ∉ T) →
      4 ≤ (cutEdges src dst T).card) (hS : RootedCritical src dst r S)
    (inner : (i : Fin k) → Option (Σ m, DoubledCycleQuotient src dst r (q.pathBlock i.succ) m)) :
    ∃ labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j),
      ∀ (i : Fin k) (l : ℕ)
        (innerCycle : DoubledCycleQuotient src dst r (q.pathBlock i.succ) (l + 1)),
        inner i = some ⟨l + 1, innerCycle⟩ →
        ∀ (hT : Tight src dst (q.pathBlock i.succ))
          (innerLabels : (j : Fin (l + 1)) → Fin 2 ≃ ↥(innerCycle.pathLink j)),
          (((q.pathChildPorts labels i).trans
            (innerCycle.pathParentPorts hT innerLabels).symm) 0).val < 2 ↔
          (((q.pathChildPorts labels i).trans
            (innerCycle.pathParentPorts hT innerLabels).symm) 2).val < 2 := by
  obtain ⟨labels, chosen⟩ := q.chooseTracksForCycleChildren minCut hS inner
  refine ⟨labels, ?_⟩
  intro i l innerCycle hinner hT innerLabels
  exact q.pathChild_track_pair_same_half labels i innerCycle hT innerLabels
    (chosen i ⟨l + 1, innerCycle⟩ hinner)

end DoubledCycleQuotient
end AIMath.TSP

#print axioms AIMath.TSP.DoubledCycleQuotient.pathChild_track_pair_same_half
#print axioms AIMath.TSP.DoubledCycleQuotient.chooseTracks_cycle_child_pairings

