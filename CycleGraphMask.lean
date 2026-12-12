import CycleGraphPorts
import CycleLocal

namespace AIMath.TSP
open CycleLocal

/-- An even four-port mask determines the common pair parity and the two
    boundary state bits in the left-top, left-bottom, right-top, right-bottom order. -/
def decodeCycleMask (m : Mask) : Bool × Bool × Bool :=
  (Bool.xor (m 0) (m 1), m 0, m 2)

theorem childMask_decompose : ∀ m : Mask, EvenMask m →
    childMask (decodeCycleMask m).1 (decodeCycleMask m).2.1 (decodeCycleMask m).2.2 = m := by
  unfold EvenMask
  decide

theorem parityBefore_first {k : ℕ} (hk : 0 < k) (start : Bool) (flips : Finset (Fin k)) :
    parityBefore start flips ⟨0, hk⟩ = start := by
  simp [parityBefore, Finset.filter_false]

theorem parityBefore_succ {k : ℕ} (start : Bool) (flips : Finset (Fin k))
    (i : Fin k) (hi : i.val + 1 < k) :
    parityBefore start flips ⟨i.val + 1, hi⟩ = parityAfter start flips i := by
  have hfilter : (flips.filter fun j => j.val < i.val + 1) =
      flips.filter (fun j => j.val ≤ i.val) := by
    ext j
    simp [Nat.lt_succ_iff]
  unfold parityBefore parityAfter flipsAt
  change Bool.xor start (decide ((flips.filter fun j => j.val < i.val + 1).card % 2 = 1)) = _
  rw [hfilter, filter_card_le_split, parity_add_membership]
  exact (Bool.xor_assoc start
    (decide ((flips.filter fun j => j.val < i.val).card % 2 = 1)) (decide (i ∈ flips))).symm

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {src dst : E → V} {r : V} {S : Finset V} {k : ℕ}

namespace DoubledCycleQuotient
variable (q : DoubledCycleQuotient src dst r S (k + 1))

/-- Realize all link pairs, including inherited port values. Every labelled
    edge occurs on at most one link. -/
noncomputable def allLinkAssignment
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (values : Fin (k + 1) → Fin 2 → ℕ) (e : E) : ℕ := by
  classical
  exact if h : ∃ j, e ∈ q.pathLink j then
    values h.choose ((labels h.choose).symm ⟨e, h.choose_spec⟩)
  else 0

theorem allLinkAssignment_at
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (values : Fin (k + 1) → Fin 2 → ℕ) (j : Fin (k + 1)) (t : Fin 2) :
    q.allLinkAssignment labels values (labels j t).val = values j t := by
  classical
  have h : ∃ i, (labels j t).val ∈ q.pathLink i := ⟨j, (labels j t).property⟩
  have hchoose := q.pathLink_unique h.choose_spec (labels j t).property
  have ht : (labels h.choose).symm ⟨(labels j t).val, h.choose_spec⟩ = t := by
    apply (labels h.choose).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    change (labels j t).val = (labels h.choose t).val
    rw [hchoose]
  simp only [allLinkAssignment, dif_pos h, ht, hchoose]

theorem allLinkAssignment_cycleGraphVector
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (values : Fin (k + 1) → Fin 2 → Fin 3) :
    writeInterchild src dst r S
      (q.allLinkAssignment labels (fun j t => (values j t).val))
      (q.cycleGraphVector labels (fun it => values (internalLinkIndex it.1) it.2)) =
      q.allLinkAssignment labels (fun j t => (values j t).val) := by
  funext e
  by_cases he : Interchild src dst r S e
  · let i := (q.ownedPathEdgeEquiv labels).symm ⟨e, he⟩
    have hi : q.ownedPathEdgeEquiv labels i = ⟨e, he⟩ :=
      (q.ownedPathEdgeEquiv labels).apply_symm_apply _
    have hEdge : (labels (internalLinkIndex i.1) i.2).val = e :=
      (q.ownedPathEdgeEquiv_at labels i.1 i.2).symm.trans (congrArg Subtype.val hi)
    rw [writeInterchild_owned src dst r _ _ he, ← hEdge]
    rw [q.cycleGraphVector_at, q.allLinkAssignment_at]
  · exact writeInterchild_other src dst r _ _ he

theorem graphMask_pathChildPorts
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (values : Fin (k + 1) → Fin 2 → ℕ) (i : Fin k) :
    graphMask src dst (q.pathChildPorts labels i) (q.allLinkAssignment labels values) =
      maskOf (fourPortMultiplicity (values i.castSucc) (values i.succ)) := by
  funext j
  fin_cases j <;> simp [graphMask, maskOf, fourPortMultiplicity]
  · have h : (q.pathChildPorts labels i (0 : Fin 4)).val = (labels i.castSucc 0).val :=
      q.pathChildPorts_at_left labels i 0
    rw [h, q.allLinkAssignment_at]
  · have h : (q.pathChildPorts labels i (1 : Fin 4)).val = (labels i.castSucc 1).val :=
      q.pathChildPorts_at_left labels i 1
    rw [h, q.allLinkAssignment_at]
  · have h : (q.pathChildPorts labels i (2 : Fin 4)).val = (labels i.succ 0).val :=
      q.pathChildPorts_at_right labels i 0
    rw [h, q.allLinkAssignment_at]
  · have h : (q.pathChildPorts labels i (3 : Fin 4)).val = (labels i.succ 1).val :=
      q.pathChildPorts_at_right labels i 1
    rw [h, q.allLinkAssignment_at]

theorem graphMask_pathParentPorts (hS : Tight src dst S)
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (values : Fin (k + 1) → Fin 2 → ℕ) :
    graphMask src dst (q.pathParentPorts hS labels) (q.allLinkAssignment labels values) =
      maskOf (fourPortMultiplicity (values 0) (values (Fin.last k))) := by
  funext j
  fin_cases j <;> simp [graphMask, maskOf, fourPortMultiplicity]
  · have h : (q.pathParentPorts hS labels (0 : Fin 4)).val = (labels 0 0).val :=
      q.pathParentPorts_at_left hS labels 0
    rw [h, q.allLinkAssignment_at]
  · have h : (q.pathParentPorts hS labels (1 : Fin 4)).val = (labels 0 1).val :=
      q.pathParentPorts_at_left hS labels 1
    rw [h, q.allLinkAssignment_at]
  · have h : (q.pathParentPorts hS labels (2 : Fin 4)).val = (labels (Fin.last k) 0).val :=
      q.pathParentPorts_at_right hS labels 0
    rw [h, q.allLinkAssignment_at]
  · have h : (q.pathParentPorts hS labels (3 : Fin 4)).val = (labels (Fin.last k) 1).val :=
      q.pathParentPorts_at_right hS labels 1
    rw [h, q.allLinkAssignment_at]

/-- The graph's concrete update and the two-link local model use exactly
    the same bits whenever the chart port labels are selected. -/
theorem actualCycleChildMask
    (singletonsTight : ∀ v, Tight src dst {v}) (hS : RootedCritical src dst r S)
    (size : 2 ≤ S.card) (ports : CriticalPorts src dst r)
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (values : Fin (k + 1) → Fin 2 → Fin 3)
    (parentOrder : ports S hS = q.pathParentPorts hS.2.1 labels)
    (childOrder : ∀ i, ports (q.pathBlock i.succ) (q.pathChild_critical i).1 =
      q.pathChildPorts labels i) (i : Fin k) :
    childMaskAfter src dst r singletonsTight hS size ports (q.pathChildren i)
      (maskOf (fourPortMultiplicity (fun t => (values 0 t).val)
        (fun t => (values (Fin.last k) t).val)))
      (q.cycleGraphVector labels (fun it => values (internalLinkIndex it.1) it.2)) =
      maskOf (fourPortMultiplicity (fun t => (values i.castSucc t).val)
        (fun t => (values i.succ t).val)) := by
  let a := q.allLinkAssignment labels (fun j t => (values j t).val)
  have hp : graphMask src dst (ports S hS) a =
      maskOf (fourPortMultiplicity (fun t => (values 0 t).val)
        (fun t => (values (Fin.last k) t).val)) := by
    rw [parentOrder]
    exact q.graphMask_pathParentPorts _ _ _
  rw [← hp, childMaskAfter_actual, q.allLinkAssignment_cycleGraphVector]
  change graphMask src dst (ports (q.pathBlock i.succ) (q.pathChild_critical i).1) a = _
  rw [childOrder]
  exact q.graphMask_pathChildPorts _ _ _

end DoubledCycleQuotient
end AIMath.TSP

#print axioms AIMath.TSP.childMask_decompose
#print axioms AIMath.TSP.parityBefore_succ
#print axioms AIMath.TSP.DoubledCycleQuotient.actualCycleChildMask
