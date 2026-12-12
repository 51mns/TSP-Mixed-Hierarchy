import MixedCharts
import CycleTrackPairs

namespace AIMath.TSP
namespace MixedCharts

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {src dst : E → V} {r : V} {S : Finset V} {k : ℕ}

noncomputable def nativeCyclePorts (q : DoubledCycleQuotient src dst r S (k + 1))
    (hS : RootedCritical src dst r S)
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j)) :
    CriticalPorts src dst r :=
  localChartPorts src dst r (q.pathParentPorts hS.2.1 labels)
    (reindexChildPorts src dst r q.pathChildren (q.pathChildPorts labels))

@[simp] theorem nativeCyclePorts_parent (q : DoubledCycleQuotient src dst r S (k + 1))
    (hS : RootedCritical src dst r S) (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j)) :
    nativeCyclePorts q hS labels S hS = q.pathParentPorts hS.2.1 labels :=
  localChartPorts_parent src dst r hS _ _

@[simp] theorem nativeCyclePorts_child (q : DoubledCycleQuotient src dst r S (k + 1))
    (hS : RootedCritical src dst r S) (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j)) (i : Fin k) :
    nativeCyclePorts q hS labels (q.pathBlock i.succ) (q.pathChild_critical i).1 =
      q.pathChildPorts labels i := by
  change nativeCyclePorts q hS labels (q.pathChildren i).val (q.pathChildren i).property.1 = _
  simp only [nativeCyclePorts, localChartPorts_child, reindexChildPorts_apply]

/-- Transport the cycle sampler to common hierarchy coordinates, preserving
    the side pairing at a cycle and the inherited track pairing elsewhere. -/
theorem cycleTransferForGlobalPorts
    (charts : CycleCharts src dst r) (minCut : CutSizeAssumption src dst)
    (tight : ∀ v, Tight src dst {v}) (hS : RootedCritical src dst r S) (size : 2 ≤ S.card)
    (q : DoubledCycleQuotient src dst r S (k + 1)) (hq : charts S = some ⟨k, q⟩)
    {p : MaskLaw}
    (source : LocalTransferLaw p (fun _ : Fin k => 1) cyclePatternChildMask
      (fun (m : CycleVector k) e => (m e).val) cyclePatternLegal) :
    Nonempty (LocalTransferLaw p (fun C : GraphChild src dst r S => globalClass charts C.val)
      (childMaskAfter src dst r tight hS size (globalPorts charts minCut))
      (fun (m : Multiplicities E) (e : {e // Interchild src dst r S e}) => (m e.val).val)
      (fun _ m => QuotientConnected src dst r (fun e => (m e).val) S)) := by
  let labels := tracks charts minCut hS q
  let old := nativeCyclePorts q hS labels
  let new := globalPorts charts minCut
  have emitted := cyclePatternTransferToGraph q tight hS size old labels
    (nativeCyclePorts_parent q hS labels) (nativeCyclePorts_child q hS labels) source
  let w := LocalTransferLaw.renameGraphPorts src dst r tight hS size old new emitted
  have sameRoot : (old S hS).trans (new S hS).symm = Equiv.refl (Fin 4) := by
    change (nativeCyclePorts q hS labels S hS).trans ((globalPorts charts minCut) S hS).symm = _
    rw [nativeCyclePorts_parent, globalPorts_cycle charts minCut hS q hq, Equiv.self_trans_symm]
  have rootLaw : renamedLaw ((old S hS).trans (new S hS).symm) p = p := by
    rw [sameRoot]
    rfl
  have childClass : (fun C : GraphChild src dst r S =>
      portClassAction ((old C.val C.property.1).trans (new C.val C.property.1).symm) 1) =
      (fun C : GraphChild src dst r S => globalClass charts C.val) := by
    funext C
    obtain ⟨i, rfl⟩ := q.pathChildren.surjective C
    change portClassAction
      ((nativeCyclePorts q hS labels (q.pathBlock i.succ) (q.pathChild_critical i).1).trans
        ((globalPorts charts minCut) (q.pathBlock i.succ) (q.pathChild_critical i).1).symm) 1 = _
    rw [nativeCyclePorts_child]
    change _ = globalClass charts (q.pathBlock i.succ)
    cases h : charts (q.pathBlock i.succ) with
    | none =>
      rw [globalPorts_noncycle_child charts minCut tight hS q hq i h, Equiv.self_trans_symm]
      simpa [globalClass, h] using portClassAction_refl_apply 1
    | some inner =>
      rcases inner with ⟨l, inner⟩
      rw [globalPorts_cycle charts minCut (q.pathChild_critical i).1 inner h]
      have sameHalf := q.pathChild_track_pair_same_half labels i inner
        (q.pathChild_critical i).1.2.1 (tracks charts minCut (q.pathChild_critical i).1 inner)
        (tracks_agree charts minCut hS q i inner h)
      simpa [globalClass, h] using cycleClassAction_same_half _ sameHalf
  exact ⟨rootLaw ▸ childClass ▸ w⟩

end MixedCharts
end AIMath.TSP

#print axioms AIMath.TSP.MixedCharts.cycleTransferForGlobalPorts
