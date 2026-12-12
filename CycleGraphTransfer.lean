import CycleGraphMask
import TransferTransport

namespace AIMath.TSP

open CycleLocal

abbrev CycleEdgeIndex (k : ℕ) := Fin (k - 1) × Fin 2
abbrev CycleVector (k : ℕ) := CycleEdgeIndex k → Fin 3

def assembleCycleLinks {k : ℕ} (parent : Mask) (mult : CycleVector k)
    (j : Fin (k + 1)) (t : Fin 2) : Fin 3 :=
  if h0 : j = 0 then
    if parent ⟨t.val, by have := t.isLt; omega⟩ then 1 else 0
  else if hlast : j = Fin.last k then
    if parent ⟨t.val + 2, by have := t.isLt; omega⟩ then 1 else 0
  else mult (⟨j.val - 1, by
      have hj := j.isLt
      have hn0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hnk : j.val ≠ k := fun h => hlast (Fin.ext h)
      omega⟩, t)

theorem assembleCycleLinks_internal {k : ℕ} (parent : Mask) (mult : CycleVector k)
    (i : Fin (k - 1)) (t : Fin 2) :
    assembleCycleLinks parent mult (DoubledCycleQuotient.internalLinkIndex i) t = mult (i, t) := by
  simp only [assembleCycleLinks, dif_neg (DoubledCycleQuotient.internalLinkIndex_ne_zero i),
    dif_neg (DoubledCycleQuotient.internalLinkIndex_ne_last i)]
  simp [DoubledCycleQuotient.internalLinkIndex]

theorem assembleCycleLinks_rootMask {k : ℕ} (hk : 2 ≤ k) (parent : Mask) (mult : CycleVector k) :
    maskOf (fourPortMultiplicity (fun t => (assembleCycleLinks parent mult 0 t).val)
      (fun t => (assembleCycleLinks parent mult (Fin.last k) t).val)) = parent := by
  have hlast : (Fin.last k : Fin (k + 1)) ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change k = 0 at hh
    omega
  funext j
  fin_cases j <;>
    simp [maskOf, fourPortMultiplicity, assembleCycleLinks, hlast] <;>
    split <;> simp_all

def cyclePatternChildMask {k : ℕ} (i : Fin k) (p : Mask) (m : CycleVector k) : Mask :=
  maskOf (fourPortMultiplicity (fun t => (assembleCycleLinks p m i.castSucc t).val)
    (fun t => (assembleCycleLinks p m i.succ t).val))

def cyclePatternLegal {k : ℕ} (_ : Mask) (m : CycleVector k) : Prop :=
  ∀ i, ∃ t, 0 < (m (i, t)).val

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {src dst : E → V} {r : V} {S : Finset V} {k : ℕ}
variable (q : DoubledCycleQuotient src dst r S (k + 1))

/-- Transport an arbitrary-length doubled-cycle law on the path model to
    the actual labelled graph, using the common two-track chart. -/
noncomputable def cyclePatternTransferToGraph
    (singletonsTight : ∀ v, Tight src dst {v}) (hS : RootedCritical src dst r S)
    (size : 2 ≤ S.card) (ports : CriticalPorts src dst r)
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (parentOrder : ports S hS = q.pathParentPorts hS.2.1 labels)
    (childOrder : ∀ i, ports (q.pathBlock i.succ) (q.pathChild_critical i).1 =
      q.pathChildPorts labels i)
    {p : MaskLaw} {d : Fin k → Fin 3}
    (source : LocalTransferLaw p d cyclePatternChildMask
      (fun (m : CycleVector k) e => (m e).val) cyclePatternLegal) :
    LocalTransferLaw p (fun C => d (q.pathChildren.symm C))
      (childMaskAfter src dst r singletonsTight hS size ports)
      (fun (m : Multiplicities E) (e : {e // Interchild src dst r S e}) => (m e.val).val)
      (fun _ m => QuotientConnected src dst r (fun e => (m e).val) S) := by
  classical
  let map := q.cycleGraphVector labels
  let own := q.ownedPathEdgeEquiv labels
  let next := childMaskAfter src dst r singletonsTight hS size ports
  let support := fun (_ : Mask) (m : Multiplicities E) =>
    QuotientConnected src dst r (fun e => (m e).val) S
  let intermediate : LocalTransferLaw p (fun C => d (q.pathChildren.symm C))
      (fun C b o => cyclePatternChildMask (q.pathChildren.symm C) b o)
      (fun o e => (o (own.symm e)).val) cyclePatternLegal :=
    ⟨source.weights, source.nonneg, source.row, source.support,
      fun C => source.child _, fun e => source.bounded (own.symm e)⟩
  refine intermediate.pushOutcome map next (fun m e => (m e.val).val) support ?_ ?_ ?_
  · intro C m o
    obtain ⟨i, rfl⟩ := q.pathChildren.surjective C
    let allValues := assembleCycleLinks m o
    have hk : 2 ≤ k := by have := q.length; omega
    have hRoot := assembleCycleLinks_rootMask hk m o
    have hi (it : CycleEdgeIndex k) : allValues (DoubledCycleQuotient.internalLinkIndex it.1) it.2 =
        o it := assembleCycleLinks_internal m o it.1 it.2
    have h := q.actualCycleChildMask singletonsTight hS size ports labels allValues parentOrder childOrder i
    simp only [allValues, assembleCycleLinks_internal, hRoot] at h
    simpa [next, map, cyclePatternChildMask, allValues, hi] using h
  · intro m e
    exact congrArg Fin.val (embedOwned_at src dst r (fun x => m (own.symm x)) e)
  · intro m o h
    exact q.cycleGraphVector_connected labels o h

end AIMath.TSP

#print axioms AIMath.TSP.assembleCycleLinks_rootMask
#print axioms AIMath.TSP.cyclePatternTransferToGraph
