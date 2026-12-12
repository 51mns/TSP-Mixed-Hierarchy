import NodeTransfer
import LocalPortTransport
import MaskTransport
import Mathlib.Data.Fintype.Pi

namespace AIMath.TSP

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable (src dst : E → V)

/-- The algebraic renaming is exactly the change of coordinates between two
    bijections of the original four labelled boundary edges. -/
theorem graphMask_change_ports {S : Finset V}
    (old new : Fin 4 ≃ ↥(cutEdges src dst S)) (mult : E → ℕ) :
    graphMask src dst new mult =
      renameMask (old.trans new.symm) (graphMask src dst old mult) := by
  funext i
  simp [graphMask, maskOf, renameMask]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_canonical_port_permutation :
    ∀ d : Fin 3, ∃ (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 3)), τ 2 = d ∧
      ∀ c, renameMask σ.symm (pairRepresentative c) = pairRepresentative (τ c) ∨
        renameMask σ.symm (pairRepresentative c) = complementMask (pairRepresentative (τ c)) := by
  decide

/-- Any specified distinguished pairing can be renamed to the K5 table's
    canonical distinguished class, with the mask law transported exactly. -/
theorem GoodMaskLaw.toCanonical {d : Fin 3} {p : MaskLaw} (hp : GoodMaskLaw d p) :
    ∃ σ : Equiv.Perm (Fin 4), GoodMaskLaw 2 (renamedLaw σ p) := by
  obtain ⟨σ, τ, hτ, hacts⟩ := exists_canonical_port_permutation d
  refine ⟨σ, ?_⟩
  have hd : τ.symm d = 2 := by rw [← hτ, τ.symm_apply_apply]
  simpa [hd] using GoodMaskLaw_renamed_using σ p d hp τ hacts

/-- Realize any input mask by a labelled 0/1 assignment on its own cut. -/
noncomputable def liftPortMask {S : Finset V} (ports : Fin 4 ≃ ↥(cutEdges src dst S))
    (p : Mask) (e : E) : ℕ := by
  classical
  exact if h : e ∈ cutEdges src dst S then if p (ports.symm ⟨e, h⟩) then 1 else 0 else 0

theorem graphMask_liftPortMask {S : Finset V} (ports : Fin 4 ≃ ↥(cutEdges src dst S))
    (p : Mask) :
    graphMask src dst ports (liftPortMask src dst ports p) = p := by
  funext i
  have h := (ports i).property
  cases hi : p i <;> simp [graphMask, maskOf, liftPortMask, h, hi]

theorem childMaskAfter_change_ports (r : V)
    (singletonsTight : ∀ v, Tight src dst {v}) {S : Finset V}
    (hS : RootedCritical src dst r S) (size : 2 ≤ S.card)
    (old new : CriticalPorts src dst r) (C : GraphChild src dst r S)
    (p : Mask) (m : Multiplicities E) :
    childMaskAfter src dst r singletonsTight hS size new C
      (renameMask ((old S hS).trans (new S hS).symm) p) m =
    renameMask ((old C.val C.property.1).trans (new C.val C.property.1).symm)
      (childMaskAfter src dst r singletonsTight hS size old C p m) := by
  let assignment := liftPortMask src dst (old S hS) p
  have hOld : graphMask src dst (old S hS) assignment = p :=
    graphMask_liftPortMask src dst (old S hS) p
  have hNew := graphMask_change_ports src dst (old S hS) (new S hS) assignment
  rw [hOld] at hNew
  rw [← hNew, ← hOld]
  rw [childMaskAfter_actual, childMaskAfter_actual]
  exact graphMask_change_ports src dst _ _ _

/-- A port change transports a distribution back to its original coordinates. -/
theorem renamedLaw_cancel (σ : Equiv.Perm (Fin 4)) (p : MaskLaw) :
    renamedLaw σ.symm (renamedLaw σ p) = p := by
  funext m
  exact congrArg p ((renameMaskEquiv σ).symm_apply_apply m)

theorem renameMask_renameMask (σ τ : Equiv.Perm (Fin 4)) (m : Mask) :
    renameMask τ (renameMask σ m) = renameMask (σ.trans τ) m := rfl

theorem portEquiv_symm (S : Finset V)
    (old new : Fin 4 ≃ ↥(cutEdges src dst S)) :
    (old.trans new.symm).symm = new.trans old.symm := rfl

theorem pairRepresentative_classes_disjoint : ∀ a b : Fin 3,
    pairRepresentative a = pairRepresentative b ∨
      pairRepresentative a = complementMask (pairRepresentative b) → a = b := by
  decide

theorem pair_transport_unique {σ : Equiv.Perm (Fin 4)} {a b c : Fin 3}
    (hb : renameMask σ (pairRepresentative a) = pairRepresentative b ∨
          renameMask σ (pairRepresentative a) = complementMask (pairRepresentative b))
    (hc : renameMask σ (pairRepresentative a) = pairRepresentative c ∨
          renameMask σ (pairRepresentative a) = complementMask (pairRepresentative c)) :
    b = c := by
  have comp : ∀ m : Mask, complementMask (complementMask m) = m := by decide
  apply pairRepresentative_classes_disjoint
  rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact Or.inl (hb.symm.trans hc)
  · exact Or.inr (hb.symm.trans hc)
  · exact Or.inr (by rw [← hb.symm.trans hc, comp])
  · exact Or.inl (by simpa only [comp] using congrArg complementMask (hb.symm.trans hc))

noncomputable def portClassAction (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 3) :=
  Classical.choose (renameMask_induced_pair_permutation σ)

theorem portClassAction_spec (σ : Equiv.Perm (Fin 4)) (a : Fin 3) :
    renameMask σ (pairRepresentative a) = pairRepresentative (portClassAction σ a) ∨
    renameMask σ (pairRepresentative a) = complementMask (pairRepresentative (portClassAction σ a)) :=
  Classical.choose_spec (renameMask_induced_pair_permutation σ) a

theorem portClassAction_inv (σ : Equiv.Perm (Fin 4)) (a : Fin 3) :
    portClassAction σ.symm (portClassAction σ a) = a := by
  apply pair_transport_unique (portClassAction_spec σ.symm (portClassAction σ a))
  have h : renameMask σ.symm (renameMask σ (pairRepresentative a)) =
      pairRepresentative a := by
    simpa only [renameMaskEquiv] using (renameMaskEquiv σ).symm_apply_apply (pairRepresentative a)
  rcases portClassAction_spec σ a with he | he
  · rw [he] at h
    exact Or.inl h
  · rw [he, renameMask_complement] at h
    have comp : ∀ m : Mask, complementMask (complementMask m) = m := by decide
    exact Or.inr (by simpa only [comp] using congrArg complementMask h)

theorem portClassAction_inverse_apply (σ : Equiv.Perm (Fin 4)) (a : Fin 3) :
    (portClassAction σ.symm).symm a = portClassAction σ a :=
  (Equiv.symm_apply_eq _).mpr (portClassAction_inv σ a).symm

theorem GoodMaskLaw.renameCanonical (σ : Equiv.Perm (Fin 4)) {p : MaskLaw} {d : Fin 3}
    (h : GoodMaskLaw d p) : GoodMaskLaw (portClassAction σ d) (renamedLaw σ p) := by
  rw [← portClassAction_inverse_apply]
  exact GoodMaskLaw_renamed_using σ p d h (portClassAction σ.symm) (portClassAction_spec σ.symm)

/-- Quotient support and actual edge usages survive independent changes to
    all four-port charts. -/
noncomputable def LocalTransferLaw.renameGraphPorts [DecidableEq E] (r : V)
    (singletonsTight : ∀ v, Tight src dst {v}) {S : Finset V}
    (hS : RootedCritical src dst r S) (size : 2 ≤ S.card)
    (old new : CriticalPorts src dst r) {p : MaskLaw}
    {d : GraphChild src dst r S → Fin 3}
    (source : LocalTransferLaw p d
      (childMaskAfter src dst r singletonsTight hS size old)
      (fun (m : Multiplicities E) (e : {e // Interchild src dst r S e}) => (m e.val).val)
      (fun _ m => QuotientConnected src dst r (fun e => (m e).val) S)) :
    LocalTransferLaw (renamedLaw ((old S hS).trans (new S hS).symm) p)
      (fun C => portClassAction ((old C.val C.property.1).trans (new C.val C.property.1).symm) (d C))
      (childMaskAfter src dst r singletonsTight hS size new)
      (fun (m : Multiplicities E) (e : {e // Interchild src dst r S e}) => (m e.val).val)
      (fun _ m => QuotientConnected src dst r (fun e => (m e).val) S) := by
  simpa only [portClassAction_inverse_apply] using
    source.renamePorts ((old S hS).trans (new S hS).symm)
      (fun C => (old C.val C.property.1).trans (new C.val C.property.1).symm)
      (fun C => portClassAction (((old C.val C.property.1).trans (new C.val C.property.1).symm).symm))
      (fun _ => portClassAction_spec _) _ _
      (childMaskAfter_change_ports src dst r singletonsTight hS size old new) (fun _ _ h => h)

end AIMath.TSP

#print axioms AIMath.TSP.graphMask_change_ports
#print axioms AIMath.TSP.GoodMaskLaw.toCanonical
#print axioms AIMath.TSP.childMaskAfter_change_ports
