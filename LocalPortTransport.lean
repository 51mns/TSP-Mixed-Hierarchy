import TransferTransport
import MaskTransport

/-!
Parent and child port enumerations can be changed independently. The induced
three-class actions are explicit inputs, so distinguished partitions retain
exactly the class transported by the port permutation.
-/
namespace AIMath.TSP
open scoped BigOperators

variable {I E M : Type*} [Fintype M]

theorem renameMask_eq_iff (σ : Equiv.Perm (Fin 4)) (a b : Mask) :
    renameMask σ a = b ↔ a = renameMask σ.symm b :=
  (renameMaskEquiv σ).apply_eq_iff_eq_symm_apply

/-- Transport a local certificate to arbitrary independent parent/child port
    enumerations. Outcome labels and actual edge usages remain fixed. -/
noncomputable def LocalTransferLaw.renamePorts
    {p : MaskLaw} {distinguished : I → Fin 3}
    {nextMask : I → Mask → M → Mask} {use : M → E → ℕ} {legal : Mask → M → Prop}
    (source : LocalTransferLaw p distinguished nextMask use legal)
    (parentPerm : Equiv.Perm (Fin 4)) (childPerm : I → Equiv.Perm (Fin 4))
    (childClass : I → Equiv.Perm (Fin 3))
    (hClass : ∀ i c,
      renameMask (childPerm i).symm (pairRepresentative c) = pairRepresentative (childClass i c) ∨
      renameMask (childPerm i).symm (pairRepresentative c) =
        complementMask (pairRepresentative (childClass i c)))
    (targetMask : I → Mask → M → Mask) (targetLegal : Mask → M → Prop)
    (hMask : ∀ i m o, targetMask i (renameMask parentPerm m) o =
      renameMask (childPerm i) (nextMask i m o))
    (hLegal : ∀ m o, legal m o → targetLegal (renameMask parentPerm m) o) :
    LocalTransferLaw (renamedLaw parentPerm p)
      (fun i => (childClass i).symm (distinguished i)) targetMask use targetLegal where
  weights := fun m o => source.weights (renameMask parentPerm.symm m) o
  nonneg := fun m o => source.nonneg _ o
  row := fun m => source.row _
  support := by
    intro m o hm
    have h := hLegal (renameMask parentPerm.symm m) o (source.support _ o hm)
    have hcancel := (renameMaskEquiv parentPerm).apply_symm_apply m
    simpa only [renameMaskEquiv] using hcancel ▸ h
  child := by
    intro i
    let oldChild : MaskLaw := fun m =>
      ∑ p', ∑ o, if nextMask i p' o = m then source.weights p' o else 0
    have heq :
        (fun m => ∑ p', ∑ o, if targetMask i p' o = m then
          source.weights (renameMask parentPerm.symm p') o else 0) =
        renamedLaw (childPerm i) oldChild := by
      funext m
      let g : Mask → ℚ := fun p' => ∑ o, if targetMask i p' o = m then
        source.weights (renameMask parentPerm.symm p') o else 0
      change (∑ p', g p') = _
      rw [← (renameMaskEquiv parentPerm).sum_comp g]
      change (∑ p', ∑ o, if targetMask i (renameMask parentPerm p') o = m then
        source.weights (renameMask parentPerm.symm (renameMask parentPerm p')) o else 0) = _
      apply Finset.sum_congr rfl
      intro p' _
      apply Finset.sum_congr rfl
      intro o _
      have hcancel := (renameMaskEquiv parentPerm).symm_apply_apply p'
      change renameMask parentPerm.symm (renameMask parentPerm p') = p' at hcancel
      simp only [hMask, hcancel, renameMask_eq_iff]
    rw [heq]
    exact GoodMaskLaw_renamed_using (childPerm i) oldChild (distinguished i)
      (source.child i) (childClass i) (hClass i)
  bounded := by
    intro e
    have heq : (∑ p', ∑ o, source.weights (renameMask parentPerm.symm p') o * (use o e : ℚ)) =
        ∑ p', ∑ o, source.weights p' o * (use o e : ℚ) :=
      (renameMaskEquiv parentPerm.symm).sum_comp
        (fun p' => ∑ o, source.weights p' o * (use o e : ℚ))
    exact heq.trans_le (source.bounded e)

end AIMath.TSP

#print axioms AIMath.TSP.LocalTransferLaw.renamePorts
