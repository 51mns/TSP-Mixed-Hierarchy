import LocalTransfer
import Mathlib.Data.Fintype.Perm

namespace AIMath.TSP
open scoped BigOperators

def renameMask (σ : Equiv.Perm (Fin 4)) (m : Mask) : Mask :=
  fun i => m (σ.symm i)

def pairRepresentative (c : Fin 3) : Mask :=
  maskOfCode (if c = 0 then 3 else if c = 1 then 5 else 6)

theorem renameMask_even (σ : Equiv.Perm (Fin 4)) (m : Mask) :
    EvenMask (renameMask σ m) ↔ EvenMask m := by
  unfold EvenMask
  revert σ m
  decide

theorem renameMask_constants (σ : Equiv.Perm (Fin 4)) :
    renameMask σ (maskOfCode 0) = maskOfCode 0 ∧
    renameMask σ (maskOfCode 15) = maskOfCode 15 := by
  revert σ
  decide

theorem renameMask_complement (σ : Equiv.Perm (Fin 4)) (m : Mask) :
    renameMask σ (complementMask m) = complementMask (renameMask σ m) := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem renameMask_induced_pair_permutation (σ : Equiv.Perm (Fin 4)) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ c,
      renameMask σ (pairRepresentative c) = pairRepresentative (τ c) ∨
      renameMask σ (pairRepresentative c) = complementMask (pairRepresentative (τ c)) := by
  revert σ
  decide

def renameMaskEquiv (σ : Equiv.Perm (Fin 4)) : Mask ≃ Mask where
  toFun := renameMask σ
  invFun := renameMask σ.symm
  left_inv m := by funext i; simp [renameMask]
  right_inv m := by funext i; simp [renameMask]

def renamedLaw (σ : Equiv.Perm (Fin 4)) (p : MaskLaw) : MaskLaw :=
  fun m => p (renameMask σ.symm m)

theorem partitionMass_eq_pair (p : MaskLaw) (c : Fin 3) :
    partitionMass p c = p (pairRepresentative c) + p (complementMask (pairRepresentative c)) := by
  have h : maskOfCode (15 - (if c = 0 then 3 else if c = 1 then 5 else 6)) =
      complementMask (pairRepresentative c) := by revert c; decide
  unfold partitionMass maskProbabilityOfCode
  change p (pairRepresentative c) + p (maskOfCode (15 - (if c = 0 then 3 else if c = 1 then 5 else 6))) = _
  rw [h]

theorem renamedLaw_emptyFull (σ : Equiv.Perm (Fin 4)) (p : MaskLaw) :
    emptyFullMass (renamedLaw σ p) = emptyFullMass p := by
  unfold emptyFullMass maskProbabilityOfCode renamedLaw
  rw [(renameMask_constants σ.symm).1, (renameMask_constants σ.symm).2]

theorem renamedLaw_partitionMass (σ : Equiv.Perm (Fin 4)) (p : MaskLaw)
    (τ : Equiv.Perm (Fin 3))
    (hτ : ∀ c, renameMask σ.symm (pairRepresentative c) = pairRepresentative (τ c) ∨
      renameMask σ.symm (pairRepresentative c) = complementMask (pairRepresentative (τ c)))
    (c : Fin 3) :
    partitionMass (renamedLaw σ p) c = partitionMass p (τ c) := by
  rw [partitionMass_eq_pair, partitionMass_eq_pair]
  unfold renamedLaw
  rw [renameMask_complement]
  rcases hτ c with h | h
  · rw [h]
  · rw [h]
    have hc : ∀ m : Mask, complementMask (complementMask m) = m := by decide
    rw [hc, add_comm]

theorem GoodMaskLaw_renamed_using (σ : Equiv.Perm (Fin 4)) (p : MaskLaw) (d : Fin 3)
    (hp : GoodMaskLaw d p) (τ : Equiv.Perm (Fin 3))
    (hτ : ∀ c, renameMask σ.symm (pairRepresentative c) = pairRepresentative (τ c) ∨
      renameMask σ.symm (pairRepresentative c) = complementMask (pairRepresentative (τ c))) :
    GoodMaskLaw (τ.symm d) (renamedLaw σ p) := by
  rcases hp with ⟨hpos, hnorm, heven, hbalanced, hdist, hother⟩
  refine ⟨fun m => hpos _, ?_, ?_, ?_, ?_, ?_⟩
  · change (∑ m, p (renameMaskEquiv σ.symm m)) = 1
    rw [(renameMaskEquiv σ.symm).sum_comp p]
    exact hnorm
  · intro m hm
    apply heven
    exact fun he => hm ((renameMask_even σ.symm m).mp he)
  · intro m
    change p (renameMask σ.symm m) = p (renameMask σ.symm (complementMask m))
    rw [renameMask_complement]
    exact hbalanced _
  · rw [renamedLaw_partitionMass σ p τ hτ, renamedLaw_emptyFull, τ.apply_symm_apply]
    exact hdist
  · intro c hc
    rw [renamedLaw_partitionMass σ p τ hτ, renamedLaw_emptyFull]
    apply hother
    intro he
    apply hc
    apply τ.injective
    rw [τ.apply_symm_apply]
    exact he

theorem GoodMaskLaw_renamed (σ : Equiv.Perm (Fin 4)) (p : MaskLaw) (d : Fin 3)
    (hp : GoodMaskLaw d p) :
    ∃ τ : Equiv.Perm (Fin 3), GoodMaskLaw (τ.symm d) (renamedLaw σ p) := by
  obtain ⟨τ, hτ⟩ := renameMask_induced_pair_permutation σ.symm
  exact ⟨τ, GoodMaskLaw_renamed_using σ p d hp τ hτ⟩

end AIMath.TSP

#print axioms AIMath.TSP.GoodMaskLaw_renamed
