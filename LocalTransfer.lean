import Gluing
import PortInvariant
import RootDistribution
import Mathlib.Data.Fintype.Pi

namespace AIMath.TSP

open scoped BigOperators
open TSPCycleTransfer

abbrev Mask := Fin 4 → Bool
abbrev MaskLaw := Mask → ℚ

def maskOf (mult : Fin 4 → ℕ) : Mask := fun i => decide (mult i % 2 = 1)
def maskCode (mask : Mask) : ℕ := ∑ i : Fin 4, if mask i then 2 ^ i.val else 0
def maskOfCode (code : ℕ) : Mask := fun i => decide (code / 2 ^ i.val % 2 = 1)
def maskSet (mask : Mask) : Finset (Fin 4) := Finset.univ.filter (fun i => mask i = true)
def complementMask (mask : Mask) : Mask := fun i => !(mask i)
def EvenMask (mask : Mask) : Prop := (maskSet mask).card % 2 = 0

theorem maskOfCode_maskCode : ∀ m : Mask, maskOfCode (maskCode m) = m := by decide

theorem maskCode_lt : ∀ m : Mask, maskCode m < 16 := by decide

theorem maskCode_complement : ∀ m : Mask, maskCode (complementMask m) = 15 - maskCode m := by
  decide

theorem evenMask_iff_code : ∀ m : Mask, EvenMask m ↔
    maskCode m ∈ ({0, 3, 5, 6, 9, 10, 12, 15} : Finset ℕ) := by
  unfold EvenMask
  decide

theorem maskSet_injective : Function.Injective maskSet := by
  intro a b h
  funext i
  have hm : a i = true ↔ b i = true := by
    have hmem : i ∈ maskSet a ↔ i ∈ maskSet b := by rw [h]
    simpa [maskSet] using hmem
  cases ha : a i <;> cases hb : b i <;> simp_all

def maskProbabilityOfCode (p : MaskLaw) (n : ℕ) : ℚ := p (maskOfCode n)

def partitionMass (p : MaskLaw) (c : Fin 3) : ℚ :=
  let n := if c = 0 then 3 else if c = 1 then 5 else 6
  maskProbabilityOfCode p n + maskProbabilityOfCode p (15 - n)

def emptyFullMass (p : MaskLaw) : ℚ :=
  maskProbabilityOfCode p 0 + maskProbabilityOfCode p 15

/-- Class indices 0, 1 and 2 represent the three partitions into two pairs.
    The condition is invariant under exchanging the two nondistinguished classes. -/
def GoodMaskLaw (distinguished : Fin 3) (p : MaskLaw) : Prop :=
  (∀ m, 0 ≤ p m) ∧ (∑ m, p m) = 1 ∧
    (∀ m, ¬ EvenMask m → p m = 0) ∧ (∀ m, p m = p (complementMask m)) ∧
    partitionMass p distinguished + emptyFullMass p = 1 / 3 ∧
    ∀ c, c ≠ distinguished → 1 / 3 ≤ partitionMass p c + emptyFullMass p

def rootMask (outcome : RootDistribution.Pair) : Mask :=
  maskOf (RootDistribution.multiplicity outcome)

theorem rootMask_set (outcome : RootDistribution.Pair) :
    maskSet (rootMask outcome) = outcome.val := by
  simpa [rootMask, maskSet, maskOf] using RootDistribution.parity_mask outcome

def rootMaskLaw (m : Mask) : ℚ := if (maskSet m).card = 2 then 1 / 6 else 0

theorem rootMaskLaw_is_marginal :
    TSPGluing.marginal RootDistribution.probability rootMask = rootMaskLaw := by
  funext m
  unfold rootMaskLaw
  rw [← RootDistribution.all_mask_probabilities]
  unfold TSPGluing.marginal RootDistribution.maskProbability
  apply Finset.sum_congr rfl
  intro outcome _
  have he : rootMask outcome = m ↔ outcome.val = maskSet m := by
    rw [← rootMask_set outcome]
    exact ⟨congrArg maskSet, fun h => maskSet_injective h⟩
  simp [he]

theorem rootMaskLaw_good (c : Fin 3) : GoodMaskLaw c rootMaskLaw := by
  have hnorm : (∑ m, rootMaskLaw m) = 1 := by
    rw [← rootMaskLaw_is_marginal]
    unfold TSPGluing.marginal
    rw [Finset.sum_comm]
    simpa using RootDistribution.normalized
  have hbal : ∀ m : Mask, (maskSet m).card = 2 ↔
      (maskSet (complementMask m)).card = 2 := by decide
  have two (n : ℕ) (hn : n ∈ ({3, 5, 6, 9, 10, 12} : Finset ℕ)) :
      (maskSet (maskOfCode n)).card = 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h3 := two 3 (by decide)
  have h5 := two 5 (by decide)
  have h6 := two 6 (by decide)
  have h9 := two 9 (by decide)
  have h10 := two 10 (by decide)
  have h12 := two 12 (by decide)
  have hclass : ∀ d : Fin 3, partitionMass rootMaskLaw d = 1 / 3 := by
    intro d
    fin_cases d <;> norm_num [partitionMass, maskProbabilityOfCode, rootMaskLaw,
      h3, h5, h6, h9, h10, h12]
  have hEmpty : (maskSet (maskOfCode 0)).card ≠ 2 := by decide
  have hFull : (maskSet (maskOfCode 15)).card ≠ 2 := by decide
  have hzero : emptyFullMass rootMaskLaw = 0 := by
    norm_num [emptyFullMass, maskProbabilityOfCode, rootMaskLaw, hEmpty, hFull]
  refine ⟨?_, hnorm, ?_, ?_, ?_, ?_⟩
  · intro m
    unfold rootMaskLaw
    split_ifs <;> norm_num
  · intro m hm
    apply if_neg
    intro ht
    exact hm (by simp [EvenMask, ht])
  · intro m
    simp only [rootMaskLaw, hbal m]
  · rw [hclass, hzero, add_zero]
  · intro d _
    rw [hclass, hzero, add_zero]

def portParity (mult : Fin 4 → ℕ) : ℕ := ∑ i : Fin 4, mult i % 2

theorem evenMask_maskOf_iff (mult : Fin 4 → ℕ) :
    EvenMask (maskOf mult) ↔ portParity mult % 2 = 0 := by
  have hcount : (maskSet (maskOf mult)).card = portParity mult := by
    unfold maskSet portParity
    have hs := Finset.natCast_card_filter (fun i => maskOf mult i = true) Finset.univ (R := ℕ)
    refine hs.trans (Finset.sum_congr rfl ?_)
    intro i _
    by_cases hi : mult i % 2 = 1
    · simp [maskOf, hi]
    · have hz : mult i % 2 = 0 := by omega
      simp [maskOf, hz]
  simp [EvenMask, hcount]

/-- A local joint law on the actual incoming mask and the newly sampled
    outcome. The row constraint permits conditional sampling against the
    correlated global history. -/
structure LocalTransferLaw {I E M : Type*} [Fintype M]
    (p : MaskLaw) (distinguished : I → Fin 3)
    (nextMask : I → Mask → M → Mask) (use : M → E → ℕ)
    (legal : Mask → M → Prop) where
  weights : Mask → M → ℚ
  nonneg : ∀ m o, 0 ≤ weights m o
  row : ∀ m, (∑ o, weights m o) = p m
  support : ∀ m o, 0 < weights m o → legal m o
  child : ∀ i, GoodMaskLaw (distinguished i)
    (fun m => ∑ p', ∑ o, if nextMask i p' o = m then weights p' o else 0)
  bounded : ∀ e, (∑ p', ∑ o, weights p' o * (use o e : ℚ)) ≤ 2 / 3

end AIMath.TSP

#print axioms AIMath.TSP.rootMaskLaw_is_marginal
#print axioms AIMath.TSP.rootMaskLaw_good
#print axioms AIMath.TSP.evenMask_maskOf_iff
