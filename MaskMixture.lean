import MaskTransport
import TransferTransport
import PortInvariant
import Mathlib.Algebra.BigOperators.Fin

namespace AIMath.TSP

open scoped BigOperators
open TSPCycleTransfer

def classMasses (p : MaskLaw) : Four :=
  ⟨partitionMass p 0, partitionMass p 1, partitionMass p 2, emptyFullMass p⟩

/-- A complementary-balanced mask law with the indicated class masses. -/
def classLaw (p : Four) (m : Mask) : ℚ :=
  let n := maskCode m
  if n = 3 ∨ n = 12 then p.first / 2
  else if n = 5 ∨ n = 10 then p.second / 2
  else if n = 6 ∨ n = 9 then p.distinguished / 2
  else if n = 0 ∨ n = 15 then p.fourth / 2
  else 0

def evenMasks : Finset Mask :=
  {maskOfCode 0, maskOfCode 3, maskOfCode 5, maskOfCode 6,
    maskOfCode 9, maskOfCode 10, maskOfCode 12, maskOfCode 15}

theorem mem_evenMasks : ∀ m, m ∈ evenMasks ↔ EvenMask m := by
  unfold EvenMask
  decide

private theorem maskCode_maskOfCode (i : Fin 16) :
    maskCode (maskOfCode i.val) = i.val := by revert i; decide

theorem mass_equals_class_sum {d : Fin 3} {p : MaskLaw} (hp : GoodMaskLaw d p) :
    (classMasses p).first + (classMasses p).second +
      (classMasses p).distinguished + (classMasses p).fourth = 1 := by
  have hone := hp.2.1
  have hsum : (∑ m ∈ evenMasks, p m) = ∑ m, p m := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro m _ hm
    exact hp.2.2.1 m (fun he => hm ((mem_evenMasks m).2 he))
  rw [hone] at hsum
  have ht : (∑ m ∈ evenMasks, p m) =
      p (maskOfCode 0) + (p (maskOfCode 3) + (p (maskOfCode 5) + (p (maskOfCode 6) +
      (p (maskOfCode 9) + (p (maskOfCode 10) + (p (maskOfCode 12) + p (maskOfCode 15))))))) := by
    unfold evenMasks
    repeat rw [Finset.sum_insert]
    all_goals first | rw [Finset.sum_singleton] | decide
  rw [ht] at hsum
  have d20 : (2 : Fin 3) ≠ 0 := by decide
  have d21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [classMasses, partitionMass, emptyFullMass, maskProbabilityOfCode, d20, d21]
  linarith only [hsum]

theorem goodMaskLaw_canonicalMasses {p : MaskLaw} (hp : GoodMaskLaw 2 p) :
    Admissible (classMasses p) := by
  have hsum := mass_equals_class_sum hp
  have h2 := hp.2.2.2.2.1
  have h0 := hp.2.2.2.2.2 0 (by decide)
  have h1 := hp.2.2.2.2.2 1 (by decide)
  refine ⟨?_, ?_, ?_, ?_, hsum, ?_, h0, h1⟩
  · exact add_nonneg (hp.1 _) (hp.1 _)
  · exact add_nonneg (hp.1 _) (hp.1 _)
  · exact add_nonneg (hp.1 _) (hp.1 _)
  · exact add_nonneg (hp.1 _) (hp.1 _)
  · change (classMasses p).distinguished + (classMasses p).fourth = 1 / 3 at h2
    linarith

set_option maxHeartbeats 2000000 in
theorem goodMaskLaw_reconstruct {d : Fin 3} {p : MaskLaw} (hp : GoodMaskLaw d p) :
    p = classLaw (classMasses p) := by
  have hbalance := hp.2.2.2.1
  have h0 : p (maskOfCode 0) = p (maskOfCode 15) :=
    (hbalance _).trans (congrArg p (by decide))
  have h3 : p (maskOfCode 3) = p (maskOfCode 12) :=
    (hbalance _).trans (congrArg p (by decide))
  have h5 : p (maskOfCode 5) = p (maskOfCode 10) :=
    (hbalance _).trans (congrArg p (by decide))
  have h6 : p (maskOfCode 6) = p (maskOfCode 9) :=
    (hbalance _).trans (congrArg p (by decide))
  have hm (i : Fin 16) : p (maskOfCode i.val) = classLaw (classMasses p) (maskOfCode i.val) := by
    have hOdd : i.val ∉ ({0, 3, 5, 6, 9, 10, 12, 15} : Finset ℕ) →
        p (maskOfCode i.val) = 0 := by
      intro h
      apply hp.2.2.1
      intro he
      exact h (maskCode_maskOfCode i ▸ (evenMask_iff_code _).1 he)
    unfold classLaw
    rw [maskCode_maskOfCode]
    have d20 : (2 : Fin 3) ≠ 0 := by decide
    have d21 : (2 : Fin 3) ≠ 1 := by decide
    fin_cases i <;>
      norm_num [classMasses, partitionMass, emptyFullMass, maskProbabilityOfCode,
        Finset.mem_insert, Finset.mem_singleton, d20, d21] at hOdd ⊢ <;>
      first | exact hOdd | linarith only [h0, h3, h5, h6]
  funext m
  let i : Fin 16 := ⟨maskCode m, maskCode_lt m⟩
  simpa [i, maskOfCode_maskCode] using hm i

theorem classLaw_mix (a b c : ℚ) (p q r : Four) (m : Mask) :
    classLaw (mixClasses a b c p q r) m =
      a * classLaw p m + b * classLaw q m + c * classLaw r m := by
  unfold classLaw
  dsimp [mixClasses]
  split_ifs <;> ring

/-- Any good incoming law with canonical distinguished class is the same
    convex mixture of the three full mask laws as of their class masses. -/
theorem goodMaskLaw_vertex_mixture {p : MaskLaw} (hp : GoodMaskLaw 2 p) :
    ∃ a b c : ℚ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      ∀ m, p m = a * classLaw rootA m + b * classLaw rootB m + c * classLaw rootC m := by
  obtain ⟨a, b, c, ha, hb, hc, hunit, hmix⟩ :=
    admissible_barycentric (classMasses p) (goodMaskLaw_canonicalMasses hp)
  refine ⟨a, b, c, ha, hb, hc, hunit, fun m => ?_⟩
  calc
    p m = classLaw (classMasses p) m := congrFun (goodMaskLaw_reconstruct hp) m
    _ = _ := by rw [hmix, classLaw_mix]

/-- Three concrete local laws give a transfer for every specified convex
    mixture of their full incoming mask laws. -/
noncomputable def LocalTransferLaw.ofVertexMixture
    {I E M : Type*} [Fintype M] {p pA pB pC : MaskLaw}
    {d : I → Fin 3} {next : I → Mask → M → Mask} {use : M → E → ℕ}
    {legal : Mask → M → Prop}
    (witnesses : ∃ a b c : ℚ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      ∀ m, p m = a * pA m + b * pB m + c * pC m)
    (A : LocalTransferLaw pA d next use legal)
    (B : LocalTransferLaw pB d next use legal)
    (C : LocalTransferLaw pC d next use legal) :
    LocalTransferLaw p d next use legal := by
  classical
  let a := witnesses.choose
  let b := witnesses.choose_spec.choose
  let c := witnesses.choose_spec.choose_spec.choose
  obtain ⟨ha, hb, hc, hunit, heq⟩ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      ∀ m, p m = a * pA m + b * pB m + c * pC m :=
    witnesses.choose_spec.choose_spec.choose_spec
  by_cases hz : b + c = 0
  · have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have ha1 : a = 1 := by linarith
    have h : p = pA := by
      funext m
      simpa [ha1, hb0, hc0] using heq m
    exact h.symm ▸ A
  · have hpos : 0 < b + c := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm hz)
    let t : ℚ := b / (b + c)
    have ht : 0 ≤ t := div_nonneg hb (le_of_lt hpos)
    have ht1 : t ≤ 1 := (div_le_one hpos).2 (by linarith)
    have ha1 : a ≤ 1 := by linarith
    have hrest : 1 - a = b + c := by linarith
    have htB : (b + c) * t = b := by
      dsimp [t]
      field_simp
    have htC : (b + c) * (1 - t) = c := by linarith only [htB]
    let mix := A.mix (B.mix C t ht ht1) a ha ha1
    have h : mixMaskLaws a pA (mixMaskLaws t pB pC) = p := by
      funext m
      rw [heq m]
      simp only [mixMaskLaws, hrest, mul_add, ← mul_assoc, htB, htC, add_assoc]
    exact h ▸ mix

/-- Three compatible certificate laws suffice for an arbitrary canonical
    incoming law. All outcomes live on the same target multiplicity type. -/
noncomputable def LocalTransferLaw.ofCanonicalVertices
    {I E M : Type*} [Fintype M] {p : MaskLaw}
    {d : I → Fin 3} {next : I → Mask → M → Mask} {use : M → E → ℕ}
    {legal : Mask → M → Prop} (hp : GoodMaskLaw 2 p)
    (A : LocalTransferLaw (classLaw rootA) d next use legal)
    (B : LocalTransferLaw (classLaw rootB) d next use legal)
    (C : LocalTransferLaw (classLaw rootC) d next use legal) :
    LocalTransferLaw p d next use legal :=
  LocalTransferLaw.ofVertexMixture (goodMaskLaw_vertex_mixture hp) A B C

end AIMath.TSP

#print axioms AIMath.TSP.goodMaskLaw_vertex_mixture
#print axioms AIMath.TSP.LocalTransferLaw.ofCanonicalVertices
