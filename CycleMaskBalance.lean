import CycleKernelTransfer
import CycleClassLaw

namespace AIMath.TSP
open CycleLocal TSPCycleTransfer
open scoped BigOperators

def cyclePredictedMask {k : ℕ} [NeZero k] (p : Mask) (o : CycleOutcome k) (i : Fin k) : Mask :=
  let b := decodeCycleMask p
  childMaskOfFlips b.1 b.2.1
    (cycleOutcomeFlips k (Bool.xor b.2.1 b.2.2) o) i

def cycleChildMarginal {k : ℕ} [NeZero k] (p : MaskLaw)
    (kernel : Mask → CycleOutcome k → ℚ) (i : Fin k) : MaskLaw :=
  fun m => ∑ x : Mask × CycleOutcome k,
    if cyclePredictedMask x.1 x.2 i = m then cycleJointProb p kernel x else 0

theorem complementMask_involutive : Function.Involutive complementMask := by
  intro m
  funext i
  simp [complementMask]

def complementMaskEquiv : Mask ≃ Mask :=
  Function.Involutive.toPerm complementMask complementMask_involutive

private theorem xor_not_left (a b : Bool) : Bool.xor (!a) b = !(Bool.xor a b) := by
  cases a <;> cases b <;> rfl

private theorem xor_not_both (a b : Bool) : Bool.xor (!a) (!b) = Bool.xor a b := by
  cases a <;> cases b <;> rfl

private theorem childMask_flipBoth (mode left right : Bool) :
    childMask mode (!left) (!right) = complementMask (childMask mode left right) := by
  revert mode left right
  decide

theorem cyclePredictedMask_complement {k : ℕ} [NeZero k]
    (p : Mask) (o : CycleOutcome k) (i : Fin k) :
    cyclePredictedMask (complementMask p) o i =
      complementMask (cyclePredictedMask p o i) := by
  unfold cyclePredictedMask
  rw [decodeCycleMask_complement]
  dsimp only
  rw [xor_not_both]
  unfold childMaskOfFlips parityAfter parityBefore
  simp only [xor_not_left, childMask_flipBoth]

theorem cyclePredictedMask_even {k : ℕ} [NeZero k]
    (m : Mask) (o : CycleOutcome k) (i : Fin k) : EvenMask (cyclePredictedMask m o i) :=
  childMaskOfFlips_even _ _ _ _

theorem cycleChildMarginal_zeroOdd {k : ℕ} [NeZero k] (p : MaskLaw)
    (kernel : Mask → CycleOutcome k → ℚ) (i : Fin k) (m : Mask) (hm : ¬ EvenMask m) :
    cycleChildMarginal p kernel i m = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  have hne : cyclePredictedMask x.1 x.2 i ≠ m :=
    fun heq => hm (heq ▸ cyclePredictedMask_even x.1 x.2 i)
  simp [hne]

theorem cycleChildMarginal_good {k : ℕ} [NeZero k] {p : MaskLaw}
    (hp : GoodMaskLaw 0 p) (kernel : Mask → CycleOutcome k → ℚ)
    (nonnegative : ∀ m o, 0 ≤ kernel m o)
    (normalized : ∀ m, EvenMask m → ∑ o, kernel m o = 1)
    (symmetric : ∀ m o, kernel (complementMask m) o = kernel m o)
    (i : Fin k) (flow : Admissible (cycleChildClasses (cycleChildMarginal p kernel i))) :
    GoodMaskLaw 1 (cycleChildMarginal p kernel i) := by
  classical
  apply cycleChildClasses_good _ _ _ _ flow
  · intro m
    apply Finset.sum_nonneg
    intro x _
    split_ifs
    · exact mul_nonneg (hp.1 _) (nonnegative _ _)
    · exact le_rfl
  · unfold cycleChildMarginal
    rw [Finset.sum_comm]
    have hsum : (∑ x : Mask × CycleOutcome k, ∑ m : Mask,
        if cyclePredictedMask x.1 x.2 i = m then cycleJointProb p kernel x else 0) =
        ∑ x : Mask × CycleOutcome k, cycleJointProb p kernel x := by
      apply Finset.sum_congr rfl
      intro x _
      simp
    rw [hsum, Fintype.sum_prod_type]
    calc
      _ = ∑ m, p m := by
        apply Finset.sum_congr rfl
        intro m _
        change (∑ o, p m * kernel m o) = p m
        rw [← Finset.mul_sum]
        by_cases h : EvenMask m
        · rw [normalized m h, mul_one]
        · simp [hp.2.2.1 _ h]
      _ = 1 := hp.2.1
  · exact cycleChildMarginal_zeroOdd p kernel i
  · intro m
    unfold cycleChildMarginal
    let f : Mask × CycleOutcome k → ℚ := fun x =>
      if cyclePredictedMask x.1 x.2 i = complementMask m then cycleJointProb p kernel x else 0
    change _ = ∑ x, f x
    rw [← (Equiv.prodCongr complementMaskEquiv (Equiv.refl (CycleOutcome k))).sum_comp f]
    apply Finset.sum_congr rfl
    intro x _
    change _ = (if cyclePredictedMask (complementMask x.1) x.2 i = complementMask m then
      cycleJointProb p kernel (complementMask x.1, x.2) else 0)
    simp only [cyclePredictedMask_complement, complementMask_involutive.injective.eq_iff,
      cycleJointProb, hp.2.2.2.1 (complementMask x.1), complementMask_involutive x.1,
      symmetric]

end AIMath.TSP

#print axioms AIMath.TSP.cycleChildMarginal_good
