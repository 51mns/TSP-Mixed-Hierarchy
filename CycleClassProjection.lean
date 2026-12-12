import CycleRateSelection
import CycleMaskBalance

namespace AIMath.TSP
open TSPCycleTransfer
open scoped BigOperators

/-- The class indexed by the end-pair convention. This function is used
    for the input masks and also as an index for the four code pairs. -/
def cycleCodeClass (m : Mask) : Fin 4 := cycleRateClass m

theorem cycleClassProjection {p : MaskLaw}
    (zeroOdd : ∀ m, ¬ EvenMask m → p m = 0) (c : Fin 4) :
    (∑ m, if cycleCodeClass m = c then p m else 0) =
      cycleFourAt (cycleParentClasses p) c := by
  have restrict : (∑ m ∈ evenMasks, if cycleCodeClass m = c then p m else 0) =
      ∑ m, if cycleCodeClass m = c then p m else 0 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro m _ hm
    simp [zeroOdd m (fun h => hm ((mem_evenMasks m).2 h))]
  rw [← restrict]
  unfold evenMasks
  repeat rw [Finset.sum_insert]
  all_goals first | rw [Finset.sum_singleton] | decide
  have ha : cycleCodeClass (maskOfCode 0) = 3 := by decide
  have hb : cycleCodeClass (maskOfCode 3) = 2 := by decide
  have hc : cycleCodeClass (maskOfCode 5) = 1 := by decide
  have hd : cycleCodeClass (maskOfCode 6) = 0 := by decide
  have he : cycleCodeClass (maskOfCode 9) = 0 := by decide
  have hf : cycleCodeClass (maskOfCode 10) = 1 := by decide
  have hg : cycleCodeClass (maskOfCode 12) = 2 := by decide
  have hh : cycleCodeClass (maskOfCode 15) = 3 := by decide
  fin_cases c <;>
    norm_num [Fin.ext_iff, ha, hb, hc, hd, he, hf, hg, hh, cycleFourAt, cycleParentClasses,
      partitionMass, emptyFullMass, maskProbabilityOfCode,
      show (2 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 1 from by decide]

/-- The child convention swaps the second and third code classes. -/
def cycleChildCodeClass (m : Mask) : Fin 4 :=
  Equiv.swap (1 : Fin 4) 2 (cycleCodeClass m)

theorem cycleChildClassProjection {p : MaskLaw}
    (zeroOdd : ∀ m, ¬ EvenMask m → p m = 0) (c : Fin 4) :
    (∑ m, if cycleChildCodeClass m = c then p m else 0) =
      cycleFourAt (cycleChildClasses p) c := by
  have he (m : Mask) : cycleChildCodeClass m = c ↔
      cycleCodeClass m = Equiv.swap (1 : Fin 4) 2 c := by
    exact (Equiv.swap (1 : Fin 4) 2).apply_eq_iff_eq_symm_apply
  simp_rw [he]
  rw [cycleClassProjection zeroOdd]
  fin_cases c <;> simp [cycleFourAt, cycleChildClasses, cycleParentClasses, Equiv.swap_apply_def]

theorem cycleChildClassMarginal_sum {k : ℕ} [NeZero k] (p : MaskLaw)
    (kernel : Mask → CycleLocal.CycleOutcome k → ℚ) (i : Fin k) (c : Fin 4) :
    cycleFourAt (cycleChildClasses (cycleChildMarginal p kernel i)) c =
      ∑ m, p m * ∑ o : CycleLocal.CycleOutcome k,
        if cycleChildCodeClass (cyclePredictedMask m o i) = c then kernel m o else 0 := by
  rw [← cycleChildClassProjection (cycleChildMarginal_zeroOdd p kernel i)]
  unfold cycleChildMarginal
  have hsum :
      (∑ m : Mask, if cycleChildCodeClass m = c then
        ∑ x : Mask × CycleLocal.CycleOutcome k, if cyclePredictedMask x.1 x.2 i = m then
          cycleJointProb p kernel x else 0 else 0) =
      ∑ x : Mask × CycleLocal.CycleOutcome k, if cycleChildCodeClass (cyclePredictedMask x.1 x.2 i) = c
        then cycleJointProb p kernel x else 0 := by
    trans ∑ m : Mask, ∑ x : Mask × CycleLocal.CycleOutcome k,
      if cyclePredictedMask x.1 x.2 i = m then
        if cycleChildCodeClass m = c then cycleJointProb p kernel x else 0 else 0
    · apply Finset.sum_congr rfl
      intro m _
      by_cases ho : cycleChildCodeClass m = c <;> simp [ho]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp
  rw [hsum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  change (if cycleChildCodeClass (cyclePredictedMask m o i) = c
      then p m * kernel m o else 0) =
      p m * (if cycleChildCodeClass (cyclePredictedMask m o i) = c then kernel m o else 0)
  rw [mul_ite, mul_zero]

theorem cycleClassWeighted_sum {p : MaskLaw}
    (zeroOdd : ∀ m, ¬ EvenMask m → p m = 0) (g : Fin 4 → ℚ) :
    (∑ m : Mask, p m * g (cycleCodeClass m)) =
      ∑ c : Fin 4, cycleFourAt (cycleParentClasses p) c * g c := by
  trans ∑ m : Mask, ∑ c : Fin 4, if cycleCodeClass m = c then p m * g c else 0
  · apply Finset.sum_congr rfl
    intro m _
    simp
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [← cycleClassProjection zeroOdd, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [ite_mul, zero_mul]

def cycleTransitionClass (a : Fin 4) (flips : Bool) : Fin 4 :=
  if a = 0 ∨ a = 1 then (if flips then 0 else 2) else (if flips then 1 else 3)

def cycleTransition (f : Four) (a c : Fin 4) : ℚ :=
  (if cycleTransitionClass a true = c then cycleFourAt f a else 0) +
  (if cycleTransitionClass a false = c then 1 - cycleFourAt f a else 0)

theorem cycleClassFlow_sum (p f : Four) (c : Fin 4) :
    (∑ a : Fin 4, cycleFourAt p a * cycleTransition f a c) = cycleFourAt (flow p f) c := by
  rw [Fin.sum_univ_four]
  fin_cases c <;>
    norm_num [Fin.ext_iff, cycleTransition, cycleTransitionClass,
      cycleFourAt, flow] <;> rfl

theorem cycleCodeClass_odd (m : Mask) :
    (cycleCodeClass m = 0 ∨ cycleCodeClass m = 1) ↔ (decodeCycleMask m).1 = true := by
  revert m
  decide

theorem cyclePredictedMask_transitionClass {k : ℕ} [NeZero k]
    (m : Mask) (o : CycleLocal.CycleOutcome k) (i : Fin k) :
    cycleChildCodeClass (cyclePredictedMask m o i) =
      cycleTransitionClass (cycleCodeClass m)
        (decide (i ∈ CycleLocal.cycleOutcomeFlips k (cycleMaskParity m) o)) := by
  have table : ∀ mode left flip : Bool,
      cycleChildCodeClass (CycleLocal.childMask mode left (Bool.xor left flip)) =
        (if mode then (if flip then 0 else 2) else (if flip then 1 else 3)) := by decide
  have hx := cycleCodeClass_odd m
  unfold cyclePredictedMask CycleLocal.childMaskOfFlips CycleLocal.parityAfter cycleTransitionClass
  change cycleChildCodeClass (CycleLocal.childMask (decodeCycleMask m).1 _
    (Bool.xor _ (decide (i ∈ CycleLocal.cycleOutcomeFlips k (cycleMaskParity m) o)))) = _
  simp only [table, hx]

end AIMath.TSP

#print axioms AIMath.TSP.cycleClassProjection
#print axioms AIMath.TSP.cycleChildClassProjection
