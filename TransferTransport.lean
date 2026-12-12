import LocalTransfer

/-!
Outcome aggregation and convex combination for the common local-transfer
interface. Aggregation retains the incoming mask, child masks, edge uses and
positive-support legality while replacing the finite outcome alphabet.
-/
namespace AIMath.TSP
open scoped BigOperators

variable {I E M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]

def pushOutcomeWeights (weights : Mask → M → ℚ) (f : M → N) (p : Mask) (n : N) : ℚ :=
  ∑ m, if f m = n then weights p m else 0

theorem pushOutcome_expectation (weights : Mask → M → ℚ) (f : M → N)
    (p : Mask) (g : N → ℚ) :
    (∑ n, pushOutcomeWeights weights f p n * g n) = ∑ m, weights p m * g (f m) := by
  unfold pushOutcomeWeights
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Merge any number of source outcomes with the same target representation.
    The assumptions concern actual values on mapped source outcomes. -/
noncomputable def LocalTransferLaw.pushOutcome
    {p : MaskLaw} {distinguished : I → Fin 3}
    {nextMask : I → Mask → M → Mask} {use : M → E → ℕ} {legal : Mask → M → Prop}
    (source : LocalTransferLaw p distinguished nextMask use legal)
    (f : M → N) (targetMask : I → Mask → N → Mask)
    (targetUse : N → E → ℕ) (targetLegal : Mask → N → Prop)
    (hMask : ∀ i p m, targetMask i p (f m) = nextMask i p m)
    (hUse : ∀ m e, targetUse (f m) e = use m e)
    (hLegal : ∀ p m, legal p m → targetLegal p (f m)) :
    LocalTransferLaw p distinguished targetMask targetUse targetLegal where
  weights := pushOutcomeWeights source.weights f
  nonneg := by
    intro p n
    apply Finset.sum_nonneg
    intro m _
    split_ifs
    · exact source.nonneg p m
    · exact le_rfl
  row := by
    intro p
    have h := pushOutcome_expectation source.weights f p (fun _ => 1)
    simpa using h.trans (by simpa using source.row p)
  support := by
    intro p n hp
    obtain ⟨m, _, hm⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun m _ => show 0 ≤ (if f m = n then source.weights p m else 0) by
        split_ifs
        · exact source.nonneg p m
        · exact le_rfl)).mp hp
    by_cases he : f m = n
    · have hpositive : 0 < source.weights p m := by simpa [he] using hm
      simpa [he] using hLegal p m (source.support p m hpositive)
    · simp [he] at hm
  child := by
    intro i
    have heq :
        (fun m => ∑ p', ∑ n, if targetMask i p' n = m then
          pushOutcomeWeights source.weights f p' n else 0) =
        (fun m => ∑ p', ∑ o, if nextMask i p' o = m then source.weights p' o else 0) := by
      funext m
      apply Finset.sum_congr rfl
      intro p' _
      have h := pushOutcome_expectation source.weights f p'
        (fun n => if targetMask i p' n = m then 1 else 0)
      simpa [mul_ite, hMask] using h
    rw [heq]
    exact source.child i
  bounded := by
    intro e
    have heq : (∑ p', ∑ n, pushOutcomeWeights source.weights f p' n * (targetUse n e : ℚ)) =
        ∑ p', ∑ m, source.weights p' m * (use m e : ℚ) := by
      apply Finset.sum_congr rfl
      intro p' _
      simpa [hUse] using pushOutcome_expectation source.weights f p' (fun n => (targetUse n e : ℚ))
    rw [heq]
    exact source.bounded e

/-- Convex mixture of full parity-mask distributions. -/
def mixMaskLaws (a : ℚ) (p q : MaskLaw) : MaskLaw :=
  fun m => a * p m + (1 - a) * q m

theorem partitionMass_mix (a : ℚ) (p q : MaskLaw) (c : Fin 3) :
    partitionMass (mixMaskLaws a p q) c = a * partitionMass p c + (1 - a) * partitionMass q c := by
  unfold partitionMass maskProbabilityOfCode mixMaskLaws
  ring

theorem emptyFullMass_mix (a : ℚ) (p q : MaskLaw) :
    emptyFullMass (mixMaskLaws a p q) = a * emptyFullMass p + (1 - a) * emptyFullMass q := by
  unfold emptyFullMass maskProbabilityOfCode mixMaskLaws
  ring

theorem GoodMaskLaw.mix {d : Fin 3} {p q : MaskLaw} (hp : GoodMaskLaw d p)
    (hq : GoodMaskLaw d q) {a : ℚ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    GoodMaskLaw d (mixMaskLaws a p q) := by
  rcases hp with ⟨hp0, hp1, hpOdd, hpComp, hpDist, hpOther⟩
  rcases hq with ⟨hq0, hq1, hqOdd, hqComp, hqDist, hqOther⟩
  have hrest : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    exact add_nonneg (mul_nonneg ha (hp0 m)) (mul_nonneg hrest (hq0 m))
  · simp only [mixMaskLaws, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1]
    ring
  · intro m hm
    simp [mixMaskLaws, hpOdd m hm, hqOdd m hm]
  · intro m
    simp only [mixMaskLaws, hpComp m, hqComp m]
  · rw [partitionMass_mix, emptyFullMass_mix]
    nlinarith only [congrArg (a * ·) hpDist, congrArg ((1 - a) * ·) hqDist]
  · intro c hc
    rw [partitionMass_mix, emptyFullMass_mix]
    nlinarith only [mul_le_mul_of_nonneg_left (hpOther c hc) ha,
      mul_le_mul_of_nonneg_left (hqOther c hc) hrest]

/-- Mix two local laws for the same node and outcome semantics. -/
noncomputable def LocalTransferLaw.mix
    {p q : MaskLaw} {distinguished : I → Fin 3}
    {nextMask : I → Mask → M → Mask} {use : M → E → ℕ} {legal : Mask → M → Prop}
    (first : LocalTransferLaw p distinguished nextMask use legal)
    (second : LocalTransferLaw q distinguished nextMask use legal)
    (a : ℚ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    LocalTransferLaw (mixMaskLaws a p q) distinguished nextMask use legal where
  weights := fun p' m => a * first.weights p' m + (1 - a) * second.weights p' m
  nonneg := fun p' m => add_nonneg (mul_nonneg ha (first.nonneg p' m))
    (mul_nonneg (sub_nonneg.mpr ha1) (second.nonneg p' m))
  row := by
    intro p'
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, first.row, second.row, mixMaskLaws]
  support := by
    intro p' m hp
    by_cases hfirst : 0 < first.weights p' m
    · exact first.support p' m hfirst
    · have hsecond : 0 < second.weights p' m := by
        have hrest : 0 ≤ 1 - a := sub_nonneg.mpr ha1
        have hfirst0 : first.weights p' m = 0 := le_antisymm (le_of_not_gt hfirst) (first.nonneg p' m)
        rw [hfirst0, mul_zero, zero_add] at hp
        by_contra! hsecond
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hrest hsecond)) hp
      exact second.support p' m hsecond
  child := by
    intro i
    have heq : (fun m => ∑ p', ∑ o, if nextMask i p' o = m then
        a * first.weights p' o + (1 - a) * second.weights p' o else 0) =
      mixMaskLaws a
        (fun m => ∑ p', ∑ o, if nextMask i p' o = m then first.weights p' o else 0)
        (fun m => ∑ p', ∑ o, if nextMask i p' o = m then second.weights p' o else 0) := by
      funext m
      simp only [mixMaskLaws, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p' _
      apply Finset.sum_congr rfl
      intro o _
      split_ifs <;> ring
    rw [heq]
    exact (first.child i).mix (second.child i) ha ha1
  bounded := by
    intro e
    have heq : (∑ p', ∑ m, (a * first.weights p' m + (1 - a) * second.weights p' m) *
        (use m e : ℚ)) =
      a * (∑ p', ∑ m, first.weights p' m * (use m e : ℚ)) +
        (1 - a) * (∑ p', ∑ m, second.weights p' m * (use m e : ℚ)) := by
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
    rw [heq]
    nlinarith only [mul_le_mul_of_nonneg_left (first.bounded e) ha,
      mul_le_mul_of_nonneg_left (second.bounded e) (sub_nonneg.mpr ha1)]

end AIMath.TSP

#print axioms AIMath.TSP.LocalTransferLaw.pushOutcome
#print axioms AIMath.TSP.GoodMaskLaw.mix
#print axioms AIMath.TSP.LocalTransferLaw.mix
