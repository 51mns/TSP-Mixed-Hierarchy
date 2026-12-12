import CycleOutcomeGraph
import OutcomeTransfer

namespace AIMath.TSP
open CycleLocal
open scoped BigOperators

def cycleJointProb {k : ℕ} [NeZero k] (p : MaskLaw)
    (kernel : Mask → CycleOutcome k → ℚ) (x : Mask × CycleOutcome k) : ℚ :=
  p x.1 * kernel x.1 x.2

/-- Package the distribution on flip sets and the common tie coin into the
    uniform local-transfer interface, using its actual edge multiplicities. -/
noncomputable def cycleKernelTransfer {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {p : MaskLaw} (hp : GoodMaskLaw 0 p) (kernel : Mask → CycleOutcome k → ℚ)
    (nonnegative : ∀ m o, 0 ≤ kernel m o)
    (normalized : ∀ m, EvenMask m → ∑ o, kernel m o = 1)
    (marginal : ∀ i : Fin k, GoodMaskLaw 1 (fun m =>
      ∑ x : Mask × CycleOutcome k,
        if (let b := decodeCycleMask x.1
            childMaskOfFlips b.1 b.2.1
              (cycleOutcomeFlips k (Bool.xor b.2.1 b.2.2) x.2) i) = m
        then cycleJointProb p kernel x else 0))
    (budget : ∀ e : CycleEdgeIndex k,
      (∑ x : Mask × CycleOutcome k,
        cycleJointProb p kernel x * ((sampleCycleVector x.1 x.2 e).val : ℚ)) ≤ 2 / 3) :
    LocalTransferLaw p (fun _ : Fin k => 1) cyclePatternChildMask
      (fun (m : CycleVector k) e => (m e).val) cyclePatternLegal := by
  classical
  let sample (x : Mask × CycleOutcome k) := sampleCycleVector x.1 x.2
  let w : LocalTransferLaw p (fun _ : Fin k => 1)
      (fun i m x => cyclePatternChildMask i m (sample x))
      (fun x e => (sample x e).val)
      (fun m x => cyclePatternLegal m (sample x)) :=
    LocalTransferLaw.ofOutcomes (cycleJointProb p kernel) Prod.fst p _ _ _ _
      (fun x => mul_nonneg (hp.1 _) (nonnegative _ _))
      (by
        intro m
        rw [Fintype.sum_prod_type]
        change (∑ m', ∑ o, if m' = m then p m' * kernel m' o else 0) = p m
        rw [Finset.sum_eq_single m]
        · simp only [if_true, ← Finset.mul_sum]
          by_cases he : EvenMask m
          · rw [normalized m he, mul_one]
          · simp [hp.2.2.1 _ he]
        · intro m' _ hm'
          simp [hm']
        · simp)
      (fun x _ => sampleCycleVector_legal x.1 x.2)
      (by
        intro i
        have heq : (fun m => ∑ x : Mask × CycleOutcome k,
            if cyclePatternChildMask i x.1 (sample x) = m
            then cycleJointProb p kernel x else 0) =
            (fun m => ∑ x : Mask × CycleOutcome k,
            if (let b := decodeCycleMask x.1
                childMaskOfFlips b.1 b.2.1
                  (cycleOutcomeFlips k (Bool.xor b.2.1 b.2.2) x.2) i) = m
            then cycleJointProb p kernel x else 0) := by
          funext m
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : EvenMask x.1
          · rw [show cyclePatternChildMask i x.1 (sample x) = _ from
              sampleCycleVector_child hk x.1 h x.2 i]
          · simp [cycleJointProb, hp.2.2.1 _ h]
        rw [heq]
        exact marginal i)
      budget
  exact w.pushOutcome sample cyclePatternChildMask (fun m e => (m e).val)
    cyclePatternLegal (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ h => h)

end AIMath.TSP

#print axioms AIMath.TSP.cycleKernelTransfer
