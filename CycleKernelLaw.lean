import CycleMaskBalance
import CycleEdgeBudget

namespace AIMath.TSP
open CycleLocal TSPCycleTransfer

/-- A symmetric choice of flip mixture with the admissible class flow is
    enough for a full arbitrary-length cycle transfer. -/
noncomputable def cycleTransferOfTheta {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {p : MaskLaw} (hp : GoodMaskLaw 0 p) (theta : Mask → ℚ)
    (range : ∀ m, 0 ≤ theta m ∧ theta m ≤ 1)
    (symmetric : ∀ m, theta (complementMask m) = theta m)
    (flow : ∀ i : Fin k, Admissible
      (cycleChildClasses (cycleChildMarginal p
        (fun m => cycleOutcomeWeight (theta m)) i))) :
    LocalTransferLaw p (fun _ : Fin k => 1) cyclePatternChildMask
      (fun (m : CycleVector k) e => (m e).val) cyclePatternLegal := by
  let kernel : Mask → CycleOutcome k → ℚ := fun m => cycleOutcomeWeight (theta m)
  have hn (m : Mask) (o : CycleOutcome k) : 0 ≤ kernel m o :=
    cycleOutcomeWeight_nonneg (theta m) (range m).1 (range m).2 o
  have hz (m : Mask) : ∑ o, kernel m o = 1 := cycleOutcomeWeight_normalized _
  have hs (m : Mask) (o : CycleOutcome k) : kernel (complementMask m) o = kernel m o := by
    simp only [kernel, symmetric]
  exact cycleKernelTransfer hk hp kernel hn (fun m _ => hz m)
    (fun i => cycleChildMarginal_good hp kernel hn (fun m _ => hz m) hs i (flow i))
    (fun e => (cycle_edge_expectation_two_thirds hp theta (fun m _ => symmetric m) e).le)

end AIMath.TSP

#print axioms AIMath.TSP.cycleTransferOfTheta
