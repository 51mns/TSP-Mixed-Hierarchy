import CycleClassProjection
import CycleVertexTransfer

namespace AIMath.TSP
open CycleLocal TSPCycleTransfer
open scoped BigOperators

private theorem cycleConditionalTransition {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (v : Fin 3) (m : Mask) (i : Fin k) (c : Fin 4) :
    (∑ o : CycleOutcome k, if cycleChildCodeClass (cyclePredictedMask m o i) = c then
      cycleOutcomeWeight (cycleThetaForVertex hk v m) o else 0) =
      cycleTransition (cycleRates k v) (cycleCodeClass m) c := by
  let a := cycleCodeClass m
  let theta := cycleThetaForVertex hk v m
  let flip (o : CycleOutcome k) := i ∈ cycleOutcomeFlips k (cycleMaskParity m) o
  let w := @cycleOutcomeWeight k _ theta
  let yes := fun o => if flip o then w o else 0
  let no := fun o => if flip o then 0 else w o
  have hYes : (∑ o, yes o) = cycleFourAt (cycleRates k v) a :=
    cycleThetaForVertex_flip_marginal hk v m i
  have hSplit : (∑ o, yes o) + (∑ o, no o) = 1 := by
    rw [← Finset.sum_add_distrib, ← cycleOutcomeWeight_normalized (k := k) theta]
    apply Finset.sum_congr rfl
    intro o _
    by_cases hf : flip o <;> simp [yes, no, w, hf]
  have hNo : (∑ o, no o) = 1 - cycleFourAt (cycleRates k v) a := by
    rw [hYes] at hSplit
    linarith only [hSplit]
  have hTerm (o : CycleOutcome k) :
      (if cycleChildCodeClass (cyclePredictedMask m o i) = c then w o else 0) =
        (if cycleTransitionClass a true = c then yes o else 0) +
        (if cycleTransitionClass a false = c then no o else 0) := by
    rw [cyclePredictedMask_transitionClass]
    by_cases hf : flip o <;> by_cases hy : cycleTransitionClass a true = c <;>
      by_cases hn : cycleTransitionClass a false = c <;>
      simp_all [a, yes, no, flip]
  simp_rw [show cycleOutcomeWeight (cycleThetaForVertex hk v m) = w from rfl, hTerm]
  rw [Finset.sum_add_distrib]
  unfold cycleTransition
  change ((∑ o, if cycleTransitionClass a true = c then yes o else 0) +
    (∑ o, if cycleTransitionClass a false = c then no o else 0)) =
      (if cycleTransitionClass a true = c then cycleFourAt (cycleRates k v) a else 0) +
      (if cycleTransitionClass a false = c then 1 - cycleFourAt (cycleRates k v) a else 0)
  by_cases hy : cycleTransitionClass a true = c <;>
    by_cases hn : cycleTransitionClass a false = c <;> simp [hy, hn, hYes, hNo]

/-- At every child each of the four mask probabilities is the exact
    conditional flip flow prescribed by the arbitrary-length cycle argument. -/
theorem cycleVertex_exact_flow {k : ℕ} [NeZero k] (hk : 2 ≤ k) (v : Fin 3) (i : Fin k) :
    cycleChildClasses (cycleChildMarginal
      (cycleInputLaw (![rootA, rootB, rootC] v))
      (fun m => cycleOutcomeWeight (cycleThetaForVertex hk v m)) i) =
    flow (![rootA, rootB, rootC] v) (cycleRates k v) := by
  let p := cycleInputLaw (![rootA, rootB, rootC] v)
  let kernel : Mask → CycleOutcome k → ℚ := fun m => cycleOutcomeWeight (cycleThetaForVertex hk v m)
  have coords (c : Fin 4) :
      cycleFourAt (cycleChildClasses (cycleChildMarginal p kernel i)) c =
        cycleFourAt (flow (![rootA, rootB, rootC] v) (cycleRates k v)) c := by
    rw [cycleChildClassMarginal_sum]
    simp_rw [kernel, cycleConditionalTransition hk v _ i c]
    rw [cycleClassWeighted_sum (p := p) (cycleInputVertex_good v).2.2.1
      (fun a => cycleTransition (cycleRates k v) a c), cycleClassFlow_sum]
    rw [show cycleParentClasses p = _ from cycleParentClasses_inputLaw _]
  exact Four.ext (coords 0) (coords 1) (coords 2) (coords 3)

theorem cycle_transfer_available : CycleTransferAvailability :=
  cycleTransferAvailable_of_vertex_flow cycleVertex_exact_flow

end AIMath.TSP

#print axioms AIMath.TSP.cycleVertex_exact_flow
#print axioms AIMath.TSP.cycle_transfer_available
