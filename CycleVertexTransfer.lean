import CycleInputMixture
import CycleRateSelection
import CycleKernelLaw
import MixedHierarchy

namespace AIMath.TSP
open CycleLocal TSPCycleTransfer

private theorem cycleVertex_flow_good (k : ℕ) (v : Fin 3) :
    let before := ![rootA, rootB, rootC] v
    Admissible (flow before (cycleRates k v)) := by
  dsimp only
  by_cases h : k % 2 = 1
  · simp only [cycleRates, if_pos h]
    apply odd_cycle_flow_preserves_admissibility
    fin_cases v <;> norm_num [rootA, rootB, rootC, Admissible]
  · simp only [cycleRates, if_neg h]
    fin_cases v
    · exact even_cycle_vertex_transfers.1
    · exact even_cycle_vertex_transfers.2.1
    · exact even_cycle_vertex_transfers.2.2

theorem cycleInputVertex_good (v : Fin 3) :
    GoodMaskLaw 0 (cycleInputLaw (![rootA, rootB, rootC] v)) := by
  fin_cases v
  · exact cycleInputLaw_A
  · exact cycleInputLaw_B
  · exact cycleInputLaw_C

theorem cycleTransferAvailable_of_vertex_flow
    (vertex_flow : ∀ {k : ℕ} [NeZero k] (hk : 2 ≤ k) (v : Fin 3) (i : Fin k),
      cycleChildClasses (cycleChildMarginal
        (cycleInputLaw (![rootA, rootB, rootC] v))
        (fun m => cycleOutcomeWeight (cycleThetaForVertex hk v m)) i) =
      flow (![rootA, rootB, rootC] v) (cycleRates k v)) :
    CycleTransferAvailability := by
  intro k hk p hp
  letI : NeZero k := ⟨by omega⟩
  have witness (v : Fin 3) : LocalTransferLaw
      (cycleInputLaw (![rootA, rootB, rootC] v))
      (fun _ : Fin k => 1) cyclePatternChildMask
      (fun (m : CycleVector k) e => (m e).val) cyclePatternLegal := by
    refine cycleTransferOfTheta hk (cycleInputVertex_good v)
      (cycleThetaForVertex hk v) (cycleThetaForVertex_range hk v)
      (cycleThetaForVertex_complement hk v) ?_
    intro i
    rw [vertex_flow hk v i]
    exact cycleVertex_flow_good k v
  exact ⟨LocalTransferLaw.ofCycleVertices hp (witness 0) (witness 1) (witness 2)⟩

end AIMath.TSP

#print axioms AIMath.TSP.cycleTransferAvailable_of_vertex_flow
