import LocalTransfer

namespace AIMath.TSP
open scoped BigOperators

variable {M : Type*} [Fintype M]

def deterministicJoint (prob : M → ℚ) (input : M → Mask) (p : Mask) (o : M) : ℚ :=
  if input o = p then prob o else 0

omit [Fintype M] in
theorem deterministicJoint_sum (prob : M → ℚ) (input : M → Mask) (o : M)
    (g : Mask → ℚ) :
    (∑ p, deterministicJoint prob input p o * g p) = prob o * g (input o) := by
  simp [deterministicJoint, ite_mul]

/-- A distribution on concrete outcomes gives a local joint law whenever
    each outcome determines the parent mask. The child and budget fields
    can be proved directly on the smaller outcome sample space. -/
def LocalTransferLaw.ofOutcomes {I E : Type*}
    (prob : M → ℚ) (input : M → Mask) (p : MaskLaw)
    (d : I → Fin 3) (next : I → Mask → M → Mask) (use : M → E → ℕ)
    (legal : Mask → M → Prop)
    (nonneg : ∀ o, 0 ≤ prob o)
    (root : ∀ m, (∑ o, if input o = m then prob o else 0) = p m)
    (support : ∀ o, 0 < prob o → legal (input o) o)
    (child : ∀ i, GoodMaskLaw (d i)
      (fun m => ∑ o, if next i (input o) o = m then prob o else 0))
    (budget : ∀ e, (∑ o, prob o * (use o e : ℚ)) ≤ 2 / 3) :
    LocalTransferLaw p d next use legal where
  weights := deterministicJoint prob input
  nonneg m o := by unfold deterministicJoint; split_ifs <;> simp [nonneg]
  row := root
  support := by
    intro m o h
    by_cases he : input o = m
    · have hp : 0 < prob o := by simpa [deterministicJoint, he] using h
      exact he ▸ support o hp
    · simp [deterministicJoint, he] at h
  child := by
    intro i
    have heq : (fun m => ∑ p', ∑ o, if next i p' o = m then
        deterministicJoint prob input p' o else 0) =
      (fun m => ∑ o, if next i (input o) o = m then prob o else 0) := by
      funext m
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro o _
      simpa [mul_ite] using deterministicJoint_sum prob input o
        (fun p' => if next i p' o = m then 1 else 0)
    rw [heq]
    exact child i
  bounded := by
    intro e
    rw [Finset.sum_comm]
    simp_rw [deterministicJoint_sum]
    exact budget e

end AIMath.TSP

#print axioms AIMath.TSP.LocalTransferLaw.ofOutcomes
