import CycleClassLaw

namespace AIMath.TSP
open TSPCycleTransfer

def cycleInputLaw (x : Four) : MaskLaw :=
  classLaw ⟨x.distinguished, x.second, x.first, x.fourth⟩

theorem cycleInputLaw_A : GoodMaskLaw 0 (cycleInputLaw rootA) := by
  unfold GoodMaskLaw EvenMask
  decide +kernel

theorem cycleInputLaw_B : GoodMaskLaw 0 (cycleInputLaw rootB) := by
  unfold GoodMaskLaw EvenMask
  decide +kernel

theorem cycleInputLaw_C : GoodMaskLaw 0 (cycleInputLaw rootC) := by
  unfold GoodMaskLaw EvenMask
  decide +kernel

theorem cycleParentClasses_inputLaw (x : Four) :
    cycleParentClasses (cycleInputLaw x) = x := by
  rcases x with ⟨a,b,c,d⟩
  apply Four.ext <;>
    norm_num [cycleParentClasses, cycleInputLaw, classLaw, partitionMass, emptyFullMass,
      maskProbabilityOfCode, show (2 : Fin 3) ≠ 0 from by decide,
      show (2 : Fin 3) ≠ 1 from by decide,
      show maskCode (maskOfCode 0) = 0 from by decide,
      show maskCode (maskOfCode 3) = 3 from by decide,
      show maskCode (maskOfCode 5) = 5 from by decide,
      show maskCode (maskOfCode 6) = 6 from by decide,
      show maskCode (maskOfCode 9) = 9 from by decide,
      show maskCode (maskOfCode 10) = 10 from by decide,
      show maskCode (maskOfCode 12) = 12 from by decide,
      show maskCode (maskOfCode 15) = 15 from by decide]

private theorem cycleInputLaw_mix (a b c : ℚ) (p q r : Four) (m : Mask) :
    cycleInputLaw (mixClasses a b c p q r) m =
      a * cycleInputLaw p m + b * cycleInputLaw q m + c * cycleInputLaw r m :=
  classLaw_mix a b c ⟨p.distinguished, p.second, p.first, p.fourth⟩
    ⟨q.distinguished, q.second, q.first, q.fourth⟩
    ⟨r.distinguished, r.second, r.first, r.fourth⟩ m

theorem cycleInput_vertex_mixture {p : MaskLaw} (hp : GoodMaskLaw 0 p) :
    ∃ a b c : ℚ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      ∀ m, p m = a * cycleInputLaw rootA m + b * cycleInputLaw rootB m +
        c * cycleInputLaw rootC m := by
  obtain ⟨a, b, c, ha, hb, hc, hunit, hmix⟩ :=
    admissible_barycentric (cycleParentClasses p) (cycleParentClasses_admissible hp)
  have heq (m : Mask) : p m = cycleInputLaw (cycleParentClasses p) m :=
    congrFun (goodMaskLaw_reconstruct hp) m
  refine ⟨a, b, c, ha, hb, hc, hunit, fun m => ?_⟩
  calc
    p m = cycleInputLaw (cycleParentClasses p) m := heq m
    _ = _ := by rw [hmix, cycleInputLaw_mix]

/-- The three admissible vertex laws for the cycle parent class. -/
noncomputable def LocalTransferLaw.ofCycleVertices
    {I E M : Type*} [Fintype M] {p : MaskLaw}
    {d : I → Fin 3} {next : I → Mask → M → Mask} {use : M → E → ℕ}
    {legal : Mask → M → Prop} (hp : GoodMaskLaw 0 p)
    (A : LocalTransferLaw (cycleInputLaw rootA) d next use legal)
    (B : LocalTransferLaw (cycleInputLaw rootB) d next use legal)
    (C : LocalTransferLaw (cycleInputLaw rootC) d next use legal) :
    LocalTransferLaw p d next use legal :=
  LocalTransferLaw.ofVertexMixture (cycleInput_vertex_mixture hp) A B C

end AIMath.TSP

#print axioms AIMath.TSP.LocalTransferLaw.ofCycleVertices
