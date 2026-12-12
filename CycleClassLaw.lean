import CycleGraphMask
import MaskMixture

namespace AIMath.TSP
open TSPCycleTransfer
open scoped BigOperators


/-- Incoming end-pair order. The first two flow coordinates are odd mode
    with different and equal endpoints, respectively. -/
def cycleParentClasses (p : MaskLaw) : Four :=
  ⟨partitionMass p 2, partitionMass p 1, partitionMass p 0, emptyFullMass p⟩

/-- Outgoing child order. The first two flow coordinates are the odd-mode
    and even-mode flips. The distinguished class is the same-track pair. -/
def cycleChildClasses (p : MaskLaw) : Four :=
  ⟨partitionMass p 2, partitionMass p 0, partitionMass p 1, emptyFullMass p⟩

theorem cycleParentClasses_admissible {p : MaskLaw} (h : GoodMaskLaw 0 p) :
    Admissible (cycleParentClasses p) := by
  have hsum := mass_equals_class_sum h
  have hd := h.2.2.2.2.1
  have h2 := h.2.2.2.2.2 2 (by decide)
  have h1 := h.2.2.2.2.2 1 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h2, h1⟩
  · exact add_nonneg (h.1 _) (h.1 _)
  · exact add_nonneg (h.1 _) (h.1 _)
  · exact add_nonneg (h.1 _) (h.1 _)
  · exact add_nonneg (h.1 _) (h.1 _)
  · simp only [cycleParentClasses, classMasses] at hsum ⊢
    linarith only [hsum]
  · simp only [cycleParentClasses, classMasses] at hsum ⊢
    linarith only [hsum, hd]

theorem cycleChildClasses_good {p : MaskLaw}
    (nonneg : ∀ m, 0 ≤ p m) (norm : ∑ m, p m = 1)
    (even : ∀ m, ¬ EvenMask m → p m = 0)
    (balance : ∀ m, p m = p (complementMask m))
    (classes : Admissible (cycleChildClasses p)) :
    GoodMaskLaw 1 p := by
  rcases classes with ⟨_, _, _, _, htotal, hpair, hfirst, hsecond⟩
  refine ⟨nonneg, norm, even, balance, ?_, ?_⟩
  · simp only [cycleChildClasses] at htotal hpair
    linarith only [htotal, hpair]
  · intro c hc
    fin_cases c
    · exact hsecond
    · exact (hc rfl).elim
    · exact hfirst

theorem decodeCycleMask_complement : ∀ m : Mask,
    decodeCycleMask (complementMask m) =
      ((decodeCycleMask m).1, !(decodeCycleMask m).2.1, !(decodeCycleMask m).2.2) := by decide

theorem parent_oddMode_iff : ∀ m : Mask, EvenMask m →
    ((decodeCycleMask m).1 = true ↔ maskCode m ∈ ({5, 6, 9, 10} : Finset ℕ)) := by
  unfold EvenMask
  decide

theorem parent_class_of_parity : ∀ m : Mask, EvenMask m →
    let decoded := decodeCycleMask m
    let code := maskCode m
    code ∈ ({6, 9} : Finset ℕ) ↔ decoded.1 = true ∧ decoded.2.1 ≠ decoded.2.2 := by
  unfold EvenMask
  decide

end AIMath.TSP

#print axioms AIMath.TSP.cycleParentClasses_admissible
#print axioms AIMath.TSP.cycleChildClasses_good
