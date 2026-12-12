import CycleGraphTransfer

namespace AIMath.TSP

open CycleLocal

def sampleCycleVector {k : ℕ} [NeZero k] (p : Mask) (o : CycleOutcome k) :
    CycleVector k := fun it =>
  let b := decodeCycleMask p
  ⟨cycleOutcomeLinkMultiplicity b.1 b.2.1 (Bool.xor b.2.1 b.2.2) o it.1
    (decide (it.2.val = 0)), Nat.lt_succ_of_le
      (cycleOutcomeLinkMultiplicity_le_two _ _ _ _ _ _)⟩

theorem sampleCycleVector_legal {k : ℕ} [NeZero k] (p : Mask) (o : CycleOutcome k) :
    cyclePatternLegal p (sampleCycleVector p o) := by
  intro i
  rcases cycleOutcomeLinkMultiplicity_positive (decodeCycleMask p).1
    (decodeCycleMask p).2.1 (Bool.xor (decodeCycleMask p).2.1 (decodeCycleMask p).2.2)
    o i with h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

private theorem assemble_left_bit {k : ℕ} (p : Mask) (v : CycleVector k) (t : Fin 2) :
    decide ((assembleCycleLinks p v 0 t).val % 2 = 1) =
      p ⟨t.val, by have := t.isLt; omega⟩ := by
  unfold assembleCycleLinks
  rw [dif_pos rfl]
  split <;> simp_all

private theorem assemble_right_bit {k : ℕ} (hk : 2 ≤ k) (p : Mask) (v : CycleVector k)
    (t : Fin 2) : decide ((assembleCycleLinks p v (Fin.last k) t).val % 2 = 1) =
      p ⟨t.val + 2, by have := t.isLt; omega⟩ := by
  have h : (Fin.last k : Fin (k + 1)) ≠ 0 := by
    intro h
    have he := congrArg Fin.val h
    change k = 0 at he
    omega
  unfold assembleCycleLinks
  rw [dif_neg h, dif_pos rfl]
  split <;> simp_all

private theorem sampled_sorted_port {k : ℕ} [NeZero k]
    (p : Mask) (o : CycleOutcome k) (i : Fin (k - 1)) (t : Fin 2) :
    let b := decodeCycleMask p
    let flips := cycleOutcomeFlips k (Bool.xor b.2.1 b.2.2) o
    decide (((sampleCycleVector p o) (i, t)).val % 2 = 1) =
      pairMask b.1 (parityAfter b.2.1 flips ⟨i.val, by omega⟩) t := by
  dsimp [sampleCycleVector, cycleOutcomeLinkMultiplicity, linkMultiplicity]
  generalize (decodeCycleMask p).1 = oddMode
  generalize parityAfter (decodeCycleMask p).2.1
    (cycleOutcomeFlips k ((decodeCycleMask p).2.1.xor (decodeCycleMask p).2.2) o)
    ⟨i.val, by omega⟩ = state
  generalize o.2 = coin
  cases oddMode <;> cases state <;> cases coin <;> fin_cases t <;> decide

/-- The sampler's finite link outcome produces exactly its predicted child
    mask, including the two ends where the parent bits are inherited. -/
theorem sampleCycleVector_child {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (p : Mask) (hp : EvenMask p) (o : CycleOutcome k) (i : Fin k) :
    let b := decodeCycleMask p
    cyclePatternChildMask i p (sampleCycleVector p o) =
      childMaskOfFlips b.1 b.2.1
        (cycleOutcomeFlips k (Bool.xor b.2.1 b.2.2) o) i := by
  let b := decodeCycleMask p
  let flips := cycleOutcomeFlips k (Bool.xor b.2.1 b.2.2) o
  let v := sampleCycleVector p o
  change cyclePatternChildMask i p v = childMaskOfFlips b.1 b.2.1 flips i
  have hdec : childMask b.1 b.2.1 b.2.2 = p := childMask_decompose p hp
  unfold cyclePatternChildMask childMaskOfFlips
  apply maskOf_fourPortMultiplicity
  · intro t
    by_cases hz : i.val = 0
    · have h0 : i.castSucc = 0 := Fin.ext hz
      have hfirst : i = ⟨0, by omega⟩ := Fin.ext hz
      rw [h0, assemble_left_bit, hfirst, parityBefore_first, ← hdec]
      fin_cases t <;> simp [childMask]
    · let j : Fin (k - 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hlink : i.castSucc = DoubledCycleQuotient.internalLinkIndex j := by
        apply Fin.ext
        change i.val = j.val + 1
        dsimp [j]
        omega
      have hj : j.val + 1 < k := by
        have := i.isLt
        dsimp [j]
        omega
      have hi : (⟨j.val + 1, hj⟩ : Fin k) = i := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [hlink, assembleCycleLinks_internal]
      have hs := parityBefore_succ b.2.1 flips ⟨j.val, by omega⟩ hj
      change parityBefore b.2.1 flips ⟨j.val + 1, hj⟩ = _ at hs
      rw [hi] at hs
      rw [hs]
      exact sampled_sorted_port p o j t
  · intro t
    by_cases hl : i.val + 1 = k
    · have hlast : i.succ = Fin.last k := Fin.ext hl
      have hi : i = ⟨k - 1, by omega⟩ := Fin.ext (show i.val = k - 1 by omega)
      have hend := cycleOutcome_final_parity (Bool.xor b.2.1 b.2.2) b.2.1 o hk
      have hxor : Bool.xor b.2.1 (Bool.xor b.2.1 b.2.2) = b.2.2 := by
        generalize b.2.1 = a
        generalize b.2.2 = c
        cases a <;> cases c <;> rfl
      change parityAfter b.2.1 flips ⟨k - 1, by omega⟩ = _ at hend
      rw [hlast, assemble_right_bit hk, hi, hend, hxor, ← hdec]
      fin_cases t <;> simp [childMask]
    · let j : Fin (k - 1) := ⟨i.val, by have := i.isLt; omega⟩
      have hlink : i.succ = DoubledCycleQuotient.internalLinkIndex j := Fin.ext rfl
      rw [hlink, assembleCycleLinks_internal]
      exact sampled_sorted_port p o j t

end AIMath.TSP

#print axioms AIMath.TSP.sampleCycleVector_child
