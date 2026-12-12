import CycleClassLaw

namespace AIMath.TSP
open CycleLocal TSPCycleTransfer
open scoped BigOperators

def cycleFourAt (f : Four) (c : Fin 4) : ℚ :=
  ![f.first, f.second, f.distinguished, f.fourth] c

def cycleRates (k : ℕ) (v : Fin 3) : Four :=
  if k % 2 = 1 then ⟨2 / 3, 2 / 3, 2 / 3, 2 / 3⟩
  else ![evenFlipA, evenFlipB, evenFlipC] v

def cycleRateClass (m : Mask) : Fin 4 :=
  let b := decodeCycleMask m
  if Bool.xor b.2.1 b.2.2 then if b.1 then 0 else 2 else if b.1 then 1 else 3

def cycleMaskParity (m : Mask) : Bool :=
  Bool.xor (decodeCycleMask m).2.1 (decodeCycleMask m).2.2

private theorem cycleRateInputs_complement (m : Mask) :
    cycleMaskParity (complementMask m) = cycleMaskParity m ∧
      cycleRateClass (complementMask m) = cycleRateClass m := by
  revert m
  decide

private theorem cycleVertexRate_bounds (k : ℕ) (hk : 2 ≤ k) (v : Fin 3) (m : Mask) :
    (parityValue (cycleMaskParity m) : ℚ) / k ≤ cycleFourAt (cycleRates k v) (cycleRateClass m) ∧
    cycleFourAt (cycleRates k v) (cycleRateClass m) ≤
      (upperFlipCard k (cycleMaskParity m) : ℚ) / k := by
  have castSub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rcases Nat.mod_two_eq_zero_or_one k with even | odd
  · have hkq : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
    have hnodd : k % 2 ≠ 1 := by omega
    have hodd := half_in_odd_flip_interval k hk
    rw [if_neg hnodd] at hodd
    have unit : (k : ℚ) / k = 1 := div_self (ne_of_gt hkq)
    unfold cycleMaskParity cycleRateClass
    dsimp only
    cases Bool.xor (decodeCycleMask m).2.1 (decodeCycleMask m).2.2 <;>
      cases (decodeCycleMask m).1 <;> fin_cases v <;>
      simp [cycleFourAt, cycleRates, even, unit, upperFlipCard,
        parityValue, evenFlipA, evenFlipB, evenFlipC] <;>
      (first | simpa [castSub, div_eq_mul_inv] using hodd | norm_num)
  · have hk3 : 3 ≤ k := by omega
    have interval := two_thirds_in_odd_cycle_intervals k hk3 odd
    have hkq : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
    have unit : (k : ℚ) / k = 1 := div_self (ne_of_gt hkq)
    unfold cycleMaskParity cycleRateClass
    dsimp only
    cases Bool.xor (decodeCycleMask m).2.1 (decodeCycleMask m).2.2 <;>
      cases (decodeCycleMask m).1 <;>
      simp [cycleFourAt, cycleRates, odd, unit, upperFlipCard, parityValue]
    all_goals
      first
      | simpa [odd, castSub, div_eq_mul_inv] using
          And.intro (show (0 : ℚ) ≤ 2 / 3 by norm_num) interval.2.2
      | exact ⟨by simpa [div_eq_mul_inv] using interval.1, by norm_num⟩

private theorem cycleThetaForRate_congr {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {b b' : Bool} (hb : b = b') {x x' : ℚ} (hx : x = x')
    (hlo : (parityValue b : ℚ) / k ≤ x) (hhi : x ≤ (upperFlipCard k b : ℚ) / k)
    (hlo' : (parityValue b' : ℚ) / k ≤ x') (hhi' : x' ≤ (upperFlipCard k b' : ℚ) / k) :
    cycleThetaForRate b x hk hlo hhi = cycleThetaForRate b' x' hk hlo' hhi' := by
  subst b'
  subst x'
  rfl

noncomputable def cycleThetaForVertex {k : ℕ} [NeZero k] (hk : 2 ≤ k) (v : Fin 3) (m : Mask) : ℚ :=
  cycleThetaForRate (cycleMaskParity m) (cycleFourAt (cycleRates k v) (cycleRateClass m))
    hk (cycleVertexRate_bounds k hk v m).1 (cycleVertexRate_bounds k hk v m).2

theorem cycleThetaForVertex_range {k : ℕ} [NeZero k] (hk : 2 ≤ k) (v : Fin 3) (m : Mask) :
    0 ≤ cycleThetaForVertex hk v m ∧ cycleThetaForVertex hk v m ≤ 1 :=
  ⟨(cycleThetaForRate_spec _ _ hk (cycleVertexRate_bounds k hk v m).1
      (cycleVertexRate_bounds k hk v m).2).1,
    (cycleThetaForRate_spec _ _ hk (cycleVertexRate_bounds k hk v m).1
      (cycleVertexRate_bounds k hk v m).2).2.1⟩

theorem cycleThetaForVertex_complement {k : ℕ} [NeZero k] (hk : 2 ≤ k) (v : Fin 3) (m : Mask) :
    cycleThetaForVertex hk v (complementMask m) = cycleThetaForVertex hk v m := by
  unfold cycleThetaForVertex
  exact cycleThetaForRate_congr hk (cycleRateInputs_complement m).1
    (congrArg (cycleFourAt (cycleRates k v)) (cycleRateInputs_complement m).2) _ _ _ _

theorem cycleThetaForVertex_flip_marginal {k : ℕ} [NeZero k]
    (hk : 2 ≤ k) (v : Fin 3) (m : Mask) (i : Fin k) :
    (∑ o : CycleOutcome k, if i ∈ cycleOutcomeFlips k (cycleMaskParity m) o then
      cycleOutcomeWeight (cycleThetaForVertex hk v m) o else 0) =
      cycleFourAt (cycleRates k v) (cycleRateClass m) :=
  cycleRateKernel_flip_marginal _ _ hk (cycleVertexRate_bounds k hk v m).1
    (cycleVertexRate_bounds k hk v m).2 i

end AIMath.TSP

#print axioms AIMath.TSP.cycleThetaForVertex_flip_marginal
