import CycleKernelTransfer
import CycleClassLaw

namespace AIMath.TSP
open CycleLocal
open scoped BigOperators

private def complementEquiv : Mask ≃ Mask where
  toFun := complementMask
  invFun := complementMask
  left_inv m := by funext i; simp [complementMask]
  right_inv m := by funext i; simp [complementMask]

private theorem parent_odd_mode_mass {p : MaskLaw} (hp : GoodMaskLaw 0 p) :
    (∑ m, if (decodeCycleMask m).1 then p m else 0) = 2 / 3 := by
  have hsum : (∑ m ∈ evenMasks, if (decodeCycleMask m).1 then p m else 0) =
      ∑ m, if (decodeCycleMask m).1 then p m else 0 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro m _ hm
    have hz := hp.2.2.1 m (fun he => hm ((mem_evenMasks m).2 he))
    simp [hz]
  have hexpand : (∑ m ∈ evenMasks, if (decodeCycleMask m).1 then p m else 0) =
      p (maskOfCode 5) + p (maskOfCode 6) + p (maskOfCode 9) + p (maskOfCode 10) := by
    unfold evenMasks
    repeat rw [Finset.sum_insert]
    all_goals first
      | rw [Finset.sum_singleton]
      | decide
    norm_num [decodeCycleMask, maskOfCode]
    ring
  rw [hexpand] at hsum
  have hmass := (cycleParentClasses_admissible hp).2.2.2.2.2.1
  change partitionMass p 2 + partitionMass p 1 = 2 / 3 at hmass
  have d20 : (2 : Fin 3) ≠ 0 := by decide
  have d21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [partitionMass, maskProbabilityOfCode, d20, d21] at hmass
  linarith only [hsum, hmass]

private theorem odd_start_pair_sum {k : ℕ} [NeZero k]
    (theta : ℚ) (start parity : Bool) (i : Fin (k - 1)) (topTrack : Bool) :
    (∑ o : CycleOutcome k, cycleOutcomeWeight theta o *
      (cycleOutcomeLinkMultiplicity true start parity o i topTrack : ℚ)) +
    (∑ o : CycleOutcome k, cycleOutcomeWeight theta o *
      (cycleOutcomeLinkMultiplicity true (!start) parity o i topTrack : ℚ)) = 1 := by
  have h := cycleOutcome_odd_start_complement_edge_average theta parity i topTrack
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool, complementPairedWeight] at h
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div] at h
  cases start <;> simp only [Bool.not_false, Bool.not_true] <;> linarith only [h]

private def edgeMean {k : ℕ} [NeZero k] (theta : Mask → ℚ)
    (e : CycleEdgeIndex k) (m : Mask) : ℚ :=
  ∑ o : CycleOutcome k, cycleOutcomeWeight (theta m) o * ((sampleCycleVector m o e).val : ℚ)

private theorem even_mode_edge_mean {k : ℕ} [NeZero k] (theta : Mask → ℚ)
    (e : CycleEdgeIndex k) (m : Mask) (hm : (decodeCycleMask m).1 = false) :
    edgeMean theta e m = 1 := by
  unfold edgeMean
  change (∑ o : CycleOutcome k, cycleOutcomeWeight (theta m) o *
    (cycleOutcomeLinkMultiplicity (decodeCycleMask m).1 (decodeCycleMask m).2.1
      (Bool.xor (decodeCycleMask m).2.1 (decodeCycleMask m).2.2) o e.1
      (decide (e.2.val = 0)) : ℚ)) = 1
  rw [hm]
  exact cycleOutcome_even_link_edge_expectation _ _ _ _ _

private theorem odd_mode_paired_edge_mean {k : ℕ} [NeZero k] (theta : Mask → ℚ)
    (e : CycleEdgeIndex k) (m : Mask)
    (htheta : theta (complementMask m) = theta m)
    (hm : (decodeCycleMask m).1 = true) :
    edgeMean theta e m + edgeMean theta e (complementMask m) = 1 := by
  have hparity : Bool.xor (!(decodeCycleMask m).2.1) (!(decodeCycleMask m).2.2) =
      Bool.xor (decodeCycleMask m).2.1 (decodeCycleMask m).2.2 := by
    generalize (decodeCycleMask m).2.1 = a
    generalize (decodeCycleMask m).2.2 = b
    cases a <;> cases b <;> rfl
  unfold edgeMean
  simp only [sampleCycleVector, decodeCycleMask_complement, htheta, hm, hparity]
  exact odd_start_pair_sum (theta m) (decodeCycleMask m).2.1
    (Bool.xor (decodeCycleMask m).2.1 (decodeCycleMask m).2.2) e.1 (decide (e.2.val = 0))

/-- Complement-balanced incoming masks make every internal edge have exact
    expectation 2/3. The algebraic identity holds for every rational theta;
    nonnegativity bounds are supplied separately when packaging a kernel. -/
theorem cycle_edge_expectation_two_thirds {k : ℕ} [NeZero k]
    {p : MaskLaw} (hp : GoodMaskLaw 0 p) (theta : Mask → ℚ)
    (htheta : ∀ m, EvenMask m → theta (complementMask m) = theta m)
    (e : CycleEdgeIndex k) :
    (∑ x : Mask × CycleOutcome k,
      cycleJointProb p (fun m => cycleOutcomeWeight (theta m)) x *
        ((sampleCycleVector x.1 x.2 e).val : ℚ)) = 2 / 3 := by
  have hcomp : (∑ m, p m * edgeMean theta e (complementMask m)) =
      ∑ m, p m * edgeMean theta e m := by
    calc
      _ = ∑ m, p (complementMask m) * edgeMean theta e (complementMask m) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [hp.2.2.2.1 m]
      _ = _ := complementEquiv.sum_comp (fun m => p m * edgeMean theta e m)
  have hpair (m : Mask) :
      p m * edgeMean theta e m + p m * edgeMean theta e (complementMask m) =
        2 * p m - (if (decodeCycleMask m).1 then p m else 0) := by
    by_cases he : EvenMask m
    · cases hm : (decodeCycleMask m).1
      · have hother : (decodeCycleMask (complementMask m)).1 = false := by
          rw [decodeCycleMask_complement]
          exact hm
        rw [even_mode_edge_mean theta e m hm,
          even_mode_edge_mean theta e (complementMask m) hother]
        simp
        ring
      · have hmean := odd_mode_paired_edge_mean theta e m (htheta m he) hm
        simp only [if_true]
        nlinarith only [congrArg (p m * ·) hmean]
    · simp [hp.2.2.1 m he]
  have htotal := congrArg (fun g : Mask → ℚ => ∑ m, g m) (funext hpair)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hp.2.1, parent_odd_mode_mass hp] at htotal
  rw [hcomp] at htotal
  have hmean : (∑ m, p m * edgeMean theta e m) = 2 / 3 := by linarith only [htotal]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ m, p m * edgeMean theta e m := by
      apply Finset.sum_congr rfl
      intro m _
      unfold edgeMean
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      unfold cycleJointProb
      ring
    _ = 2 / 3 := hmean

end AIMath.TSP

#print axioms AIMath.TSP.cycle_edge_expectation_two_thirds
