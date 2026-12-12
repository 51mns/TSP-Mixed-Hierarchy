import CriticalCuts
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Initialization at a four-edge root cut. Parallel copies retain their edge IDs.
Every two-port mask has mass 1/6, so every complementary two-mask class has
mass 1/3 and the empty/full class has mass zero for any distinguished partition.
-/
namespace AIMath.TSP.RootDistribution
open scoped BigOperators

abbrev Pair := {s : Finset (Fin 4) // s.card = 2}

instance : Fintype Pair := inferInstanceAs (Fintype {s : Finset (Fin 4) // s.card = 2})
instance : DecidableEq Pair := inferInstance

def probability (_ : Pair) : ℚ := 1 / 6

def multiplicity (outcome : Pair) (i : Fin 4) : ℕ :=
  if i ∈ outcome.val then 1 else 0

def maskProbability (s : Finset (Fin 4)) : ℚ :=
  ∑ outcome : Pair, if outcome.val = s then probability outcome else 0

theorem six_outcomes : Fintype.card Pair = 6 := by decide

theorem probability_nonneg (outcome : Pair) : 0 ≤ probability outcome := by
  norm_num [probability]

theorem normalized : (∑ outcome : Pair, probability outcome) = 1 := by
  simp only [probability, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [six_outcomes]
  norm_num

theorem multiplicity_zero_or_one (outcome : Pair) (i : Fin 4) :
    multiplicity outcome i = 0 ∨ multiplicity outcome i = 1 := by
  unfold multiplicity
  split_ifs <;> simp

theorem degree_two (outcome : Pair) : (∑ i : Fin 4, multiplicity outcome i) = 2 := by
  revert outcome
  decide

theorem parity_mask (outcome : Pair) :
    Finset.univ.filter (fun i => multiplicity outcome i % 2 = 1) = outcome.val := by
  ext i
  by_cases hi : i ∈ outcome.val <;> simp [multiplicity, hi]

theorem expected_multiplicity (i : Fin 4) :
    (∑ outcome : Pair, probability outcome * (multiplicity outcome i : ℚ)) = 1 / 2 := by
  have hcount : (∑ outcome : Pair, multiplicity outcome i) = 3 := by
    fin_cases i <;> decide
  simp_rw [probability]
  rw [← Finset.mul_sum, ← Nat.cast_sum, hcount]
  norm_num

theorem all_mask_probabilities (s : Finset (Fin 4)) :
    maskProbability s = if s.card = 2 then 1 / 6 else 0 := by
  have hcount : (∑ outcome : Pair, if outcome.val = s then (1 : ℕ) else 0) =
      if s.card = 2 then 1 else 0 := by
    revert s
    decide
  calc
    maskProbability s = (∑ outcome : Pair,
        (if outcome.val = s then (1 : ℚ) else 0)) * (1 / 6) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro outcome _
      split_ifs <;> norm_num [probability]
    _ = (↑(∑ outcome : Pair, if outcome.val = s then (1 : ℕ) else 0) : ℚ) * (1 / 6) := by
      push_cast
      rfl
    _ = if s.card = 2 then 1 / 6 else 0 := by
      rw [hcount]
      split_ifs <;> norm_num

theorem complement_balance (s : Finset (Fin 4)) :
    maskProbability s = maskProbability sᶜ := by
  rw [all_mask_probabilities, all_mask_probabilities]
  have hc : sᶜ.card = 4 - s.card := by simp [Finset.card_compl]
  have hs : s.card ≤ 4 := by simpa using Finset.card_le_univ s
  rw [hc]
  have heq : s.card = 2 ↔ 4 - s.card = 2 := by omega
  simp [heq]

theorem pair_class_mass (s : Finset (Fin 4)) (hs : s.card = 2) :
    maskProbability s + maskProbability sᶜ = 1 / 3 := by
  rw [← complement_balance, all_mask_probabilities, if_pos hs]
  norm_num

theorem empty_full_class_mass :
    maskProbability ∅ + maskProbability Finset.univ = 0 := by
  norm_num [all_mask_probabilities]

/-- Port renaming preserves every mask probability. -/
theorem permuted_mask_probability (σ : Equiv.Perm (Fin 4)) (s : Finset (Fin 4)) :
    maskProbability (s.image σ) = maskProbability s := by
  rw [all_mask_probabilities, all_mask_probabilities,
    Finset.card_image_of_injective s σ.injective]

section EdgeTransport
variable {V E : Type*} [DecidableEq V] [Fintype E]
variable (src dst : E → V) {C : Finset V}

/-- The initialization can use any enumeration of the four original edge IDs. -/
def boundaryMultiplicity (ports : Fin 4 ≃ ↥(cutEdges src dst C))
    (outcome : Pair) (edge : ↥(cutEdges src dst C)) : ℕ :=
  multiplicity outcome (ports.symm edge)

theorem boundary_degree_two (ports : Fin 4 ≃ ↥(cutEdges src dst C)) (outcome : Pair) :
    (∑ edge : ↥(cutEdges src dst C), boundaryMultiplicity src dst ports outcome edge) = 2 := by
  rw [← ports.sum_comp (boundaryMultiplicity src dst ports outcome)]
  simpa [boundaryMultiplicity] using degree_two outcome

theorem boundary_expected_multiplicity
    (ports : Fin 4 ≃ ↥(cutEdges src dst C)) (edge : ↥(cutEdges src dst C)) :
    (∑ outcome : Pair, probability outcome *
      (boundaryMultiplicity src dst ports outcome edge : ℚ)) = 1 / 2 :=
  expected_multiplicity (ports.symm edge)

/-- In particular a tight cut supplies the required port enumeration. -/
theorem tight_cut_expected_multiplicity (hC : Tight src dst C)
    (edge : ↥(cutEdges src dst C)) :
    (∑ outcome : Pair, probability outcome *
      (boundaryMultiplicity src dst (fourPorts src dst hC) outcome edge : ℚ)) = 1 / 2 :=
  boundary_expected_multiplicity src dst (fourPorts src dst hC) edge

end EdgeTransport
end AIMath.TSP.RootDistribution

#print axioms AIMath.TSP.RootDistribution.normalized
#print axioms AIMath.TSP.RootDistribution.parity_mask
#print axioms AIMath.TSP.RootDistribution.boundary_degree_two
#print axioms AIMath.TSP.RootDistribution.degree_two
#print axioms AIMath.TSP.RootDistribution.expected_multiplicity
#print axioms AIMath.TSP.RootDistribution.complement_balance
#print axioms AIMath.TSP.RootDistribution.pair_class_mass
#print axioms AIMath.TSP.RootDistribution.tight_cut_expected_multiplicity
