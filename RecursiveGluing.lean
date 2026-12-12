import Gluing

/-!
Finite rational kernel composition on concrete product histories.

Graph-specific obligations remain explicit: a graph construction must supply
normalized kernels and prove that their positive support preserves its invariant.
The conditional kernels in `TSPGluing` satisfy the probability hypotheses below.
-/
set_option linter.unusedSectionVars false

namespace TSPRecursiveGluing
open scoped BigOperators

universe u
variable {Root : Type u} {Choice : ℕ → Type u}

def History (Root : Type u) (Choice : ℕ → Type u) : ℕ → Type u
  | 0 => Root
  | n + 1 => History Root Choice n × Choice n

instance historyFintype [Fintype Root] [∀ n, Fintype (Choice n)] (n : ℕ) :
    Fintype (History Root Choice n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Root)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (History Root Choice n × Choice n))

def weight (initial : Root → ℚ)
    (K : (n : ℕ) → History Root Choice n → Choice n → ℚ) :
    (n : ℕ) → History Root Choice n → ℚ
  | 0 => initial
  | n + 1 => fun h => weight initial K n h.1 * K n h.1 h.2

def truncate (n : ℕ) : (k : ℕ) → History Root Choice (n + k) → History Root Choice n
  | 0 => id
  | k + 1 => fun h => truncate n k h.1

section Probability
variable [Fintype Root] [∀ n, Fintype (Choice n)]
variable (initial : Root → ℚ)
variable (K : (n : ℕ) → History Root Choice n → Choice n → ℚ)

def expectation (n : ℕ) (g : History Root Choice n → ℚ) : ℚ :=
  ∑ h, weight initial K n h * g h

theorem weight_nonneg
    (hinitial : ∀ h, 0 ≤ initial h)
    (hK : ∀ n h m, 0 ≤ K n h m) :
    ∀ n h, 0 ≤ weight initial K n h := by
  intro n
  induction n with
  | zero => exact hinitial
  | succ n ih =>
    intro h
    exact mul_nonneg (ih h.1) (hK n h.1 h.2)

theorem expectation_step_at
    (n : ℕ) (hK : ∀ h, (∑ m, K n h m) = 1)
    (g : History Root Choice n → ℚ) :
    expectation initial K (n + 1) (fun h => g h.1) = expectation initial K n g := by
  unfold expectation
  change (∑ h : History Root Choice n × Choice n,
    (weight initial K n h.1 * K n h.1 h.2) * g h.1) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  change (∑ m, weight initial K n h * K n h m * g h) = _
  simp_rw [mul_assoc, mul_comm (K n h _), ← mul_assoc]
  rw [← Finset.mul_sum, hK h, mul_one]

theorem expectation_step
    (hK : ∀ n h, (∑ m, K n h m) = 1)
    (n : ℕ) (g : History Root Choice n → ℚ) :
    expectation initial K (n + 1) (fun h => g h.1) = expectation initial K n g :=
  expectation_step_at initial K n (hK n) g

-- A finite hierarchy needs normalization only at the stages it traverses.
theorem expectation_finite_depth
    (n k : ℕ)
    (hK : ∀ i, n ≤ i → i < n + k → ∀ h, (∑ m, K i h m) = 1)
    (g : History Root Choice n → ℚ) :
    expectation initial K (n + k) (fun h => g (truncate n k h)) =
      expectation initial K n g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change expectation initial K (n + k + 1)
      (fun h => g (truncate n k h.1)) = _
    have hlast : ∀ h, (∑ m, K (n + k) h m) = 1 :=
      hK (n + k) (by omega) (by omega)
    refine (expectation_step_at initial K (n + k) hlast
      (fun h => g (truncate n k h))).trans ?_
    exact ih (fun i hi hj => hK i hi (by omega))

theorem expectation_all_depths
    (hK : ∀ n h, (∑ m, K n h m) = 1)
    (n k : ℕ) (g : History Root Choice n → ℚ) :
    expectation initial K (n + k) (fun h => g (truncate n k h)) =
      expectation initial K n g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change expectation initial K (n + k + 1)
      (fun h => g (truncate n k h.1)) = _
    exact (expectation_step initial K hK (n + k)
      (fun h => g (truncate n k h))).trans ih

theorem total_mass_step
    (hK : ∀ n h, (∑ m, K n h m) = 1) (n : ℕ) :
    (∑ h, weight initial K (n + 1) h) = ∑ h, weight initial K n h := by
  simpa [expectation] using expectation_step initial K hK n (fun _ => 1)

theorem total_mass_all_depths
    (hK : ∀ n h, (∑ m, K n h m) = 1) (n k : ℕ) :
    (∑ h, weight initial K (n + k) h) = ∑ h, weight initial K n h := by
  simpa [expectation] using expectation_all_depths initial K hK n k (fun _ => 1)

theorem normalized
    (hinitial : (∑ h, initial h) = 1)
    (hK : ∀ n h, (∑ m, K n h m) = 1) (n : ℕ) :
    (∑ h, weight initial K n h) = 1 := by
  induction n with
  | zero => exact hinitial
  | succ n ih => exact (total_mass_step initial K hK n).trans ih

theorem normalized_finite
    (hinitial : (∑ h, initial h) = 1) (n : ℕ)
    (hK : ∀ i, i < n → ∀ h, (∑ m, K i h m) = 1) :
    (∑ h, weight initial K n h) = 1 := by
  induction n with
  | zero => exact hinitial
  | succ n ih =>
    have hstep := expectation_step_at initial K n (hK n (by omega)) (fun _ => 1)
    have hmass : (∑ h, weight initial K (n + 1) h) = ∑ h, weight initial K n h := by
      simpa [expectation] using hstep
    exact hmass.trans (ih (fun i hi => hK i (by omega)))

theorem earlier_marginal
    (hK : ∀ n h, (∑ m, K n h m) = 1)
    (n k : ℕ) [DecidableEq (History Root Choice n)] (old : History Root Choice n) :
    (∑ h, if truncate n k h = old then weight initial K (n + k) h else 0) =
      weight initial K n old := by
  classical
  have h := expectation_all_depths initial K hK n k (fun x => if x = old then 1 else 0)
  simpa [expectation, mul_ite] using h

-- Every observable of a newly inserted local outcome keeps the transfer
-- table's expectation at all later depths, including correlated histories.
theorem local_expectation_all_depths
    {P : Type*} [Fintype P] [DecidableEq P]
    (hK : ∀ n h, (∑ m, K n h m) = 1)
    (n k : ℕ) [DecidableEq (Choice n)]
    (f : History Root Choice n → P) (μ : P → Choice n → ℚ)
    (m₀ : Choice n)
    (hμ : ∀ p m, 0 ≤ μ p m)
    (hrow : ∀ p, (∑ m, μ p m) = TSPGluing.marginal (weight initial K n) f p)
    (hconditional : ∀ h m, K n h m =
      TSPGluing.kernel (weight initial K n) f μ m₀ (f h) m)
    (g : P → Choice n → ℚ) :
    expectation initial K ((n + 1) + k)
      (fun h => g (f (truncate (n + 1) k h).1) (truncate (n + 1) k h).2) =
      ∑ p, ∑ m, μ p m * g p m := by
  rw [expectation_all_depths initial K hK (n + 1) k
    (fun h => g (f h.1) h.2)]
  unfold expectation
  change (∑ h : History Root Choice n × Choice n,
    (weight initial K n h.1 * K n h.1 h.2) * g (f h.1) h.2) = _
  rw [Fintype.sum_prod_type]
  simpa only [hconditional, TSPGluing.extension] using
    TSPGluing.new_expectation_realized (weight initial K n) f μ m₀ hμ hrow g

theorem positive_weight_parent
    (hinitial : ∀ h, 0 ≤ initial h)
    (hK : ∀ n h m, 0 ≤ K n h m)
    (n : ℕ) (h : History Root Choice n) (m : Choice n)
    (hpositive : 0 < weight initial K (n + 1) (h, m)) :
    0 < weight initial K n h ∧ 0 < K n h m := by
  have hw := weight_nonneg initial K hinitial hK n h
  have hk := hK n h m
  change 0 < weight initial K n h * K n h m at hpositive
  constructor <;> nlinarith

theorem support_invariant
    (hinitial : ∀ h, 0 ≤ initial h)
    (hK : ∀ n h m, 0 ≤ K n h m)
    (Valid : (n : ℕ) → History Root Choice n → Prop)
    (hbase : ∀ h, 0 < initial h → Valid 0 h)
    (hstep : ∀ n h m, 0 < weight initial K n h → 0 < K n h m →
      Valid n h → Valid (n + 1) (h, m)) :
    ∀ n h, 0 < weight initial K n h → Valid n h := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih =>
    intro h hp
    obtain ⟨hw, hk⟩ := positive_weight_parent initial K hinitial hK n h.1 h.2 hp
    exact hstep n h.1 h.2 hw hk (ih h.1 hw)

end Probability

-- A local transfer table with the prescribed mask row sums gives a usable
-- normalized kernel even when an input mask has zero probability.
theorem conditional_kernel_hypotheses
    {H P M : Type*} [Fintype H] [Fintype P] [Fintype M]
    [DecidableEq P] [DecidableEq M]
    (w : H → ℚ) (f : H → P) (μ : P → M → ℚ) (m₀ : M)
    (hw : ∀ h, 0 ≤ w h) (hμ : ∀ p m, 0 ≤ μ p m)
    (hrow : ∀ p, (∑ m, μ p m) = TSPGluing.marginal w f p) :
    (∀ h m, 0 ≤ TSPGluing.kernel w f μ m₀ (f h) m) ∧
      (∀ h, (∑ m, TSPGluing.kernel w f μ m₀ (f h) m) = 1) := by
  exact ⟨fun h m => TSPGluing.kernel_nonneg w f μ m₀ hw hμ (f h) m,
    fun h => TSPGluing.kernel_normalized w f μ m₀ hrow (f h)⟩

end TSPRecursiveGluing

#print axioms TSPRecursiveGluing.normalized_finite
#print axioms TSPRecursiveGluing.expectation_finite_depth
#print axioms TSPRecursiveGluing.normalized
#print axioms TSPRecursiveGluing.expectation_all_depths
#print axioms TSPRecursiveGluing.local_expectation_all_depths
#print axioms TSPRecursiveGluing.earlier_marginal
#print axioms TSPRecursiveGluing.support_invariant
#print axioms TSPRecursiveGluing.conditional_kernel_hypotheses
