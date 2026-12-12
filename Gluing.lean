import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option linter.unusedSectionVars false
open scoped BigOperators
namespace TSPGluing

variable {H P M : Type*} [Fintype H] [Fintype P] [Fintype M]
  [DecidableEq P] [DecidableEq M]

def marginal (w : H → ℚ) (f : H → P) (p : P) : ℚ :=
  ∑ h, if f h = p then w h else 0

def kernel (w : H → ℚ) (f : H → P) (μ : P → M → ℚ)
    (m₀ : M) (p : P) (m : M) : ℚ :=
  if marginal w f p = 0 then (if m = m₀ then 1 else 0)
  else μ p m / marginal w f p

def extension (w : H → ℚ) (f : H → P) (μ : P → M → ℚ)
    (m₀ : M) (h : H) (m : M) : ℚ :=
  w h * kernel w f μ m₀ (f h) m

theorem marginal_nonneg (w : H → ℚ) (f : H → P)
    (hw : ∀ h, 0 ≤ w h) (p : P) : 0 ≤ marginal w f p := by
  unfold marginal
  apply Finset.sum_nonneg
  intro h _
  split_ifs
  · exact hw h
  · exact le_rfl

theorem kernel_nonneg (w : H → ℚ) (f : H → P) (μ : P → M → ℚ)
    (m₀ : M) (hw : ∀ h, 0 ≤ w h) (hμ : ∀ p m, 0 ≤ μ p m)
    (p : P) (m : M) : 0 ≤ kernel w f μ m₀ p m := by
  unfold kernel
  split_ifs
  · norm_num
  · exact le_rfl
  · exact div_nonneg (hμ p m) (marginal_nonneg w f hw p)

theorem kernel_normalized (w : H → ℚ) (f : H → P) (μ : P → M → ℚ)
    (m₀ : M) (hrow : ∀ p, (∑ m, μ p m) = marginal w f p)
    (p : P) : (∑ m, kernel w f μ m₀ p m) = 1 := by
  by_cases hz : marginal w f p = 0
  · simp [kernel, hz]
  · simp only [kernel, if_neg hz]
    rw [← Finset.sum_div, hrow p, div_self hz]

theorem old_joint_preserved (w : H → ℚ) (f : H → P)
    (μ : P → M → ℚ) (m₀ : M)
    (hrow : ∀ p, (∑ m, μ p m) = marginal w f p) (h : H) :
    (∑ m, extension w f μ m₀ h m) = w h := by
  unfold extension
  rw [← Finset.mul_sum, kernel_normalized w f μ m₀ hrow, mul_one]

theorem local_joint_realized (w : H → ℚ) (f : H → P)
    (μ : P → M → ℚ) (m₀ : M)
    (hμ : ∀ p m, 0 ≤ μ p m)
    (hrow : ∀ p, (∑ m, μ p m) = marginal w f p)
    (p : P) (m : M) :
    (∑ h, if f h = p then extension w f μ m₀ h m else 0) = μ p m := by
  calc
    _ = marginal w f p * kernel w f μ m₀ p m := by
      unfold marginal
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      by_cases he : f h = p
      · simp [he, extension]
      · simp [he]
    _ = μ p m := by
      by_cases hz : marginal w f p = 0
      · have hm : μ p m ≤ ∑ j, μ p j :=
          Finset.single_le_sum (fun j _ => hμ p j) (Finset.mem_univ m)
        rw [hrow p, hz] at hm
        simp [hz, le_antisymm hm (hμ p m)]
      · simp only [kernel, if_neg hz]
        field_simp [hz]

theorem old_expectation_preserved (w : H → ℚ) (f : H → P)
    (μ : P → M → ℚ) (m₀ : M)
    (hrow : ∀ p, (∑ m, μ p m) = marginal w f p) (g : H → ℚ) :
    (∑ h, ∑ m, extension w f μ m₀ h m * g h) = ∑ h, w h * g h := by
  apply Finset.sum_congr rfl
  intro h _
  rw [← Finset.sum_mul, old_joint_preserved w f μ m₀ hrow]

theorem new_expectation_realized (w : H → ℚ) (f : H → P)
    (μ : P → M → ℚ) (m₀ : M)
    (hμ : ∀ p m, 0 ≤ μ p m)
    (hrow : ∀ p, (∑ m, μ p m) = marginal w f p) (g : P → M → ℚ) :
    (∑ h, ∑ m, extension w f μ m₀ h m * g (f h) m) =
      ∑ p, ∑ m, μ p m * g p m := by
  calc
    _ = ∑ h, ∑ m, ∑ p, if f h = p then extension w f μ m₀ h m * g p m else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro m _
      simp [eq_comm]
    _ = ∑ h, ∑ p, ∑ m, if f h = p then extension w f μ m₀ h m * g p m else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      exact Finset.sum_comm
    _ = ∑ p, ∑ h, ∑ m, if f h = p then extension w f μ m₀ h m * g p m else 0 := by
      exact Finset.sum_comm
    _ = ∑ p, ∑ m, ∑ h, if f h = p then extension w f μ m₀ h m * g p m else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro m _
      rw [← local_joint_realized w f μ m₀ hμ hrow p m, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      by_cases he : f h = p <;> simp [he]

theorem extension_nonneg (w : H → ℚ) (f : H → P) (μ : P → M → ℚ)
    (m₀ : M) (hw : ∀ h, 0 ≤ w h) (hμ : ∀ p m, 0 ≤ μ p m)
    (h : H) (m : M) : 0 ≤ extension w f μ m₀ h m :=
  mul_nonneg (hw h) (kernel_nonneg w f μ m₀ hw hμ (f h) m)

theorem total_mass_preserved (w : H → ℚ) (f : H → P)
    (μ : P → M → ℚ) (m₀ : M)
    (hrow : ∀ p, (∑ m, μ p m) = marginal w f p) :
    (∑ h, ∑ m, extension w f μ m₀ h m) = ∑ h, w h := by
  apply Finset.sum_congr rfl
  intro h _
  exact old_joint_preserved w f μ m₀ hrow h

-- Zero-mass histories cannot introduce a spurious positive outcome.
theorem positive_extension_support (w : H → ℚ) (f : H → P)
    (μ : P → M → ℚ) (m₀ : M)
    (hw : ∀ h, 0 ≤ w h) (hμ : ∀ p m, 0 ≤ μ p m)
    (h : H) (m : M) (he : 0 < extension w f μ m₀ h m) :
    0 < w h ∧ 0 < μ (f h) m := by
  have hwp : 0 < w h := by
    by_contra! hn
    have hz : w h = 0 := le_antisymm hn (hw h)
    simp [extension, hz] at he
  have hpge : w h ≤ marginal w f (f h) := by
    unfold marginal
    have hs := Finset.single_le_sum
      (s := (Finset.univ : Finset H))
      (f := fun k => if f k = f h then w k else 0)
      (fun k _ => by
        change 0 ≤ (if f k = f h then w k else 0)
        split_ifs
        · exact hw k
        · exact le_rfl)
      (Finset.mem_univ h)
    simpa using hs
  have hp : 0 < marginal w f (f h) := lt_of_lt_of_le hwp hpge
  refine ⟨hwp, ?_⟩
  by_cases hpos : 0 < μ (f h) m
  · exact hpos
  · have hz : μ (f h) m = 0 := le_antisymm (le_of_not_gt hpos) (hμ (f h) m)
    simp [extension, kernel, ne_of_gt hp, hz] at he

end TSPGluing

namespace TSPIteration

-- An observable assigned at stage 0, pulled back to later histories.
def liftObs {Hist : ℕ → Type*}
    (forget : (n : ℕ) → Hist (n+1) → Hist n) (g : Hist 0 → ℚ) :
    (n : ℕ) → Hist n → ℚ
  | 0 => g
  | n+1 => fun h => liftObs forget g n (forget n h)

-- Any finite number of normalized kernel extensions preserves the original
-- observable. old_expectation_preserved discharges the one-step hypothesis
-- when Hist (n+1) is a product of Hist n with the new choices.
theorem preserve_all_depths {Hist : ℕ → Type*}
    (forget : (n : ℕ) → Hist (n+1) → Hist n)
    (expect : (n : ℕ) → (Hist n → ℚ) → ℚ)
    (step : ∀ n (g : Hist n → ℚ),
      expect (n+1) (fun h => g (forget n h)) = expect n g)
    (g : Hist 0 → ℚ) (n : ℕ) :
    expect n (liftObs forget g n) = expect 0 g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change expect (n+1) (fun h => liftObs forget g n (forget n h)) =
      expect 0 g
    rw [step n, ih]

end TSPIteration

namespace TSPConnectivity
open Relation

-- Each child is internally connected; every quotient adjacency has an actual
-- positive interchild edge. Reachability in the quotient lifts to reachability
-- in the expanded graph. This is the bottom-up step, not an assertion that
-- arbitrary local witnesses exist.
theorem lift_path {V C : Type*} (edge : V → V → Prop)
    (child : V → C) (qedge : C → C → Prop)
    (fiber : ∀ x y, child x = child y → ReflTransGen edge x y)
    (lift : ∀ a b, qedge a b →
      ∃ x y, child x = a ∧ child y = b ∧ edge x y)
    {a b : C} (path : ReflTransGen qedge a b) :
    ∀ x y, child x = a → child y = b → ReflTransGen edge x y := by
  induction path with
  | refl =>
    intro x y hx hy
    exact fiber x y (hx.trans hy.symm)
  | @tail b c path e ih =>
    intro x y hx hy
    obtain ⟨u, v, hu, hv, huv⟩ := lift b c e
    exact (ih x u hx hu).trans
      ((ReflTransGen.single huv).trans (fiber v y (hv.trans hy.symm)))

theorem connected_expansion {V C : Type*} (edge : V → V → Prop)
    (child : V → C) (qedge : C → C → Prop)
    (fiber : ∀ x y, child x = child y → ReflTransGen edge x y)
    (lift : ∀ a b, qedge a b →
      ∃ x y, child x = a ∧ child y = b ∧ edge x y)
    (connected : ∀ a b, ReflTransGen qedge a b) :
    ∀ x y, ReflTransGen edge x y := by
  intro x y
  exact lift_path edge child qedge fiber lift (connected (child x) (child y))
    x y rfl rfl

end TSPConnectivity

#print axioms TSPGluing.local_joint_realized
#print axioms TSPGluing.old_expectation_preserved
#print axioms TSPGluing.new_expectation_realized
#print axioms TSPGluing.extension_nonneg
#print axioms TSPGluing.total_mass_preserved
#print axioms TSPConnectivity.connected_expansion

#print axioms TSPGluing.positive_extension_support
#print axioms TSPIteration.preserve_all_depths
