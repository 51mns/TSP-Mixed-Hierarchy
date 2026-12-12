import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact constants and the limiting integrality gap. The parameter runs
over naturals. To use the graph family, only the tail k ≥ 4 is needed. -/
namespace AIMath.TSP.SharpLimit
open Filter Topology
noncomputable section

def order (k : ℕ) : ℝ := 3 * k + 23
def hk (k : ℕ) : ℝ := order k * (3 * k + 4) + 33
def opt (k : ℕ) : ℝ := order k * (4 * k + 3) + 34
def ratio (k : ℕ) : ℝ := opt k / hk k

theorem hk_pos (k : ℕ) : 0 < hk k := by unfold hk order; positivity

theorem defect (k : ℕ) : 4 * hk k - 3 * opt k = 7 * order k + 30 := by
  unfold hk opt order
  ring

theorem error (k : ℕ) : 4/3 - ratio k = (7 * order k + 30) / (3 * hk k) := by
  rw [← defect, ratio]
  have h := hk_pos k
  field_simp

theorem below (k : ℕ) : ratio k < 4/3 := by
  apply sub_pos.mp
  rw [error]
  have h := hk_pos k
  unfold order
  positivity

theorem rate (k : ℕ) : 4/3 - ratio k ≤ 1 / ((k : ℝ) + 1) := by
  rw [error]
  apply (div_le_div_iff₀ (mul_pos (by norm_num) (hk_pos k)) (by positivity)).mpr
  unfold hk order
  nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

theorem tends : Tendsto ratio atTop (𝓝 (4/3)) := by
  have left := (tendsto_const_nhds (x := (4/3 : ℝ))).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at left
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le left tendsto_const_nhds
  · intro k
    change 4/3 - 1 / ((k : ℝ) + 1) ≤ ratio k
    linarith only [rate k]
  · exact fun k => (below k).le

/-- Any set of ratios containing the family from k=4 onward and satisfying
the distribution upper bound has supremum exactly four thirds. -/
theorem sharp (S : Set ℝ) (upper : ∀ a ∈ S, a ≤ 4/3)
    (family : ∀ k, 4 ≤ k → ratio k ∈ S) : IsLUB S (4/3) := by
  refine ⟨fun a ha => upper a ha, ?_⟩
  intro b hb
  apply le_of_tendsto tends
  exact (eventually_ge_atTop 4).mono fun k hk4 => hb (family k hk4)

#print axioms defect
#print axioms below
#print axioms rate
#print axioms tends
#print axioms sharp
end
end AIMath.TSP.SharpLimit
