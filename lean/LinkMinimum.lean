import PathMinimum

/-! Exact compression from positive physical link choices to parity pairs. -/
namespace AIMath.TSP.PathMinimum
open scoped BigOperators
noncomputable section

def cheap (w : Fin 2 → ℝ) : Fin 2 := if w 0 < w 1 then 0 else 1

theorem cheap_le (w : Fin 2 → ℝ) (t : Fin 2) : w (cheap w) ≤ w t := by
  fin_cases t <;> unfold cheap <;> split <;> simp <;> linarith

def pick (w : Fin 2 → ℝ) (p : P) (t : Fin 2) : Fin 3 :=
  if p = 0 then (if t = cheap w then 2 else 0)
  else ⟨(p t).val, Nat.lt_succ_of_lt (p t).isLt⟩

theorem pick_parity (w : Fin 2 → ℝ) (p : P) (t : Fin 2) :
    (pick w p t).val % 2 = (p t).val := by
  by_cases hp : p = 0
  · subst p
    simp only [pick, if_true]
    split <;> rfl
  · simp only [pick, if_neg hp, Nat.mod_eq_of_lt (p t).isLt]

theorem pick_positive (w : Fin 2 → ℝ) (p : P) : ∃ t, 0 < (pick w p t).val := by
  by_cases hp : p = 0
  · exact ⟨cheap w, by simp [pick, hp]⟩
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp hp
    refine ⟨t, ?_⟩
    simp only [pick, if_neg hp]
    exact Nat.pos_of_ne_zero (fun e => ht (Fin.ext e))

def price (w : Fin 2 → ℝ) (p : P) : ℝ := ∑ t, w t * ((pick w p t).val : ℝ)

theorem price_nonneg {w : Fin 2 → ℝ} (hw : ∀ t, 0 ≤ w t) (p : P) : 0 ≤ price w p :=
  Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (Nat.cast_nonneg _)

theorem price_zero (w : Fin 2 → ℝ) : price w 0 = w (cheap w) * 2 := by
  unfold price
  rw [Finset.sum_eq_single (cheap w)]
  · simp [pick]
  · intro t _ h
    simp [pick, h]
  · simp

theorem price_le {w : Fin 2 → ℝ} (hw : ∀ t, 0 ≤ w t) (m : Fin 2 → ℕ) (p : P)
    (positive : ∃ t, 0 < m t) (par : ∀ t, m t % 2 = (p t).val) :
    price w p ≤ ∑ t, w t * (m t : ℝ) := by
  by_cases hp : p = 0
  · subst p
    obtain ⟨t, ht⟩ := positive
    have even : m t % 2 = 0 := par t
    have two : 2 ≤ m t := by omega
    rw [price_zero]
    calc
      w (cheap w) * 2 ≤ w t * 2 := mul_le_mul_of_nonneg_right (cheap_le w t) (by norm_num)
      _ ≤ w t * (m t : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast two) (hw t)
      _ ≤ ∑ i, w i * (m i : ℝ) :=
        Finset.single_le_sum (f := fun i => w i * (m i : ℝ))
          (fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)) (Finset.mem_univ t)
  · apply Finset.sum_le_sum
    intro t _
    apply mul_le_mul_of_nonneg_left _ (hw t)
    have h : (pick w p t).val ≤ m t := by
      simp only [pick, if_neg hp, ← par t]
      exact Nat.mod_le _ _
    exact_mod_cast h

end
end AIMath.TSP.PathMinimum
#print axioms AIMath.TSP.PathMinimum.pick_parity
#print axioms AIMath.TSP.PathMinimum.pick_positive
#print axioms AIMath.TSP.PathMinimum.price_le
