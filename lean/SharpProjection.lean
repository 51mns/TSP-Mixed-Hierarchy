import SharpDual

/-! Pushing a real subtour point through a contraction. The image need not
satisfy the degree equations until the contracted shore is tight. -/
open scoped BigOperators
open Classical
namespace AIMath.TSP.Splice

variable {V W : Type} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
local instance instPairs (U : Type) [Fintype U] [DecidableEq U] : Fintype (Sym2 U) :=
  Fintype.ofSurjective Sym2.mk (Sym2.ind fun u v => ⟨(u, v), rfl⟩)
noncomputable section

def push (f : V → W) (y : Sym2 V → ℝ) (q : Sym2 W) : ℝ :=
  if q.IsDiag then 0 else ∑ p, if Sym2.map f p = q then y p else 0

def fibre (f : V → W) (S : Finset W) : Finset V :=
  Finset.univ.filter fun v => f v ∈ S

omit [Fintype W] in
theorem push_diag (f : V → W) (y : Sym2 V → ℝ) (w : W) :
    push f y (Sym2.diag w) = 0 := by
  simp [push, Sym2.diag]

theorem push_objective (f : V → W) (y : Sym2 V → ℝ)
    (c : Sym2 W → ℝ) (h : ∀ w, c (Sym2.diag w) = 0) :
    hkObjective c (push f y) = hkObjective (c ∘ Sym2.map f) y := by
  have weight (q : Sym2 W) :
      c q * push f y q = ∑ p, if Sym2.map f p = q then c q * y p else 0 := by
    by_cases d : q.IsDiag
    · obtain ⟨w, rfl⟩ := (Sym2.isDiag_iff_mem_range_diag q).mp d
      simp [h]
    simp [push, d, Finset.mul_sum, mul_ite]
  unfold hkObjective
  simp_rw [weight]
  rw [Finset.sum_comm]
  simp

theorem push_cut (f : V → W) (y : Sym2 V → ℝ) (S : Finset W) :
    fractionalCut (push f y) S = fractionalCut y (fibre f S) := by
  let c : Sym2 W → ℝ := fun q => if pairCrosses S q then 1 else 0
  have diag (w : W) : c (Sym2.diag w) = 0 := by
    simp [c, Sym2.diag, pairCrosses]
  have lifts (p : Sym2 V) : pairCrosses S (Sym2.map f p) ↔ pairCrosses (fibre f S) p := by
    induction p using Sym2.ind with
    | _ a b => simp [pairCrosses, fibre]
  simpa only [fractionalCut, hkObjective, c, Function.comp_apply, lifts, ite_mul, one_mul,
    zero_mul] using push_objective f y c diag

/-- All the cut and degree data retained by a one-shore contraction. -/
structure ImagePoint (z : Sym2 W → ℝ) (w : W) (s : ℝ) : Prop where
  nn : ∀ p, 0 ≤ z p
  diag : ∀ a, z (Sym2.diag a) = 0
  degree : ∀ a, fractionalCut z {a} = if a = w then s else 2
  cuts : ∀ S, S.Nonempty → (∃ v, v ∉ S) → 2 ≤ fractionalCut z S

theorem image_of_collapse (f : V → W) (onto : Function.Surjective f) (w : W)
    (single : ∀ a, a ≠ w → ∃ v, fibre f {a} = {v})
    {y : Sym2 V → ℝ} (hy : SubtourFeasible y) :
    ImagePoint (push f y) w (fractionalCut y (fibre f {w})) := by
  refine ⟨?_, push_diag f y, ?_, ?_⟩
  · intro p
    unfold push
    split
    · exact le_rfl
    apply Finset.sum_nonneg
    intro q _
    split
    · exact hy.1 _
    exact le_rfl
  · intro a
    rw [push_cut]
    split
    · next h => rw [h]
    · next h =>
        obtain ⟨v, hv⟩ := single a h
        rw [hv, hy.2.2.1]
  · rintro S ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨v, rfl⟩ := onto a
    obtain ⟨u, rfl⟩ := onto b
    rw [push_cut]
    exact hy.2.2.2 _ ⟨v, by simp [fibre, ha]⟩ ⟨u, by simp [fibre, hb]⟩

variable {z : Sym2 W → ℝ} {w : W} {s : ℝ}

theorem ImagePoint.tight (hz : ImagePoint z w s) (hs : s = 2) : SubtourFeasible z := by
  exact ⟨hz.nn, hz.diag, fun a => by simp [hz.degree, hs], hz.cuts⟩

theorem mass_identity (x : Sym2 W → ℝ) (diag : ∀ a, x (Sym2.diag a) = 0) :
    2 * (∑ p, x p) = ∑ a, fractionalCut x {a} := by
  have hz (p : Sym2 W) : 2 * x p = Bellman.vertexCharge (fun _ => 1) p * x p := by
    induction p using Sym2.ind with
    | _ a b =>
      rw [Bellman.vertexCharge_mk]
      split
      · next h => subst b; change 2 * x (Sym2.diag a) = _; simp [diag]
      · norm_num
  rw [Finset.mul_sum]
  simp_rw [hz, Bellman.vertexCharge, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [fractionalCut, ite_mul, one_mul, zero_mul]

theorem ImagePoint.mass (hz : ImagePoint z w s) :
    (∑ p, z p) = (Fintype.card W : ℝ) - 1 + s / 2 := by
  have h := mass_identity z hz.diag
  have aux (a : W) : fractionalCut z {a} = 2 + (if a = w then s - 2 else 0) := by
    rw [hz.degree]; split <;> ring
  simp only [aux, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  linarith

theorem subtour_mass {x : Sym2 V → ℝ} (hx : SubtourFeasible x) :
    (∑ p, x p) = Fintype.card V := by
  have h := mass_identity x hx.2.1
  simp [hx.2.2.1] at h
  linarith


/-- Reduced cost on real nonnegative weights. -/
theorem unit_lower {c x : Sym2 W → ℝ} (diag : ∀ a, x (Sym2.diag a) = 0)
    (nn : ∀ p, 0 ≤ x p) (lower : ∀ p, ¬p.IsDiag → 1 ≤ c p) :
    (∑ p, x p) ≤ hkObjective c x := by
  apply Finset.sum_le_sum
  intro p _
  by_cases h : p.IsDiag
  · obtain ⟨a, rfl⟩ := (Sym2.isDiag_iff_mem_range_diag p).mp h
    simp [diag]
  exact le_mul_of_one_le_left (nn p) (lower p h)

theorem forbid_expensive {c x : Sym2 W → ℝ} (diag : ∀ a, x (Sym2.diag a) = 0)
    (nn : ∀ p, 0 ≤ x p) (lower : ∀ p, ¬p.IsDiag → 1 ≤ c p)
    (tight : hkObjective c x = ∑ p, x p) (p : Sym2 W) (pos : x p ≠ 0) : c p = 1 := by
  have comp (q : Sym2 W) (_ : q ∈ Finset.univ) : x q ≤ c q * x q := by
    by_cases h : q.IsDiag
    · obtain ⟨a, rfl⟩ := (Sym2.isDiag_iff_mem_range_diag q).mp h
      simp [diag]
    exact le_mul_of_one_le_left (nn q) (lower q h)
  have e := (Finset.sum_eq_sum_iff_of_le comp).mp tight.symm p (Finset.mem_univ p)
  exact mul_right_cancel₀ pos (e.symm.trans (one_mul _).symm)

/-- On the 22-vertex factor the 11 matching pairs give 11 proper cuts.
Their half-prices add one on every off-matching edge, zero on each mate.
No componentwise unit upper bound is assumed for the contracted point. -/
theorem witness_lower (hz : ImagePoint z w s) (size : Fintype.card W = 22)
    (cuts : Fin 11 → Finset W) (proper : ∀ i, (cuts i).Nonempty ∧ ∃ v, v ∉ cuts i)
    (c : Sym2 W → ℝ)
    (minorant : ∀ p, ¬p.IsDiag →
      1 + Sharp.indexedCutCharge cuts (fun _ => 1/2) p ≤ c p) :
    32 + s/2 ≤ hkObjective c z := by
  let μ : Fin 11 → ℝ := fun _ => 1/2
  have minsum : (∑ p, z p) + ∑ p, Sharp.indexedCutCharge cuts μ p * z p ≤ hkObjective c z := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    by_cases h : p.IsDiag
    · obtain ⟨a, rfl⟩ := (Sym2.isDiag_iff_mem_range_diag p).mp h
      simp [hz.diag]
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right (minorant p h) (hz.nn p)
  have cuts_lb : (11 : ℝ) ≤ ∑ i, μ i * fractionalCut z (cuts i) := by
    calc
      _ = ∑ _i : Fin 11, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [μ]
        linarith [hz.cuts _ (proper i).1 (proper i).2]
  rw [Sharp.indexedCut_mass_identity, hz.mass, size] at minsum
  norm_num at minsum
  linarith

#print axioms push_objective
#print axioms push_cut
#print axioms image_of_collapse
#print axioms ImagePoint.tight
#print axioms ImagePoint.mass
#print axioms subtour_mass
#print axioms unit_lower
#print axioms forbid_expensive
#print axioms witness_lower
end
end AIMath.TSP.Splice
