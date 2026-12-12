import SharpProjection

/-! A sufficient condition for uniqueness after a two-factor metric splice.
The finite geometric hypotheses are explicit. All competitors are real. -/
open scoped BigOperators
open Classical
namespace AIMath.TSP.Splice
variable {V B W : Type} [DecidableEq V] [Fintype V]
  [DecidableEq B] [Fintype B] [DecidableEq W] [Fintype W]
attribute [local instance] instPairs
noncomputable section

def Isolated (f : V → B) (t : Sym2 V → ℝ) (p : Sym2 V) : Prop :=
  ¬(Sym2.map f p).IsDiag ∧ ∀ q, t q = 1 → Sym2.map f q = Sym2.map f p → q = p

omit [Fintype B] in
theorem recover {f : V → B} {t y : Sym2 V → ℝ} {p : Sym2 V}
    (only : Isolated f t p) (supp : ∀ q, y q ≠ 0 → t q = 1) :
    push f y (Sym2.map f p) = y p := by
  rw [push, if_neg only.1, Finset.sum_eq_single p]
  · simp
  · intro q _ ne
    split
    · next g => by_contra h; exact ne (only.2 q (supp q h) g)
    · rfl
  · simp

theorem cut_complement (y : Sym2 V → ℝ) (S : Finset V) :
    fractionalCut y Sᶜ = fractionalCut y S := by
  unfold fractionalCut
  apply Finset.sum_congr rfl
  intro p _
  have h : pairCrosses Sᶜ p ↔ pairCrosses S p := by
    induction p using Sym2.ind with
    | _ a b => simp only [pairCrosses, Sym2.lift_mk, Finset.mem_compl]; tauto
  simp only [h]

structure Geometry (f : V → B) (g : V → W) (u : B) (r : W)
    (d : Sym2 B → ℝ) (c : Sym2 W → ℝ) (t : Sym2 V → ℝ) where
  ontoB : Function.Surjective f
  ontoW : Function.Surjective g
  singleB : ∀ a, a ≠ u → ∃ v, fibre f {a} = {v}
  singleW : ∀ a, a ≠ r → ∃ v, fibre g {a} = {v}
  shores : fibre g {r} = (fibre f {u})ᶜ
  proper : (fibre f {u}).Nonempty ∧ ∃ v, v ∉ fibre f {u}
  diagB : ∀ a, d (Sym2.diag a) = 0
  diagW : ∀ a, c (Sym2.diag a) = 0
  unitB : ∀ p, ¬p.IsDiag → 1 ≤ d p
  sizeW : Fintype.card W = 22
  pairs : Fin 11 → Finset W
  properW : ∀ i, (pairs i).Nonempty ∧ ∃ v, v ∉ pairs i
  unitW : ∀ p, ¬p.IsDiag → 1 + Sharp.indexedCutCharge pairs (fun _ => 1/2) p ≤ c p
  unitT : ∀ p, ¬p.IsDiag → 1 ≤ t p
  distinguish : ∀ p, ¬p.IsDiag → t p = 1 → Isolated f t p ∨ Isolated g t p

variable {f : V → B} {g : V → W} {u : B} {r : W} {d : Sym2 B → ℝ}
    {c : Sym2 W → ℝ} {t : Sym2 V → ℝ}

def total (f : V → B) (g : V → W) (d : Sym2 B → ℝ) (c : Sym2 W → ℝ)
    (t : Sym2 V → ℝ) (p : Sym2 V) : ℝ :=
  Fintype.card V * d (Sym2.map f p) + c (Sym2.map g p) + t p

def target (V B : Type) [Fintype V] [Fintype B] : ℝ :=
  (Fintype.card V : ℝ) * Fintype.card B + 33 + Fintype.card V

theorem Geometry.objective (data : Geometry f g u r d c t) (y : Sym2 V → ℝ) :
    hkObjective (total f g d c t) y =
      Fintype.card V * hkObjective d (push f y) +
      hkObjective c (push g y) + hkObjective t y := by
  rw [push_objective f y d data.diagB, push_objective g y c data.diagW]
  simp only [hkObjective, total, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    Function.comp_apply, mul_assoc]

variable {x y : Sym2 V → ℝ}

theorem Geometry.bounds (data : Geometry f g u r d c t) (hy : SubtourFeasible y) :
    let s := fractionalCut y (fibre f {u})
    2 ≤ s ∧
    (Fintype.card B : ℝ) - 1 + s/2 ≤ hkObjective d (push f y) ∧
    32 + s/2 ≤ hkObjective c (push g y) ∧
    (Fintype.card V : ℝ) ≤ hkObjective t y := by
  have b := image_of_collapse f data.ontoB u data.singleB hy
  have w := image_of_collapse g data.ontoW r data.singleW hy
  rw [data.shores, cut_complement] at w
  refine ⟨hy.2.2.2 _ data.proper.1 data.proper.2, ?_,
    witness_lower w data.sizeW data.pairs data.properW c data.unitW, ?_⟩
  · rw [← b.mass]
    exact unit_lower b.diag b.nn data.unitB
  · rw [← subtour_mass hy]
    exact unit_lower hy.2.1 hy.1 data.unitT

theorem Geometry.lower (data : Geometry f g u r d c t) (hy : SubtourFeasible y) :
    target V B + ((Fintype.card V : ℝ) + 1) / 2 *
      (fractionalCut y (fibre f {u}) - 2) ≤ hkObjective (total f g d c t) y := by
  obtain ⟨_, hb, hw, ht⟩ := data.bounds hy
  rw [data.objective, target]
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (Fintype.card V)),
    hw, ht]

theorem Geometry.equality (data : Geometry f g u r d c t) (hy : SubtourFeasible y)
    (attain : hkObjective (total f g d c t) y ≤ target V B) :
    fractionalCut y (fibre f {u}) = 2 ∧
    SubtourFeasible (push f y) ∧ SubtourFeasible (push g y) ∧
    hkObjective d (push f y) = Fintype.card B ∧ hkObjective c (push g y) = 33 ∧
    (∀ q, y q ≠ 0 → t q = 1) := by
  obtain ⟨hs, hb, hw, ht⟩ := data.bounds hy
  have npos : (0 : ℝ) < Fintype.card V := by
    obtain ⟨v, _⟩ := data.proper.1
    haveI : Nonempty V := ⟨v⟩
    exact_mod_cast Fintype.card_pos
  have eq : fractionalCut y (fibre f {u}) = 2 := by
    apply le_antisymm _ hs
    by_contra! h
    have pos := mul_pos (show 0 < ((Fintype.card V : ℝ) + 1) / 2 by positivity)
      (sub_pos.mpr h)
    linarith only [data.lower hy, attain, pos]
  have b := image_of_collapse f data.ontoB u data.singleB hy
  have w := image_of_collapse g data.ontoW r data.singleW hy
  rw [data.shores, cut_complement] at w
  rw [eq] at hb hw
  have bb : (Fintype.card B : ℝ) ≤ hkObjective d (push f y) := by linarith only [hb]
  have ww : 33 ≤ hkObjective c (push g y) := by linarith only [hw]
  rw [data.objective, target] at attain
  have mult := mul_le_mul_of_nonneg_left bb npos.le
  have ee : hkObjective d (push f y) = Fintype.card B := by
    apply le_antisymm _ bb
    apply le_of_mul_le_mul_left _ npos
    linarith only [attain, ww, ht]
  have eW : hkObjective c (push g y) = 33 := by linarith only [attain, ht, ww, mult]
  have eT : hkObjective t y = ∑ p, y p := by
    rw [subtour_mass hy]
    linarith only [attain, ht, ww, mult]
  exact ⟨eq, b.tight eq, w.tight eq, ee, eW, forbid_expensive hy.2.1 hy.1 data.unitT eT⟩

/-- The target is the minimum, and every real minimizer is the exhibited point.
Only uniqueness at the specified costs in the two smaller LPs is required. -/
theorem Geometry.unique (data : Geometry f g u r d c t) (hx : SubtourFeasible x)
    (costX : hkObjective (total f g d c t) x = target V B)
    (base : ∀ b, SubtourFeasible b → hkObjective d b = Fintype.card B → b = push f x)
    (witness : ∀ w, SubtourFeasible w → hkObjective c w = 33 → w = push g x)
    (hy : SubtourFeasible y) :
    target V B ≤ hkObjective (total f g d c t) y ∧
    (hkObjective (total f g d c t) y = target V B → y = x) := by
  constructor
  · have h := mul_nonneg (show 0 ≤ ((Fintype.card V : ℝ) + 1) / 2 by positivity)
      (sub_nonneg.mpr (data.bounds hy).1)
    exact (le_add_of_nonneg_right h).trans (data.lower hy)
  intro e
  obtain ⟨_, byf, wyf, hb, hw, sy⟩ := data.equality hy e.le
  obtain ⟨_, _, _, _, _, sx⟩ := data.equality hx costX.le
  funext p
  by_cases h : p.IsDiag
  · obtain ⟨a, rfl⟩ := (Sym2.isDiag_iff_mem_range_diag p).mp h
    rw [hy.2.1, hx.2.1]
  by_cases tp : t p = 1
  · rcases data.distinguish p h tp with ib | iw
    · rw [← recover ib sy, ← recover ib sx, base _ byf hb]
    · rw [← recover iw sy, ← recover iw sx, witness _ wyf hw]
  · rw [of_not_not (mt (sy p) tp), of_not_not (mt (sx p) tp)]

#print axioms recover
#print axioms Geometry.objective
#print axioms Geometry.bounds
#print axioms Geometry.lower
#print axioms Geometry.equality
#print axioms Geometry.unique

end
end AIMath.TSP.Splice
