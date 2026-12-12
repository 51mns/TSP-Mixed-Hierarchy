import Dual

open scoped BigOperators
open Classical

namespace AIMath.TSP.Sharp

open AIMath.TSP.Bellman

variable {V E I : Type} [DecidableEq V] [Fintype V]
  [Fintype E] [DecidableEq E] [Fintype I]

local instance : Fintype (Sym2 V) :=
  Fintype.ofSurjective Sym2.mk (Sym2.ind fun u v => ⟨(u, v), rfl⟩)

/-- The edge coefficient contributed by a finite indexed family of cut prices.
    Indexing permits repeated subsets, as in a certificate written with repeated
    constraints. -/
noncomputable def indexedCutCharge (cuts : I → Finset V) (μ : I → ℝ) (p : Sym2 V) : ℝ :=
  ∑ i, if pairCrosses (cuts i) p then μ i else 0

/-- Dual objective for vertex equality prices and lower-cut prices. -/
def indexedDualValue (π : V → ℝ) (μ : I → ℝ) : ℝ :=
  (∑ v, π v * 2) + ∑ i, μ i * 2

/-- Summing the edgewise cut coefficients against an assignment is the same as
    summing each cut price times that cut's fractional boundary. -/
theorem indexedCut_mass_identity (cuts : I → Finset V) (μ : I → ℝ)
    (x : Sym2 V → ℝ) :
    (∑ p, indexedCutCharge cuts μ p * x p) =
      ∑ i, μ i * fractionalCut x (cuts i) := by
  classical
  unfold indexedCutCharge
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  unfold fractionalCut
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : pairCrosses (cuts i) p
  · simp [h]
  · simp [h]

/-- General weak duality certificate. Each indexed cut must be nonempty and
    proper, each cut price is nonnegative, and the combined edge charge is
    dominated pointwise by the cost. -/
theorem indexed_cut_weak_duality (cost : Sym2 V → ℝ) (π : V → ℝ)
    (cuts : I → Finset V) (μ : I → ℝ)
    (cutNonempty : ∀ i, (cuts i).Nonempty)
    (cutProper : ∀ i, ∃ v, v ∉ cuts i)
    (μ_nonnegative : ∀ i, 0 ≤ μ i)
    (domination : ∀ p,
      vertexCharge π p + indexedCutCharge cuts μ p ≤ cost p)
    {x : Sym2 V → ℝ} (feasible : SubtourFeasible x) :
    indexedDualValue π μ ≤ hkObjective cost x := by
  classical
  have hcuts : (∑ i, μ i * 2) ≤ ∑ p, indexedCutCharge cuts μ p * x p := by
    rw [indexedCut_mass_identity cuts μ x]
    apply Finset.sum_le_sum
    intro i hi
    have hcut := feasible.2.2.2 (cuts i) (cutNonempty i) (cutProper i)
    exact mul_le_mul_of_nonneg_left hcut (μ_nonnegative i)
  have hdomination :
      (∑ p, (vertexCharge π p + indexedCutCharge cuts μ p) * x p) ≤
        hkObjective cost x := by
    unfold hkObjective
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_right (domination p) (feasible.1 p)
  unfold indexedDualValue
  rw [← vertex_balance feasible π]
  calc
    (∑ p, vertexCharge π p * x p) + ∑ i, μ i * 2 ≤
        (∑ p, vertexCharge π p * x p) +
          ∑ p, indexedCutCharge cuts μ p * x p := add_le_add_left hcuts _
    _ = ∑ p, (vertexCharge π p + indexedCutCharge cuts μ p) * x p := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ ≤ hkObjective cost x := hdomination

/-- A tight certificate makes the feasible point optimal in the original HK
    feasible domain. -/
theorem optimal_of_indexed_cut_certificate (cost : Sym2 V → ℝ) (π : V → ℝ)
    (cuts : I → Finset V) (μ : I → ℝ)
    (cutNonempty : ∀ i, (cuts i).Nonempty)
    (cutProper : ∀ i, ∃ v, v ∉ cuts i)
    (μ_nonnegative : ∀ i, 0 ≤ μ i)
    (domination : ∀ p,
      vertexCharge π p + indexedCutCharge cuts μ p ≤ cost p)
    {x : Sym2 V → ℝ} (feasible : SubtourFeasible x)
    (tight : hkObjective cost x = indexedDualValue π μ) :
    IsLeast {z : ℝ | ∃ y, SubtourFeasible y ∧ hkObjective cost y = z}
      (hkObjective cost x) := by
  refine ⟨⟨x, feasible, rfl⟩, ?_⟩
  rintro z ⟨y, hy, rfl⟩
  calc
    hkObjective cost x = indexedDualValue π μ := tight
    _ ≤ hkObjective cost y :=
      indexed_cut_weak_duality cost π cuts μ cutNonempty cutProper
        μ_nonnegative domination hy

noncomputable def indexedEdgeSlack (cost : Sym2 V → ℝ) (π : V → ℝ)
    (cuts : I → Finset V) (μ : I → ℝ) (p : Sym2 V) : ℝ :=
  cost p - (vertexCharge π p + indexedCutCharge cuts μ p)

noncomputable def indexedCutSlack (x : Sym2 V → ℝ) (cuts : I → Finset V) (i : I) : ℝ :=
  fractionalCut x (cuts i) - 2

/-- Exact primal-dual gap decomposition into edge slacks and cut slacks. -/
theorem indexed_dual_gap_decomposition (cost : Sym2 V → ℝ) (π : V → ℝ)
    (cuts : I → Finset V) (μ : I → ℝ) {x : Sym2 V → ℝ}
    (feasible : SubtourFeasible x) :
    hkObjective cost x - indexedDualValue π μ =
      (∑ p, indexedEdgeSlack cost π cuts μ p * x p) +
        ∑ i, μ i * indexedCutSlack x cuts i := by
  classical
  let A : ℝ := ∑ p, cost p * x p
  let B : ℝ := ∑ p, vertexCharge π p * x p
  let C : ℝ := ∑ p, indexedCutCharge cuts μ p * x p
  let D : ℝ := ∑ i, μ i * fractionalCut x (cuts i)
  let Vdual : ℝ := ∑ v, π v * 2
  let Cdual : ℝ := ∑ i, μ i * 2
  have hV : B = Vdual := by
    dsimp [B, Vdual]
    exact vertex_balance feasible π
  have hC : C = D := by
    dsimp [C, D]
    exact indexedCut_mass_identity cuts μ x
  have hEdge :
      (∑ p, indexedEdgeSlack cost π cuts μ p * x p) = A - B - C := by
    dsimp [indexedEdgeSlack, A, B, C]
    calc
      (∑ p, (cost p - (vertexCharge π p + indexedCutCharge cuts μ p)) * x p) =
          ∑ p, (cost p * x p -
            (vertexCharge π p * x p + indexedCutCharge cuts μ p * x p)) := by
              apply Finset.sum_congr rfl
              intro p hp
              ring
      _ = (∑ p, cost p * x p) -
          ∑ p, (vertexCharge π p * x p + indexedCutCharge cuts μ p * x p) :=
            by rw [Finset.sum_sub_distrib]
      _ = A - B - C := by
            rw [Finset.sum_add_distrib]
            ring
  have hCut :
      (∑ i, μ i * indexedCutSlack x cuts i) = D - Cdual := by
    dsimp [indexedCutSlack, D, Cdual]
    calc
      (∑ i, μ i * (fractionalCut x (cuts i) - 2)) =
          ∑ i, (μ i * fractionalCut x (cuts i) - μ i * 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i, μ i * fractionalCut x (cuts i)) - ∑ i, μ i * 2 :=
            by rw [Finset.sum_sub_distrib]
  dsimp [hkObjective, indexedDualValue, A, Vdual, Cdual]
  calc
    (∑ p, cost p * x p) - ((∑ v, π v * 2) + ∑ i, μ i * 2) =
        A - (Vdual + Cdual) := by rfl
    _ = A - (B + Cdual) := by rw [← hV]
    _ = (A - B - C) + (D - Cdual) := by rw [← hC]; ring
    _ = (∑ p, indexedEdgeSlack cost π cuts μ p * x p) +
        ∑ i, μ i * indexedCutSlack x cuts i := by rw [hEdge, hCut]

/-- Complementary slackness for the indexed certificate: every positive cut
    price has a tight cut, and every positive edge variable saturates its
    pointwise domination inequality. -/
theorem indexed_complementary_slackness (cost : Sym2 V → ℝ) (π : V → ℝ)
    (cuts : I → Finset V) (μ : I → ℝ)
    (cutNonempty : ∀ i, (cuts i).Nonempty)
    (cutProper : ∀ i, ∃ v, v ∉ cuts i)
    (μ_nonnegative : ∀ i, 0 ≤ μ i)
    (domination : ∀ p,
      vertexCharge π p + indexedCutCharge cuts μ p ≤ cost p)
    {x : Sym2 V → ℝ} (feasible : SubtourFeasible x)
    (tight : hkObjective cost x = indexedDualValue π μ) :
    (∀ i, 0 < μ i → fractionalCut x (cuts i) = 2) ∧
    (∀ p, 0 < x p → vertexCharge π p + indexedCutCharge cuts μ p = cost p) := by
  classical
  have hedge_nonneg (p : Sym2 V) :
      0 ≤ indexedEdgeSlack cost π cuts μ p * x p :=
    mul_nonneg (sub_nonneg.mpr (domination p)) (feasible.1 p)
  have hcut_nonneg (i : I) : 0 ≤ μ i * indexedCutSlack x cuts i := by
    have hcut := feasible.2.2.2 (cuts i) (cutNonempty i) (cutProper i)
    exact mul_nonneg (μ_nonnegative i) (sub_nonneg.mpr hcut)
  have hzero :
      (∑ p, indexedEdgeSlack cost π cuts μ p * x p) +
        ∑ i, μ i * indexedCutSlack x cuts i = 0 := by
    calc
      (∑ p, indexedEdgeSlack cost π cuts μ p * x p) +
          ∑ i, μ i * indexedCutSlack x cuts i =
        hkObjective cost x - indexedDualValue π μ :=
          (indexed_dual_gap_decomposition cost π cuts μ feasible).symm
      _ = 0 := sub_eq_zero.mpr tight
  have hedge_sum_nonneg : 0 ≤ ∑ p, indexedEdgeSlack cost π cuts μ p * x p :=
    Finset.sum_nonneg (fun p hp => hedge_nonneg p)
  have hcut_sum_nonneg : 0 ≤ ∑ i, μ i * indexedCutSlack x cuts i :=
    Finset.sum_nonneg (fun i hi => hcut_nonneg i)
  have hedge_sum_zero : ∑ p, indexedEdgeSlack cost π cuts μ p * x p = 0 := by
    linarith
  have hcut_sum_zero : ∑ i, μ i * indexedCutSlack x cuts i = 0 := by
    linarith
  constructor
  · intro i hμ
    have hterm : μ i * indexedCutSlack x cuts i = 0 := by
      apply le_antisymm
      · calc
          μ i * indexedCutSlack x cuts i ≤
              ∑ j, μ j * indexedCutSlack x cuts j :=
                Finset.single_le_sum (fun j hj => hcut_nonneg j) (Finset.mem_univ i)
          _ = 0 := hcut_sum_zero
      · exact hcut_nonneg i
    rcases mul_eq_zero.mp hterm with hprice | hslack
    · linarith
    · dsimp [indexedCutSlack] at hslack
      linarith
  · intro p hx
    have hterm : indexedEdgeSlack cost π cuts μ p * x p = 0 := by
      apply le_antisymm
      · calc
          indexedEdgeSlack cost π cuts μ p * x p ≤
              ∑ q, indexedEdgeSlack cost π cuts μ q * x q :=
                Finset.single_le_sum (fun q hq => hedge_nonneg q) (Finset.mem_univ p)
          _ = 0 := hedge_sum_zero
      · exact hedge_nonneg p
    rcases mul_eq_zero.mp hterm with hslack | hzeroX
    · dsimp [indexedEdgeSlack] at hslack
      linarith
    · linarith

end AIMath.TSP.Sharp

#print axioms AIMath.TSP.Sharp.indexedCut_mass_identity
#print axioms AIMath.TSP.Sharp.indexed_cut_weak_duality
#print axioms AIMath.TSP.Sharp.optimal_of_indexed_cut_certificate
#print axioms AIMath.TSP.Sharp.indexed_dual_gap_decomposition
#print axioms AIMath.TSP.Sharp.indexed_complementary_slackness
