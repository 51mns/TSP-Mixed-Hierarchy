import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
The all-length arithmetic part of the doubled-cycle transfer in §4 of
WRITER_GLUING.zip.  This file formalizes the parity-cardinality interval and
the rational class-flow calculation.  A uniform cyclic shift of a fixed block
also realizes each prescribed flip cardinality with the required one-point
marginal.  Encoding those flip sets into edge multiplicities and proving the
full local witness remain separate steps.
-/

namespace TSPCycleTransfer

open scoped BigOperators

noncomputable section

/-- Any set of flips whose cardinality has parity `parity` has a size in this
interval.  In a doubled-cycle node, the left and right endpoint bits prescribe
this parity. -/
theorem parity_cardinality_interval (k r parity : ℕ)
    (hk : 2 ≤ k) (hp : parity < 2)
    (hr : r ≤ k) (hpar : r % 2 = parity) :
    parity ≤ r ∧ r ≤ (if k % 2 = parity then k else k - 1) := by
  by_cases h : k % 2 = parity
  · simp [h]
    omega
  · simp [h]
    omega

/-- Both ends of the parity-cardinality interval are attainable. -/
theorem parity_interval_endpoints (k parity : ℕ)
    (hk : 2 ≤ k) (hp : parity < 2) :
    parity ≤ (if k % 2 = parity then k else k - 1) ∧
    (if k % 2 = parity then k else k - 1) ≤ k ∧
    (if k % 2 = parity then k else k - 1) % 2 = parity := by
  by_cases h : k % 2 = parity
  · simp [h]
    omega
  · simp [h]
    omega

/-- An intermediate rational flip frequency is a convex mixture of the
frequencies at the two endpoint cardinalities. -/
theorem rational_interval_is_mixture (a b x : ℚ) (hab : a ≤ b)
    (ha : a ≤ x) (hb : x ≤ b) :
    ∃ θ : ℚ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = θ * a + (1 - θ) * b := by
  by_cases heq : a = b
  · subst b
    have hx : x = a := le_antisymm hb ha
    subst x
    refine ⟨0, by norm_num, by norm_num, ?_⟩
    ring
  · have hab' : a < b := lt_of_le_of_ne hab heq
    let θ : ℚ := (b - x) / (b - a)
    have hd : 0 < b - a := sub_pos.mpr hab'
    have hθ : 0 ≤ θ := by
      dsimp [θ]
      exact div_nonneg (sub_nonneg.mpr hb) (le_of_lt hd)
    have hθ1 : θ ≤ 1 := by
      dsimp [θ]
      rw [div_le_one hd]
      linarith
    refine ⟨θ, hθ, hθ1, ?_⟩
    dsimp [θ]
    field_simp
    ring

/-- A feasible marginal flip rate is a rational mixture of the rates produced
by uniformly selecting subsets of the two endpoint cardinalities. -/
theorem feasible_flip_rate_is_endpoint_mixture (k parity : ℕ) (x : ℚ)
    (hk : 2 ≤ k) (hp : parity < 2)
    (hlo : (parity : ℚ) / k ≤ x)
    (hhi : x ≤ ((if k % 2 = parity then k else k - 1 : ℕ) : ℚ) / k) :
    ∃ θ : ℚ, 0 ≤ θ ∧ θ ≤ 1 ∧
      x = θ * ((parity : ℚ) / k) +
        (1 - θ) * (((if k % 2 = parity then k else k - 1 : ℕ) : ℚ) / k) := by
  let top := if k % 2 = parity then k else k - 1
  have hends := parity_interval_endpoints k parity hk hp
  have hkq : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hab : (parity : ℚ) / k ≤ (top : ℚ) / k := by
    apply (div_le_div_iff_of_pos_right hkq).2
    exact_mod_cast hends.1
  exact rational_interval_is_mixture _ _ _ hab hlo hhi

/-- A four-class mask distribution.  The fourth class is the empty/full
complementary pair, and class three is the distinguished pair partition. -/
structure Four where
  first : ℚ
  second : ℚ
  distinguished : ℚ
  fourth : ℚ
  deriving DecidableEq, Repr

@[ext]
theorem Four.ext {x y : Four} (hfirst : x.first = y.first)
    (hsecond : x.second = y.second)
    (hdistinguished : x.distinguished = y.distinguished)
    (hfourth : x.fourth = y.fourth) : x = y := by
  cases x
  cases y
  simp_all

/-- The admissible triangle of complementary-balanced mask laws. -/
def Admissible (p : Four) : Prop :=
  0 ≤ p.first ∧ 0 ≤ p.second ∧ 0 ≤ p.distinguished ∧ 0 ≤ p.fourth ∧
    p.first + p.second + p.distinguished + p.fourth = 1 ∧
    p.first + p.second = 2 / 3 ∧
    1 / 3 ≤ p.first + p.fourth ∧ 1 / 3 ≤ p.second + p.fourth

/-- Child-class probabilities induced by conditional flip frequencies. -/
def flow (p f : Four) : Four :=
  ⟨p.first * f.first + p.second * f.second,
   p.distinguished * f.distinguished + p.fourth * f.fourth,
   p.first * (1 - f.first) + p.second * (1 - f.second),
   p.distinguished * (1 - f.distinguished) + p.fourth * (1 - f.fourth)⟩

theorem odd_cycle_flow_exact (p : Four)
    (hsum : p.first + p.second + p.distinguished + p.fourth = 1)
    (hpair : p.first + p.second = 2 / 3) :
    flow p ⟨2 / 3, 2 / 3, 2 / 3, 2 / 3⟩ =
      ⟨4 / 9, 2 / 9, 2 / 9, 1 / 9⟩ := by
  rcases p with ⟨p1, p2, p3, p4⟩
  have h34 : p3 + p4 = 1 / 3 := by linarith
  apply Four.ext <;> simp [flow] <;> nlinarith

theorem odd_cycle_flow_preserves_admissibility (p : Four)
    (hp : Admissible p) :
    Admissible (flow p ⟨2 / 3, 2 / 3, 2 / 3, 2 / 3⟩) := by
  rcases p with ⟨p1, p2, p3, p4⟩
  rcases hp with ⟨hp1, hp2, hp3, hp4, hsum, hpair, hleft, hright⟩
  have hq := odd_cycle_flow_exact ⟨p1, p2, p3, p4⟩ hsum hpair
  rw [hq]
  norm_num [Admissible]

def rootA : Four := ⟨1 / 3, 1 / 3, 1 / 3, 0⟩
def rootB : Four := ⟨0, 2 / 3, 0, 1 / 3⟩
def rootC : Four := ⟨2 / 3, 0, 0, 1 / 3⟩

def evenFlipA : Four := ⟨1 / 2, 1, 1 / 2, 1⟩
def evenFlipB : Four := ⟨1 / 2, 1 / 2, 1 / 2, 1⟩
def evenFlipC : Four := ⟨1 / 2, 0, 1 / 2, 1⟩

/-- For even cycle length, the explicit three root-vertex transfers remain in
the admissible triangle. -/
theorem even_cycle_vertex_transfers :
    Admissible (flow rootA evenFlipA) ∧
    Admissible (flow rootB evenFlipB) ∧
    Admissible (flow rootC evenFlipC) := by
  norm_num [Admissible, flow, rootA, rootB, rootC,
    evenFlipA, evenFlipB, evenFlipC]

theorem even_cycle_vertex_flow_values :
    flow rootA evenFlipA = ⟨1 / 2, 1 / 6, 1 / 6, 1 / 6⟩ ∧
    flow rootB evenFlipB = ⟨1 / 3, 1 / 3, 1 / 3, 0⟩ ∧
    flow rootC evenFlipC = ⟨1 / 3, 1 / 3, 1 / 3, 0⟩ := by
  norm_num [flow, rootA, rootB, rootC, evenFlipA, evenFlipB, evenFlipC]

/-- Odd-cardinality flip subsets have marginal frequency in the interval
`[1/k, 1]` when `k` is odd, and `[1/k, (k-1)/k]` when `k` is even. -/
theorem odd_flip_frequency_endpoints (k : ℕ) (hk : 2 ≤ k) :
    let upper := if k % 2 = 1 then k else k - 1
    (1 : ℚ) / k ≤ (upper : ℚ) / k ∧
      (upper : ℚ) / k ≤ 1 := by
  dsimp
  have hkupper : 1 ≤ (if k % 2 = 1 then k else k - 1) ∧
      (if k % 2 = 1 then k else k - 1) ≤ k := by
    split_ifs <;> omega
  constructor
  · exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℚ) < k)).2
      (by exact_mod_cast hkupper.1)
  · exact (div_le_one (by positivity : (0 : ℚ) < k)).2 (by exact_mod_cast hkupper.2)

/-- Even-cardinality flip subsets include both the empty set and the largest
even subset. -/
theorem even_flip_frequency_endpoints (k : ℕ) (hk : 2 ≤ k) :
    let upper := if k % 2 = 0 then k else k - 1
    (0 : ℚ) ≤ (upper : ℚ) / k ∧
      (upper : ℚ) / k ≤ 1 := by
  dsimp
  have hkupper : 0 ≤ (if k % 2 = 0 then k else k - 1) ∧
      (if k % 2 = 0 then k else k - 1) ≤ k := by
    split_ifs <;> omega
  constructor
  · exact div_nonneg (by exact_mod_cast hkupper.1) (by positivity : (0 : ℚ) ≤ k)
  · exact (div_le_one (by positivity : (0 : ℚ) < k)).2 (by exact_mod_cast hkupper.2)

/-- For a cycle of odd length at least three, the target flip rate `2/3` lies
in both parity intervals used by §4. -/
theorem two_thirds_in_odd_cycle_intervals (k : ℕ)
    (hk : 3 ≤ k) (hkodd : k % 2 = 1) :
    (1 : ℚ) / k ≤ 2 / 3 ∧ 2 / 3 ≤ 1 ∧
      0 ≤ 2 / 3 ∧ 2 / 3 ≤ (if k % 2 = 1 then k - 1 else k : ℚ) / k := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_ne_zero : k % 2 ≠ 0 := by omega
  have hlow : (1 : ℚ) / k ≤ 2 / 3 := by
    apply (div_le_div_iff₀ hkq (by norm_num : (0 : ℚ) < 3)).2
    exact_mod_cast (by omega : 3 ≤ 2 * k)
  have hhigh : 2 / 3 ≤ (if k % 2 = 1 then k - 1 else k : ℚ) / k := by
    rw [if_pos hkodd]
    apply (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hkq).2
    have hkq3 : (3 : ℚ) ≤ k := by exact_mod_cast hk
    nlinarith
  exact ⟨hlow, by norm_num, by norm_num, hhigh⟩

/-- For every cycle length at least two, `1/2` lies in the odd-cardinality
flip interval. -/
theorem half_in_odd_flip_interval (k : ℕ) (hk : 2 ≤ k) :
    (1 : ℚ) / k ≤ 1 / 2 ∧
      1 / 2 ≤ (if k % 2 = 1 then k else k - 1 : ℚ) / k := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hupper : 1 ≤ (if k % 2 = 1 then k else k - 1) ∧
      k ≤ 2 * (if k % 2 = 1 then k else k - 1) := by
    split_ifs <;> omega
  have hupperQ : (k : ℚ) ≤ 2 *
      (if k % 2 = 1 then (k : ℚ) else (k - 1 : ℚ)) := by
    by_cases h : k % 2 = 1
    · simp [h]
      nlinarith
    · simp [h]
      have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk
      nlinarith
  constructor
  · apply (div_le_div_iff₀ hkq (by norm_num : (0 : ℚ) < 2)).2
    norm_num
    exact_mod_cast (by omega : 2 ≤ k)
  · apply (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hkq).2
    norm_num
    by_cases h : k % 2 = 1
    · simp [h] at hupperQ ⊢
      nlinarith
    · simp [h] at hupperQ ⊢
      nlinarith

/-- A fixed block of `r` consecutive residues in the cyclic group of order `k`.
Its cyclic translates give a concrete finite law for a flip subset. -/
def cyclicSeed (k r : ℕ) : Finset (ZMod k) :=
  Finset.univ.image fun i : Fin r => (i.val : ZMod k)

theorem cyclicSeed_card (k r : ℕ) (hr : r ≤ k) :
    (cyclicSeed k r).card = r := by
  classical
  unfold cyclicSeed
  have hinj : Set.InjOn (fun i : Fin r => (i.val : ZMod k))
      (Finset.univ : Finset (Fin r)) := by
    intro i _ j _ hij
    apply Fin.ext
    have hmod := (ZMod.natCast_eq_natCast_iff' i.val j.val k).mp hij
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hr),
      Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hr)] at hmod
    exact hmod
  have hc := (Finset.card_image_iff).2 hinj
  simpa using hc

/-- The outcome flip set after choosing a cyclic shift. -/
def cyclicShift (k r : ℕ) (a : ZMod k) : Finset (ZMod k) :=
  (cyclicSeed k r).image fun s => s + a

theorem cyclicShift_card (k r : ℕ) (hr : r ≤ k) (a : ZMod k) :
    (cyclicShift k r a).card = r := by
  classical
  have hinj : Set.InjOn (fun s : ZMod k => s + a) (cyclicSeed k r) := by
    intro s _ t _ hst
    exact add_right_cancel hst
  rw [cyclicShift, (Finset.card_image_iff).2 hinj, cyclicSeed_card k r hr]

/-- Shifts that make a fixed vertex land in the chosen seed. -/
def goodShifts (k r : ℕ) [NeZero k] (x : ZMod k) : Finset (ZMod k) :=
  Finset.univ.filter fun a => x - a ∈ cyclicSeed k r

/-- Translating a fixed `r`-set by a uniformly chosen cyclic shift gives each
vertex exactly `r` favorable shifts.  The law therefore gives every vertex
the same one-point marginal, without enumerating all `r`-subsets. -/
theorem goodShifts_card (k r : ℕ) [NeZero k] (hr : r ≤ k) (x : ZMod k) :
    (goodShifts k r x).card = r := by
  classical
  have heq : goodShifts k r x =
      (cyclicSeed k r).image (fun s => x - s) := by
    ext a
    simp only [goodShifts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro ha
      exact ⟨x - a, ha, by simp⟩
    · rintro ⟨s, hs, hsa⟩
      have hs' : s = x - a := by
        calc
          s = x - (x - s) := by simp
          _ = x - a := by rw [hsa]
      simpa [hs'] using hs
  have hinj : Set.InjOn (fun s => x - s) (cyclicSeed k r) := by
    intro s _ t _ hst
    have hst' : x - s = x - t := hst
    calc
      s = x - (x - s) := by simp
      _ = x - (x - t) := by rw [hst']
      _ = t := by simp
  rw [heq, (Finset.card_image_iff).2 hinj, cyclicSeed_card k r hr]

/-- The rational inclusion probability under cyclic translation is exactly
`r/k`, including the degenerate parity case `r = 0` or `r = k`. -/
theorem cyclic_shift_frequency (k r : ℕ) [NeZero k] (hr : r ≤ k)
    (x : ZMod k) :
    ((goodShifts k r x).card : ℚ) / (Fintype.card (ZMod k) : ℚ) =
      (r : ℚ) / k := by
  rw [goodShifts_card k r hr x, ZMod.card]

/-- The uniform probability assigned to each cyclic shift. -/
def uniformShiftMass (k : ℕ) [NeZero k] (_ : ZMod k) : ℚ :=
  1 / (Fintype.card (ZMod k) : ℚ)

theorem uniformShiftMass_normalized (k : ℕ) [NeZero k] :
    (∑ a : ZMod k, uniformShiftMass k a) = 1 := by
  have hk : (k : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  simp [uniformShiftMass, ZMod.card]
  field_simp [hk]

theorem uniformShiftMass_goodShifts (k r : ℕ) [NeZero k] (hr : r ≤ k)
    (x : ZMod k) :
    (∑ a ∈ goodShifts k r x, uniformShiftMass k a) = (r : ℚ) / k := by
  have hk : (k : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  simp [uniformShiftMass, goodShifts_card k r hr x, ZMod.card]
  field_simp [hk]

#print axioms TSPCycleTransfer.parity_cardinality_interval
#print axioms TSPCycleTransfer.parity_interval_endpoints
#print axioms TSPCycleTransfer.feasible_flip_rate_is_endpoint_mixture
#print axioms TSPCycleTransfer.odd_cycle_flow_exact
#print axioms TSPCycleTransfer.odd_cycle_flow_preserves_admissibility
#print axioms TSPCycleTransfer.even_cycle_vertex_transfers
#print axioms TSPCycleTransfer.even_cycle_vertex_flow_values
#print axioms TSPCycleTransfer.two_thirds_in_odd_cycle_intervals
#print axioms TSPCycleTransfer.half_in_odd_flip_interval
#print axioms TSPCycleTransfer.cyclic_shift_frequency
#print axioms TSPCycleTransfer.cyclicShift_card
#print axioms TSPCycleTransfer.uniformShiftMass_normalized
#print axioms TSPCycleTransfer.uniformShiftMass_goodShifts

end
end TSPCycleTransfer
