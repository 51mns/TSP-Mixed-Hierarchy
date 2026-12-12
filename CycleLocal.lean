import LocalTransfer
import CycleTransfer
import Mathlib.Tactic

/-!
Concrete doubled-cycle multiplicities.  A `true` mode means that every pair
has one odd edge.  A `false` mode means that both edges in a pair are even or
both are odd.  The state chooses the odd track in the first mode and whether
both tracks are odd in the second mode.  The tie coin chooses which edge is
doubled when the even state is empty.
-/

namespace AIMath.TSP.CycleLocal

open scoped BigOperators
open Relation

/-- Multiplicity assigned to a labelled top or bottom edge of one internal
two-edge link. -/
def pairMultiplicity (oddMode state tieCoin topTrack : Bool) : ℕ :=
  if oddMode then
    if decide (topTrack = state) then 1 else 0
  else if state then 1 else if decide (topTrack = tieCoin) then 2 else 0

theorem pairMultiplicity_le_two (oddMode state tieCoin topTrack : Bool) :
    pairMultiplicity oddMode state tieCoin topTrack ≤ 2 := by
  cases oddMode <;> cases state <;> cases tieCoin <;> cases topTrack <;>
    simp [pairMultiplicity]

/-- Every internal link has at least one selected copy in every outcome. -/
theorem pairMultiplicity_positive (oddMode state tieCoin : Bool) :
    0 < pairMultiplicity oddMode state tieCoin true ∨
      0 < pairMultiplicity oddMode state tieCoin false := by
  cases oddMode <;> cases state <;> cases tieCoin <;> norm_num [pairMultiplicity]

/-- The total multiplicity of a two-edge link is independent of its state and
tie coin. -/
theorem pairMultiplicity_total (oddMode state tieCoin : Bool) :
    pairMultiplicity oddMode state tieCoin true +
      pairMultiplicity oddMode state tieCoin false = if oddMode then 1 else 2 := by
  cases oddMode <;> cases state <;> cases tieCoin <;> norm_num [pairMultiplicity]

/-- In odd mode, the parity mask picks the state-labelled track. -/
theorem pairMultiplicity_odd_mask (state tieCoin topTrack : Bool) :
    decide (pairMultiplicity true state tieCoin topTrack % 2 = 1) =
      decide (topTrack = state) := by
  cases state <;> cases tieCoin <;> cases topTrack <;> decide

/-- In even mode, the pair is either `00` or `11` in the parity mask. -/
theorem pairMultiplicity_even_mask (state tieCoin topTrack : Bool) :
    decide (pairMultiplicity false state tieCoin topTrack % 2 = 1) = state := by
  cases state <;> cases tieCoin <;> cases topTrack <;> decide

theorem pairMultiplicity_odd_complement (state tieCoin topTrack : Bool) :
    pairMultiplicity true state tieCoin topTrack +
      pairMultiplicity true (!state) tieCoin topTrack = 1 := by
  cases state <;> cases tieCoin <;> cases topTrack <;> decide

/-- Averaging the odd-mode state uniformly gives expected use `1/2` on each
labelled edge. -/
theorem odd_pair_edge_average (tieCoin topTrack : Bool) :
    (∑ state : Bool, (pairMultiplicity true state tieCoin topTrack : ℚ)) / 2 =
      1 / 2 := by
  cases tieCoin <;> cases topTrack <;> norm_num [pairMultiplicity]

/-- Averaging the tie coin uniformly gives expected use `1` on each edge in
even mode, for either pair state. -/
theorem even_pair_edge_average (state topTrack : Bool) :
    (∑ tieCoin : Bool, (pairMultiplicity false state tieCoin topTrack : ℚ)) / 2 =
      1 := by
  cases state <;> cases topTrack <;> norm_num [pairMultiplicity]

/-- Parity mask on one two-edge pair, ordered top then bottom. -/
def pairMask (oddMode state : Bool) : Fin 2 → Bool := fun track =>
  if oddMode then decide (decide (track.val = 0) = state) else state

/-- Child port order is left-top, left-bottom, right-top, right-bottom. -/
def childMask (oddMode leftState rightState : Bool) : Mask := fun port =>
  let rightSide := decide (2 ≤ port.val)
  let topTrack := decide (port.val % 2 = 0)
  pairMask oddMode (if rightSide then rightState else leftState)
    ⟨port.val % 2, by omega⟩

theorem childMask_even (oddMode leftState rightState : Bool) :
    EvenMask (childMask oddMode leftState rightState) := by
  classical
  rw [evenMask_iff_code]
  cases oddMode <;> cases leftState <;> cases rightState <;>
    decide

/-- Combine actual multiplicities on the left and right port pairs in the
fixed order `[left-top,left-bottom,right-top,right-bottom]`. -/
def fourPortMultiplicity (left right : Fin 2 → ℕ) : Fin 4 → ℕ := fun port =>
  if h : port.val < 2 then left ⟨port.val, h⟩
  else right ⟨port.val - 2, by have hp := port.isLt; omega⟩

theorem maskOf_fourPortMultiplicity (left right : Fin 2 → ℕ)
    (oddMode leftState rightState : Bool)
    (hleft : ∀ t, decide (left t % 2 = 1) = pairMask oddMode leftState t)
    (hright : ∀ t, decide (right t % 2 = 1) = pairMask oddMode rightState t) :
    maskOf (fourPortMultiplicity left right) = childMask oddMode leftState rightState := by
  funext port
  fin_cases port <;>
    simp [maskOf, fourPortMultiplicity, childMask, pairMask, hleft, hright]

theorem fourPort_mask_even (left right : Fin 2 → ℕ)
    (oddMode leftState rightState : Bool)
    (hleft : ∀ t, decide (left t % 2 = 1) = pairMask oddMode leftState t)
    (hright : ∀ t, decide (right t % 2 = 1) = pairMask oddMode rightState t) :
    EvenMask (maskOf (fourPortMultiplicity left right)) := by
  rw [maskOf_fourPortMultiplicity left right oddMode leftState rightState hleft hright]
  exact childMask_even oddMode leftState rightState

theorem internal_pair_child_mask (oddMode leftState rightState leftCoin rightCoin : Bool) :
    maskOf (fourPortMultiplicity
      (fun t => pairMultiplicity oddMode leftState leftCoin (decide (t.val = 0)))
      (fun t => pairMultiplicity oddMode rightState rightCoin (decide (t.val = 0)))) =
      childMask oddMode leftState rightState := by
  apply maskOf_fourPortMultiplicity
  · intro t
    cases oddMode <;> simp [pairMask, pairMultiplicity_odd_mask,
      pairMultiplicity_even_mask]
  · intro t
    cases oddMode <;> simp [pairMask, pairMultiplicity_odd_mask,
      pairMultiplicity_even_mask]

/-- The canonical mask classes of a child follow directly from whether the
left and right states agree.  Class `5/10` is the same-track distinguished
partition used by a doubled-cycle node. -/
theorem odd_child_mask_codes (leftState rightState : Bool) :
    maskCode (childMask true leftState rightState) =
      (if leftState = rightState then (if leftState then 5 else 10)
        else if leftState then 9 else 6) := by
  cases leftState <;> cases rightState <;> decide

theorem even_child_mask_codes (leftState rightState : Bool) :
    maskCode (childMask false leftState rightState) =
      (if leftState = rightState then (if leftState then 15 else 0)
        else if leftState then 3 else 12) := by
  cases leftState <;> cases rightState <;> decide

/-- Parity state at the left of child `i`, determined by the flips before it. -/
def parityBefore {k : ℕ} (start : Bool) (flips : Finset (Fin k)) (i : Fin k) : Bool :=
  Bool.xor start (decide ((flips.filter fun j => j.val < i.val).card % 2 = 1))

def flipsAt {k : ℕ} (flips : Finset (Fin k)) (i : Fin k) : Bool :=
  decide (i ∈ flips)

def parityAfter {k : ℕ} (start : Bool) (flips : Finset (Fin k)) (i : Fin k) : Bool :=
  Bool.xor (parityBefore start flips i) (flipsAt flips i)

theorem filter_card_le_split {k : ℕ} (flips : Finset (Fin k)) (i : Fin k) :
    (flips.filter fun j => j.val ≤ i.val).card =
      (flips.filter fun j => j.val < i.val).card + if i ∈ flips then 1 else 0 := by
  by_cases hi : i ∈ flips
  · have hset : flips.filter (fun j => j.val ≤ i.val) =
        insert i (flips.filter fun j => j.val < i.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hjle⟩
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr ⟨hj, by omega⟩
      · rintro (hji | ⟨hj, hjlt⟩)
        · subst j
          exact ⟨hi, le_rfl⟩
        · exact ⟨hj, le_of_lt hjlt⟩
    have hnot : i ∉ flips.filter (fun j => j.val < i.val) := by
      simp only [Finset.mem_filter]
      exact fun h => (not_lt_of_ge (le_rfl : i.val ≤ i.val)) h.2
    rw [hset, Finset.card_insert_of_notMem hnot]
    simp [hi]
  · have hset : flips.filter (fun j => j.val ≤ i.val) =
        flips.filter fun j => j.val < i.val := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hjle⟩
        refine ⟨hj, ?_⟩
        by_contra hnotlt
        have hji : j = i := by omega
        subst j
        exact hi hj
      · rintro ⟨hj, hjlt⟩
        exact ⟨hj, le_of_lt hjlt⟩
    rw [hset]
    simp [hi]

theorem parity_add_indicator (n : ℕ) (bit : Bool) :
    decide ((n + if bit then 1 else 0) % 2 = 1) =
      Bool.xor (decide (n % 2 = 1)) bit := by
  cases bit
  · simp
  · have hmod : n % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases hodd : n % 2 = 1
    · have hevenNext : (n + 1) % 2 = 0 := by omega
      simp [hodd, hevenNext]
    · have heven : n % 2 = 0 := by omega
      have hoddNext : (n + 1) % 2 = 1 := by omega
      simp [heven, hoddNext]

theorem parity_add_membership {α : Type*} [DecidableEq α] (n : ℕ)
    (s : Finset α) (x : α) :
    decide ((n + if x ∈ s then 1 else 0) % 2 = 1) =
      Bool.xor (decide (n % 2 = 1)) (decide (x ∈ s)) := by
  by_cases h : x ∈ s
  · simpa [h] using parity_add_indicator n true
  · simp [h]

theorem parityAfter_last {k : ℕ} (hk : 0 < k) (start : Bool)
    (flips : Finset (Fin k)) :
    parityAfter start flips ⟨k - 1, by omega⟩ =
      Bool.xor start (decide (flips.card % 2 = 1)) := by
  let last : Fin k := ⟨k - 1, by omega⟩
  change parityAfter start flips last =
    Bool.xor start (decide (flips.card % 2 = 1))
  have hall : flips.filter (fun j => j.val ≤ last.val) = flips := by
    apply Finset.filter_eq_self.mpr
    intro j _
    change j.val ≤ k - 1
    omega
  have hsplit := filter_card_le_split flips last
  rw [hall] at hsplit
  unfold parityAfter parityBefore flipsAt
  rw [hsplit, parity_add_membership]
  exact Bool.xor_assoc start
    (decide ((flips.filter fun j => j.val < last.val).card % 2 = 1))
    (decide (last ∈ flips))

/-- The natural number represented by a parity bit. -/
def parityValue (parity : Bool) : ℕ := if parity then 1 else 0

/-- The upper endpoint of the attainable cardinality interval for a fixed
parity. -/
def upperFlipCard (k : ℕ) (parity : Bool) : ℕ :=
  if k % 2 = parityValue parity then k else k - 1

theorem upperFlipCard_bounds (k : ℕ) (parity : Bool) (hk : 2 ≤ k) :
    parityValue parity ≤ upperFlipCard k parity ∧
      upperFlipCard k parity ≤ k ∧
      upperFlipCard k parity % 2 = parityValue parity := by
  have hp : parityValue parity < 2 := by cases parity <;> simp [parityValue]
  simpa [upperFlipCard] using
    TSPCycleTransfer.parity_interval_endpoints k (parityValue parity) hk hp

/-- Convert residues to the ordinary linear index used by the doubled path. -/
def zmodToFin {k : ℕ} [NeZero k] (x : ZMod k) : Fin k := ⟨x.val, x.val_lt⟩

def finCycleShift (k r : ℕ) [NeZero k] (a : ZMod k) : Finset (Fin k) :=
  (TSPCycleTransfer.cyclicShift k r a).image (zmodToFin (k := k))

theorem finCycleShift_card (k r : ℕ) [NeZero k] (hr : r ≤ k) (a : ZMod k) :
    (finCycleShift k r a).card = r := by
  classical
  have hinj : Function.Injective (zmodToFin (k := k)) := by
    intro a b hab
    apply ZMod.val_injective k
    exact congrArg Fin.val hab
  rw [finCycleShift, Finset.card_image_iff.mpr hinj.injOn,
    TSPCycleTransfer.cyclicShift_card k r hr a]

theorem finCycleShift_mem (k r : ℕ) [NeZero k] (a : ZMod k) (i : Fin k) :
    i ∈ finCycleShift k r a ↔
      (i.val : ZMod k) ∈ TSPCycleTransfer.cyclicShift k r a := by
  classical
  constructor
  · intro hi
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp hi
    have hxval : x.val = i.val := by
      exact congrArg Fin.val hxi
    have hcast : (i.val : ZMod k) = x := by
      apply ZMod.val_injective k
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, hxval]
    rw [hcast]
    exact hx
  · intro hi
    refine Finset.mem_image.mpr ⟨(i.val : ZMod k), hi, ?_⟩
    apply Fin.ext
    simp [zmodToFin, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

theorem cyclicShift_mem_iff (k r : ℕ) (a x : ZMod k) :
    x ∈ TSPCycleTransfer.cyclicShift k r a ↔
      x - a ∈ TSPCycleTransfer.cyclicSeed k r := by
  classical
  rw [TSPCycleTransfer.cyclicShift]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, hEq⟩
    rw [← hEq]
    simpa using hs
  · intro hs
    exact ⟨x - a, hs, by simp⟩

theorem finCycleShift_favorable (k r : ℕ) [NeZero k] (_hr : r ≤ k) (i : Fin k) :
    (Finset.univ.filter fun a : ZMod k => i ∈ finCycleShift k r a) =
      TSPCycleTransfer.goodShifts k r (i.val : ZMod k) := by
  classical
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    TSPCycleTransfer.goodShifts, Finset.mem_filter]
  rw [finCycleShift_mem, cyclicShift_mem_iff]

theorem uniformFinCycleShift_marginal (k r : ℕ) [NeZero k] (hr : r ≤ k)
    (i : Fin k) :
    (∑ a : ZMod k,
      if i ∈ finCycleShift k r a then TSPCycleTransfer.uniformShiftMass k a else 0) =
      (r : ℚ) / k := by
  classical
  rw [← Finset.sum_filter]
  rw [finCycleShift_favorable k r hr i]
  exact TSPCycleTransfer.uniformShiftMass_goodShifts k r hr (i.val : ZMod k)

/-- A finite outcome stores the endpoint branch and its cyclic translate. -/
abbrev FlipOutcome (k : ℕ) := Bool × ZMod k

def cycleFlipSet (k : ℕ) [NeZero k] (parity : Bool) (o : FlipOutcome k) :
    Finset (Fin k) :=
  finCycleShift k (if o.1 then upperFlipCard k parity else parityValue parity) o.2

/-- Rational kernel on the lower and upper parity-cardinality endpoints. -/
def cycleFlipKernel {k : ℕ} [NeZero k] (theta : ℚ) (o : FlipOutcome k) : ℚ :=
  (if o.1 then 1 - theta else theta) *
    TSPCycleTransfer.uniformShiftMass k o.2

theorem cycleFlipKernel_nonneg {k : ℕ} [NeZero k] (theta : ℚ)
    (hθ0 : 0 ≤ theta) (hθ1 : theta ≤ 1) (o : FlipOutcome k) :
    0 ≤ cycleFlipKernel theta o := by
  unfold cycleFlipKernel TSPCycleTransfer.uniformShiftMass
  apply mul_nonneg
  · split_ifs <;> linarith
  · positivity

theorem cycleFlipKernel_normalized {k : ℕ} [NeZero k] (theta : ℚ) :
    (∑ o : FlipOutcome k, cycleFlipKernel theta o) = 1 := by
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  simp only [cycleFlipKernel, Bool.false_eq_true, if_true, if_false]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [TSPCycleTransfer.uniformShiftMass_normalized]
  ring

theorem cycleFlipSet_card {k : ℕ} [NeZero k] (parity : Bool)
    (o : FlipOutcome k) (hk : 2 ≤ k) :
    (cycleFlipSet k parity o).card % 2 = parityValue parity := by
  have hupper := upperFlipCard_bounds k parity hk
  unfold cycleFlipSet
  rw [finCycleShift_card]
  · split
    · exact hupper.2.2
    · cases parity <;> simp [parityValue]
  · split
    · exact hupper.2.1
    · cases parity <;> simp [parityValue, show 1 ≤ k from by omega]

theorem cycleFlipSet_card_le {k : ℕ} [NeZero k] (parity : Bool)
    (o : FlipOutcome k) (hk : 2 ≤ k) :
    (cycleFlipSet k parity o).card ≤ k := by
  have hupper := upperFlipCard_bounds k parity hk
  unfold cycleFlipSet
  rw [finCycleShift_card]
  · split
    · exact hupper.2.1
    · cases parity <;> simp [parityValue, show 1 ≤ k from by omega]
  · split
    · exact hupper.2.1
    · cases parity <;> simp [parityValue, show 1 ≤ k from by omega]

theorem uniformFinCycleShift_weighted_marginal {k : ℕ} [NeZero k]
    (r : ℕ) (hr : r ≤ k) (i : Fin k) (c : ℚ) :
    (∑ a : ZMod k,
      if i ∈ finCycleShift k r a then
        c * TSPCycleTransfer.uniformShiftMass k a else 0) = c * ((r : ℚ) / k) := by
  calc
    _ = ∑ a : ZMod k,
        c * (if i ∈ finCycleShift k r a then
          TSPCycleTransfer.uniformShiftMass k a else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          split_ifs <;> simp
    _ = c * (∑ a : ZMod k,
        if i ∈ finCycleShift k r a then
          TSPCycleTransfer.uniformShiftMass k a else 0) := by
          rw [Finset.mul_sum]
    _ = _ := by rw [uniformFinCycleShift_marginal k r hr i]

theorem cycleFlipSet_member_probability {k : ℕ} [NeZero k] (parity : Bool)
    (theta : ℚ) (hk : 2 ≤ k) (i : Fin k) :
    (∑ o : FlipOutcome k,
      if i ∈ cycleFlipSet k parity o then cycleFlipKernel theta o else 0) =
      theta * ((parityValue parity : ℚ) / k) +
        (1 - theta) * ((upperFlipCard k parity : ℚ) / k) := by
  classical
  have hUpper : (∑ a : ZMod k,
      if i ∈ finCycleShift k (upperFlipCard k parity) a then
        (1 - theta) * TSPCycleTransfer.uniformShiftMass k a else 0) =
      (1 - theta) * ((upperFlipCard k parity : ℚ) / k) :=
    uniformFinCycleShift_weighted_marginal _
      (upperFlipCard_bounds k parity hk).2.1 i (1 - theta)
  have hLower : (∑ a : ZMod k,
      if i ∈ finCycleShift k (parityValue parity) a then
        theta * TSPCycleTransfer.uniformShiftMass k a else 0) =
      theta * ((parityValue parity : ℚ) / k) := by
    apply uniformFinCycleShift_weighted_marginal
    exact (upperFlipCard_bounds k parity hk).1.trans
      (upperFlipCard_bounds k parity hk).2.1
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [cycleFlipSet, cycleFlipKernel, Bool.false_eq_true,
    if_true, if_false]
  rw [hUpper, hLower]
  ring

theorem cycleFlipKernel_realizes_interval {k : ℕ} [NeZero k] (parity : Bool)
    (x : ℚ) (hk : 2 ≤ k)
    (hlo : (parityValue parity : ℚ) / k ≤ x)
    (hhi : x ≤ (upperFlipCard k parity : ℚ) / k) :
    ∃ theta : ℚ, 0 ≤ theta ∧ theta ≤ 1 ∧
      x = theta * ((parityValue parity : ℚ) / k) +
        (1 - theta) * ((upperFlipCard k parity : ℚ) / k) ∧
      ∀ i : Fin k,
        (∑ o : FlipOutcome k,
          if i ∈ cycleFlipSet k parity o then cycleFlipKernel theta o else 0) = x := by
  have hp : parityValue parity < 2 := by cases parity <;> simp [parityValue]
  obtain ⟨theta, hθ0, hθ1, hx⟩ :=
    TSPCycleTransfer.feasible_flip_rate_is_endpoint_mixture k (parityValue parity) x
      hk hp hlo hhi
  have hx' : x = theta * ((parityValue parity : ℚ) / k) +
      (1 - theta) * ((upperFlipCard k parity : ℚ) / k) := by
    simpa [upperFlipCard, parityValue] using hx
  refine ⟨theta, hθ0, hθ1, hx', ?_⟩
  intro i
  rw [cycleFlipSet_member_probability parity theta hk i]
  exact hx'.symm

noncomputable def cycleThetaForRate {k : ℕ} [NeZero k] (parity : Bool)
    (x : ℚ) (hk : 2 ≤ k)
    (hlo : (parityValue parity : ℚ) / k ≤ x)
    (hhi : x ≤ (upperFlipCard k parity : ℚ) / k) : ℚ :=
  Classical.choose (cycleFlipKernel_realizes_interval parity x hk hlo hhi)

theorem cycleThetaForRate_spec {k : ℕ} [NeZero k] (parity : Bool)
    (x : ℚ) (hk : 2 ≤ k)
    (hlo : (parityValue parity : ℚ) / k ≤ x)
    (hhi : x ≤ (upperFlipCard k parity : ℚ) / k) :
    0 ≤ cycleThetaForRate parity x hk hlo hhi ∧
    cycleThetaForRate parity x hk hlo hhi ≤ 1 ∧
    x = cycleThetaForRate parity x hk hlo hhi *
      ((parityValue parity : ℚ) / k) +
      (1 - cycleThetaForRate parity x hk hlo hhi) *
        ((upperFlipCard k parity : ℚ) / k) := by
  rcases Classical.choose_spec
      (cycleFlipKernel_realizes_interval parity x hk hlo hhi) with
    ⟨hθ0, hθ1, hx, _⟩
  exact ⟨hθ0, hθ1, hx⟩

/-- The full local sample additionally carries one fair tie bit, reused at
every internal link. -/
abbrev CycleOutcome (k : ℕ) := FlipOutcome k × Bool

def cycleOutcomeFlips (k : ℕ) [NeZero k] (parity : Bool) (o : CycleOutcome k) :
    Finset (Fin k) := cycleFlipSet k parity o.1

def cycleOutcomeWeight {k : ℕ} [NeZero k] (theta : ℚ) (o : CycleOutcome k) : ℚ :=
  cycleFlipKernel theta o.1 / 2

theorem cycleOutcomeWeight_nonneg {k : ℕ} [NeZero k] (theta : ℚ)
    (hθ0 : 0 ≤ theta) (hθ1 : theta ≤ 1) (o : CycleOutcome k) :
    0 ≤ cycleOutcomeWeight theta o := by
  unfold cycleOutcomeWeight
  exact div_nonneg (cycleFlipKernel_nonneg theta hθ0 hθ1 o.1) (by norm_num)

theorem cycleOutcomeWeight_normalized {k : ℕ} [NeZero k] (theta : ℚ) :
    (∑ o : CycleOutcome k, cycleOutcomeWeight theta o) = 1 := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ o : FlipOutcome k, ∑ b : Bool, cycleOutcomeWeight theta (o, b)) =
        ∑ o : FlipOutcome k, cycleFlipKernel theta o := by
      apply Finset.sum_congr rfl
      intro o _
      rw [Fintype.sum_bool]
      simp [cycleOutcomeWeight]
    _ = 1 := cycleFlipKernel_normalized theta

theorem cycleOutcome_flip_marginal {k : ℕ} [NeZero k] (parity : Bool)
    (theta : ℚ) (hk : 2 ≤ k) (i : Fin k) :
    (∑ o : CycleOutcome k,
      if i ∈ cycleOutcomeFlips k parity o then cycleOutcomeWeight theta o else 0) =
      theta * ((parityValue parity : ℚ) / k) +
        (1 - theta) * ((upperFlipCard k parity : ℚ) / k) := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ o : FlipOutcome k, ∑ b : Bool,
        if i ∈ cycleOutcomeFlips k parity (o, b) then
          cycleOutcomeWeight theta (o, b) else 0) =
      ∑ o : FlipOutcome k,
        if i ∈ cycleFlipSet k parity o then cycleFlipKernel theta o else 0 := by
      apply Finset.sum_congr rfl
      intro o _
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ cycleFlipSet k parity o
      · simp [cycleOutcomeFlips, cycleOutcomeWeight, hi]
      · simp [cycleOutcomeFlips, hi]
    _ = _ := cycleFlipSet_member_probability parity theta hk i

noncomputable def cycleRateKernel {k : ℕ} [NeZero k] (parity : Bool)
    (x : ℚ) (hk : 2 ≤ k)
    (hlo : (parityValue parity : ℚ) / k ≤ x)
    (hhi : x ≤ (upperFlipCard k parity : ℚ) / k) : CycleOutcome k → ℚ :=
  fun o => cycleOutcomeWeight (cycleThetaForRate parity x hk hlo hhi) o

theorem cycleRateKernel_nonneg {k : ℕ} [NeZero k] (parity : Bool)
    (x : ℚ) (hk : 2 ≤ k)
    (hlo : (parityValue parity : ℚ) / k ≤ x)
    (hhi : x ≤ (upperFlipCard k parity : ℚ) / k) (o : CycleOutcome k) :
    0 ≤ cycleRateKernel parity x hk hlo hhi o := by
  apply cycleOutcomeWeight_nonneg
  · exact (cycleThetaForRate_spec parity x hk hlo hhi).1
  · exact (cycleThetaForRate_spec parity x hk hlo hhi).2.1

theorem cycleRateKernel_normalized {k : ℕ} [NeZero k] (parity : Bool)
    (x : ℚ) (hk : 2 ≤ k)
    (hlo : (parityValue parity : ℚ) / k ≤ x)
    (hhi : x ≤ (upperFlipCard k parity : ℚ) / k) :
    (∑ o : CycleOutcome k, cycleRateKernel parity x hk hlo hhi o) = 1 :=
  cycleOutcomeWeight_normalized (cycleThetaForRate parity x hk hlo hhi)

theorem cycleRateKernel_flip_marginal {k : ℕ} [NeZero k] (parity : Bool)
    (x : ℚ) (hk : 2 ≤ k)
    (hlo : (parityValue parity : ℚ) / k ≤ x)
    (hhi : x ≤ (upperFlipCard k parity : ℚ) / k) (i : Fin k) :
    (∑ o : CycleOutcome k,
      if i ∈ cycleOutcomeFlips k parity o then cycleRateKernel parity x hk hlo hhi o
      else 0) = x := by
  change (∑ o : CycleOutcome k,
      if i ∈ cycleOutcomeFlips k parity o then
        cycleOutcomeWeight (cycleThetaForRate parity x hk hlo hhi) o else 0) = x
  rw [cycleOutcome_flip_marginal parity
    (cycleThetaForRate parity x hk hlo hhi) hk i]
  exact (cycleThetaForRate_spec parity x hk hlo hhi).2.2.symm

theorem cycleOutcome_final_parity {k : ℕ} [NeZero k] (parity start : Bool)
    (o : CycleOutcome k) (hk : 2 ≤ k) :
    parityAfter start (cycleOutcomeFlips k parity o)
      ⟨k - 1, by omega⟩ = Bool.xor start parity := by
  rw [parityAfter_last (by omega) start (cycleOutcomeFlips k parity o)]
  have hc := cycleFlipSet_card parity o.1 hk
  have hbit : decide ((cycleOutcomeFlips k parity o).card % 2 = 1) = parity := by
    cases parity
    · have hz : (cycleOutcomeFlips k false o).card % 2 = 0 := by
        simpa [cycleOutcomeFlips, parityValue] using hc
      simp [hz]
    · have ho : (cycleOutcomeFlips k true o).card % 2 = 1 := by
        simpa [cycleOutcomeFlips, parityValue] using hc
      simp [ho]
  rw [hbit]

/-- The parity mask produced at child `i` by its two adjacent pair states. -/
def childMaskOfFlips {k : ℕ} (oddMode start : Bool)
    (flips : Finset (Fin k)) (i : Fin k) : Mask :=
  childMask oddMode (parityBefore start flips i) (parityAfter start flips i)

theorem childMaskOfFlips_even {k : ℕ} (oddMode start : Bool)
    (flips : Finset (Fin k)) (i : Fin k) :
    EvenMask (childMaskOfFlips oddMode start flips i) :=
  childMask_even _ _ _

/-- Multiplicity on the internal link to the right of child `i`.  Such a link
exists for `i.val < k-1`. -/
def linkMultiplicity {k : ℕ} (oddMode start : Bool) (flips : Finset (Fin k))
    (tieCoin : Fin (k - 1) → Bool) (i : Fin (k - 1)) (topTrack : Bool) : ℕ :=
  pairMultiplicity oddMode (parityAfter start flips ⟨i.val, by omega⟩)
    (tieCoin i) topTrack

theorem linkMultiplicity_le_two {k : ℕ} (oddMode start : Bool)
    (flips : Finset (Fin k)) (tieCoin : Fin (k - 1) → Bool)
    (i : Fin (k - 1)) (topTrack : Bool) :
    linkMultiplicity oddMode start flips tieCoin i topTrack ≤ 2 :=
  pairMultiplicity_le_two _ _ _ _

theorem linkMultiplicity_positive {k : ℕ} (oddMode start : Bool)
    (flips : Finset (Fin k)) (tieCoin : Fin (k - 1) → Bool) (i : Fin (k - 1)) :
    0 < linkMultiplicity oddMode start flips tieCoin i true ∨
      0 < linkMultiplicity oddMode start flips tieCoin i false :=
  pairMultiplicity_positive _ _ _

/-- Quotient adjacency supplied by a positive two-edge internal link. -/
def selectedCycleEdge {k : ℕ} (oddMode start : Bool) (flips : Finset (Fin k))
    (tieCoin : Fin (k - 1) → Bool) (a b : Fin k) : Prop :=
  ∃ l : Fin (k - 1),
    ((a.val = l.val ∧ b.val = l.val + 1) ∨
      (b.val = l.val ∧ a.val = l.val + 1)) ∧
    (0 < linkMultiplicity oddMode start flips tieCoin l true ∨
      0 < linkMultiplicity oddMode start flips tieCoin l false)

theorem selectedCycleEdge_symm {k : ℕ} (oddMode start : Bool)
    (flips : Finset (Fin k)) (tieCoin : Fin (k - 1) → Bool) :
    Symmetric (selectedCycleEdge oddMode start flips tieCoin) := by
  intro a b h
  obtain ⟨l, hab, hp⟩ := h
  exact ⟨l, Or.symm hab, hp⟩

/-- Every consecutive pair of children is adjacent in the selected support. -/
theorem selectedCycleEdge_consecutive {k : ℕ} (oddMode start : Bool)
    (flips : Finset (Fin k)) (tieCoin : Fin (k - 1) → Bool)
    (i : Fin k) (hi : i.val + 1 < k) :
    selectedCycleEdge oddMode start flips tieCoin i ⟨i.val + 1, hi⟩ := by
  have hlink : i.val < k - 1 := by omega
  refine ⟨⟨i.val, hlink⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
  exact linkMultiplicity_positive oddMode start flips tieCoin ⟨i.val, hlink⟩

theorem reflTransGen_reverse {α : Type*} {edge : α → α → Prop}
    (hedge : Symmetric edge) {a b : α} (h : ReflTransGen edge a b) :
    ReflTransGen edge b a := by
  induction h with
  | refl => exact .refl
  | @tail b c h he ih => exact (ReflTransGen.single (hedge he)).trans ih

/-- The selected support on an arbitrary-length doubled path is connected. -/
theorem selectedCycle_connected {k : ℕ} (hk : 0 < k) (oddMode start : Bool)
    (flips : Finset (Fin k)) (tieCoin : Fin (k - 1) → Bool) :
    ∀ a b : Fin k, ReflTransGen (selectedCycleEdge oddMode start flips tieCoin) a b := by
  let zero : Fin k := ⟨0, hk⟩
  have hzero : ∀ n, ∀ hn : n < k,
      ReflTransGen (selectedCycleEdge oddMode start flips tieCoin) zero ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
        intro hn
        exact .refl
    | succ n ih =>
        intro hn
        have hn' : n < k := by omega
        have hp := ih hn'
        have hnext := selectedCycleEdge_consecutive oddMode start flips tieCoin
          ⟨n, hn'⟩ (by omega)
        exact hp.tail hnext
  have hsymmetric := selectedCycleEdge_symm oddMode start flips tieCoin
  intro a b
  exact (reflTransGen_reverse hsymmetric (hzero a.val a.isLt)).trans
    (hzero b.val b.isLt)

def cycleOutcomeLinkMultiplicity {k : ℕ} [NeZero k] (oddMode start parity : Bool)
    (o : CycleOutcome k) (i : Fin (k - 1)) (topTrack : Bool) : ℕ :=
  linkMultiplicity oddMode start (cycleOutcomeFlips k parity o)
    (fun _ => o.2) i topTrack

theorem cycleOutcomeLinkMultiplicity_le_two {k : ℕ} [NeZero k]
    (oddMode start parity : Bool) (o : CycleOutcome k) (i : Fin (k - 1))
    (topTrack : Bool) :
    cycleOutcomeLinkMultiplicity oddMode start parity o i topTrack ≤ 2 :=
  linkMultiplicity_le_two oddMode start (cycleOutcomeFlips k parity o)
    (fun _ => o.2) i topTrack

theorem cycleOutcomeLinkMultiplicity_positive {k : ℕ} [NeZero k]
    (oddMode start parity : Bool) (o : CycleOutcome k) (i : Fin (k - 1)) :
    0 < cycleOutcomeLinkMultiplicity oddMode start parity o i true ∨
      0 < cycleOutcomeLinkMultiplicity oddMode start parity o i false :=
  linkMultiplicity_positive oddMode start (cycleOutcomeFlips k parity o)
    (fun _ => o.2) i

theorem cycleOutcome_selected_connected {k : ℕ} [NeZero k] (hk : 0 < k)
    (oddMode start parity : Bool) (o : CycleOutcome k) :
    ∀ a b : Fin k,
      ReflTransGen
        (selectedCycleEdge oddMode start (cycleOutcomeFlips k parity o)
          (fun _ => o.2)) a b :=
  selectedCycle_connected hk oddMode start (cycleOutcomeFlips k parity o)
    (fun _ => o.2)

theorem cycleOutcome_even_link_edge_expectation {k : ℕ} [NeZero k]
    (theta : ℚ) (start parity : Bool) (i : Fin (k - 1)) (topTrack : Bool) :
    (∑ o : CycleOutcome k, cycleOutcomeWeight theta o *
      (cycleOutcomeLinkMultiplicity false start parity o i topTrack : ℚ)) = 1 := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ f : FlipOutcome k, ∑ b : Bool,
      cycleOutcomeWeight theta (f, b) *
        (cycleOutcomeLinkMultiplicity false start parity (f, b) i topTrack : ℚ)) =
      ∑ f : FlipOutcome k, cycleFlipKernel theta f := by
      apply Finset.sum_congr rfl
      intro f _
      let state := parityAfter start (cycleFlipSet k parity f)
        ⟨i.val, by have hi := i.isLt; omega⟩
      have hmean := even_pair_edge_average state topTrack
      simp only [Fintype.sum_bool] at hmean
      have hsum :
          (pairMultiplicity false state true topTrack : ℚ) +
            (pairMultiplicity false state false topTrack : ℚ) = 2 := by
        linarith
      rw [Fintype.sum_bool]
      simp only [cycleOutcomeWeight, cycleOutcomeLinkMultiplicity,
        linkMultiplicity, cycleOutcomeFlips]
      change (cycleFlipKernel theta f / 2) *
          (pairMultiplicity false state true topTrack : ℚ) +
        (cycleFlipKernel theta f / 2) *
          (pairMultiplicity false state false topTrack : ℚ) = _
      calc
        _ = cycleFlipKernel theta f / 2 *
            ((pairMultiplicity false state true topTrack : ℚ) +
              (pairMultiplicity false state false topTrack : ℚ)) := by ring
        _ = cycleFlipKernel theta f := by rw [hsum]; ring
    _ = 1 := cycleFlipKernel_normalized theta

def complementPairedWeight {k : ℕ} [NeZero k] (theta : ℚ)
    (o : Bool × CycleOutcome k) : ℚ := cycleOutcomeWeight theta o.2 / 2

theorem cycleOutcome_odd_start_complement_edge_average {k : ℕ} [NeZero k]
    (theta : ℚ) (parity : Bool) (i : Fin (k - 1)) (topTrack : Bool) :
    (∑ o : Bool × CycleOutcome k, complementPairedWeight theta o *
      (cycleOutcomeLinkMultiplicity true o.1 parity o.2 i topTrack : ℚ)) = 1 / 2 := by
  rw [Fintype.sum_prod_type_right]
  calc
    (∑ o : CycleOutcome k, ∑ start : Bool,
      complementPairedWeight theta (start, o) *
        (cycleOutcomeLinkMultiplicity true start parity o i topTrack : ℚ)) =
      ∑ o : CycleOutcome k, cycleOutcomeWeight theta o / 2 := by
      apply Finset.sum_congr rfl
      intro o _
      rw [Fintype.sum_bool]
      let flips := cycleOutcomeFlips k parity o
      let idx : Fin k := ⟨i.val, by have hi := i.isLt; omega⟩
      let state := parityAfter false flips idx
      have hcomp : parityAfter true flips idx = !state := by
        simp [state, parityAfter, parityBefore, flipsAt, Bool.xor]
      have hpair := pairMultiplicity_odd_complement state o.2 topTrack
      have hpair' :
          (pairMultiplicity true state o.2 topTrack : ℚ) +
            (pairMultiplicity true (!state) o.2 topTrack : ℚ) = 1 := by
        exact_mod_cast hpair
      have hpair'' :
          (pairMultiplicity true (!state) o.2 topTrack : ℚ) +
            (pairMultiplicity true state o.2 topTrack : ℚ) = 1 := by
        linarith [hpair']
      have hcomp' :
          parityAfter true (cycleFlipSet k parity o.1)
              ⟨i.val, by have hi := i.isLt; omega⟩ =
            !parityAfter false (cycleFlipSet k parity o.1)
              ⟨i.val, by have hi := i.isLt; omega⟩ := by
        simpa [cycleOutcomeFlips, flips, idx] using hcomp
      have hstate' : parityAfter false (cycleFlipSet k parity o.1)
          ⟨i.val, by have hi := i.isLt; omega⟩ = state := by
        rfl
      simp only [complementPairedWeight, cycleOutcomeLinkMultiplicity,
        linkMultiplicity, cycleOutcomeFlips]
      rw [hcomp']
      rw [hstate']
      change (cycleOutcomeWeight theta o / 2) *
          (pairMultiplicity true (!state) o.2 topTrack : ℚ) +
        (cycleOutcomeWeight theta o / 2) *
          (pairMultiplicity true state o.2 topTrack : ℚ) = _
      calc
        _ = cycleOutcomeWeight theta o / 2 *
            ((pairMultiplicity true (!state) o.2 topTrack : ℚ) +
              (pairMultiplicity true state o.2 topTrack : ℚ)) := by ring
        _ = cycleOutcomeWeight theta o / 2 := by rw [hpair'']; ring
    _ = 1 / 2 := by
      rw [← Finset.sum_div, cycleOutcomeWeight_normalized]

theorem cycleOutcome_mode_mixture_two_thirds (oddMass : ℚ) (hodd : oddMass = 2 / 3) :
    oddMass * (1 / 2) + (1 - oddMass) * 1 = 2 / 3 := by
  rw [hodd]
  norm_num

end AIMath.TSP.CycleLocal

#print axioms AIMath.TSP.CycleLocal.pairMultiplicity_positive
#print axioms AIMath.TSP.CycleLocal.pairMultiplicity_total
#print axioms AIMath.TSP.CycleLocal.odd_pair_edge_average
#print axioms AIMath.TSP.CycleLocal.even_pair_edge_average
#print axioms AIMath.TSP.CycleLocal.childMask_even
#print axioms AIMath.TSP.CycleLocal.odd_child_mask_codes
#print axioms AIMath.TSP.CycleLocal.even_child_mask_codes
#print axioms AIMath.TSP.CycleLocal.childMaskOfFlips_even
#print axioms AIMath.TSP.CycleLocal.linkMultiplicity_positive
#print axioms AIMath.TSP.CycleLocal.selectedCycleEdge_consecutive
#print axioms AIMath.TSP.CycleLocal.selectedCycle_connected
