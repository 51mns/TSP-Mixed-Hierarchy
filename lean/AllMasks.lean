import Compressed

/-!
No even row needs the infeasible sentinel on a mixed graph.  A single
strictly positive law on the eight even masks, chosen separately for each
distinguished class, supplies the local witness.  This is only for proving
totality; the deterministic evaluation uses no probabilities.
-/
namespace AIMath.TSP.Bellman
open scoped BigOperators
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

def ticket (d : Fin 3) (b : ℕ) : ℕ :=
  let a := if d = 0 then 3 else if d = 1 then 5 else 6
  if b ∈ ({0,3,5,6,9,10,12,15} : Finset ℕ) then
    if b = 0 ∨ b = 15 ∨ b = a ∨ b = 15 - a then 1 else 2
  else 0

def interiorLaw (d : Fin 3) (m : Mask) : ℚ := (ticket d (maskCode m) : ℚ) / 12

theorem interior_positive (d : Fin 3) {m : Mask} (even : EvenMask m) :
    0 < interiorLaw d m := by
  have mem := (evenMask_iff_code m).mp even
  unfold interiorLaw ticket
  dsimp only
  rw [if_pos mem]
  split_ifs <;> norm_num

theorem interior_good (d : Fin 3) : GoodMaskLaw d (interiorLaw d) := by
  have zero (m : Mask) (ho : ¬ EvenMask m) : interiorLaw d m = 0 := by
    have hx := mt (evenMask_iff_code m).mpr ho
    simp only [interiorLaw, ticket, if_neg hx, Nat.cast_zero, zero_div]
  have balance : ∀ (d : Fin 3) (b : Fin 16), ticket d b.val = ticket d (15 - b.val) := by decide
  have norm : ∑ m, interiorLaw d m = 1 := by
    have reduce : (∑ m ∈ evenMasks, interiorLaw d m) = ∑ m, interiorLaw d m := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro m _ hm
      exact zero m (fun h => hm ((mem_evenMasks m).mpr h))
    rw [← reduce]
    have count : (∑ m ∈ evenMasks, ticket d (maskCode m)) = 12 := by
      unfold evenMasks
      repeat rw [Finset.sum_insert]
      all_goals first | rw [Finset.sum_singleton] | decide
      fin_cases d <;> decide
    unfold interiorLaw
    rw [← Finset.sum_div, ← Nat.cast_sum, count]
    norm_num
  refine ⟨fun m => by unfold interiorLaw; positivity, norm, zero, ?_, ?_, ?_⟩
  · intro m
    unfold interiorLaw
    rw [maskCode_complement]
    exact congrArg (fun z : ℕ => (z : ℚ)/12) (balance d ⟨maskCode m, maskCode_lt m⟩)
  · have h : ∀ c : Fin 3,
        ticket c (if c = 0 then 3 else if c = 1 then 5 else 6) +
        ticket c (15 - (if c = 0 then 3 else if c = 1 then 5 else 6)) +
        (ticket c 0 + ticket c 15) = 4 := by decide
    unfold partitionMass emptyFullMass maskProbabilityOfCode interiorLaw
    dsimp only
    rw [← add_div, ← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
    have decoded : ∀ i : Fin 16, maskCode (maskOfCode i.val) = i.val := by decide
    set a := if d = 0 then 3 else if d = 1 then 5 else 6
    have small : a < 16 := by unfold a; split_ifs <;> decide
    rw [show maskCode (maskOfCode a) = a from decoded ⟨a, small⟩,
      show maskCode (maskOfCode (15 - a)) = 15 - a from decoded ⟨15 - a, by omega⟩,
      show maskCode (maskOfCode 0) = 0 from by decide,
      show maskCode (maskOfCode 15) = 15 from by decide, h d]
    norm_num
  · intro c ne
    have h : ∀ d c : Fin 3, c ≠ d →
        ticket d (if c = 0 then 3 else if c = 1 then 5 else 6) +
        ticket d (15 - (if c = 0 then 3 else if c = 1 then 5 else 6)) +
        (ticket d 0 + ticket d 15) = 6 := by decide
    unfold partitionMass emptyFullMass maskProbabilityOfCode interiorLaw
    dsimp only
    rw [← add_div, ← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
    have decoded : ∀ i : Fin 16, maskCode (maskOfCode i.val) = i.val := by decide
    set a := if c = 0 then 3 else if c = 1 then 5 else 6
    have small : a < 16 := by unfold a; split_ifs <;> decide
    rw [show maskCode (maskOfCode a) = a from decoded ⟨a, small⟩,
      show maskCode (maskOfCode (15 - a)) = 15 - a from decoded ⟨15 - a, by omega⟩,
      show maskCode (maskOfCode 0) = 0 from by decide,
      show maskCode (maskOfCode 15) = 15 from by decide, h d c ne]
    norm_num

theorem positive_outcome {I X M : Type} [Fintype M] {p : MaskLaw}
    {d : I → Fin 3} {next : I → Mask → M → Mask} {use : M → X → ℕ}
    {legal : Mask → M → Prop} (law : LocalTransferLaw p d next use legal)
    {b : Mask} (hp : 0 < p b) :
    ∃ o, legal b o ∧ ∀ i, EvenMask (next i b o) := by
  rw [← law.row] at hp
  obtain ⟨o, _, pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun m _ => law.nonneg b m)).mp hp
  refine ⟨o, law.support b o pos, ?_⟩
  intro i
  by_contra odd
  have bad := (law.child i).2.2.1 (next i b o) odd
  let f := fun (x : Mask) (y : M) => if next i x y = next i b o then law.weights x y else 0
  have nn (x : Mask) (y : M) : 0 ≤ f x y := by
    unfold f
    split
    · apply law.nonneg
    · exact le_rfl
  have step : f b o ≤ ∑ y, f b y :=
    Finset.single_le_sum (f := f b) (fun _ _ => nn _ _) (Finset.mem_univ o)
  have whole : (∑ y, f b y) ≤ ∑ x, ∑ y, f x y :=
    Finset.single_le_sum (f := fun x => ∑ y, f x y)
      (fun _ _ => Finset.sum_nonneg fun _ _ => nn _ _) (Finset.mem_univ b)
  have impossible := (step.trans whole).trans_eq bad
  exact (not_lt_of_ge impossible) (by simpa [f] using pos)

variable (src dst : E → V) (r : V)

theorem local_total (tight : ∀ v, Tight src dst {v}) (minCut : CutSizeAssumption src dst)
    (mixed : MixedCriticalQuotients src dst r) {S : Finset V}
    (hs : RootedCritical src dst r S) (size : 2 ≤ S.card)
    (old : E → ℕ) (even : boundaryDegree src dst old S % 2 = 0) :
    ∃ y : E → ℕ, (∀ e, y e ≤ 2) ∧
      Admissible src dst r S (state src dst S old) y := by
  classical
  obtain ⟨ports, d, transfer⟩ :=
    mixed_node_transfers src dst r tight minCut mixed cycle_transfer_available
  let a := fun e => old e % 2
  have astate : state src dst S a = state src dst S old :=
    state_eq_of_parity src dst (fun _ _ => Nat.mod_mod _ _)
  have ae : boundaryDegree src dst a S % 2 = 0 :=
    (boundary_parity_congr src dst (fun _ _ => Nat.mod_mod _ _)).trans even
  have evenA : EvenMask (graphMask src dst (ports S hs) a) :=
    (evenMask_iff_code _).mpr ((eight_codes src dst (ports S hs) a).mp ae)
  obtain ⟨law⟩ := transfer S hs size (interiorLaw (d S)) (interior_good _)
  obtain ⟨localUse, connected, child⟩ := positive_outcome law (interior_positive (d S) evenA)
  let y := writeInterchild src dst r S a localUse
  have same (e : E) (he : e ∈ cutEdges src dst S) : y e % 2 = a e % 2 := by
    have other : ¬ Interchild src dst r S e :=
      fun h => interchild_not_boundary src dst r h he
    rw [show y e = a e from writeInterchild_other src dst r a localUse other]
  refine ⟨y, ?_, (state_eq_of_parity src dst same).trans astate,
    quotientConnected_congr src dst r (fun _ h => writeInterchild_owned src dst r a localUse h)
      connected, (boundary_parity_congr src dst same).trans ae, ?_⟩
  · intro e
    by_cases he : Interchild src dst r S e
    · rw [show y e = _ from writeInterchild_owned src dst r a localUse he]
      exact Nat.le_of_lt_succ (localUse e).isLt
    · rw [show y e = _ from writeInterchild_other src dst r a localUse he]
      exact le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 2))) le_rfl
  · intro C hc
    let D : GraphChild src dst r S := ⟨C, (mem_childSet src dst r).mp hc⟩
    have h := child D
    rw [childMaskAfter_actual src dst r tight hs size ports D a localUse] at h
    exact even_boundary_of_graphMask src dst _ _ h

variable (w : E → ℝ)

/-- An explicit bound strictly below the global sentinel, for every even
    boundary assignment, including ones never encountered from the root. -/
theorem mask_bound (tight : ∀ v, Tight src dst {v}) (minCut : CutSizeAssumption src dst)
    (mixed : MixedCriticalQuotients src dst r) (hw : ∀ e, 0 ≤ w e)
    {S : Finset V} (hs : RootedCritical src dst r S)
    (old : E → ℕ) (even : boundaryDegree src dst old S % 2 = 0) :
    table src dst r w S (state src dst S old) ≤ charge w (fun _ => 2) (inner src dst S) := by
  induction S using Finset.strongInductionOn generalizing old with
  | _ S ih =>
    rw [recurrence, row]
    split
    · rename_i size
      obtain ⟨y, hy, ok⟩ := local_total src dst r tight minCut mixed hs size old even
      apply le_trans (optimize_le _ _ hy ok)
      rw [split_charge src dst r tight hs size, score]
      refine add_le_add ?_ (Finset.sum_le_sum ?_)
      · unfold charge
        exact Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hy e)) (hw e)
      · intro C hc
        have h := (mem_childSet src dst r).mp hc
        exact ih C h.2.1 h.1 y (ok.2.2.2 C hc)
    · exact charge_nonneg hw _ _

theorem all_even_finite (tight : ∀ v, Tight src dst {v}) (minCut : CutSizeAssumption src dst)
    (mixed : MixedCriticalQuotients src dst r) (hw : ∀ e, 0 ≤ w e)
    {S : Finset V} (hs : RootedCritical src dst r S)
    (old : E → ℕ) (even : boundaryDegree src dst old S % 2 = 0) :
    table src dst r w S (state src dst S old) < cap w := by
  apply lt_of_le_of_lt (mask_bound src dst r w tight minCut mixed hw hs old even)
  apply lt_of_le_of_lt _ (cost_below_cap hw (m := fun _ => 2) (fun _ => le_rfl))
  unfold charge multiplicityCost
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => mul_nonneg (hw i) (Nat.cast_nonneg _))

theorem all_even_attained (loopless : ∀ e, src e ≠ dst e) (tight : ∀ v, Tight src dst {v})
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r)
    (hw : ∀ e, 0 ≤ w e) {S : Finset V} (hs : RootedCritical src dst r S)
    (old : E → ℕ) (bound : ∀ e, old e ≤ 2) (even : boundaryDegree src dst old S % 2 = 0) :
    ∃ z, Fills src dst r S old z w (table src dst r w S (state src dst S old)) :=
  realize src dst r w loopless tight hw hs old bound even
    (all_even_finite src dst r w tight minCut mixed hw hs old even)

/-- The numerical cap can be removed from the actual four-state recurrence. -/
theorem cycle_exact {n : ℕ} {S : Finset V}
    (q : DoubledCycleQuotient src dst r S ((n+1)+1))
    (labels : (j : Fin (n+2)) → Fin 2 ≃ ↥(q.pathLink j))
    (tight : ∀ v, Tight src dst {v}) (minCut : CutSizeAssumption src dst)
    (mixed : MixedCriticalQuotients src dst r) (hw : ∀ e, 0 ≤ w e)
    (hs : RootedCritical src dst r S) (size : 2 ≤ S.card)
    (old : E → ℕ) (even : boundaryDegree src dst old S % 2 = 0) :
    table src dst r w S (state src dst S old) =
      PathMinimum.value (q.childPrices labels w (table src dst r w)) (q.linkPrices labels w)
        (q.pairState labels old 0) (q.pairState labels old (Fin.last (n+1))) := by
  have small := all_even_finite src dst r w tight minCut mixed hw hs old even
  have eq := q.bellman_by_scan labels hs.2.1 size hw old even
  rw [eq] at small ⊢
  exact min_eq_right (le_of_lt ((min_lt_iff.mp small).resolve_left (lt_irrefl _)))

end AIMath.TSP.Bellman
#print axioms AIMath.TSP.Bellman.interior_good
#print axioms AIMath.TSP.Bellman.local_total
#print axioms AIMath.TSP.Bellman.mask_bound
#print axioms AIMath.TSP.Bellman.all_even_finite
#print axioms AIMath.TSP.Bellman.all_even_attained
#print axioms AIMath.TSP.Bellman.cycle_exact
