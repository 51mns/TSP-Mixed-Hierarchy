import K5Certificate
import K5RationalProjection
import LocalTransfer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Rat

namespace TSPK5

abbrev Child := Fin 4

def childAdjacency (m : List Nat) (u v : Child) : Prop :=
  ∃ i, i < 6 ∧ m.getD i 0 > 0 ∧
    (((edgeAt i).1 = u.val + 1 ∧ (edgeAt i).2 = v.val + 1) ∨
      ((edgeAt i).1 = v.val + 1 ∧ (edgeAt i).2 = u.val + 1))

def positiveSupportCrosses (m : List Nat) (s : Finset Child) : Prop :=
  ∃ u ∈ s, ∃ v ∉ s, childAdjacency m u v

def positiveSupportCutConnected (m : List Nat) : Prop :=
  ∀ s : Finset Child, s.Nonempty → s ≠ Finset.univ → positiveSupportCrosses m s

theorem reachable_of_positive_support_cut_connected (m : List Nat)
    (hcut : positiveSupportCutConnected m) :
    ∀ u v : Child, Relation.ReflTransGen (childAdjacency m) u v := by
  classical
  intro a b
  by_contra hnot
  let reached : Finset Child :=
    Finset.univ.filter (fun v => Relation.ReflTransGen (childAdjacency m) a v)
  have ha : a ∈ reached := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, Relation.ReflTransGen.refl⟩
  have hb : b ∉ reached := by
    simpa [reached] using hnot
  have hne : reached.Nonempty := ⟨a, ha⟩
  have hproper : reached ≠ Finset.univ := by
    intro heq
    apply hb
    rw [heq]
    exact Finset.mem_univ b
  obtain ⟨u, hu, v, hv, huv⟩ := hcut reached hne hproper
  have huReach : Relation.ReflTransGen (childAdjacency m) a u :=
    (Finset.mem_filter.mp hu).2
  have hvReach : Relation.ReflTransGen (childAdjacency m) a v := huReach.tail huv
  exact hv ((Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvReach⟩))

def childSubsetCode (s : Finset Child) : Nat :=
  ∑ v ∈ s, 2 ^ v.val

theorem childSubsetCode_pos {s : Finset Child} (hs : s.Nonempty) :
    0 < childSubsetCode s := by
  fin_cases s <;> simp_all [childSubsetCode]

theorem childSubsetCode_lt_15 {s : Finset Child} (hs : s ≠ Finset.univ) :
    childSubsetCode s < 15 := by
  fin_cases s <;> simp_all [childSubsetCode]
  all_goals
    exfalso
    apply hs
    ext i
    fin_cases i <;> simp

theorem childSubsetCode_bit (s : Finset Child) (v : Child) :
    childSubsetCode s / 2 ^ v.val % 2 = 1 ↔ v ∈ s := by
  fin_cases s <;> fin_cases v <;> norm_num [childSubsetCode]

theorem childAdjacency_symm (m : List Nat) (u v : Child) :
    childAdjacency m u v ↔ childAdjacency m v u := by
  constructor
  · rintro ⟨i, hi, hpos, hends⟩
    refine ⟨i, hi, hpos, ?_⟩
    rcases hends with h | h
    · exact Or.inr ⟨h.1, h.2⟩
    · exact Or.inl ⟨h.1, h.2⟩
  · rintro ⟨i, hi, hpos, hends⟩
    refine ⟨i, hi, hpos, ?_⟩
    rcases hends with h | h
    · exact Or.inr ⟨h.1, h.2⟩
    · exact Or.inl ⟨h.1, h.2⟩

theorem edgeAt_endpoints_bounded (i : Nat) (hi : i < 6) :
    1 ≤ (edgeAt i).1 ∧ (edgeAt i).1 ≤ 4 ∧
    1 ≤ (edgeAt i).2 ∧ (edgeAt i).2 ≤ 4 := by
  interval_cases i <;> norm_num [edgeAt]

theorem positiveSupportCrosses_of_cut_check (m : List Nat) (s : Finset Child)
    (h : (List.range 6).any (crossesCut m (childSubsetCode s)) = true) :
    positiveSupportCrosses m s := by
  obtain ⟨edgeIndex, hIndex, hCross⟩ := List.any_eq_true.mp h
  unfold crossesCut at hCross
  simp only [Bool.and_eq_true] at hCross
  rcases hCross with ⟨hPositive, hBits⟩
  have hPositive' : m.getD edgeIndex 0 > 0 := of_decide_eq_true hPositive
  let a := (edgeAt edgeIndex).1
  let b := (edgeAt edgeIndex).2
  have habounds : 1 ≤ a ∧ a ≤ 4 ∧ 1 ≤ b ∧ b ≤ 4 := by
    have hi : edgeIndex < 6 := List.mem_range.mp hIndex
    simpa [a, b] using edgeAt_endpoints_bounded edgeIndex hi
  let u : Child := ⟨a - 1, by omega⟩
  let v : Child := ⟨b - 1, by omega⟩
  have hUbit : (childSubsetCode s / 2 ^ (a - 1) % 2 == 1) = true ↔ u ∈ s := by
    have hval : u.val = a - 1 := rfl
    have hbit := childSubsetCode_bit s u
    simpa [hval, Nat.beq_eq_true_eq] using hbit
  have hVbit : (childSubsetCode s / 2 ^ (b - 1) % 2 == 1) = true ↔ v ∈ s := by
    have hval : v.val = b - 1 := rfl
    have hbit := childSubsetCode_bit s v
    simpa [hval, Nat.beq_eq_true_eq] using hbit
  have hBitsNe :
      (childSubsetCode s / 2 ^ (a - 1) % 2 == 1) ≠
        (childSubsetCode s / 2 ^ (b - 1) % 2 == 1) := by
    intro heq
    have hBool :
        ((childSubsetCode s / 2 ^ (a - 1) % 2 == 1) !=
          (childSubsetCode s / 2 ^ (b - 1) % 2 == 1)) = true := by
      simpa [a, b] using hBits
    rw [heq] at hBool
    simp at hBool
  have hAdj : childAdjacency m u v := by
    refine ⟨edgeIndex, List.mem_range.mp hIndex, hPositive', ?_⟩
    left
    constructor
    · dsimp [u]
      omega
    · dsimp [v]
      omega
  by_cases hu : u ∈ s
  · have hU := hUbit.mpr hu
    have hv : v ∉ s := by
      intro hv
      have hV := hVbit.mpr hv
      exact hBitsNe (by simp [hU, hV])
    exact ⟨u, hu, v, hv, hAdj⟩
  · have hV : v ∈ s := by
      by_contra hv
      have hU := hUbit.not.mpr hu
      have hV := hVbit.not.mpr hv
      exact hBitsNe (by simp [hU, hV])
    exact ⟨v, hV, u, hu, (childAdjacency_symm m u v).mp hAdj⟩

theorem connectedSupport_implies_positive_cut_connected (m : List Nat)
    (h : connectedSupport m = true) : positiveSupportCutConnected m := by
  intro s hs hsProper
  have hpos := childSubsetCode_pos hs
  have hlt := childSubsetCode_lt_15 hsProper
  have hindex : childSubsetCode s - 1 < 14 := by omega
  have hcheck := List.all_eq_true.mp h (childSubsetCode s - 1)
    (List.mem_range.mpr hindex)
  have hcode : childSubsetCode s - 1 + 1 = childSubsetCode s := by omega
  rw [hcode] at hcheck
  exact positiveSupportCrosses_of_cut_check m s hcheck

theorem maskOfCode_code_left (n : Nat) (hn : n < 16) :
    AIMath.TSP.maskCode (AIMath.TSP.maskOfCode n) = n := by
  interval_cases n <;> decide

theorem nat_evenMask_iff_coded_even (n : Nat) (hn : n < 16) :
    TSPK5.evenMask n = true ↔ AIMath.TSP.EvenMask (AIMath.TSP.maskOfCode n) := by
  rw [AIMath.TSP.evenMask_iff_code, maskOfCode_code_left n hn]
  interval_cases n <;> decide

theorem maskAt_lt_16 (m : List Nat) (v : Nat) : maskAt m v < 16 := by
  unfold maskAt
  have hrange : List.range 4 = [0, 1, 2, 3] := by decide
  rw [hrange]
  simp only [List.foldl_cons, List.foldl_nil]
  split <;> split <;> split <;> split <;> omega

theorem validTerm_semantics (term : Term) (h : validTerm term = true) :
    connectedSupport term.multiplicities = true ∧
      (∀ v : Fin 5,
        AIMath.TSP.EvenMask
          (AIMath.TSP.maskOfCode (maskAt term.multiplicities v.val))) := by
  have h' := h
  simp only [validTerm, Bool.and_eq_true] at h'
  rcases h' with ⟨hbefore, heven⟩
  rcases hbefore with ⟨_, hconn⟩
  constructor
  · exact hconn
  · intro v
    have hmask := List.all_eq_true.mp heven v.val (List.mem_range.mpr v.isLt)
    have hcode := maskAt_lt_16 term.multiplicities v.val
    exact (nat_evenMask_iff_coded_even (maskAt term.multiplicities v.val) hcode).mp hmask

theorem validTerm_support_reachable (term : Term) (h : validTerm term = true) :
    ∀ u v : Child,
      Relation.ReflTransGen (childAdjacency term.multiplicities) u v := by
  have hs := validTerm_semantics term h
  exact reachable_of_positive_support_cut_connected term.multiplicities
    (connectedSupport_implies_positive_cut_connected term.multiplicities hs.1)

abbrev Outcome (cert : Certificate) := Fin cert.terms.length

def outcomeTerm (cert : Certificate) (o : Outcome cert) : Term := cert.terms[o.val]

def outcomeProbability (cert : Certificate) (o : Outcome cert) : ℚ :=
  TSPK5.rationalTermProbability cert (outcomeTerm cert o)

def outcomeRootMask (cert : Certificate) (o : Outcome cert) : AIMath.TSP.Mask :=
  AIMath.TSP.maskOfCode (maskAt (outcomeTerm cert o).multiplicities 0)

def outcomeChildMask (cert : Certificate) (v : Child) (o : Outcome cert) :
    AIMath.TSP.Mask :=
  AIMath.TSP.maskOfCode (maskAt (outcomeTerm cert o).multiplicities (v.val + 1))

def rootOutcomeLaw (cert : Certificate) : AIMath.TSP.MaskLaw := fun mask =>
  ∑ o : Outcome cert, if outcomeRootMask cert o = mask then outcomeProbability cert o else 0

def childOutcomeLaw (cert : Certificate) (v : Child) : AIMath.TSP.MaskLaw := fun mask =>
  ∑ o : Outcome cert, if outcomeChildMask cert v o = mask then outcomeProbability cert o else 0

def outcomeCodeMass (cert : Certificate) (vertex code : Nat) : ℚ :=
  ∑ o : Outcome cert,
    if maskAt (outcomeTerm cert o).multiplicities vertex = code
    then outcomeProbability cert o else 0

private theorem foldl_mask_count (terms : List Term) (vertex code start : Nat) :
    terms.foldl (fun count term =>
      if maskAt term.multiplicities vertex = code
      then count + term.weight else count) start =
      start + (terms.map (fun term =>
        if maskAt term.multiplicities vertex = code then term.weight else 0)).sum := by
  induction terms generalizing start with
  | nil => simp
  | cons term terms ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      by_cases h : maskAt term.multiplicities vertex = code
      · simp [h, Nat.add_assoc]
      · simp [h]

private theorem sum_rational_mask_weights (terms : List Term) (vertex code d : Nat) :
    (terms.map (fun term => if maskAt term.multiplicities vertex = code
      then (term.weight : ℚ) / (d : ℚ) else 0)).sum =
      ((((terms.map (fun term => if maskAt term.multiplicities vertex = code
        then term.weight else 0)).sum : Nat) : ℚ) / (d : ℚ)) := by
  induction terms with
  | nil => simp
  | cons term terms ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      by_cases h : maskAt term.multiplicities vertex = code
      · simp [h, ih]
        ring
      · simp [h, ih]

theorem outcomeCodeMass_eq_maskCount_ratio (cert : Certificate) (vertex code : Nat) :
    outcomeCodeMass cert vertex code =
      (maskCount cert vertex code : ℚ) / (cert.denominator : ℚ) := by
  unfold outcomeCodeMass outcomeProbability outcomeTerm TSPK5.rationalTermProbability
  change (∑ o : Fin cert.terms.length,
      (fun term : Term =>
        if maskAt term.multiplicities vertex = code
        then (term.weight : ℚ) / (cert.denominator : ℚ) else 0) cert.terms[o]) = _
  have hsum := Fin.sum_univ_fun_getElem cert.terms
    (fun term : Term =>
      if maskAt term.multiplicities vertex = code
      then (term.weight : ℚ) / (cert.denominator : ℚ) else 0)
  calc
    (∑ o : Fin cert.terms.length,
        (fun term : Term =>
          if maskAt term.multiplicities vertex = code
          then (term.weight : ℚ) / (cert.denominator : ℚ) else 0) cert.terms[o]) =
        (cert.terms.map (fun term : Term =>
          if maskAt term.multiplicities vertex = code
          then (term.weight : ℚ) / (cert.denominator : ℚ) else 0)).sum := by
            simpa using hsum
    _ = (((cert.terms.map (fun term : Term =>
          if maskAt term.multiplicities vertex = code then term.weight else 0)).sum : Nat) : ℚ) /
          (cert.denominator : ℚ) := by
      exact sum_rational_mask_weights cert.terms vertex code cert.denominator
    _ = (maskCount cert vertex code : ℚ) / (cert.denominator : ℚ) := by
      have hcount :
          (cert.terms.map (fun term : Term =>
            if maskAt term.multiplicities vertex = code then term.weight else 0)).sum =
            maskCount cert vertex code := by
        unfold maskCount
        simp only [Nat.beq_eq_true_eq]
        rw [foldl_mask_count]
        simp
      rw [← hcount]

theorem rootOutcomeLaw_code (cert : Certificate) (code : Nat) (hcode : code < 16) :
    rootOutcomeLaw cert (AIMath.TSP.maskOfCode code) = outcomeCodeMass cert 0 code := by
  unfold rootOutcomeLaw outcomeCodeMass
  apply Finset.sum_congr rfl
  intro o _
  congr 1
  have hmask := maskAt_lt_16 (outcomeTerm cert o).multiplicities 0
  have hcodeEq :
      AIMath.TSP.maskOfCode (maskAt (outcomeTerm cert o).multiplicities 0) =
        AIMath.TSP.maskOfCode code ↔
        maskAt (outcomeTerm cert o).multiplicities 0 = code := by
    constructor
    · intro heq
      have heq' := congrArg AIMath.TSP.maskCode heq
      rw [maskOfCode_code_left _ hmask, maskOfCode_code_left code hcode] at heq'
      exact heq'
    · exact fun h => congrArg AIMath.TSP.maskOfCode h
  simp [outcomeRootMask, hcodeEq]

theorem childOutcomeLaw_code (cert : Certificate) (v : Child) (code : Nat)
    (hcode : code < 16) :
    childOutcomeLaw cert v (AIMath.TSP.maskOfCode code) =
      outcomeCodeMass cert (v.val + 1) code := by
  unfold childOutcomeLaw outcomeCodeMass
  apply Finset.sum_congr rfl
  intro o _
  congr 1
  have hmask := maskAt_lt_16 (outcomeTerm cert o).multiplicities (v.val + 1)
  have hcodeEq :
      AIMath.TSP.maskOfCode
          (maskAt (outcomeTerm cert o).multiplicities (v.val + 1)) =
        AIMath.TSP.maskOfCode code ↔
        maskAt (outcomeTerm cert o).multiplicities (v.val + 1) = code := by
    constructor
    · intro heq
      have heq' := congrArg AIMath.TSP.maskCode heq
      rw [maskOfCode_code_left _ hmask, maskOfCode_code_left code hcode] at heq'
      exact heq'
    · exact fun h => congrArg AIMath.TSP.maskOfCode h
  simp [outcomeChildMask, hcodeEq]

theorem outcomeProbability_sum_eq_rationalMass (cert : Certificate) :
    (∑ o : Outcome cert, outcomeProbability cert o) = TSPK5.rationalMass cert := by
  unfold outcomeProbability outcomeTerm TSPK5.rationalMass TSPK5.rationalTermProbability
  exact Fin.sum_univ_fun_getElem cert.terms
    (fun term => (term.weight : ℚ) / (cert.denominator : ℚ))

theorem valid_certificate_outcome_law_normalized (cert : Certificate)
    (h : validCertificate cert = true) :
    (∑ o : Outcome cert, outcomeProbability cert o) = 1 := by
  rw [outcomeProbability_sum_eq_rationalMass]
  exact (TSPK5.valid_certificate_rational_mass_and_budget cert h).1

theorem valid_certificate_outcome_probability_positive (cert : Certificate)
    (h : validCertificate cert = true) (o : Outcome cert) :
    0 < outcomeProbability cert o := by
  apply (TSPK5.valid_certificate_rational_mass_and_budget cert h).2.1
  exact List.get_mem cert.terms ⟨o.val, o.isLt⟩

theorem valid_certificate_terms_valid (cert : Certificate)
    (h : validCertificate cert = true) : cert.terms.all validTerm = true := by
  have h' := h
  simp only [validCertificate, Bool.and_eq_true] at h'
  rcases h' with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨_, hTerms⟩
  exact hTerms

theorem valid_certificate_outcomes_connected (cert : Certificate)
    (h : validCertificate cert = true) (o : Outcome cert) :
    positiveSupportCutConnected (outcomeTerm cert o).multiplicities := by
  have h' := h
  simp only [validCertificate, Bool.and_eq_true] at h'
  rcases h' with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨_, hTerms⟩
  have hTerm := List.all_eq_true.mp hTerms (outcomeTerm cert o)
    (List.get_mem cert.terms ⟨o.val, o.isLt⟩)
  exact connectedSupport_implies_positive_cut_connected _ (validTerm_semantics _ hTerm).1

theorem valid_certificate_outcomes_reachable (cert : Certificate)
    (h : validCertificate cert = true) (o : Outcome cert) :
    ∀ u v : Child,
      Relation.ReflTransGen
        (childAdjacency (outcomeTerm cert o).multiplicities) u v := by
  have h' := h
  simp only [validCertificate, Bool.and_eq_true] at h'
  rcases h' with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨_, hTerms⟩
  have hTerm := List.all_eq_true.mp hTerms (outcomeTerm cert o)
    (List.get_mem cert.terms ⟨o.val, o.isLt⟩)
  exact validTerm_support_reachable _ hTerm

theorem valid_certificate_child_masks_even (cert : Certificate)
    (h : validCertificate cert = true) (o : Outcome cert) (v : Child) :
    AIMath.TSP.EvenMask (outcomeChildMask cert v o) := by
  have h' := h
  simp only [validCertificate, Bool.and_eq_true] at h'
  rcases h' with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨_, hTerms⟩
  have hTerm := List.all_eq_true.mp hTerms (outcomeTerm cert o)
    (List.get_mem cert.terms ⟨o.val, o.isLt⟩)
  have heven := (validTerm_semantics _ hTerm).2 ⟨v.val + 1, by omega⟩
  simpa [outcomeChildMask, outcomeTerm] using heven

theorem valid_certificate_child_checks (cert : Certificate)
    (h : validCertificate cert = true) (v : Child) :
    balancedAt cert (v.val + 1) = true ∧
      inInvariantTriangle cert (v.val + 1) (cert.labels.getD v.val 3) = true := by
  have h' := h
  simp only [validCertificate, Bool.and_eq_true] at h'
  rcases h' with ⟨hbefore, _⟩
  rcases hbefore with ⟨_, hchildren⟩
  have hentry := List.all_eq_true.mp hchildren v.val (List.mem_range.mpr v.isLt)
  simp only [Bool.and_eq_true] at hentry
  rcases hentry with ⟨hbefore, htriangle⟩
  rcases hbefore with ⟨_, hbalanced⟩
  exact ⟨hbalanced, htriangle⟩

theorem valid_certificate_child_class_balanced (cert : Certificate)
    (h : validCertificate cert = true) (v : Child) (j : Fin 4) :
    maskCount cert (v.val + 1) (classMasks j.val).1 =
      maskCount cert (v.val + 1) (classMasks j.val).2 := by
  have hbalanced := (valid_certificate_child_checks cert h v).1
  unfold balancedAt at hbalanced
  have hentry := List.all_eq_true.mp hbalanced j.val (List.mem_range.mpr j.isLt)
  fin_cases j <;> simpa [classMasks] using hentry

theorem valid_certificate_child_odd_mask_count_zero (cert : Certificate)
    (h : validCertificate cert = true) (v : Child) (code : Nat) (hcode : code < 16)
    (hodd : code ∉ ({0, 3, 5, 6, 9, 10, 12, 15} : Finset Nat)) :
    maskCount cert (v.val + 1) code = 0 := by
  have hTerms := valid_certificate_terms_valid cert h
  have hmap : (cert.terms.map (fun term =>
      if maskAt term.multiplicities (v.val + 1) = code then term.weight else 0)).sum = 0 := by
    have hmapGeneric : ∀ terms : List Term, terms.all validTerm = true →
        (terms.map (fun term =>
          if maskAt term.multiplicities (v.val + 1) = code then term.weight else 0)).sum = 0 := by
      intro terms htermsAll
      induction terms with
      | nil => simp
      | cons term terms ih =>
        simp only [List.all_cons, Bool.and_eq_true] at htermsAll
        rcases htermsAll with ⟨hterm, hterms⟩
        have hhead :
            (if maskAt term.multiplicities (v.val + 1) = code then term.weight else 0) = 0 := by
          by_cases heq : maskAt term.multiplicities (v.val + 1) = code
          · simp [heq]
            have hEven := (validTerm_semantics term hterm).2
              ⟨v.val + 1, by omega⟩
            rw [heq] at hEven
            have hEvenCode := (AIMath.TSP.evenMask_iff_code
              (AIMath.TSP.maskOfCode code)).mp hEven
            rw [maskOfCode_code_left code hcode] at hEvenCode
            exact (hodd hEvenCode).elim
          · simp [heq]
        simp [hhead, ih hterms]
    exact hmapGeneric cert.terms hTerms
  have hcount :
      maskCount cert (v.val + 1) code =
        (cert.terms.map (fun term =>
          if maskAt term.multiplicities (v.val + 1) = code then term.weight else 0)).sum := by
    unfold maskCount
    simp only [Nat.beq_eq_true_eq]
    rw [foldl_mask_count]
    simp
  rw [hcount, hmap]

theorem valid_certificate_child_mask_count_complement (cert : Certificate)
    (h : validCertificate cert = true) (v : Child) (code : Nat) (hcode : code < 16) :
    maskCount cert (v.val + 1) code = maskCount cert (v.val + 1) (15 - code) := by
  have h015 : maskCount cert (v.val + 1) 0 = maskCount cert (v.val + 1) 15 := by
    simpa [classMasks] using valid_certificate_child_class_balanced cert h v ⟨3, by decide⟩
  have h312 : maskCount cert (v.val + 1) 3 = maskCount cert (v.val + 1) 12 := by
    simpa [classMasks] using valid_certificate_child_class_balanced cert h v ⟨0, by decide⟩
  have h510 : maskCount cert (v.val + 1) 5 = maskCount cert (v.val + 1) 10 := by
    simpa [classMasks] using valid_certificate_child_class_balanced cert h v ⟨1, by decide⟩
  have h69 : maskCount cert (v.val + 1) 6 = maskCount cert (v.val + 1) 9 := by
    simpa [classMasks] using valid_certificate_child_class_balanced cert h v ⟨2, by decide⟩
  have h1 := valid_certificate_child_odd_mask_count_zero cert h v 1 (by decide) (by decide)
  have h2 := valid_certificate_child_odd_mask_count_zero cert h v 2 (by decide) (by decide)
  have h4 := valid_certificate_child_odd_mask_count_zero cert h v 4 (by decide) (by decide)
  have h7 := valid_certificate_child_odd_mask_count_zero cert h v 7 (by decide) (by decide)
  have h8 := valid_certificate_child_odd_mask_count_zero cert h v 8 (by decide) (by decide)
  have h11 := valid_certificate_child_odd_mask_count_zero cert h v 11 (by decide) (by decide)
  have h13 := valid_certificate_child_odd_mask_count_zero cert h v 13 (by decide) (by decide)
  have h14 := valid_certificate_child_odd_mask_count_zero cert h v 14 (by decide) (by decide)
  interval_cases code <;>
    norm_num [Nat.sub, h015, h312, h510, h69, h1, h2, h4, h7, h8, h11, h13, h14]

theorem maskOfCode_complement_code (code : Nat) (hcode : code < 16) :
    AIMath.TSP.complementMask (AIMath.TSP.maskOfCode code) =
      AIMath.TSP.maskOfCode (15 - code) := by
  interval_cases code <;> decide

theorem childOutcomeLaw_complement (cert : Certificate)
    (h : validCertificate cert = true) (v : Child) (mask : AIMath.TSP.Mask) :
    childOutcomeLaw cert v mask =
      childOutcomeLaw cert v (AIMath.TSP.complementMask mask) := by
  have hmask : AIMath.TSP.maskOfCode (AIMath.TSP.maskCode mask) = mask :=
    AIMath.TSP.maskOfCode_maskCode mask
  have hcomp : AIMath.TSP.complementMask mask =
      AIMath.TSP.maskOfCode (15 - AIMath.TSP.maskCode mask) := by
    calc
      AIMath.TSP.complementMask mask =
          AIMath.TSP.complementMask (AIMath.TSP.maskOfCode (AIMath.TSP.maskCode mask)) :=
        congrArg AIMath.TSP.complementMask hmask.symm
      _ = AIMath.TSP.maskOfCode (15 - AIMath.TSP.maskCode mask) :=
        maskOfCode_complement_code _ (AIMath.TSP.maskCode_lt mask)
  calc
    childOutcomeLaw cert v mask =
        childOutcomeLaw cert v (AIMath.TSP.maskOfCode (AIMath.TSP.maskCode mask)) := by
          rw [hmask]
    _ = childOutcomeLaw cert v (AIMath.TSP.maskOfCode (15 - AIMath.TSP.maskCode mask)) := by
      rw [childOutcomeLaw_code cert v _ (AIMath.TSP.maskCode_lt mask)]
      rw [childOutcomeLaw_code cert v _ (by omega)]
      rw [outcomeCodeMass_eq_maskCount_ratio, outcomeCodeMass_eq_maskCount_ratio]
      rw [valid_certificate_child_mask_count_complement cert h v _ (AIMath.TSP.maskCode_lt mask)]
    _ = childOutcomeLaw cert v (AIMath.TSP.complementMask mask) := by rw [← hcomp]

theorem childOutcomeLaw_normalized (cert : Certificate) (v : Child)
    (h : validCertificate cert = true) :
    (∑ mask : AIMath.TSP.Mask, childOutcomeLaw cert v mask) = 1 := by
  unfold childOutcomeLaw
  rw [Finset.sum_comm]
  simp [valid_certificate_outcome_law_normalized cert h]

theorem childOutcomeLaw_nonnegative (cert : Certificate) (v : Child) :
    ∀ mask, 0 ≤ childOutcomeLaw cert v mask := by
  intro mask
  unfold childOutcomeLaw
  apply Finset.sum_nonneg
  intro o _
  split_ifs
  · unfold outcomeProbability TSPK5.rationalTermProbability
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · simp

theorem childOutcomeLaw_supported_on_even (cert : Certificate)
    (h : validCertificate cert = true) (v : Child) (mask : AIMath.TSP.Mask)
    (hodd : ¬ AIMath.TSP.EvenMask mask) : childOutcomeLaw cert v mask = 0 := by
  unfold childOutcomeLaw
  apply Finset.sum_eq_zero
  intro o _
  by_cases heq : outcomeChildMask cert v o = mask
  · have heven := valid_certificate_child_masks_even cert h o v
    rw [heq] at heven
    exact (hodd heven).elim
  · simp [heq]

theorem childOutcomeLaw_partitionMass (cert : Certificate) (v : Child) (d : Fin 3) :
    AIMath.TSP.partitionMass (childOutcomeLaw cert v) d =
      ((classMass cert (v.val + 1) d.val : Nat) : ℚ) /
        (cert.denominator : ℚ) := by
  fin_cases d
  · norm_num [AIMath.TSP.partitionMass, AIMath.TSP.maskProbabilityOfCode]
    rw [childOutcomeLaw_code cert v 3 (by decide),
      childOutcomeLaw_code cert v 12 (by decide),
      outcomeCodeMass_eq_maskCount_ratio, outcomeCodeMass_eq_maskCount_ratio]
    norm_num [classMass, classMasks]
    ring
  · norm_num [AIMath.TSP.partitionMass, AIMath.TSP.maskProbabilityOfCode]
    rw [childOutcomeLaw_code cert v 5 (by decide),
      childOutcomeLaw_code cert v 10 (by decide),
      outcomeCodeMass_eq_maskCount_ratio, outcomeCodeMass_eq_maskCount_ratio]
    norm_num [classMass, classMasks]
    ring
  · norm_num [AIMath.TSP.partitionMass, AIMath.TSP.maskProbabilityOfCode]
    rw [childOutcomeLaw_code cert v 6 (by decide),
      childOutcomeLaw_code cert v 9 (by decide),
      outcomeCodeMass_eq_maskCount_ratio, outcomeCodeMass_eq_maskCount_ratio]
    norm_num [classMass, classMasks]
    ring

theorem childOutcomeLaw_emptyFullMass (cert : Certificate) (v : Child) :
    AIMath.TSP.emptyFullMass (childOutcomeLaw cert v) =
      ((classMass cert (v.val + 1) 3 : Nat) : ℚ) /
        (cert.denominator : ℚ) := by
  norm_num [AIMath.TSP.emptyFullMass, AIMath.TSP.maskProbabilityOfCode]
  rw [childOutcomeLaw_code cert v 0 (by decide),
    childOutcomeLaw_code cert v 15 (by decide),
    outcomeCodeMass_eq_maskCount_ratio, outcomeCodeMass_eq_maskCount_ratio]
  norm_num [classMass, classMasks]
  ring

private theorem classMass_getD (cert : Certificate) (vertex index : Nat) (hi : index < 4) :
    ((List.range 4).map (classMass cert vertex)).getD index 0 =
      classMass cert vertex index := by
  have hrange : List.range 4 = [0, 1, 2, 3] := by decide
  rw [hrange]
  interval_cases index <;> simp

theorem valid_certificate_child_triangle_facts (cert : Certificate)
    (h : validCertificate cert = true) (v : Child) (distinguished : Nat)
    (hdist : distinguished < 3)
    (hlabel : cert.labels.getD v.val 3 = distinguished) :
    3 * (classMass cert (v.val + 1) distinguished +
      classMass cert (v.val + 1) 3) = cert.denominator ∧
    ∀ j, j < 3 → j ≠ distinguished →
      cert.denominator ≤ 3 * (classMass cert (v.val + 1) j +
        classMass cert (v.val + 1) 3) := by
  have hTriangle := (valid_certificate_child_checks cert h v).2
  rw [hlabel] at hTriangle
  unfold inInvariantTriangle at hTriangle
  simp only [Bool.and_eq_true] at hTriangle
  rcases hTriangle with ⟨hprefix, hBoundsList⟩
  rcases hprefix with ⟨_, hEqBool⟩
  have hEq := of_decide_eq_true hEqBool
  have hdist4 : distinguished < 4 := by omega
  have hEqGet := hEq
  rw [classMass_getD cert (v.val + 1) distinguished hdist4,
    classMass_getD cert (v.val + 1) 3 (by decide)] at hEqGet
  refine ⟨hEqGet, ?_⟩
  intro j hj hjne
  have hBoundBool := List.all_eq_true.mp hBoundsList j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true] at hBoundBool
  rcases hBoundBool with hEqJ | hBoundBool
  · have hEqJ' := of_decide_eq_true hEqJ
    exact (hjne hEqJ').elim
  · have hBound := of_decide_eq_true hBoundBool
    rw [classMass_getD cert (v.val + 1) j (by omega),
      classMass_getD cert (v.val + 1) 3 (by decide)] at hBound
    exact hBound

theorem valid_certificate_denominator_positive (cert : Certificate)
    (h : validCertificate cert = true) : 0 < cert.denominator := by
  have h' := h
  simp only [validCertificate, Bool.and_eq_true] at h'
  rcases h' with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨_, hpos⟩
  exact of_decide_eq_true hpos

private theorem childOutcomeLaw_classTotal (cert : Certificate) (v : Child) (d : Fin 3) :
    AIMath.TSP.partitionMass (childOutcomeLaw cert v) d +
      AIMath.TSP.emptyFullMass (childOutcomeLaw cert v) =
    (((classMass cert (v.val + 1) d.val +
      classMass cert (v.val + 1) 3 : Nat) : ℚ) / (cert.denominator : ℚ)) := by
  rw [childOutcomeLaw_partitionMass, childOutcomeLaw_emptyFullMass]
  norm_num [Nat.cast_add]
  ring

theorem valid_certificate_child_goodMaskLaw (cert : Certificate)
    (h : validCertificate cert = true) (v : Child) (d : Fin 3)
    (hlabel : cert.labels.getD v.val 3 = d.val) :
    AIMath.TSP.GoodMaskLaw d (childOutcomeLaw cert v) := by
  classical
  have htriangle :=
    valid_certificate_child_triangle_facts cert h v d.val d.isLt hlabel
  have hdenNat := valid_certificate_denominator_positive cert h
  have hden : (0 : ℚ) < (cert.denominator : ℚ) := by exact_mod_cast hdenNat
  have htriangleQ :
      (3 : ℚ) * ((classMass cert (v.val + 1) d.val : ℚ) +
        (classMass cert (v.val + 1) 3 : ℚ)) = (cert.denominator : ℚ) := by
    exact_mod_cast htriangle.1
  refine ⟨childOutcomeLaw_nonnegative cert v, childOutcomeLaw_normalized cert v h,
    ?_, ?_, ?_, ?_⟩
  · intro mask hodd
    exact childOutcomeLaw_supported_on_even cert h v mask hodd
  · intro mask
    exact childOutcomeLaw_complement cert h v mask
  · rw [childOutcomeLaw_classTotal]
    apply (div_eq_iff (ne_of_gt hden)).2
    rw [Nat.cast_add]
    nlinarith [htriangleQ]
  · intro c hc
    have hcn : c.val ≠ d.val := by
      intro hval
      apply hc
      exact Fin.ext hval
    have hboundNat := htriangle.2 c.val c.isLt hcn
    have hboundQ : (cert.denominator : ℚ) ≤
        (3 : ℚ) * ((classMass cert (v.val + 1) c.val : ℚ) +
          (classMass cert (v.val + 1) 3 : ℚ)) := by
      exact_mod_cast hboundNat
    have hratio : (1 / 3 : ℚ) ≤
        ((classMass cert (v.val + 1) c.val +
          classMass cert (v.val + 1) 3 : Nat) : ℚ) / (cert.denominator : ℚ) := by
      apply (le_div_iff₀ hden).2
      rw [Nat.cast_add]
      nlinarith [hboundQ]
    rw [childOutcomeLaw_classTotal]
    exact hratio

end TSPK5
