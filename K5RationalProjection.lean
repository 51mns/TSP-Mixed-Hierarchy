import K5Certificate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

namespace TSPK5

def rationalTermProbability (cert : Certificate) (term : Term) : ℚ :=
  (term.weight : ℚ) / (cert.denominator : ℚ)

def rationalMass (cert : Certificate) : ℚ :=
  (cert.terms.map (rationalTermProbability cert)).sum

def rationalExpectedMultiplicity (cert : Certificate) (edgeIndex : Nat) : ℚ :=
  (weightedUse cert edgeIndex : ℚ) / (cert.denominator : ℚ)

private theorem sum_term_probabilities_eq_weight_ratio (terms : List Term) (d : Nat) :
    (terms.map (fun term => (term.weight : ℚ) / (d : ℚ))).sum =
      ((terms.map (fun term => term.weight)).sum : ℚ) / (d : ℚ) := by
  induction terms with
  | nil => simp
  | cons term terms ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [add_div]

theorem rational_mass_eq_checked_weight_ratio (cert : Certificate) :
    rationalMass cert = (totalWeight cert : ℚ) / (cert.denominator : ℚ) := by
  unfold rationalMass rationalTermProbability totalWeight
  rw [Nat.cast_list_sum]
  simpa only [List.map_map, Function.comp_def] using
    sum_term_probabilities_eq_weight_ratio cert.terms cert.denominator

theorem valid_certificate_rational_mass_and_budget (cert : Certificate)
    (h : validCertificate cert = true) :
    rationalMass cert = 1 ∧
      (∀ term, term ∈ cert.terms → 0 < rationalTermProbability cert term) ∧
      (∀ edgeIndex, edgeIndex < 6 →
        rationalExpectedMultiplicity cert edgeIndex ≤ (2 / 3 : ℚ)) := by
  have h' := h
  simp only [validCertificate, Bool.and_eq_true] at h'
  rcases h' with ⟨hbefore, hbudgets⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨hbefore, hterms⟩
  rcases hbefore with ⟨hbefore, hmass⟩
  rcases hbefore with ⟨hbefore, _⟩
  rcases hbefore with ⟨_, hdenPos⟩
  have hDpos : 0 < cert.denominator := of_decide_eq_true hdenPos
  have hDposRat : 0 < (cert.denominator : ℚ) := by exact_mod_cast hDpos
  have hmass' : totalWeight cert = cert.denominator := by
    simpa using hmass
  constructor
  · rw [rational_mass_eq_checked_weight_ratio, hmass']
    exact div_self (ne_of_gt hDposRat)
  · constructor
    · intro term hterm
      have htermValid := List.all_eq_true.mp hterms term hterm
      simp only [validTerm, Bool.and_eq_true] at htermValid
      rcases htermValid with ⟨htermValid, _⟩
      rcases htermValid with ⟨htermValid, _⟩
      rcases htermValid with ⟨hweightBool, _⟩
      rcases hweightBool with ⟨hweightBool, _⟩
      have hweight : 0 < term.weight := of_decide_eq_true hweightBool
      have hweightRat : 0 < (term.weight : ℚ) := by exact_mod_cast hweight
      unfold rationalTermProbability
      exact div_pos hweightRat hDposRat
    · intro edgeIndex hEdge
      have hNat : 3 * weightedUse cert edgeIndex ≤ 2 * cert.denominator := by
        unfold edgeBudgets at hbudgets
        have hEach := List.all_eq_true.mp hbudgets edgeIndex
          (List.mem_range.mpr hEdge)
        exact of_decide_eq_true hEach
      have hRat : (3 : ℚ) * (weightedUse cert edgeIndex : ℚ) ≤
          (2 : ℚ) * (cert.denominator : ℚ) := by
        exact_mod_cast hNat
      unfold rationalExpectedMultiplicity
      have hthree : (0 : ℚ) < 3 := by
        exact_mod_cast (show (0 : Nat) < 3 by decide)
      apply (div_le_div_iff₀ hDposRat hthree).2
      simpa [mul_comm] using hRat

#print axioms valid_certificate_rational_mass_and_budget
#print axioms rational_mass_eq_checked_weight_ratio

end TSPK5
