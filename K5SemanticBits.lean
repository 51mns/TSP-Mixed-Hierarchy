import K5Local
import Mathlib.Algebra.BigOperators.Fin

namespace TSPK5
open AIMath.TSP
open scoped BigOperators

theorem portNeighbor_succAbove (v : Fin 5) (i : Fin 4) :
    (portNeighbors v.val).getD i.val 0 = (v.succAbove i).val := by
  revert v i
  decide

theorem maskAt_eq_code_of_ports (m : List ℕ) (v : ℕ) :
    maskAt m v =
      maskCode (fun i : Fin 4 => portOdd m v ((portNeighbors v).getD i.val 0)) := by
  unfold maskAt maskCode
  rw [show List.range 4 = [0, 1, 2, 3] by decide]
  simp [Fin.sum_univ_four, List.foldl_cons, add_assoc]
  split_ifs <;> decide

/-- The decoded checker mask is the four incident edge parities in actual
    increasing neighbour order, including the inherited exterior port. -/
theorem decoded_maskAt_port (m : List ℕ) (v : Fin 5) (i : Fin 4) :
    maskOfCode (maskAt m v.val) i = portOdd m v.val (v.succAbove i).val := by
  rw [maskAt_eq_code_of_ports, maskOfCode_maskCode, portNeighbor_succAbove]

theorem outcomeChildMask_bit (cert : Certificate) (child : Child)
    (o : Outcome cert) (i : Fin 4) :
    outcomeChildMask cert child o i =
      portOdd (outcomeTerm cert o).multiplicities child.succ.val (child.succ.succAbove i).val := by
  exact decoded_maskAt_port _ child.succ i

theorem outcomeRootMask_bit (cert : Certificate) (o : Outcome cert) (i : Fin 4) :
    outcomeRootMask cert o i =
      portOdd (outcomeTerm cert o).multiplicities 0 (i.val + 1) := by
  simpa [outcomeRootMask] using decoded_maskAt_port (outcomeTerm cert o).multiplicities 0 i

/-- At the exterior port shared with the parent, the child's parity agrees
    exactly with the corresponding bit of the sampled input mask. -/
theorem child_inherited_port_is_parent_bit (cert : Certificate) (child : Child)
    (o : Outcome cert) :
    outcomeChildMask cert child o 0 = outcomeRootMask cert o child := by
  rw [outcomeChildMask_bit, outcomeRootMask_bit]
  have hzero : (child.succ.succAbove 0 : Fin 5) = 0 :=
    Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero child)
  simp [hzero, portOdd]

private theorem foldl_weightedUse (terms : List Term) (i start : ℕ) :
    terms.foldl (fun total term => total + term.weight * term.multiplicities.getD i 0) start =
      start + (terms.map (fun term => term.weight * term.multiplicities.getD i 0)).sum := by
  induction terms generalizing start with
  | nil => simp
  | cons term terms ih =>
    rw [List.foldl_cons, ih]
    simp [Nat.add_assoc]

theorem actual_expected_multiplicity (cert : Certificate) (i : Fin 6) :
    (∑ o : Outcome cert, outcomeProbability cert o *
        ((outcomeTerm cert o).multiplicities.getD i.val 0 : ℚ)) =
      rationalExpectedMultiplicity cert i.val := by
  have hn : (∑ o : Outcome cert,
      (outcomeTerm cert o).weight * (outcomeTerm cert o).multiplicities.getD i.val 0) =
        weightedUse cert i.val := by
    unfold weightedUse
    rw [foldl_weightedUse, zero_add]
    exact Fin.sum_univ_fun_getElem cert.terms
      (fun term : Term => term.weight * term.multiplicities.getD i.val 0)
  unfold outcomeProbability rationalTermProbability rationalExpectedMultiplicity
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  simp_rw [← Nat.cast_mul]
  rw [← Nat.cast_sum]
  exact congrArg (fun n : ℕ => (n : ℚ) / (cert.denominator : ℚ)) hn

theorem certificate_expected_edge_bound (cert : Certificate) (valid : validCertificate cert = true)
    (i : Fin 6) :
    (∑ o : Outcome cert, outcomeProbability cert o *
      ((outcomeTerm cert o).multiplicities.getD i.val 0 : ℚ)) ≤ 2 / 3 := by
  rw [actual_expected_multiplicity]
  exact (valid_certificate_rational_mass_and_budget cert valid).2.2 i.val i.isLt

theorem outcomeVector_bound (cert : Certificate) (valid : validCertificate cert = true)
    (o : Outcome cert) (i : Fin 6) :
    (outcomeTerm cert o).multiplicities.getD i.val 0 < 3 := by
  let m := (outcomeTerm cert o).multiplicities
  have ht := List.all_eq_true.mp (valid_certificate_terms_valid cert valid)
    (outcomeTerm cert o) (List.get_mem cert.terms o)
  simp only [validTerm, Bool.and_eq_true] at ht
  rcases ht with ⟨⟨⟨⟨_, hlen⟩, hvalues⟩, _⟩, _⟩
  have hlen' : m.length = 6 := by simpa [m] using hlen
  have hi : i.val < m.length := by rw [hlen']; exact i.isLt
  have hvalue : m[i.val] ≤ 2 := by
    exact of_decide_eq_true (List.all_eq_true.mp hvalues _ (List.getElem_mem hi))
  change m.getD i.val 0 < 3
  simpa [List.getD, List.getElem?_eq_getElem hi] using Nat.lt_succ_of_le hvalue

def outcomeVector (cert : Certificate) (valid : validCertificate cert = true) (o : Outcome cert)
    (i : Fin 6) : Fin 3 :=
  ⟨_, outcomeVector_bound cert valid o i⟩

@[simp] theorem outcomeVector_val (cert : Certificate) (valid : validCertificate cert = true)
    (o : Outcome cert) (i : Fin 6) :
    (outcomeVector cert valid o i).val = (outcomeTerm cert o).multiplicities.getD i.val 0 := rfl

end TSPK5

#print axioms TSPK5.decoded_maskAt_port
#print axioms TSPK5.child_inherited_port_is_parent_bit
#print axioms TSPK5.certificate_expected_edge_bound
#print axioms TSPK5.outcomeVector
