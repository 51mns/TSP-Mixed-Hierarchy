import K5Local
import MaskMixture

namespace TSPK5
open scoped BigOperators
open AIMath.TSP TSPCycleTransfer

/-- The root field names the three canonical incoming laws A, B and C. -/
def certificateRootClasses (root : Nat) : Four :=
  match root with
  | 0 => rootA
  | 1 => rootB
  | _ => rootC

theorem valid_certificate_root_masks_even (cert : Certificate)
    (h : validCertificate cert = true) (o : Outcome cert) :
    EvenMask (outcomeRootMask cert o) := by
  have hterms : cert.terms.all validTerm = true := by
    simp only [validCertificate, Bool.and_eq_true] at h
    tauto
  have hterm := List.all_eq_true.mp hterms (outcomeTerm cert o)
    (List.get_mem cert.terms ⟨o.val, o.isLt⟩)
  exact (validTerm_semantics _ hterm).2 (0 : Fin 5)

theorem valid_certificate_root_odd_mass_zero (cert : Certificate)
    (h : validCertificate cert = true) (m : Mask) (hm : ¬ EvenMask m) :
    rootOutcomeLaw cert m = 0 := by
  apply Finset.sum_eq_zero
  intro o _
  have hne : outcomeRootMask cert o ≠ m := by
    intro heq
    exact hm (heq ▸ valid_certificate_root_masks_even cert h o)
  simp [hne]

theorem checked_root_class_ratios (cert : Certificate)
    (h : validCertificate cert = true) (j : Fin 4) :
    outcomeCodeMass cert 0 (classMasks j.val).1 = (rootClassCount cert.root j.val : ℚ) / 6 ∧
    outcomeCodeMass cert 0 (classMasks j.val).2 = (rootClassCount cert.root j.val : ℚ) / 6 := by
  have hroot : rootLaw cert = true := by
    simp only [validCertificate, Bool.and_eq_true] at h
    tauto
  have hden : 0 < cert.denominator := by
    have hb : decide (0 < cert.denominator) = true := by
      simp only [validCertificate, Bool.and_eq_true] at h
      tauto
    exact of_decide_eq_true hb
  have hdenRat : (0 : ℚ) < cert.denominator := by exact_mod_cast hden
  have hchecked := List.all_eq_true.mp hroot j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true, Nat.beq_eq_true_eq] at hchecked
  have ratio (code : Nat)
      (hcount : 6 * maskCount cert 0 code = cert.denominator * rootClassCount cert.root j.val) :
      outcomeCodeMass cert 0 code = (rootClassCount cert.root j.val : ℚ) / 6 := by
    rw [outcomeCodeMass_eq_maskCount_ratio]
    apply (div_eq_iff (ne_of_gt hdenRat)).2
    have hcountRat : (6 : ℚ) * (maskCount cert 0 code : ℚ) =
        (cert.denominator : ℚ) * (rootClassCount cert.root j.val : ℚ) := by
      exact_mod_cast hcount
    nlinarith only [hcountRat]
  exact ⟨ratio _ hchecked.1, ratio _ hchecked.2⟩

set_option maxHeartbeats 1000000 in
theorem valid_certificate_root_law (cert : Certificate) (h : validCertificate cert = true) :
    rootOutcomeLaw cert = classLaw (certificateRootClasses cert.root) := by
  have hroot : cert.root < 3 := by
    have hb : decide (cert.root < 3) = true := by
      simp only [validCertificate, Bool.and_eq_true] at h
      tauto
    exact of_decide_eq_true hb
  have r0 := checked_root_class_ratios cert h 0
  have r1 := checked_root_class_ratios cert h 1
  have r2 := checked_root_class_ratios cert h 2
  have r3 := checked_root_class_ratios cert h 3
  simp only [classMasks] at r0 r1 r2 r3
  have odd (n : Nat) (hn : n < 16) (he : ¬ EvenMask (maskOfCode n)) :
      outcomeCodeMass cert 0 n = 0 := by
    rw [← rootOutcomeLaw_code cert n hn]
    exact valid_certificate_root_odd_mass_zero cert h _ he
  have codeRatio (i : Fin 16) :
      outcomeCodeMass cert 0 i.val =
        if evenMask i.val then (rootClassCount cert.root (maskClass i.val) : ℚ) / 6 else 0 := by
    fin_cases i <;> norm_num [evenMask, lowFourBitCount, maskClass]
    · exact r3.1
    · exact odd _ (by decide) (by unfold EvenMask; decide)
    · exact odd _ (by decide) (by unfold EvenMask; decide)
    · exact r0.1
    · exact odd _ (by decide) (by unfold EvenMask; decide)
    · exact r1.1
    · exact r2.1
    · exact odd _ (by decide) (by unfold EvenMask; decide)
    · exact odd _ (by decide) (by unfold EvenMask; decide)
    · exact r2.2
    · exact r1.2
    · exact odd _ (by decide) (by unfold EvenMask; decide)
    · exact r0.2
    · exact odd _ (by decide) (by unfold EvenMask; decide)
    · exact odd _ (by decide) (by unfold EvenMask; decide)
    · exact r3.2
  have classCode (i : Fin 16) :
      classLaw (certificateRootClasses cert.root) (maskOfCode i.val) =
        if evenMask i.val then (rootClassCount cert.root (maskClass i.val) : ℚ) / 6 else 0 := by
    unfold classLaw
    rw [maskOfCode_code_left i.val i.isLt]
    have hcases : cert.root = 0 ∨ cert.root = 1 ∨ cert.root = 2 := by omega
    rcases hcases with hr | hr | hr
    all_goals
      fin_cases i <;>
        norm_num [certificateRootClasses, hr, rootA, rootB, rootC,
          evenMask, lowFourBitCount, maskClass, rootClassCount] <;> decide
  have byCode (i : Fin 16) :
      rootOutcomeLaw cert (maskOfCode i.val) =
        classLaw (certificateRootClasses cert.root) (maskOfCode i.val) := by
    rw [rootOutcomeLaw_code cert i.val i.isLt, codeRatio i, classCode i]

  funext m
  simpa [maskOfCode_maskCode] using byCode ⟨maskCode m, maskCode_lt m⟩

end TSPK5

#print axioms TSPK5.valid_certificate_root_law
#print axioms TSPK5.valid_certificate_root_odd_mass_zero
