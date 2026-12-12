import CycleTransfer

namespace TSPCycleTransfer

/-- Coordinatewise mixture of three local mask-class mass vectors. -/
def mixClasses (a b c : ℚ) (p q r : Four) : Four :=
  ⟨a * p.first + b * q.first + c * r.first,
    a * p.second + b * q.second + c * r.second,
    a * p.distinguished + b * q.distinguished + c * r.distinguished,
    a * p.fourth + b * q.fourth + c * r.fourth⟩

/-- Exactly the three certificate choices A, B and C generate the
    admissible triangle used at arbitrary hierarchy nodes. -/
theorem admissible_barycentric (p : Four) (hp : Admissible p) :
    ∃ a b c : ℚ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      p = mixClasses a b c rootA rootB rootC := by
  rcases hp with ⟨_, _, hp3, _, hsum, h12, h14, h24⟩
  have h34 : p.distinguished + p.fourth = 1 / 3 := by linarith
  refine ⟨3 * p.distinguished, (3 / 2) * (p.second - p.distinguished),
    (3 / 2) * (p.first - p.distinguished), ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · apply Four.ext <;> simp [mixClasses, rootA, rootB, rootC] <;> linarith

theorem mixClasses_admissible {a b c : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hunit : a + b + c = 1) {p q r : Four}
    (hp : Admissible p) (hq : Admissible q) (hr : Admissible r) :
    Admissible (mixClasses a b c p q r) := by
  rcases hp with ⟨hp1, hp2, hp3, hp4, hpSum, hp12, hp14, hp24⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4, hqSum, hq12, hq14, hq24⟩
  rcases hr with ⟨hr1, hr2, hr3, hr4, hrSum, hr12, hr14, hr24⟩
  simp only [Admissible, mixClasses]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · positivity
  · positivity
  · nlinarith only [congrArg (a * ·) hpSum, congrArg (b * ·) hqSum,
      congrArg (c * ·) hrSum, hunit]
  · nlinarith only [congrArg (a * ·) hp12, congrArg (b * ·) hq12,
      congrArg (c * ·) hr12, hunit]
  · nlinarith only [mul_le_mul_of_nonneg_left hp14 ha,
      mul_le_mul_of_nonneg_left hq14 hb, mul_le_mul_of_nonneg_left hr14 hc, hunit]
  · nlinarith only [mul_le_mul_of_nonneg_left hp24 ha,
      mul_le_mul_of_nonneg_left hq24 hb, mul_le_mul_of_nonneg_left hr24 hc, hunit]

/-- Mixing the three supported even-length transfers preserves the child
    invariant for the barycentric weights of any admissible parent. -/
theorem even_cycle_admissible_mix (p : Four) (hp : Admissible p) :
    ∃ a b c : ℚ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      p = mixClasses a b c rootA rootB rootC ∧
      Admissible (mixClasses a b c (flow rootA evenFlipA)
        (flow rootB evenFlipB) (flow rootC evenFlipC)) := by
  obtain ⟨a, b, c, ha, hb, hc, hunit, hparent⟩ := admissible_barycentric p hp
  obtain ⟨ha', hb', hc'⟩ := even_cycle_vertex_transfers
  exact ⟨a, b, c, ha, hb, hc, hunit, hparent, mixClasses_admissible ha hb hc hunit ha' hb' hc'⟩

end TSPCycleTransfer

#print axioms TSPCycleTransfer.admissible_barycentric
#print axioms TSPCycleTransfer.mixClasses_admissible
#print axioms TSPCycleTransfer.even_cycle_admissible_mix
