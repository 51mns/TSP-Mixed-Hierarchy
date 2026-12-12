import CycleLocality
import LinkMinimum

/-!
Bridge from the four-state scan to the local Bellman row of the original
labelled graph. End links are inherited. Their representative multiplicities
can be chosen freely at this node provided their parities do not change.
-/
namespace AIMath.TSP.DoubledCycleQuotient
open Bellman PathMinimum
open scoped BigOperators
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
variable {src dst : E → V} {r : V} {S : Finset V} {n : ℕ}
variable (q : DoubledCycleQuotient src dst r S ((n+1)+1))
variable (labels : (j : Fin (n+2)) → Fin 2 ≃ ↥(q.pathLink j))
noncomputable section

def trackWeights (w : E → ℝ) (j : Fin (n+2)) (t : Fin 2) : ℝ := w (labels j t).val

def physical (w : E → ℝ) (b : Fin (n+2) → P) : E → ℕ :=
  q.allLinkAssignment labels (fun j t => (pick (q.trackWeights labels w j) (b j) t).val)

theorem physical_at (w : E → ℝ) (b : Fin (n+2) → P) (j : Fin (n+2)) (t : Fin 2) :
    q.physical labels w b (labels j t).val =
      (pick (q.trackWeights labels w j) (b j) t).val :=
  q.allLinkAssignment_at labels _ j t

theorem physical_bounded (w : E → ℝ) (b : Fin (n+2) → P) (e : E) :
    q.physical labels w b e ≤ 2 := by
  unfold physical allLinkAssignment
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · decide

theorem physical_connected (w : E → ℝ) (b : Fin (n+2) → P) :
    QuotientConnected src dst r (q.physical labels w b) S := by
  apply q.quotientConnected_of_positive_internal_links
  intro j _ _
  obtain ⟨t, pos⟩ := pick_positive (q.trackWeights labels w j) (b j)
  exact ⟨(labels j t).val, (labels j t).property, (q.physical_at labels w b j t).symm ▸ pos⟩

theorem physical_states (w : E → ℝ) (b : Fin (n+2) → P) (j : Fin (n+2)) :
    q.pairState labels (q.physical labels w b) j = b j := by
  funext t
  apply Fin.ext
  change q.physical labels w b (labels j t).val % 2 = (b j t).val
  rw [q.physical_at, pick_parity]

def linkPrices (w : E → ℝ) : Link n :=
  fun i => price (q.trackWeights labels w (internalLinkIndex (k := n+1) i))

def childPrices (w : E → ℝ) (F : Table V E) : Child n := fun i x y =>
  let m := q.physical labels w (fun j => if j = i.castSucc then x else y)
  let C := q.pathBlock i.succ
  if boundaryDegree src dst m C % 2 = 0 then F C (state src dst C m) else cap w

theorem childPrices_at (w : E → ℝ) (F : Table V E) (i : Fin (n+1)) (m : E → ℕ) :
    q.childPrices labels w F i (q.pairState labels m i.castSucc) (q.pairState labels m i.succ) =
      if boundaryDegree src dst m (q.pathBlock i.succ) % 2 = 0 then
        F (q.pathBlock i.succ) (state src dst (q.pathBlock i.succ) m)
      else cap w := by
  let b := fun j => if j = i.castSucc then q.pairState labels m i.castSucc
                     else q.pairState labels m i.succ
  have diff : i.succ ≠ i.castSucc := fun he => by
    have := congrArg Fin.val he
    simp at this
  obtain ⟨hs, hp⟩ := q.child_depends_on_adjacent labels i
    (m := q.physical labels w b) (n := m)
    (by rw [q.physical_states]; simp [b]) (by rw [q.physical_states]; simp [b, diff])
  change (if boundaryDegree src dst (q.physical labels w b) (q.pathBlock i.succ) % 2 = 0
      then F (q.pathBlock i.succ) (state src dst (q.pathBlock i.succ) (q.physical labels w b))
      else cap w) = _
  rw [hs, hp]

theorem childPrices_nonneg {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {F : Table V E}
    (hf : ∀ C A, 0 ≤ F C A) (i : Fin (n+1)) (x y : P) :
    0 ≤ q.childPrices labels w F i x y := by
  unfold childPrices
  dsimp only
  split
  · apply hf
  · exact cap_nonneg hw

omit [DecidableEq E] in
theorem linkPrices_nonneg {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (i : Fin n) (x : P) :
    0 ≤ q.linkPrices labels w i x := price_nonneg (fun _ => hw _) _

theorem score_of_line (w : E → ℝ) (F : Table V E) (x y : P) (a : Fin n → P)
    (m : E → ℕ) (hm : ∀ j, q.pairState labels m j = line x y a j)
    (heven : ∀ i : Fin (n+1), boundaryDegree src dst m (q.pathBlock i.succ) % 2 = 0) :
    score src dst r w F S m =
      (∑ i : Fin n, ∑ t : Fin 2,
        w (labels (internalLinkIndex (k := n+1) i) t).val *
          (m (labels (internalLinkIndex (k := n+1) i) t).val : ℝ)) +
      ∑ i : Fin (n+1), q.childPrices labels w F i
        (line x y a i.castSucc) (line x y a i.succ) := by
  rw [q.score_by_links labels]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [← hm, ← hm, q.childPrices_at, if_pos (heven i)]

theorem physical_score (w : E → ℝ) (F : Table V E) (x y : P) (a : Fin n → P)
    (heven : ∀ i : Fin (n+1), boundaryDegree src dst (q.physical labels w (line x y a))
      (q.pathBlock i.succ) % 2 = 0) :
    score src dst r w F S (q.physical labels w (line x y a)) =
      total (q.childPrices labels w F) (q.linkPrices labels w) x y a := by
  rw [q.score_of_line labels w F x y a _ (q.physical_states labels w _) heven, total]
  apply congrArg (· + _)
  apply Finset.sum_congr rfl
  intro i _
  have hi : internalLinkIndex (k := n+1) i = i.castSucc.succ := rfl
  unfold linkPrices price
  simp only [q.physical_at, hi, line_mid]
  rfl

theorem even_of_total_lt {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {F : Table V E}
    (hf : ∀ C A, 0 ≤ F C A) (x y : P) (a : Fin n → P)
    (hlt : total (q.childPrices labels w F) (q.linkPrices labels w) x y a < cap w)
    (i : Fin (n+1)) : boundaryDegree src dst (q.physical labels w (line x y a))
      (q.pathBlock i.succ) % 2 = 0 := by
  let b := line x y a
  let c := fun j : Fin (n+1) => q.childPrices labels w F j (b j.castSucc) (b j.succ)
  have hchild : c i ≤ ∑ j, c j :=
    Finset.single_le_sum (f := c) (fun j _ => q.childPrices_nonneg labels hw hf _ _ _)
      (Finset.mem_univ i)
  have hlink : 0 ≤ ∑ j, q.linkPrices labels w j (a j) :=
    Finset.sum_nonneg fun j _ => q.linkPrices_nonneg labels hw _ _
  have small : c i < cap w := lt_of_le_of_lt (hchild.trans (le_add_of_nonneg_left hlink)) hlt
  by_contra bad
  change boundaryDegree src dst (q.physical labels w b) (q.pathBlock i.succ) % 2 ≠ 0 at bad
  unfold c at small
  rw [← q.physical_states labels w b i.castSucc, ← q.physical_states labels w b i.succ,
    q.childPrices_at, if_neg bad] at small
  exact (lt_irrefl _ small)

/-- Any positive connected assignment gives a valid path of parity states,
    with no increase when each link is priced at its least representative. -/
theorem scan_le_score (tight : Tight src dst S) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    (F : Table V E) (old m : E → ℕ)
    (ok : Admissible src dst r S (state src dst S old) m) :
    value (q.childPrices labels w F) (q.linkPrices labels w)
      (q.pairState labels old 0) (q.pairState labels old (Fin.last (n+1))) ≤
      score src dst r w F S m := by
  let x := q.pairState labels old 0
  let y := q.pairState labels old (Fin.last (n+1))
  let a : Fin n → P := fun i => q.pairState labels m i.castSucc.succ
  have ends (j : Fin (n+2)) (hj : j = 0 ∨ j = Fin.last (n+1)) :
      q.pairState labels m j = q.pairState labels old j := by
    funext t
    apply Fin.ext
    apply parity_of_state_eq src dst ok.1
    rw [q.parent_boundary_eq_end_links tight, Finset.mem_union]
    rcases hj with rfl | rfl
    · exact Or.inl (labels _ t).property
    · exact Or.inr (labels _ t).property
  have agree (j) : q.pairState labels m j = line x y a j := by
    induction j using Fin.cases with
    | zero => rw [line_zero]; exact ends _ (Or.inl rfl)
    | succ i =>
      induction i using Fin.lastCases with
      | last => rw [Fin.succ_last, line_last]; exact ends _ (Or.inr rfl)
      | cast t => rw [line_mid]
  have ev (i : Fin (n+1)) : boundaryDegree src dst m (q.pathBlock i.succ) % 2 = 0 :=
    ok.2.2.2 _ ((mem_childSet src dst r).mpr (q.pathChild_critical i))
  have pos := (q.connected_iff_links m).mp ok.2.1
  apply le_trans (value_le _ _ x y a)
  rw [q.score_of_line labels w F x y a m agree ev, total]
  refine add_le_add ?_ le_rfl
  apply Finset.sum_le_sum
  intro i _
  let j := internalLinkIndex (k := n+1) i
  obtain ⟨e, he, positive⟩ := pos j (internalLinkIndex_ne_zero (k := n+1) i) (internalLinkIndex_ne_last (k := n+1) i)
  obtain ⟨t, eq⟩ := (labels j).surjective ⟨e, he⟩
  have pos' : ∃ s, 0 < m (labels j s).val := ⟨t, by rw [eq]; exact positive⟩
  exact price_le (w := q.trackWeights labels w j) (fun _ => hw _)
    (fun s => m (labels j s).val) (a i) pos' (fun _ => rfl)

/-- The attained value below the sentinel lifts back to an admissible
    assignment on the original graph with that exact cost. -/
theorem scan_witness (tight : Tight src dst S) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    {F : Table V E} (hf : ∀ C A, 0 ≤ F C A)
    (old : E → ℕ) (even : boundaryDegree src dst old S % 2 = 0)
    (lt : value (q.childPrices labels w F) (q.linkPrices labels w)
      (q.pairState labels old 0) (q.pairState labels old (Fin.last (n+1))) < cap w) :
    ∃ m, (∀ e, m e ≤ 2) ∧ Admissible src dst r S (state src dst S old) m ∧
      score src dst r w F S m =
        value (q.childPrices labels w F) (q.linkPrices labels w)
          (q.pairState labels old 0) (q.pairState labels old (Fin.last (n+1))) := by
  let x := q.pairState labels old 0
  let y := q.pairState labels old (Fin.last (n+1))
  obtain ⟨a, ha⟩ := attained (q.childPrices labels w F) (q.linkPrices labels w) x y
  let m := q.physical labels w (line x y a)
  have ev := q.even_of_total_lt labels hw hf x y a (ha.trans_lt lt)
  have same := q.parent_depends_on_ends labels tight (m := m) (n := old)
    ((q.physical_states labels w _ _).trans (line_zero x y a))
    ((q.physical_states labels w _ _).trans (line_last x y a))
  refine ⟨m, q.physical_bounded labels w _,
    ⟨same.1, q.physical_connected labels w _, same.2.trans even, ?_⟩,
    (q.physical_score labels w F x y a ev).trans ha⟩
  intro C hc
  obtain ⟨i, hi⟩ := q.pathChildren.surjective ⟨C, (mem_childSet src dst r).mp hc⟩
  have eq : q.pathBlock i.succ = C := congrArg Subtype.val hi
  rw [← eq]
  exact ev i

theorem scan_eq_optimize (tight : Tight src dst S) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    {F : Table V E} (hf : ∀ C A, 0 ≤ F C A)
    (old : E → ℕ) (even : boundaryDegree src dst old S % 2 = 0) :
    optimize (cap w) (Admissible src dst r S (state src dst S old)) (score src dst r w F S) =
      min (cap w) (value (q.childPrices labels w F) (q.linkPrices labels w)
        (q.pairState labels old 0) (q.pairState labels old (Fin.last (n+1)))) := by
  let P := Admissible src dst r S (state src dst S old)
  let f := score src dst r w F S
  let d := value (q.childPrices labels w F) (q.linkPrices labels w)
    (q.pairState labels old 0) (q.pairState labels old (Fin.last (n+1)))
  have capMem : cap w ∈ scores (cap w) P f := mem_scores.mpr (Or.inl rfl)
  have ub : optimize (cap w) P f ≤ cap w := Finset.min'_le _ _ capMem
  change optimize (cap w) P f = min (cap w) d
  apply le_antisymm
  · refine le_min ub ?_
    rcases le_or_gt (cap w) d with h | h
    · exact ub.trans h
    obtain ⟨m, hm, ok, eq⟩ := q.scan_witness labels tight hw hf old even h
    exact (optimize_le (cap w) f hm ok).trans_eq eq
  · have mem : optimize (cap w) P f ∈ scores (cap w) P f := Finset.min'_mem _ _
    rcases mem_scores.mp mem with eq | ⟨m, ⟨_, ok⟩, eq⟩
    · exact (min_le_left _ _).trans_eq eq.symm
    · exact (min_le_right _ _).trans ((q.scan_le_score labels tight hw F old m ok).trans_eq eq)

/-- Substitution theorem for an arbitrary doubled-cycle node of the actual
    mixed hierarchy. The right hand side uses only adjacent child lookups,
    the owned pairs, and the four-port state at the two ends. -/
theorem bellman_by_scan (tight : Tight src dst S) (size : 2 ≤ S.card)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    (old : E → ℕ) (even : boundaryDegree src dst old S % 2 = 0) :
    table src dst r w S (state src dst S old) =
      min (cap w) (value (q.childPrices labels w (table src dst r w)) (q.linkPrices labels w)
        (q.pairState labels old 0) (q.pairState labels old (Fin.last (n+1)))) := by
  calc
    _ = row src dst r w (table src dst r w) S (state src dst S old) :=
      congrFun (recurrence src dst r w S) _
    _ = _ := by
      rw [row, if_pos size]
      exact q.scan_eq_optimize labels tight hw (table_nonneg src dst r w hw) old even

end
end AIMath.TSP.DoubledCycleQuotient
#print axioms AIMath.TSP.DoubledCycleQuotient.physical_score
#print axioms AIMath.TSP.DoubledCycleQuotient.even_of_total_lt
#print axioms AIMath.TSP.DoubledCycleQuotient.scan_le_score
#print axioms AIMath.TSP.DoubledCycleQuotient.scan_witness
#print axioms AIMath.TSP.DoubledCycleQuotient.scan_eq_optimize
#print axioms AIMath.TSP.DoubledCycleQuotient.bellman_by_scan
