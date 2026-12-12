import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

/-!
# Uniform lower bound for the three-path base walk

The source graph has three length-k paths between two 3-cycles. This file
formalizes only the multiplicity-count argument. Internal even degrees are
formalized directly. Two graph-theoretic connectivity consequences are
explicit premises of `WalkData`: each path has at most one zero-use edge, and
when an even path has a gap its endpoint attachments to each end triangle are
positive. These are the only connectivity facts imported by the counting
argument; no graph theorem is hidden in the arithmetic proof.
-/
namespace AIMath.TSP.SharpPaths

abbrev Vertex := Fin 3
abbrev TriangleUse := Vertex → ℕ
abbrev PathUse (k : ℕ) := Vertex → Fin k → ℕ

def firstIndex (k : ℕ) (hk : 4 ≤ k) : Fin k := ⟨0, by omega⟩

def lastIndex (k : ℕ) (hk : 4 ≤ k) : Fin k := ⟨k - 1, by omega⟩

def nextIndex {k : ℕ} (i : Fin k) (h : i.val + 1 < k) : Fin k := ⟨i.val + 1, h⟩

def pathCost {k : ℕ} (m : Fin k → ℕ) : ℕ := ∑ i, m i

def zeroCount {k : ℕ} (m : Fin k → ℕ) : ℕ := ∑ i, if m i = 0 then 1 else 0

def triangleCost (t : TriangleUse) : ℕ := t 0 + t 1 + t 2

/-- The triangle edges are indexed by `01`, `12`, and `20`. -/
def triangleDegree (t : TriangleUse) (v : Vertex) : ℕ :=
  if v = 0 then t 0 + t 2 else if v = 1 then t 0 + t 1 else t 1 + t 2

theorem triangleDegree_le_cost (t : TriangleUse) (v : Vertex) :
    triangleDegree t v ≤ triangleCost t := by
  fin_cases v <;> simp [triangleDegree, triangleCost]

/-- At an internal path vertex, even degree forces the adjacent edge counts
    to have the same parity. -/
theorem adjacent_parity_of_even_degree {a b : ℕ} (h : Even (a + b)) : a % 2 = b % 2 := by
  rcases h with ⟨q, hq⟩
  omega

theorem path_parity_uniform {k : ℕ} (hk : 0 < k) (m : Fin k → ℕ)
    (hdegree : ∀ i : Fin k, ∀ h : i.val + 1 < k,
      Even (m i + m (nextIndex i h))) :
    ∀ i : Fin k, m i % 2 = m (⟨0, hk⟩ : Fin k) % 2 := by
  have aux : ∀ n (hn : n < k), m ⟨n, hn⟩ % 2 = m (⟨0, hk⟩ : Fin k) % 2 := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      have hnlt : n < k := by omega
      have he := hdegree ⟨n, hnlt⟩ (by omega)
      have hlocal : m ⟨n + 1, hn⟩ % 2 = m ⟨n, hnlt⟩ % 2 := by
        exact (adjacent_parity_of_even_degree he).symm
      rw [hlocal, ih hnlt]
  intro i
  exact aux i.val i.isLt

theorem even_of_mod_eq_zero {n : ℕ} (h : n % 2 = 0) : Even n := by
  have hdiv := Nat.mod_add_div n 2
  rw [h] at hdiv
  refine ⟨n / 2, ?_⟩
  omega

/-- A path whose positive uses are even and whose support has at most one gap
    costs at least twice the number of non-gap edges. -/
theorem even_path_bound {k : ℕ} (m : Fin k → ℕ)
    (heven : ∀ i, Even (m i)) (hzero : zeroCount m ≤ 1) :
    2 * (k - 1) ≤ pathCost m := by
  have hpt : ∀ i : Fin k, 2 ≤ m i + if m i = 0 then 2 else 0 := by
    intro i
    by_cases h : m i = 0
    · simp [h]
    · obtain ⟨q, hq⟩ := heven i
      simp only [if_neg h]
      omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i hi => hpt i)
  have hpen : (∑ i : Fin k, (if m i = 0 then 2 else 0)) =
      2 * zeroCount m := by
    unfold zeroCount
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> norm_num
  have hconst : (∑ i : Fin k, (2 : ℕ)) = 2 * k := by simp; omega
  have hsum : 2 * k ≤ pathCost m + 2 * zeroCount m := by
    unfold pathCost at hs
    rw [Finset.sum_add_distrib, hpen, hconst] at hs
    exact hs
  omega

theorem even_positive_path_bound {k : ℕ} (m : Fin k → ℕ)
    (heven : ∀ i, Even (m i)) (hpositive : ∀ i, 0 < m i) :
    2 * k ≤ pathCost m := by
  have hpt : ∀ i : Fin k, 2 ≤ m i := by
    intro i
    obtain ⟨q, hq⟩ := heven i
    have hp := hpositive i
    omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i hi => hpt i)
  have hconst : (∑ i : Fin k, (2 : ℕ)) = 2 * k := by simp; omega
  unfold pathCost at hs
  rw [hconst] at hs
  exact hs

theorem odd_path_bound {k : ℕ} (m : Fin k → ℕ)
    (hodd : ∀ i, m i % 2 = 1) : k ≤ pathCost m := by
  have hpt : ∀ i : Fin k, 1 ≤ m i := by
    intro i
    have := hodd i
    omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i hi => hpt i)
  unfold pathCost at hs
  simpa using hs

theorem zeroCount_pos_of_zero {k : ℕ} (m : Fin k → ℕ) (i : Fin k)
    (hzero : m i = 0) : 0 < zeroCount m := by
  have hle : (if m i = 0 then 1 else 0) ≤ zeroCount m := by
    unfold zeroCount
    exact Finset.single_le_sum (f := fun j : Fin k => if m j = 0 then 1 else 0)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  simp [hzero] at hle
  omega

/-- If a path has no gaps, every one of its edges is positively used. -/
theorem positive_of_zeroCount_zero {k : ℕ} (m : Fin k → ℕ)
    (hz : zeroCount m = 0) : ∀ i, 0 < m i := by
  intro i
  by_contra hpos
  have hzero : m i = 0 := by omega
  have hpositive := zeroCount_pos_of_zero m i hzero
  omega

/-- Summing the three even degree equations cancels every triangle edge twice,
    so the three path multiplicities crossing a triangle cut have even sum. -/
theorem cut_even (k : ℕ) (hk : 0 < k) (p : PathUse k) (t : TriangleUse)
    (hdegree : ∀ v, Even (triangleDegree t v + p v (⟨0, hk⟩ : Fin k))) :
    Even (p 0 ⟨0, hk⟩ + p 1 ⟨0, hk⟩ + p 2 ⟨0, hk⟩) := by
  have h0 : Even (t 0 + t 2 + p 0 ⟨0, hk⟩) := by simpa [triangleDegree] using hdegree 0
  have h1 : Even (t 0 + t 1 + p 1 ⟨0, hk⟩) := by simpa [triangleDegree] using hdegree 1
  have h2 : Even (t 1 + t 2 + p 2 ⟨0, hk⟩) := by simpa [triangleDegree] using hdegree 2
  rcases h0 with ⟨a, ha⟩
  rcases h1 with ⟨b, hb⟩
  rcases h2 with ⟨c, hc⟩
  refine ⟨a + b + c - (t 0 + t 1 + t 2), ?_⟩
  omega

theorem odd_count_cases {a b c : ℕ} (h : Even (a + b + c)) :
    a % 2 + b % 2 + c % 2 = 0 ∨ a % 2 + b % 2 + c % 2 = 2 := by
  rcases h with ⟨q, hq⟩
  omega

theorem two_others_odd (p : Vertex → ℕ) (hbit : ∀ v, p v < 2)
    (hsum : p 0 + p 1 + p 2 = 2) (e : Vertex) (he : p e = 0) :
    ∀ v, v ≠ e → p v = 1 := by
  intro v hne
  fin_cases e <;> fin_cases v <;> simp_all <;>
    have h0 := hbit 0 <;>
    have h1 := hbit 1 <;>
    have h2 := hbit 2 <;>
    omega

theorem odd_other_exists (p : Vertex → ℕ) (hbit : ∀ v, p v < 2)
    (hsum : p 0 + p 1 + p 2 = 2) (e : Vertex) (he : p e = 0) :
    ∃ v, v ≠ e ∧ p v = 1 := by
  have hOther := two_others_odd p hbit hsum e he
  fin_cases e
  · exact ⟨1, by decide, hOther 1 (by decide)⟩
  · exact ⟨0, by decide, hOther 0 (by decide)⟩
  · exact ⟨0, by decide, hOther 0 (by decide)⟩

def otherTwoPathCost {k : ℕ} (p : PathUse k) (e : Vertex) : ℕ :=
  if e = 0 then pathCost (p 1) + pathCost (p 2)
  else if e = 1 then pathCost (p 0) + pathCost (p 2)
  else pathCost (p 0) + pathCost (p 1)

theorem other_odd_costs_lower {k : ℕ} (p : PathUse k) (first : Fin k)
    (e : Vertex) (hodd : ∀ v, v ≠ e → p v first % 2 = 1)
    (huniform : ∀ v i, p v i % 2 = p v first % 2) :
    2 * k ≤ otherTwoPathCost p e := by
  fin_cases e
  · have h1 := odd_path_bound (p 1) (fun i => by rw [huniform 1 i, hodd 1 (by decide)])
    have h2 := odd_path_bound (p 2) (fun i => by rw [huniform 2 i, hodd 2 (by decide)])
    simp [otherTwoPathCost]
    omega
  · have h0 := odd_path_bound (p 0) (fun i => by rw [huniform 0 i, hodd 0 (by decide)])
    have h2 := odd_path_bound (p 2) (fun i => by rw [huniform 2 i, hodd 2 (by decide)])
    simp [otherTwoPathCost]
    omega
  · have h0 := odd_path_bound (p 0) (fun i => by rw [huniform 0 i, hodd 0 (by decide)])
    have h1 := odd_path_bound (p 1) (fun i => by rw [huniform 1 i, hodd 1 (by decide)])
    simp [otherTwoPathCost]
    omega

theorem path_sum_selected_eq {k : ℕ} (p : PathUse k) (e : Vertex) :
    pathCost (p 0) + pathCost (p 1) + pathCost (p 2) =
      pathCost (p e) + otherTwoPathCost p e := by
  fin_cases e <;> simp [otherTwoPathCost] <;> omega

theorem triangle_cost_ge_one_of_odd (t : TriangleUse) (v : Vertex) (edgeUse : ℕ)
    (hodd : edgeUse % 2 = 1) (hdegree : Even (triangleDegree t v + edgeUse)) :
    1 ≤ triangleCost t := by
  rcases hdegree with ⟨q, hq⟩
  have hpositive : 0 < triangleDegree t v := by omega
  have hle := triangleDegree_le_cost t v
  omega

theorem triangle_cost_ge_two_of_even_positive (t : TriangleUse) (v : Vertex)
    (edgeUse : ℕ) (heven : edgeUse % 2 = 0)
    (hpositive : 0 < triangleDegree t v)
    (hdegree : Even (triangleDegree t v + edgeUse)) : 2 ≤ triangleCost t := by
  rcases hdegree with ⟨q, hq⟩
  have htriEven : triangleDegree t v % 2 = 0 := by omega
  have htriTwo : 2 ≤ triangleDegree t v := by omega
  have hle := triangleDegree_le_cost t v
  omega

/-- The graph-theoretic premises needed by the count. `noTwoGaps` and the two
    attachment fields are imported connectivity consequences of support
    connectivity. All degree parity premises describe an integer closed walk. -/
structure WalkData (k : ℕ) where
  size : 4 ≤ k
  paths : PathUse k
  leftTriangle : TriangleUse
  rightTriangle : TriangleUse
  internalEven : ∀ (v : Vertex) (i : Fin k) (h : i.val + 1 < k),
    Even (paths v i + paths v (nextIndex i h))
  leftDegreeEven : ∀ v, Even (triangleDegree leftTriangle v + paths v (firstIndex k size))
  rightDegreeEven : ∀ v, Even (triangleDegree rightTriangle v + paths v (lastIndex k size))
  noTwoGaps : ∀ v, zeroCount (paths v) ≤ 1
  leftGapAttached : ∀ v, paths v (firstIndex k size) % 2 = 0 →
    0 < zeroCount (paths v) → 0 < triangleDegree leftTriangle v
  rightGapAttached : ∀ v, paths v (lastIndex k size) % 2 = 0 →
    0 < zeroCount (paths v) → 0 < triangleDegree rightTriangle v

def firstParity {k : ℕ} (w : WalkData k) (v : Vertex) : ℕ :=
  w.paths v (firstIndex k w.size) % 2

def lastParity {k : ℕ} (w : WalkData k) (v : Vertex) : ℕ :=
  w.paths v (lastIndex k w.size) % 2

def oddPathCount {k : ℕ} (w : WalkData k) : ℕ :=
  firstParity w 0 + firstParity w 1 + firstParity w 2

def walkLength {k : ℕ} (w : WalkData k) : ℕ :=
  pathCost (w.paths 0) + pathCost (w.paths 1) + pathCost (w.paths 2) +
    triangleCost w.leftTriangle + triangleCost w.rightTriangle

theorem parity_uniform {k : ℕ} (w : WalkData k) (v : Vertex) :
    ∀ i : Fin k, w.paths v i % 2 = firstParity w v := by
  have hsize : 4 ≤ k := w.size
  have hk : 0 < k := by omega
  exact path_parity_uniform hk (w.paths v) (w.internalEven v)

theorem odd_path_count_cases {k : ℕ} (w : WalkData k) :
    oddPathCount w = 0 ∨ oddPathCount w = 2 := by
  have hsize : 4 ≤ k := w.size
  have hk : 0 < k := by omega
  have hcut := cut_even k hk w.paths w.leftTriangle w.leftDegreeEven
  exact odd_count_cases hcut

/-- A uniform-in-k lower bound for every base walk satisfying the degree and
    connectivity premises above. -/
theorem base_walk_lower_bound {k : ℕ} (w : WalkData k) : 4 * k + 2 ≤ walkLength w := by
  have hk : 4 ≤ k := w.size
  have hcases := odd_path_count_cases w
  have hbit (v : Vertex) : firstParity w v < 2 := by
    unfold firstParity
    exact Nat.mod_lt _ (by omega)
  have hevenPath (v : Vertex) (hv : firstParity w v = 0) :
      ∀ i, Even (w.paths v i) := by
    intro i
    apply even_of_mod_eq_zero
    rw [parity_uniform w v i, hv]
  rcases hcases with hallEven | htwoOdd
  · have hcount : firstParity w 0 + firstParity w 1 + firstParity w 2 = 0 := by
      simpa [oddPathCount] using hallEven
    have h0 : firstParity w 0 = 0 := by omega
    have h1 : firstParity w 1 = 0 := by omega
    have h2 : firstParity w 2 = 0 := by omega
    have hc0 := even_path_bound (w.paths 0) (hevenPath 0 h0) (w.noTwoGaps 0)
    have hc1 := even_path_bound (w.paths 1) (hevenPath 1 h1) (w.noTwoGaps 1)
    have hc2 := even_path_bound (w.paths 2) (hevenPath 2 h2) (w.noTwoGaps 2)
    unfold walkLength
    omega
  · have hevenExists : ∃ e : Vertex, firstParity w e = 0 := by
      have hcount : firstParity w 0 + firstParity w 1 + firstParity w 2 = 2 := by
        simpa [oddPathCount] using htwoOdd
      by_contra h
      push_neg at h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      omega
    obtain ⟨e, he⟩ := hevenExists
    have hparities : ∀ v, v ≠ e → firstParity w v = 1 := by
      have hcount : firstParity w 0 + firstParity w 1 + firstParity w 2 = 2 := by
        simpa [oddPathCount] using htwoOdd
      exact two_others_odd (fun v => firstParity w v) hbit hcount e he
    have hcount : firstParity w 0 + firstParity w 1 + firstParity w 2 = 2 := by
      simpa [oddPathCount] using htwoOdd
    obtain ⟨o, hone, ho⟩ := odd_other_exists (fun v => firstParity w v)
      hbit hcount e he
    have htriLeftOne := triangle_cost_ge_one_of_odd w.leftTriangle o
      (w.paths o (firstIndex k hk)) (by simpa [firstParity] using ho) (w.leftDegreeEven o)
    have hlastOdd : lastParity w o = 1 := by
      change w.paths o (lastIndex k hk) % 2 = 1
      calc
        _ = firstParity w o := parity_uniform w o (lastIndex k hk)
        _ = 1 := ho
    have htriRightOne := triangle_cost_ge_one_of_odd w.rightTriangle o
      (w.paths o (lastIndex k hk)) hlastOdd (w.rightDegreeEven o)
    by_cases hgap : zeroCount (w.paths e) = 0
    · have hpositive := positive_of_zeroCount_zero (w.paths e) hgap
      have hcostEven := even_positive_path_bound (w.paths e) (hevenPath e he) hpositive
      have hcostOthers := other_odd_costs_lower w.paths (firstIndex k hk) e
        hparities (fun v i => parity_uniform w v i)
      unfold walkLength
      rw [path_sum_selected_eq w.paths e]
      omega
    · have hgapPos : 0 < zeroCount (w.paths e) := by omega
      have hcostEven := even_path_bound (w.paths e) (hevenPath e he) (w.noTwoGaps e)
      have hfirstAttach := w.leftGapAttached e he hgapPos
      have hlastEven : lastParity w e = 0 := by
        change w.paths e (lastIndex k hk) % 2 = 0
        calc
          _ = firstParity w e := parity_uniform w e (lastIndex k hk)
          _ = 0 := he
      have hlastAttach := w.rightGapAttached e hlastEven hgapPos
      have htriLeftTwo := triangle_cost_ge_two_of_even_positive w.leftTriangle e
        (w.paths e (firstIndex k hk)) he hfirstAttach (w.leftDegreeEven e)
      have htriRightTwo := triangle_cost_ge_two_of_even_positive w.rightTriangle e
        (w.paths e (lastIndex k hk)) hlastEven hlastAttach (w.rightDegreeEven e)
      have hcostOthers := other_odd_costs_lower w.paths (firstIndex k hk) e
        hparities (fun v i => parity_uniform w v i)
      unfold walkLength
      rw [path_sum_selected_eq w.paths e]
      omega

#print axioms path_parity_uniform
#print axioms cut_even
#print axioms base_walk_lower_bound

end AIMath.TSP.SharpPaths
