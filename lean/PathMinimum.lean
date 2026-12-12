import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
A four-state min-plus scan for an arbitrary finite path. Each row consists
of four stored numbers. The endpoint cost equals the attained minimum of a
sum over the entire path; the slow path assignment is never an input to the
recurrence. The costs here live in ℝ to match the graph-level objective.
-/
namespace AIMath.TSP.PathMinimum
open scoped BigOperators
noncomputable section

abbrev P := Fin 2 → Fin 2
abbrev Row := ℝ × ℝ × ℝ × ℝ
abbrev Child (n : ℕ) := Fin (n+1) → P → P → ℝ
abbrev Link (n : ℕ) := Fin n → P → ℝ

def bits (a b : Fin 2) : P := fun i => if i = 0 then a else b

theorem four : Fintype.card P = 4 := by
  rw [Fintype.card_fun, Fintype.card_fin]
  decide

theorem rebuild (s : P) : bits (s 0) (s 1) = s := by
  funext i
  fin_cases i <;> rfl

def tabulate (f : P → ℝ) : Row := (f (bits 0 0), f (bits 0 1), f (bits 1 0), f (bits 1 1))

def atPair (v : Row) (p : P) :=
  if p 0 = 0 then (if p 1 = 0 then v.1 else v.2.1)
  else (if p 1 = 0 then v.2.2.1 else v.2.2.2)

@[simp] theorem get_tabulate (f : P → ℝ) (p : P) : atPair (tabulate f) p = f p := by
  conv => rhs; rw [← rebuild p]
  unfold atPair tabulate
  generalize p 0 = a
  generalize p 1 = b
  fin_cases a <;> fin_cases b <;> rfl

def best (f : P → ℝ) : ℝ :=
  (Finset.univ.image f).min' (Finset.univ_nonempty.image _)

theorem best_le (f : P → ℝ) (p : P) : best f ≤ f p :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)

theorem best_eq (f : P → ℝ) : ∃ p, f p = best f := by
  have h : best f ∈ Finset.univ.image f := Finset.min'_mem _ _
  obtain ⟨p, _, eq⟩ := Finset.mem_image.mp h
  exact ⟨p, eq⟩

/-- n is the number of internal links. Row i stores optimal costs for the
    four right endpoint states, for one fixed left endpoint. -/
def scan : (n : ℕ) → Child n → Link n → P → Row
  | 0, C, _, x => tabulate (C 0 x)
  | n+1, C, L, x =>
    let old := scan n (fun i => C i.castSucc) (fun i => L i.castSucc) x
    tabulate fun y => best fun z =>
      atPair old z + L (Fin.last n) z + C (Fin.last (n+1)) z y

variable {n : ℕ}

def value (C : Child n) (L : Link n) (x y : P) : ℝ := atPair (scan n C L x) y

def line (x y : P) (a : Fin n → P) : Fin (n+2) → P :=
  Fin.cons (α := fun _ => P) x (Fin.snoc (α := fun _ => P) a y)

@[simp] theorem line_zero (x y : P) (a : Fin n → P) : line x y a 0 = x := by
  simp only [line, Fin.cons_zero]

@[simp] theorem line_last (x y : P) (a : Fin n → P) : line x y a (Fin.last (n+1)) = y := by
  rw [← Fin.succ_last]
  simp only [line, Fin.cons_succ, Fin.snoc_last]

@[simp] theorem line_mid (x y : P) (a : Fin n → P) (i : Fin n) :
    line x y a i.castSucc.succ = a i := by
  simp only [line, Fin.cons_succ, Fin.snoc_castSucc]

theorem line_prefix (x y : P) (a : Fin (n+1) → P) (j : Fin (n+2)) :
    line x y a j.castSucc =
      line x (a (Fin.last n)) (fun i : Fin n => a i.castSucc) j := by
  induction j using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Fin.castSucc_succ, line_mid]
    induction i using Fin.lastCases with
    | last => rw [Fin.succ_last, line_last]
    | cast j => rw [line_mid]

def total (C : Child n) (L : Link n) (x y : P) (a : Fin n → P) : ℝ :=
  (∑ i, L i (a i)) +
    ∑ i, C i (line x y a i.castSucc) (line x y a i.succ)

theorem total_one (C : Child 0) (L : Link 0) (x y : P) (a : Fin 0 → P) :
    total C L x y a = C 0 x y := by
  unfold total
  have hL : (∑ i, L i (a i)) = 0 := by simp
  rw [hL, zero_add, Fin.sum_univ_one]
  have h : (0 : Fin 1).succ = Fin.last 1 := rfl
  rw [Fin.castSucc_zero, line_zero, h, line_last]

theorem total_step (C : Child (n+1)) (L : Link (n+1)) (x y : P) (a : Fin (n+1) → P) :
    total C L x y a =
      total (n := n) (fun i => C i.castSucc) (fun i => L i.castSucc) x (a (Fin.last n))
        (fun i => a i.castSucc) +
      L (Fin.last n) (a (Fin.last n)) + C (Fin.last (n+1)) (a (Fin.last n)) y := by
  unfold total
  rw [Fin.sum_univ_castSucc (n := n), Fin.sum_univ_castSucc (n := n+1)]
  have h : (Fin.last (n+1)).castSucc = (Fin.last n).castSucc.succ := by
    rw [Fin.succ_castSucc, Fin.succ_last]
  rw [h, line_mid, Fin.succ_last, line_last]
  simp only [Fin.succ_castSucc, line_prefix]
  ring

theorem value_step (C : Child (n+1)) (L : Link (n+1)) (x y : P) :
    value C L x y = best fun z =>
      value (n := n) (fun i => C i.castSucc) (fun i => L i.castSucc) x z +
      L (Fin.last n) z + C (Fin.last (n+1)) z y := by
  rw [value, scan, get_tabulate]
  rfl

theorem value_le (C : Child n) (L : Link n) (x y : P) (a : Fin n → P) :
    value C L x y ≤ total C L x y a := by
  induction n generalizing y with
  | zero => simp only [value, scan, get_tabulate, total_one, le_refl]
  | succ n ih =>
    rw [value_step, total_step]
    apply le_trans (best_le _ (a (Fin.last n)))
    exact add_le_add (add_le_add (ih _ _ _ _) le_rfl) le_rfl

theorem attained (C : Child n) (L : Link n) (x y : P) :
    ∃ a : Fin n → P, total C L x y a = value C L x y := by
  induction n generalizing y with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp only [total_one, value, scan, get_tabulate]
  | succ n ih =>
    rw [value_step]
    obtain ⟨z, hz⟩ := best_eq (fun z =>
      value (n := n) (fun i => C i.castSucc) (fun i => L i.castSucc) x z +
      L (Fin.last n) z + C (Fin.last (n+1)) z y)
    obtain ⟨a, ha⟩ := ih (fun i => C i.castSucc) (fun i => L i.castSucc) z
    refine ⟨Fin.snoc (α := fun _ => P) a z, ?_⟩
    rw [total_step]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, ha]
    exact hz

theorem scan_spec (C : Child n) (L : Link n) (x y : P) :
    IsLeast (Set.range (total C L x y)) (value C L x y) := by
  refine ⟨attained C L x y, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact value_le C L x y a

end
end AIMath.TSP.PathMinimum

#print axioms AIMath.TSP.PathMinimum.four
#print axioms AIMath.TSP.PathMinimum.scan_spec
