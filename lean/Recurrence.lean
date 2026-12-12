import Bellman

/-!
Finite Bellman recurrence over the *actual* critical family. This is a mathematical
reference specification, using full functions on E to index the finite local
choices. The objective and admissibility inspect only owned IDs and boundary
parities. Empty local domains are given a sentinel larger than all possible
feasible costs. The solver replaces local enumeration by the four-state path
recurrence on cycles.
-/
namespace AIMath.TSP.Bellman
open scoped BigOperators

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

noncomputable section

/-- An alternative representation of the finite domain 0,1,2 on labelled IDs. -/
def assignments (E : Type) [Fintype E] : Finset (E → ℕ) := by
  classical
  exact Finset.univ.image (fun a : E → Fin 3 => fun e => (a e).val)

omit [DecidableEq E] in
theorem mem_assignments {m : E → ℕ} :
    m ∈ assignments E ↔ ∀ e, m e ≤ 2 := by
  classical
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    exact fun e => Nat.le_of_lt_succ (a e).isLt
  · intro h
    exact Finset.mem_image.mpr ⟨fun e => ⟨m e, Nat.lt_succ_of_le (h e)⟩, Finset.mem_univ _, rfl⟩

def choices (P : (E → ℕ) → Prop) : Finset (E → ℕ) := by
  classical
  exact (assignments E).filter P

omit [DecidableEq E] in
theorem mem_choices {P : (E → ℕ) → Prop} {m : E → ℕ} :
    m ∈ choices P ↔ (∀ e, m e ≤ 2) ∧ P m := by
  classical
  simp [choices, mem_assignments]

def scores (limit : ℝ) (P : (E → ℕ) → Prop) (f : (E → ℕ) → ℝ) : Finset ℝ := by
  classical
  exact insert limit ((choices P).image f)

omit [DecidableEq E] in
theorem mem_scores {limit a : ℝ} {P : (E → ℕ) → Prop} {f : (E → ℕ) → ℝ} :
    a ∈ scores limit P f ↔ a = limit ∨ ∃ m, ((∀ e, m e ≤ 2) ∧ P m) ∧ f m = a := by
  classical
  simp only [scores, Finset.mem_insert, Finset.mem_image, mem_choices]

def optimize (limit : ℝ) (P : (E → ℕ) → Prop) (f : (E → ℕ) → ℝ) : ℝ :=
  (scores limit P f).min' ⟨limit, mem_scores.mpr (Or.inl rfl)⟩

omit [DecidableEq E] in
theorem optimize_le (limit : ℝ) {P : (E → ℕ) → Prop} (f : (E → ℕ) → ℝ)
    {m : E → ℕ} (hm : ∀ e, m e ≤ 2) (hp : P m) :
    optimize limit P f ≤ f m :=
  Finset.min'_le _ _ (mem_scores.mpr (Or.inr ⟨m, ⟨hm, hp⟩, rfl⟩))

omit [DecidableEq E] in
theorem optimize_witness {limit : ℝ} {P : (E → ℕ) → Prop} {f : (E → ℕ) → ℝ}
    (hlt : optimize limit P f < limit) :
    ∃ m, (∀ e, m e ≤ 2) ∧ P m ∧ f m = optimize limit P f := by
  have hm : optimize limit P f ∈ scores limit P f := Finset.min'_mem _ _
  obtain ⟨m, ⟨bound, ok⟩, eq⟩ := (mem_scores.mp hm).resolve_left (ne_of_lt hlt)
  exact ⟨m, bound, ok, eq⟩

omit [DecidableEq E] in
theorem optimize_nonneg {limit : ℝ} {P : (E → ℕ) → Prop} {f : (E → ℕ) → ℝ}
    (hl : 0 ≤ limit) (hf : ∀ m, 0 ≤ f m) : 0 ≤ optimize limit P f := by
  have hm : optimize limit P f ∈ scores limit P f := Finset.min'_mem _ _
  rcases mem_scores.mp hm with eq | ⟨m, _, eq⟩
  · exact eq.symm ▸ hl
  · rw [← eq]
    exact hf m

omit [DecidableEq E] [Fintype E] in
theorem charge_nonneg {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (m : E → ℕ) (A : Finset E) :
    0 ≤ charge w m A :=
  Finset.sum_nonneg (fun e _ => mul_nonneg (hw e) (Nat.cast_nonneg _))

def cap (w : E → ℝ) := 2 * ∑ e, w e + 1

omit [DecidableEq E] in
theorem cap_nonneg {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) : 0 ≤ cap w := by
  have : 0 ≤ ∑ e, w e := Finset.sum_nonneg (fun e _ => hw e)
  unfold cap
  linarith

omit [DecidableEq E] in
theorem cost_below_cap {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {m : E → ℕ}
    (hm : ∀ e, m e ≤ 2) : multiplicityCost w m < cap w := by
  have bound : multiplicityCost w m ≤ (∑ e, w e) * 2 := by
    unfold multiplicityCost
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left
      (show (m e : ℝ) ≤ 2 by exact_mod_cast hm e) (hw e))
  unfold cap
  linarith

variable (src dst : E → V) (r : V) (w : E → ℝ)

def Admissible (S : Finset V) (A : Finset E) (m : E → ℕ) : Prop :=
  state src dst S m = A ∧ QuotientConnected src dst r m S ∧
    boundaryDegree src dst m S % 2 = 0 ∧
      ∀ C ∈ childSet src dst r S, boundaryDegree src dst m C % 2 = 0

def score (F : Table V E) (S : Finset V) (m : E → ℕ) : ℝ :=
  charge w m (ownedEdges src dst r S) +
    ∑ C ∈ childSet src dst r S, F C (state src dst C m)

def row (F : Table V E) (S : Finset V) : Finset E → ℝ :=
  if 2 ≤ S.card then fun A =>
    optimize (cap w) (Admissible src dst r S A) (score src dst r w F S)
  else fun _ => 0

omit [DecidableEq E] in
theorem row_congr {S : Finset V} {F G : Table V E}
    (h : ∀ C ∈ childSet src dst r S, F C = G C) :
    row src dst r w F S = row src dst r w G S := by
  have eq : score src dst r w F S = score src dst r w G S := by
    funext m
    unfold score
    exact congrArg (_ + ·) (Finset.sum_congr rfl (fun C hc => congrFun (h C hc) _))
  simp only [row, eq]

/-- Fuel bounds the number of successive proper inclusions. -/
def rounds : ℕ → Table V E
  | 0 => fun _ _ => 0
  | k + 1 => row src dst r w (rounds k)

omit [DecidableEq E] in
theorem stable (a b : ℕ) {S : Finset V} (ha : S.card ≤ a) (hb : S.card ≤ b) :
    rounds src dst r w a S = rounds src dst r w b S := by
  induction a generalizing S b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => simp [rounds, row, show ¬2 ≤ S.card by omega]
  | succ a ih =>
    cases b with
    | zero => simp [rounds, row, show ¬2 ≤ S.card by omega]
    | succ b =>
      simp only [rounds]
      apply row_congr
      intro C hc
      have hlt := Finset.card_lt_card ((mem_childSet src dst r).mp hc).2.1
      exact ih b (by omega) (by omega)

def table : Table V E := fun S => rounds src dst r w S.card S

omit [DecidableEq E] in
theorem recurrence (S : Finset V) :
    table src dst r w S = row src dst r w (table src dst r w) S := by
  change rounds src dst r w S.card S = _
  rw [stable src dst r w S.card (S.card + 1) le_rfl (Nat.le_succ _), rounds]
  apply row_congr
  intro C hc
  exact stable src dst r w S.card C.card
    (Finset.card_le_card ((mem_childSet src dst r).mp hc).2.1.1) le_rfl

omit [DecidableEq E] in
theorem table_nonneg (hw : ∀ e, 0 ≤ w e) (S : Finset V) (A : Finset E) :
    0 ≤ table src dst r w S A := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    rw [recurrence, row]
    split
    · refine optimize_nonneg (cap_nonneg hw) ?_
      intro m
      exact add_nonneg (charge_nonneg hw m _) (Finset.sum_nonneg (fun C hc =>
        ih C ((mem_childSet src dst r).mp hc).2.1 _))
    · exact le_rfl

def RootOK (m : E → ℕ) : Prop :=
  boundaryDegree src dst m {r} = 2 ∧ (∀ e ∈ cutEdges src dst {r}, m e ≤ 1)

def rootScore (F : Table V E) (m : E → ℕ) : ℝ :=
  charge w m (cutEdges src dst {r}) + F (exterior {r}) (state src dst (exterior {r}) m)

def output : ℝ :=
  optimize (cap w) (RootOK src dst r) (rootScore src dst r w (table src dst r w))

omit [DecidableEq E] in
/-- Every reachable table entry dominates its subtree from below, including
    the root minimization over the six two-edge masks. -/
theorem table_lower : Lower src dst r w (table src dst r w) (output src dst r w) := by
  constructor
  · intro S _ one m _
    rw [recurrence, row, if_neg (by omega)]
  · intro S _ size m hm conn parity children
    rw [recurrence, row, if_pos size]
    exact optimize_le (cap w) _ hm ⟨rfl, conn, parity, children⟩
  · intro m hm degree bound
    exact optimize_le (cap w) _ hm ⟨degree, bound⟩

end
end AIMath.TSP.Bellman

#print axioms AIMath.TSP.Bellman.recurrence
#print axioms AIMath.TSP.Bellman.table_nonneg
#print axioms AIMath.TSP.Bellman.table_lower
