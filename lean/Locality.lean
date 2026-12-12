import Realization

/-!
Reduction of the finite reference Bellman minimizations to local data.
Only the four boundary bits and the multiplicities on the owned IDs matter.
The K5 and root enumerations have respectively 729 and 6 raw possibilities.
-/
namespace AIMath.TSP.Bellman
open scoped BigOperators
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
variable (src dst : E → V) (r : V)
noncomputable section

omit [Fintype V] [DecidableEq E] in
theorem state_eq_of_parity {S : Finset V} {a b : E → ℕ}
    (h : ∀ e ∈ cutEdges src dst S, a e % 2 = b e % 2) :
    state src dst S a = state src dst S b := by
  ext e
  by_cases he : e ∈ cutEdges src dst S
  · simp [state, he, h e he]
  · simp [state, he]

omit [Fintype V] [DecidableEq E] in
theorem eight_codes {S : Finset V} (ports : Fin 4 ≃ ↥(cutEdges src dst S)) (m : E → ℕ) :
    boundaryDegree src dst m S % 2 = 0 ↔
      maskCode (graphMask src dst ports m) ∈ ({0, 3, 5, 6, 9, 10, 12, 15} : Finset ℕ) := by
  rw [← evenMask_iff_code, graphMask, evenMask_maskOf_iff,
    boundaryDegree_eq_port_sum src dst m ports, Finset.sum_nat_mod]
  rfl

omit [DecidableEq E] in
/-- Equality of all local masks and of the objective for a fixed candidate. -/
theorem locality (tight : ∀ v, Tight src dst {v}) {S : Finset V}
    (hs : RootedCritical src dst r S) (size : 2 ≤ S.card) {A : Finset E}
    {m n : E → ℕ} (hm : Admissible src dst r S A m)
    (same : state src dst S n = state src dst S m)
    (uses : ∀ e ∈ ownedEdges src dst r S, n e = m e) (w : E → ℝ) (F : Table V E) :
    Admissible src dst r S A n ∧ score src dst r w F S n = score src dst r w F S m := by
  have par (C : Finset V) (hc : C ∈ childSet src dst r S) (e : E)
      (he : e ∈ cutEdges src dst C) : n e % 2 = m e % 2 := by
    rcases child_cut_from_parent_or_interchild src dst r tight hs size
        ⟨C, (mem_childSet src dst r).mp hc⟩ he with parent | own
    · exact parity_of_state_eq src dst same parent
    · rw [uses e ((mem_ownedEdges src dst r).mpr own)]
  refine ⟨⟨same.trans hm.1, quotientConnected_congr src dst r
    (fun e he => uses e ((mem_ownedEdges src dst r).mpr he)) hm.2.1, ?_, ?_⟩, ?_⟩
  · exact (boundary_parity_congr src dst (fun _ he =>
      parity_of_state_eq src dst same he)).trans hm.2.2.1
  · intro C hc
    exact (boundary_parity_congr src dst (par C hc)).trans (hm.2.2.2 C hc)
  · unfold score
    apply congrArg₂ (· + ·)
    · exact Finset.sum_congr rfl (fun e he => by rw [uses e he])
    · exact Finset.sum_congr rfl (fun C hc => by rw [state_eq_of_parity src dst (par C hc)])

abbrev LocalChoice (S : Finset V) := ↥(ownedEdges src dst r S) → Fin 3

def extendLocal (S : Finset V) (A : Finset E) (a : LocalChoice src dst r S) (e : E) : ℕ :=
  if h : e ∈ ownedEdges src dst r S then (a ⟨e, h⟩).val else if e ∈ A then 1 else 0

def localScores (S : Finset V) (A : Finset E) (w : E → ℝ) (F : Table V E) : Finset ℝ := by
  classical
  let run := extendLocal src dst r S A
  let ok := fun a => Admissible src dst r S A (run a)
  exact insert (cap w) ((Finset.univ.filter ok).image (fun a => score src dst r w F S (run a)))

theorem scores_local (tight : ∀ v, Tight src dst {v}) {S : Finset V}
    (hs : RootedCritical src dst r S) (size : 2 ≤ S.card)
    (A : Finset E) (w : E → ℝ) (F : Table V E) :
    scores (cap w) (Admissible src dst r S A) (score src dst r w F S) =
      localScores src dst r S A w F := by
  classical
  ext z
  simp only [mem_scores, localScores, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨m, ⟨bound, hm⟩, rfl⟩
    let a : LocalChoice src dst r S := fun e => ⟨m e.val, Nat.lt_succ_of_le (bound _)⟩
    let n := extendLocal src dst r S A a
    have same : state src dst S n = state src dst S m := by
      apply state_eq_of_parity
      intro e he
      have hn : e ∉ ownedEdges src dst r S := fun own =>
        interchild_not_boundary src dst r ((mem_ownedEdges src dst r).mp own) he
      have bits : e ∈ A ↔ m e % 2 = 1 := by rw [← hm.1]; simp [state, he]
      simp only [n, extendLocal, dif_neg hn, bits]
      split <;> omega
    have uses (e) (he : e ∈ ownedEdges src dst r S) : n e = m e := by
      simp only [n, extendLocal, dif_pos he, a]
    exact ⟨a, locality src dst r tight hs size hm same uses w F⟩
  · rintro ⟨a, ok, eq⟩
    refine ⟨extendLocal src dst r S A a, ⟨?_, ok⟩, eq⟩
    intro e
    unfold extendLocal
    split_ifs
    · exact Nat.le_of_lt_succ (a _).isLt
    all_goals decide

theorem k5_raw_count {S : Finset V} (q : K5Quotient src dst r S) :
    Fintype.card (LocalChoice src dst r S) = 729 := by
  let eqv : Fin 6 ≃ ↥(ownedEdges src dst r S) :=
    (TSPK5.checkerGraphEdges q).trans (Equiv.subtypeEquivRight
      (fun _ => (mem_ownedEdges src dst r).symm))
  unfold LocalChoice
  rw [Fintype.card_fun, ← Fintype.card_congr eqv, Fintype.card_fin, Fintype.card_fin]
  decide

def select (A : Finset E) (e : E) : ℕ := if e ∈ A then 1 else 0

omit [Fintype V] [DecidableEq E] in
theorem root_count (tight : Tight src dst {r}) :
    ((cutEdges src dst {r}).powersetCard 2).card = 6 := by
  rw [Finset.card_powersetCard, show (cutEdges src dst {r}).card = 4 from tight]
  decide

theorem root_scores_local (w : E → ℝ) (F : Table V E) :
    scores (cap w) (RootOK src dst r) (rootScore src dst r w F) =
      insert (cap w) (((cutEdges src dst {r}).powersetCard 2).image
        (fun A => rootScore src dst r w F (select A))) := by
  classical
  ext z
  simp only [mem_scores, Finset.mem_insert, Finset.mem_image, Finset.mem_powersetCard]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨m, ⟨_, degree, bound⟩, rfl⟩
    let A := (cutEdges src dst {r}).filter (fun e => m e = 1)
    have same (e) (he : e ∈ cutEdges src dst {r}) : select A e = m e := by
      have := bound e he
      simp only [select, A, Finset.mem_filter, he, true_and]
      split <;> omega
    refine ⟨A, ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · rw [← degree]
      unfold A boundaryDegree
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl (fun e he => by have := bound e he; split_ifs <;> omega)
    · unfold rootScore
      apply congrArg₂ (· + ·)
      · exact Finset.sum_congr rfl (fun e he => by rw [same e he])
      · apply congrArg
        apply state_eq_of_parity
        rw [cutEdges_exterior]
        intro e he
        rw [same e he]
  · rintro ⟨A, ⟨sub, card⟩, rfl⟩
    refine ⟨select A, ⟨?_, ?_, ?_⟩, rfl⟩
    · intro e
      unfold select
      split <;> decide
    · unfold boundaryDegree select
      rw [← Finset.card_filter]
      have h : (cutEdges src dst {r}).filter (fun e => e ∈ A) = A := by
        ext e
        exact Finset.mem_filter.trans ⟨And.right, fun he => ⟨sub he, he⟩⟩
      rw [h, card]
    · intro e _
      unfold select
      split <;> decide

end
end AIMath.TSP.Bellman
#print axioms AIMath.TSP.Bellman.eight_codes
#print axioms AIMath.TSP.Bellman.scores_local
#print axioms AIMath.TSP.Bellman.k5_raw_count
#print axioms AIMath.TSP.Bellman.root_count
#print axioms AIMath.TSP.Bellman.root_scores_local
