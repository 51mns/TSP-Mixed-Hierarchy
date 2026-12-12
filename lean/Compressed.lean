import CycleScan

/-!
A characterization of the answer using only the compressed equations.
For each non-leaf a solver may exhibit any valid K5 chart, or any doubled
path order and track labelling. Even entries are constrained; unused entries
may be filled with zero. No cost optimum or probability law is an input.
-/
namespace AIMath.TSP.Bellman
open scoped BigOperators
open PathMinimum
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
noncomputable section

def least (T : Finset ℝ) : ℝ := if h : T.Nonempty then T.min' h else 0

omit [DecidableEq E] in
theorem least_scores (b : ℝ) (ok : (E → ℕ) → Prop) (f : (E → ℕ) → ℝ) :
    least (scores b ok f) = optimize b ok f := by
  have nonempty : (scores b ok f).Nonempty := ⟨b, mem_scores.mpr (Or.inl rfl)⟩
  rw [least, dif_pos nonempty]
  rfl

omit [DecidableEq E] in
theorem optimize_congr (b : ℝ) (ok : (E → ℕ) → Prop) (f g : (E → ℕ) → ℝ)
    (agree : ∀ m, ok m → f m = g m) : optimize b ok f = optimize b ok g := by
  rw [← least_scores, ← least_scores]
  apply congrArg least
  ext z
  simp only [mem_scores]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨m, valid, eq⟩
    exact ⟨m, valid, (agree m valid.2).symm.trans eq⟩
  · rintro ⟨m, valid, eq⟩
    exact ⟨m, valid, (agree m valid.2).trans eq⟩

variable (src dst : E → V) (r : V) (w : E → ℝ)

def six (F : Table V E) : ℝ :=
  least (insert (cap w) (((cutEdges src dst {r}).powersetCard 2).image
    (fun A => rootScore src dst r w F (select A))))

theorem six_eq (F : Table V E) :
    six src dst r w F = optimize (cap w) (RootOK src dst r) (rootScore src dst r w F) := by
  rw [six, ← root_scores_local, least_scores]

/-- Every equation can be checked without enumerating the joint distribution
    or assignments to the global edge set. -/
structure Compressed (F : Table V E) (z : ℝ) : Prop where
  nonnegative : ∀ S A, 0 ≤ F S A
  leaf : ∀ S, RootedCritical src dst r S → S.card < 2 → ∀ m : E → ℕ,
    boundaryDegree src dst m S % 2 = 0 → F S (state src dst S m) = 0
  step : ∀ S, RootedCritical src dst r S → 2 ≤ S.card →
    (Nonempty (K5Quotient src dst r S) ∧
      ∀ m : E → ℕ, boundaryDegree src dst m S % 2 = 0 →
        F S (state src dst S m) =
          least (localScores src dst r S (state src dst S m) w F)) ∨
    (∃ (n : ℕ) (q : DoubledCycleQuotient src dst r S ((n+1)+1))
        (labels : (j : Fin (n+2)) → Fin 2 ≃ ↥(q.pathLink j)),
      ∀ m : E → ℕ, boundaryDegree src dst m S % 2 = 0 →
        F S (state src dst S m) =
          min (cap w) (value (q.childPrices labels w F) (q.linkPrices labels w)
            (q.pairState labels m 0) (q.pairState labels m (Fin.last (n+1)))))
  root : z = six src dst r w F

variable {F : Table V E} {z : ℝ}

omit [DecidableEq E] in
theorem cycle_labels {S : Finset V} {k : ℕ}
    (q : DoubledCycleQuotient src dst r S (k+1)) :
    Nonempty ((j : Fin (k+1)) → Fin 2 ≃ ↥(q.pathLink j)) := by
  exact ⟨fun j => Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, q.pathLink_card])⟩

theorem table_compressed (tight : ∀ v, Tight src dst {v}) (hw : ∀ e, 0 ≤ w e)
    (mixed : MixedCriticalQuotients src dst r) :
    Compressed src dst r w (table src dst r w) (output src dst r w) := by
  refine ⟨table_nonneg src dst r w hw, ?_, ?_, (six_eq src dst r w _).symm⟩
  · intro S _ small m _
    rw [recurrence, row, if_neg (not_le.mpr small)]
  · intro S hs size
    rcases mixed S hs size with ⟨k, ⟨q⟩⟩ | kfive
    · cases k with
      | zero => have h := q.length; omega
      | succ n =>
        obtain ⟨labels⟩ := cycle_labels src dst r q
        exact Or.inr ⟨n, q, labels, q.bellman_by_scan labels hs.2.1 size hw⟩
    · refine Or.inl ⟨kfive, ?_⟩
      intro m _
      rw [← scores_local src dst r tight hs size, least_scores]
      exact (congrFun (recurrence src dst r w S) _).trans (by rw [row, if_pos size])

theorem Compressed.mixed (spec : Compressed src dst r w F z) : MixedCriticalQuotients src dst r := by
  intro S hs size
  rcases spec.step S hs size with ⟨kfive, _⟩ | ⟨n, q, _, _⟩
  · exact Or.inr kfive
  · exact Or.inl ⟨n+1, ⟨q⟩⟩

theorem Compressed.local_eq (spec : Compressed src dst r w F z) (tight : ∀ v, Tight src dst {v})
    (hw : ∀ e, 0 ≤ w e) {S : Finset V} (hs : RootedCritical src dst r S)
    (size : 2 ≤ S.card) (m : E → ℕ) (even : boundaryDegree src dst m S % 2 = 0) :
    F S (state src dst S m) =
      optimize (cap w) (Admissible src dst r S (state src dst S m)) (score src dst r w F S) := by
  rcases spec.step S hs size with ⟨_, kfive⟩ | ⟨n, q, labels, eq⟩
  · rw [kfive m even, ← scores_local src dst r tight hs size, least_scores]
  · exact (eq m even).trans (q.scan_eq_optimize labels hs.2.1 hw spec.nonnegative m even).symm

/-- Independence of the chosen port order. Only even child masks are read. -/
theorem Compressed.agrees (spec : Compressed src dst r w F z) (tight : ∀ v, Tight src dst {v})
    (hw : ∀ e, 0 ≤ w e) {S : Finset V} (hs : RootedCritical src dst r S)
    (m : E → ℕ) (even : boundaryDegree src dst m S % 2 = 0) :
    F S (state src dst S m) = table src dst r w S (state src dst S m) := by
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    rw [recurrence, row]
    split
    · rename_i size
      rw [spec.local_eq src dst r w tight hw hs size m even]
      apply optimize_congr
      intro a ok
      unfold score
      apply congrArg (_ + ·)
      apply Finset.sum_congr rfl
      intro C hc
      have h := (mem_childSet src dst r).mp hc
      exact ih C h.2.1 h.1 a (ok.2.2.2 C hc)
    · exact spec.leaf S hs (by omega) m even

theorem Compressed.output_eq (spec : Compressed src dst r w F z) (tight : ∀ v, Tight src dst {v})
    (hw : ∀ e, 0 ≤ w e) : z = output src dst r w := by
  rw [spec.root, six_eq, output]
  apply optimize_congr
  intro m hm
  have eq : boundaryDegree src dst m (exterior {r}) % 2 = 0 := by
    unfold boundaryDegree
    rw [cutEdges_exterior]
    change boundaryDegree src dst m {r} % 2 = 0
    rw [hm.1]
  unfold rootScore
  rw [spec.agrees src dst r w tight hw (rootedCritical_top src dst r (tight r)) m eq]

/-- A compressed solution exists on every mixed input. Every solution of
    the local equations returns the same attainable optimum and a short tour. -/
theorem compressed_four_thirds [Nontrivial V]
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r)
    (cost : V → V → ℝ) (symmetric : ∀ u v, cost u v = cost v u)
    (triangle : ∀ u v t, cost u t ≤ cost u v + cost v t)
    (nn : ∀ u v, 0 ≤ cost u v) :
    let W := fun e => cost (src e) (dst e)
    (∃ G b, Compressed src dst r W G b) ∧
    ∀ G b, Compressed src dst r W G b →
      (∃ m, DPFeasible src dst r m ∧ multiplicityCost W m = b ∧
        ∀ other, DPFeasible src dst r other → b ≤ multiplicityCost W other) ∧
      (∃ tail : List V, (r :: tail).Nodup ∧ (∀ v, v ∈ r :: tail) ∧
        TSPCostBridge.routeCost cost r tail r ≤ b) ∧
      b ≤ (4 / 3 : ℝ) * hkObjective (Sym2.lift ⟨cost, symmetric⟩)
        (TSPCostBridge.halfCopySolution (edgePair src dst)) := by
  let W := fun e => cost (src e) (dst e)
  have tight := fun v => singleton_tight_of_degree_four src dst loopless v (regular v)
  have hw : ∀ e, 0 ≤ W e := fun _ => nn _ _
  refine ⟨⟨_, _, table_compressed src dst r W tight hw mixed⟩, ?_⟩
  intro G b spec
  rw [spec.output_eq src dst r W tight hw]
  obtain ⟨m, ok, eq, minimum, tail, nodup, visits, short, ub⟩ :=
    mixed_bellman_four_thirds src dst r loopless regular minCut mixed cost symmetric triangle nn
  exact ⟨⟨m, ok, eq, fun other valid => eq.symm.trans_le (minimum other valid)⟩,
    ⟨tail, nodup, visits, short⟩, ub⟩

end
end AIMath.TSP.Bellman

#print axioms AIMath.TSP.Bellman.table_compressed
#print axioms AIMath.TSP.Bellman.Compressed.agrees
#print axioms AIMath.TSP.Bellman.Compressed.output_eq
#print axioms AIMath.TSP.Bellman.compressed_four_thirds
