import Assembly

/-!
Optimal substructure and recovery of the root minimizer. Every table entry
strictly below the finite sentinel is realized for *any* bounded assignment
of its external IDs with the specified parity mask. For a mixed graph the
root optimum is strictly below that sentinel by the frozen construction.
-/
namespace AIMath.TSP.Bellman
open scoped BigOperators
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
variable (src dst : E → V) (r : V) (w : E → ℝ)

theorem realize (loopless : ∀ e, src e ≠ dst e) (tight : ∀ v, Tight src dst {v})
    (hw : ∀ e, 0 ≤ w e) {S : Finset V} (hs : RootedCritical src dst r S)
    (old : E → ℕ) (hOld : ∀ e, old e ≤ 2) (even : boundaryDegree src dst old S % 2 = 0)
    (lt : table src dst r w S (state src dst S old) < cap w) :
    ∃ z, Fills src dst r S old z w (table src dst r w S (state src dst S old)) := by
  induction S using Finset.strongInductionOn generalizing old with
  | _ S ih =>
    by_cases size : 2 ≤ S.card
    · have eq : table src dst r w S (state src dst S old) =
          optimize (cap w) (Admissible src dst r S (state src dst S old))
            (score src dst r w (table src dst r w) S) := by
        rw [recurrence, row, if_pos size]
      obtain ⟨y, hy, ⟨same, conn, _, childParity⟩, cost⟩ :=
        optimize_witness (eq ▸ lt : optimize (cap w)
          (Admissible src dst r S (state src dst S old))
          (score src dst r w (table src dst r w) S) < cap w)
      have price := cost.trans eq.symm
      rw [← price]
      refine glue src dst r loopless tight hs size old y hOld hy same conn w (table src dst r w) ?_
      intro C hc
      have child := (mem_childSet src dst r).mp hc
      refine ih C child.2.1 child.1 y hy (childParity C hc) ?_
      apply lt_of_le_of_lt _ (price.trans_lt lt)
      unfold score
      exact le_add_of_nonneg_of_le (charge_nonneg hw _ _) (Finset.single_le_sum
        (f := fun D => table src dst r w D (state src dst D y))
        (fun D _ => table_nonneg src dst r w hw D _) hc)
    · have pos := Finset.card_pos.mpr (tight_nonempty src dst hs.2.1)
      have card : S.card = 1 := by omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp card
      refine ⟨old, (fun _ _ => rfl), ⟨hOld, ?_, ?_⟩, ?_⟩
      · intro u hu
        rw [Finset.mem_singleton.mp hu, ← singleton_boundary_degree src dst old loopless v]
        exact even
      · intro T sub _ hT
        have := Finset.card_le_card sub
        rw [Finset.card_singleton] at this
        omega
      · have empty : inner src dst {v} = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          rw [mem_inner, Finset.mem_singleton, Finset.mem_singleton] at he
          exact loopless e (he.1.trans he.2.symm)
        rw [recurrence, row, if_neg size, empty]
        simp [charge]

/-- A single feasible assignment makes the sentinel irrelevant at the root.
    This theorem does not use the mixed-quotient restriction. -/
theorem recover (loopless : ∀ e, src e ≠ dst e) (tight : ∀ v, Tight src dst {v})
    (hw : ∀ e, 0 ≤ w e) (possible : ∃ z, DPFeasible src dst r z) :
    ∃ m, DPFeasible src dst r m ∧ multiplicityCost w m = output src dst r w := by
  obtain ⟨initial, valid⟩ := possible
  have lt : output src dst r w < cap w :=
    ((table_lower src dst r w).sound src dst r loopless tight _ valid).trans_lt
      (cost_below_cap hw valid.bound)
  unfold output at lt
  obtain ⟨old, hb, ⟨rootDeg, rootBound⟩, eq⟩ := optimize_witness lt
  have top := rootedCritical_top src dst r (tight r)
  have even : boundaryDegree src dst old (exterior {r}) % 2 = 0 := by
    unfold boundaryDegree at rootDeg ⊢
    rw [cutEdges_exterior, rootDeg]
  have finite : table src dst r w (exterior {r})
      (state src dst (exterior {r}) old) < cap w := by
    exact lt_of_le_of_lt (le_add_of_nonneg_left (charge_nonneg hw old _)) (eq.trans_lt lt)
  obtain ⟨m, outside, region, price⟩ := realize src dst r w loopless tight hw top old hb even finite
  have rootEq (e : E) (he : e ∈ cutEdges src dst {r}) : m e = old e := by
    apply outside e
    apply not_inner_of_cut
    rwa [cutEdges_exterior]
  have rootDegree : boundaryDegree src dst m {r} = 2 := by
    rw [← rootDeg]
    exact Finset.sum_congr rfl rootEq
  refine ⟨m, ⟨region.bounded, rootDegree, ?_, ?_, ?_⟩, ?_⟩
  · intro e he
    rw [rootEq e he]
    exact rootBound e he
  · intro S hs size
    exact region.connected S (rootedCritical_subset_top src dst r hs) hs size
  · intro v
    by_cases hv : v = r
    · subst v
      rw [← singleton_boundary_degree src dst m loopless, rootDegree]
    · exact region.even v (by simpa using hv)
  · rw [root_charge src dst r loopless, price]
    refine Eq.trans ?_ eq
    unfold rootScore
    exact congrArg (· + _) (Finset.sum_congr rfl (fun e he => by rw [rootEq e he]))

/-- The finite table actually attains the minimum over the graph-defined
    feasible domain, at arbitrary finite depth. -/
theorem exact_minimum (loopless : ∀ e, src e ≠ dst e) (tight : ∀ v, Tight src dst {v})
    (hw : ∀ e, 0 ≤ w e) (possible : ∃ z, DPFeasible src dst r z) :
    ∃ m, DPFeasible src dst r m ∧ multiplicityCost w m = output src dst r w ∧
      ∀ n, DPFeasible src dst r n → multiplicityCost w m ≤ multiplicityCost w n := by
  obtain ⟨m, valid, price⟩ := recover src dst r w loopless tight hw possible
  refine ⟨m, valid, price, ?_⟩
  rw [price]
  exact (table_lower src dst r w).sound src dst r loopless tight

theorem mixed_possible (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r) :
    ∃ z, DPFeasible src dst r z := by
  obtain ⟨_, ⟨⟨dist, support⟩⟩⟩ :=
    mixed_supported_spanning_even src dst r loopless regular minCut mixed
  by_contra hn
  have zero : ∀ h, dist.law.weight h = 0 := by
    intro h
    apply le_antisymm _ (dist.law.nonneg h)
    by_contra! positive
    exact hn ⟨dist.mult h, support h positive⟩
  have bad := dist.law.normalized
  simp [zero] at bad

/-- End-to-end mathematical specification. No optimum, DP feasibility,
    local table, or attainment assumption is needed at this endpoint. -/
theorem mixed_bellman_four_thirds [Nontrivial V]
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r)
    (cost : V → V → ℝ) (symmetric : ∀ u v, cost u v = cost v u)
    (triangle : ∀ u v z, cost u z ≤ cost u v + cost v z)
    (nonnegative : ∀ u v, 0 ≤ cost u v) :
    let edgeCost := fun e => cost (src e) (dst e)
    ∃ m, DPFeasible src dst r m ∧ multiplicityCost edgeCost m = output src dst r edgeCost ∧
      (∀ m', DPFeasible src dst r m' → multiplicityCost edgeCost m ≤ multiplicityCost edgeCost m') ∧
      ∃ tail : List V, (r :: tail).Nodup ∧ (∀ v, v ∈ r :: tail) ∧
        TSPCostBridge.routeCost cost r tail r ≤ output src dst r edgeCost ∧
        output src dst r edgeCost ≤ (4 / 3 : ℝ) *
          hkObjective (Sym2.lift ⟨cost, symmetric⟩)
            (TSPCostBridge.halfCopySolution (edgePair src dst)) := by
  let tight := fun v => singleton_tight_of_degree_four src dst loopless v (regular v)
  let edgeCost := fun e => cost (src e) (dst e)
  obtain ⟨m, valid, price, minimum⟩ := exact_minimum src dst r edgeCost loopless tight
    (fun _ => nonnegative _ _) (mixed_possible src dst r loopless regular minCut mixed)
  refine ⟨m, valid, price, minimum, ?_⟩
  obtain ⟨tail, nodup, visits, short⟩ := valid.metric_shortcut src dst r tight cost symmetric triangle
  refine ⟨tail, nodup, visits, short.trans_eq price, ?_⟩
  exact price.symm.trans_le (mixed_minimum_cost_le_four_thirds_halfCopy src dst r loopless
    regular minCut mixed cost symmetric nonnegative m valid minimum)

end AIMath.TSP.Bellman
#print axioms AIMath.TSP.Bellman.realize
#print axioms AIMath.TSP.Bellman.recover
#print axioms AIMath.TSP.Bellman.exact_minimum
#print axioms AIMath.TSP.Bellman.mixed_bellman_four_thirds
