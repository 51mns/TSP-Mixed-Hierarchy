import MixedTheorem

/- Adapted by Codex from the AIMath Project's Apache-2.0 Lean sources
   GlobalDistribution, CriticalDistribution and MixedHierarchy. This file
   retains extra support conditions and derives deterministic cost bounds.
   Research direction and oversight: なしみるく. See ../SOURCE-PROVENANCE.md. -/

namespace AIMath.TSP
open Relation
open scoped BigOperators
open TSPFrontierGluing

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

/-- The finite-domain feasibility contract used by the deterministic minimization.
    Bounds are on labelled original edges, retaining parallel copies. -/
structure DPFeasible (src dst : E → V) (r : V) (m : E → ℕ) : Prop where
  bound : ∀ e, m e ≤ 2
  root_degree : boundaryDegree src dst m {r} = 2
  root_bound : ∀ e ∈ cutEdges src dst {r}, m e ≤ 1
  local_connected : ∀ S, RootedCritical src dst r S → 2 ≤ S.card →
    QuotientConnected src dst r m S
  even : ∀ v, degree src dst m v % 2 = 0

variable (src dst : E → V) (r : V)

/-- Strengthening of the frozen construction: its original proof keeps the
    quotient connectivity and root degree invariant internally, then forgets
    them in `SpanningEvenDistribution`. This adaptation exposes them and adds
    preservation of the distinct root-pair bound. Frozen sources are unchanged. -/
theorem supported_spanning_even_of_node_transfers (singletonsTight : ∀ v, Tight src dst {v})
    (loopless : ∀ e, src e ≠ dst e) (ports : CriticalPorts src dst r)
    (distinguished : Finset V → Fin 3)
    (available : HasNodeTransfer src dst r singletonsTight ports distinguished)
    {N : ℕ} (schedule : GraphSchedule src dst r N) :
    Nonempty {dist : SpanningEvenDistribution src dst
      (Hist RootDistribution.Pair (Multiplicities E) N) //
        ∀ h, 0 < dist.law.weight h → DPFeasible src dst r (dist.mult h)} := by
  classical
  let init := initialGraphFrame src dst r singletonsTight ports
  let stages := graphStages src dst r singletonsTight ports schedule
  let admissible := fun S => GoodMaskLaw (distinguished S)
  let default : Multiplicities E := fun _ => 0
  have hactive : ∀ n, n < N →
      schedule.active (n + 1) = nextFrontier (schedule.active n) (stages n) := by
    intro n hn
    simpa [stages, graphStages, hn, graphNodeStage, nextFrontier] using schedule.active_next n hn
  have hinit : init.Valid (schedule.active 0) admissible := by
    rw [schedule.active_zero]
    exact initialGraphFrame_valid src dst r singletonsTight ports distinguished
  have hparent : ∀ n, n < N → (stages n).parent ∈ schedule.active n := by
    intro n hn
    simpa [stages, graphStages, hn, graphNodeStage] using schedule.parent_active n hn
  have hwitness : ∀ n, n < N → ∀ p : MaskLaw, admissible (stages n).parent p →
      Nonempty (Transfer (stages n) p admissible) := by
    intro n hn p hp
    simp only [stages, graphStages, dif_pos hn] at hp ⊢
    exact nodeStage_witness src dst r singletonsTight ports distinguished available
      (schedule.critical n hn) (schedule.size n hn) hp
  obtain ⟨final, hrun, hvalid⟩ :=
    exists_finite_run init stages admissible default schedule.active N hactive hinit hparent hwitness
  let Good (n : ℕ) (frame : Frame (Hist RootDistribution.Pair (Multiplicities E) n)
      (Finset V) E Mask) (h : Hist RootDistribution.Pair (Multiplicities E) n) : Prop :=
    (hbound : n ≤ N) →
    boundaryDegree src dst (frame.assignment h) {r} = 2 ∧
      (∀ i, i < n → QuotientConnected src dst r (frame.assignment h) (schedule.node i)) ∧
      ∀ C (hC : C ∈ schedule.active n),
        frame.masks h C =
          graphMask src dst (ports C (schedule.frontier_critical n hbound C hC))
            (frame.assignment h)
  have base : ∀ h, 0 < init.law.weight h → Good 0 init h := by
    intro h _ hn
    refine ⟨rootAssignment_boundaryDegree src dst r singletonsTight ports h, ?_, ?_⟩
    · intro i hi
      omega
    · intro C hC
      have hc := schedule.frontier_critical 0 hn C hC
      simp [init, initialGraphFrame, hc]
  have step : ∀ n (frame : Frame (Hist RootDistribution.Pair (Multiplicities E) n)
        (Finset V) E Mask)
      (transfer : Transfer (stages n) (TSPGluing.marginal frame.law.weight
        (fun h => frame.masks h (stages n).parent)) admissible)
      (h : Hist RootDistribution.Pair (Multiplicities E) n) (m : Multiplicities E),
      0 < frame.law.weight h → (stages n).legal (frame.masks h (stages n).parent) m →
      Good n frame h → Good (n + 1) (extend frame (stages n) admissible transfer default) (h, m) := by
    intro n frame transfer h m _ hlegal hbefore hnext
    have hn : n < N := by omega
    have hS := schedule.critical n hn
    have hsize := schedule.size n hn
    have prior := hbefore (Nat.le_of_lt hn)
    let S := schedule.node n
    let fresh := writeInterchild src dst r S (frame.assignment h) m
    let next := extend frame (stages n) admissible transfer default
    have hassign : next.assignment (h, m) = fresh := by
      funext e
      simp [next, fresh, S, extend, stages, graphStages, hn, graphNodeStage, writeInterchild]
    have newConn : QuotientConnected src dst r (fun e => (m e).val) S := by
      simpa [stages, graphStages, hn, graphNodeStage, S] using hlegal
    change boundaryDegree src dst (next.assignment (h, m)) {r} = 2 ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · rw [hassign, ← prior.1]
      unfold boundaryDegree
      apply Finset.sum_congr rfl
      intro e he
      apply writeInterchild_other
      intro heOwned
      have ends := interchild_in_cluster src dst r heOwned
      have rootEnd : (src e = r ∧ dst e ≠ r) ∨ (dst e = r ∧ src e ≠ r) := by
        simpa [crossesBoundary] using (Finset.mem_filter.mp he).2
      rcases rootEnd with hr | hr
      · exact hS.1 (hr.1 ▸ ends.1)
      · exact hS.1 (hr.1 ▸ ends.2)
    · intro i hi
      rw [hassign]
      by_cases same : i = n
      · subst i
        exact quotientConnected_congr src dst r
          (fun _ he => writeInterchild_owned src dst r _ _ he) newConn
      · have earlier : i < n := by omega
        apply quotientConnected_congr src dst r _ (prior.2.1 i earlier)
        intro e he
        exact writeInterchild_other src dst r _ _
          (no_interchild_between_owners src dst r
            (schedule.critical i (earlier.trans hn)) hS
            (schedule.no_repeat i n earlier hn) he)
    · intro C hC
      have activeNext := schedule.active_next n hn
      have actualC := schedule.frontier_critical (n + 1) hnext C hC
      have hSactive := schedule.parent_active n hn
      have parentMask := prior.2.2 S hSactive
      by_cases hChild : CriticalChild src dst r S C
      · have hm : next.masks (h, m) C = childMaskAfter src dst r singletonsTight
            hS hsize ports ⟨C, hChild⟩ (frame.masks h S) m := by
          simp [next, extend, stages, graphStages, hn, graphNodeStage, S, hChild]
        rw [hm, parentMask, hassign]
        exact childMaskAfter_actual src dst r singletonsTight hS hsize ports ⟨C, hChild⟩ _ m
      · have hChild' : C ∉ childSet src dst r S := by simpa
        have oldC : C ∈ schedule.active n := by
          rw [activeNext] at hC
          rcases Finset.mem_union.mp hC with he | he
          · exact (Finset.mem_erase.mp he).2
          · exact (hChild' he).elim
        have hm : next.masks (h, m) C = frame.masks h C := by
          simp [next, extend, stages, graphStages, hn, graphNodeStage, S, hChild]
        rw [hm, prior.2.2 C oldC, hassign]
        exact (mask_preserved_of_no_owned_edge src dst r (ports C actualC) _ _
          (fun _ he => no_interchild_on_non_descendant_boundary src dst r hS actualC
            (schedule.no_descendant n hn C oldC) he)).symm
  have terminal := reachable_support_invariant init stages admissible default Good base step hrun
  let RootGood (n : ℕ) (frame : Frame (Hist RootDistribution.Pair (Multiplicities E) n)
      (Finset V) E Mask) (h : Hist RootDistribution.Pair (Multiplicities E) n) : Prop :=
    n ≤ N → ∀ e ∈ cutEdges src dst {r}, frame.assignment h e ≤ 1
  have rootBase : ∀ h, 0 < init.law.weight h → RootGood 0 init h := by
    intro h _ _ e _
    change rootAssignment src dst r singletonsTight ports h e ≤ 1
    dsimp [rootAssignment]
    split
    · rename_i he
      rcases RootDistribution.multiplicity_zero_or_one h
        ((ports (exterior {r}) (rootedCritical_top src dst r (singletonsTight r))).symm
          ⟨e, he⟩) with hh | hh <;> simp [hh]
    · decide
  have rootStep : ∀ n (frame : Frame (Hist RootDistribution.Pair (Multiplicities E) n)
        (Finset V) E Mask)
      (transfer : Transfer (stages n) (TSPGluing.marginal frame.law.weight
        (fun h => frame.masks h (stages n).parent)) admissible)
      (h : Hist RootDistribution.Pair (Multiplicities E) n) (m : Multiplicities E),
      0 < frame.law.weight h → (stages n).legal (frame.masks h (stages n).parent) m →
      RootGood n frame h →
      RootGood (n + 1) (extend frame (stages n) admissible transfer default) (h, m) := by
    intro n frame transfer h m _ _ before hnext e he
    have hn : n < N := by omega
    have hS := schedule.critical n hn
    have notOwned : ¬ Interchild src dst r (schedule.node n) e := by
      intro heOwned
      have ends := interchild_in_cluster src dst r heOwned
      have rootEnd : (src e = r ∧ dst e ≠ r) ∨ (dst e = r ∧ src e ≠ r) := by
        simpa [crossesBoundary] using (Finset.mem_filter.mp he).2
      rcases rootEnd with hr | hr
      · exact hS.1 (hr.1 ▸ ends.1)
      · exact hS.1 (hr.1 ▸ ends.2)
    have same : (extend frame (stages n) admissible transfer default).assignment (h, m) e =
        frame.assignment h e := by
      simp [extend, stages, graphStages, hn, graphNodeStage, notOwned]
    rw [same]
    exact before (Nat.le_of_lt hn) e he
  have rootTerminal :=
    reachable_support_invariant init stages admissible default RootGood rootBase rootStep hrun
  have rootSelected (h) (hp : 0 < final.law.weight h) :
      ∃ e ∈ cutEdges src dst {r}, 0 < final.assignment h e := by
    have htwo := (terminal h hp le_rfl).1
    by_contra! hzero
    have hsum : boundaryDegree src dst (final.assignment h) {r} = 0 :=
      Finset.sum_eq_zero (fun e he => by have hz := hzero e he; omega)
    omega
  let dist : SpanningEvenDistribution src dst
      (Hist RootDistribution.Pair (Multiplicities E) N) := {
    law := final.law
    mult := final.assignment
    bound := hvalid.2.2
    connected := by
      intro h hp
      apply globally_connected_of_quotients src dst r singletonsTight _ _ (rootSelected h hp)
      intro S hS hsize
      obtain ⟨n, hn, hnode⟩ := schedule.covers S hS hsize
      rw [← hnode]
      exact (terminal h hp le_rfl).2.1 n hn
    even := by
      intro h hp v
      rw [← singleton_boundary_degree src dst _ loopless v]
      by_cases hv : v = r
      · subst v
        rw [(terminal h hp le_rfl).1]
      · have activeLeaf := schedule.vertex v hv
        let f := fun h' => final.masks h' ({v} : Finset V)
        have good := hvalid.1 {v} activeLeaf
        have hpar : EvenMask (f h) := by
          by_contra hm
          have hz := good.2.2.1 (f h) hm
          exact (ne_of_gt (positive_marginal_at_state final.law f hp)) hz
        have heq := (terminal h hp le_rfl).2.2 {v} activeLeaf
        change EvenMask (final.masks h {v}) at hpar
        rw [heq] at hpar
        exact even_boundary_of_graphMask src dst _ _ hpar
    budget := hvalid.2.1
  }
  refine ⟨⟨dist, ?_⟩⟩
  intro h hp
  refine ⟨hvalid.2.2 h hp, (terminal h hp le_rfl).1,
    rootTerminal h hp le_rfl, ?_, dist.even h hp⟩
  intro S hS hsize
  obtain ⟨n, hn, hnode⟩ := schedule.covers S hS hsize
  rw [← hnode]
  exact (terminal h hp le_rfl).2.1 n hn


/-- The supported construction needs no externally supplied order or schedule. -/
theorem critical_supported_spanning_even_of_transfers
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (ports : CriticalPorts src dst r) (distinguished : Finset V → Fin 3)
    (available : HasNodeTransfer src dst r
      (fun v => singleton_tight_of_degree_four src dst loopless v (regular v))
      ports distinguished) :
    ∃ N, Nonempty {dist : SpanningEvenDistribution src dst
      (Hist RootDistribution.Pair (Multiplicities E) N) //
        ∀ h, 0 < dist.law.weight h → DPFeasible src dst r (dist.mult h)} := by
  let tight := fun v => singleton_tight_of_degree_four src dst loopless v (regular v)
  have parent (C : Finset V) (hC : RootedCritical src dst r C) (hne : C ≠ exterior {r}) :
      ∃ S, RootedCritical src dst r S ∧ CriticalChild src dst r S C :=
    (critical_parent_exists_unique src dst r tight hC hne).exists
  obtain ⟨N, order, monotone⟩ := exists_criticalOrder_enumeration src dst r
  have earlier (i j : Fin N) (h : (order j).val ⊂ (order i).val) : i < j := by
    have ho := monotone (order j).property.1 (order i).property.1
      (order j).property.2 (order i).property.2 h
    simpa using ho
  let schedule := scheduleOfOrdering src dst r (tight r) tight parent order earlier
  exact ⟨N, supported_spanning_even_of_node_transfers src dst r tight loopless ports distinguished
    available schedule⟩

/-- Under exactly the frozen mixed theorem hypotheses, every positive-mass
    assignment is in the finite feasible set optimized by the DP. -/
theorem mixed_supported_spanning_even
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r) :
    ∃ N, Nonempty {dist : SpanningEvenDistribution src dst
      (Hist RootDistribution.Pair (Multiplicities E) N) //
        ∀ h, 0 < dist.law.weight h → DPFeasible src dst r (dist.mult h)} := by
  let tight := fun v => singleton_tight_of_degree_four src dst loopless v (regular v)
  obtain ⟨ports, designated, transfer⟩ :=
    mixed_node_transfers src dst r tight minCut mixed cycle_transfer_available
  exact critical_supported_spanning_even_of_transfers src dst r loopless regular
    ports designated transfer

omit [DecidableEq E] in
/-- Local quotient connectivity plus a selected root edge implies global connectivity. -/
theorem DPFeasible.connected {m : E → ℕ} (feasible : DPFeasible src dst r m)
    (tight : ∀ v, Tight src dst {v}) :
    ∀ u v, ReflTransGen (selectedEdge src dst m) u v := by
  apply globally_connected_of_quotients src dst r tight m feasible.local_connected
  by_contra! hzero
  have hz : boundaryDegree src dst m {r} = 0 :=
    Finset.sum_eq_zero (fun e he => by have := hzero e he; omega)
  have := feasible.root_degree
  omega

omit [Fintype V] [DecidableEq E] in
/-- Exactly two distinct labelled root edges have multiplicity one. -/
theorem DPFeasible.root_support_card {m : E → ℕ} (feasible : DPFeasible src dst r m) :
    ((cutEdges src dst {r}).filter (fun e => m e = 1)).card = 2 := by
  rw [← feasible.root_degree]
  unfold boundaryDegree
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro e he
  have := feasible.root_bound e he
  split_ifs <;> omega

/-- Cost counts original labelled edge copies, including parallel copies. -/
noncomputable def multiplicityCost (edgeCost : E → ℝ) (m : E → ℕ) : ℝ :=
  ∑ e, edgeCost e * (m e : ℝ)

/-- Any minimum over the DP feasible set is at most the averaged support cost. -/
theorem mixed_minimum_cost_le_two_thirds
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r)
    (edgeCost : E → ℝ) (nonnegative : ∀ e, 0 ≤ edgeCost e)
    (m : E → ℕ) (_feasible : DPFeasible src dst r m)
    (minimum : ∀ n, DPFeasible src dst r n →
      multiplicityCost edgeCost m ≤ multiplicityCost edgeCost n) :
    multiplicityCost edgeCost m ≤ (2 / 3 : ℝ) * ∑ e, edgeCost e := by
  obtain ⟨N, ⟨⟨dist, support⟩⟩⟩ :=
    mixed_supported_spanning_even src dst r loopless regular minCut mixed
  have expectation := TSPCostBridge.expected_cost_le
    (fun h => (dist.law.weight h : ℝ)) dist.mult edgeCost (2 / 3)
    nonnegative (TSPCostBridge.rational_multiplicity_budget_cast _ _ dist.budget)
  have normalized : ∑ h, (dist.law.weight h : ℝ) = 1 := by
    exact_mod_cast dist.law.normalized
  obtain ⟨h, positive, cheap⟩ := TSPCostBridge.positive_outcome_le_expectation_bound
    (fun h => (dist.law.weight h : ℝ)) (multiplicityCost edgeCost ∘ dist.mult)
    ((2 / 3 : ℝ) * ∑ e, edgeCost e)
    (fun h => Rat.cast_nonneg.mpr (dist.law.nonneg h)) normalized expectation
  have hp : 0 < dist.law.weight h := by exact_mod_cast positive
  exact (minimum (dist.mult h) (support h hp)).trans cheap

/-- The deterministic minimum inherits the same half-copy four-thirds bound. -/
theorem mixed_minimum_cost_le_four_thirds_halfCopy
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r)
    (cost : V → V → ℝ) (symmetric : ∀ u v, cost u v = cost v u)
    (nonnegative : ∀ u v, 0 ≤ cost u v)
    (m : E → ℕ) (feasible : DPFeasible src dst r m)
    (minimum : ∀ n, DPFeasible src dst r n →
      multiplicityCost (fun e => cost (src e) (dst e)) m ≤
        multiplicityCost (fun e => cost (src e) (dst e)) n) :
    multiplicityCost (fun e => cost (src e) (dst e)) m ≤ (4 / 3 : ℝ) *
      hkObjective (Sym2.lift ⟨cost, symmetric⟩)
        (TSPCostBridge.halfCopySolution (edgePair src dst)) := by
  letI : Fintype (Sym2 V) :=
    Fintype.ofSurjective Sym2.mk (Sym2.ind fun u v => ⟨(u, v), rfl⟩)
  have bound := mixed_minimum_cost_le_two_thirds src dst r loopless regular minCut mixed
    (fun e => cost (src e) (dst e)) (fun e => nonnegative (src e) (dst e)) m feasible minimum
  have identity := TSPCostBridge.half_copy_cost_identity (edgePair src dst)
    (Sym2.lift ⟨cost, symmetric⟩)
  change hkObjective (Sym2.lift ⟨cost, symmetric⟩)
      (TSPCostBridge.halfCopySolution (edgePair src dst)) = _ at identity
  simp only [edgePair, Sym2.lift_mk] at identity
  rw [identity]
  linarith

/-- The shortcut is applied to the chosen deterministic feasible multiplicity. -/
theorem DPFeasible.metric_shortcut [Nontrivial V]
    {m : E → ℕ} (feasible : DPFeasible src dst r m)
    (tight : ∀ v, Tight src dst {v})
    (cost : V → V → ℝ) (symmetric : ∀ u v, cost u v = cost v u)
    (triangle : ∀ u v w, cost u w ≤ cost u v + cost v w) :
    ∃ tail : List V, (r :: tail).Nodup ∧ (∀ v, v ∈ r :: tail) ∧
      TSPCostBridge.routeCost cost r tail r ≤
        multiplicityCost (fun e => cost (src e) (dst e)) m := by
  have connected := feasible.connected src dst r tight
  have positive (v : V) : 0 < degree src dst m v := by
    by_contra! hzero
    have zero : degree src dst m v = 0 := by omega
    have noIncident (u : V) : ¬ selectedEdge src dst m v u := by
      rintro ⟨e, he, hends⟩
      have endpoint : src e = v ∨ dst e = v :=
        hends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hb := incident_multiplicity_le_degree src dst m e v endpoint
      omega
    obtain ⟨u, hu⟩ := exists_ne v
    have onlySelf (z : V) (p : ReflTransGen (selectedEdge src dst m) v z) : z = v := by
      induction p with
      | refl => rfl
      | @tail a b _ edge ih => exact (noIncident b (ih ▸ edge)).elim
    exact hu (onlySelf u (connected v u))
  obtain ⟨walk, spanning, walkCost⟩ := spanning_walk_of_connected_even src dst m r cost symmetric
    positive feasible.even (connected r)
  obtain ⟨tail, nodup, spanning', shortCost⟩ :=
    TSPCostBridge.metric_shortcut cost triangle r walk spanning
  exact ⟨tail, nodup, spanning', shortCost.trans walkCost⟩

end AIMath.TSP

#print axioms AIMath.TSP.supported_spanning_even_of_node_transfers
#print axioms AIMath.TSP.mixed_supported_spanning_even
#print axioms AIMath.TSP.DPFeasible.root_support_card
#print axioms AIMath.TSP.mixed_minimum_cost_le_two_thirds
#print axioms AIMath.TSP.mixed_minimum_cost_le_four_thirds_halfCopy
#print axioms AIMath.TSP.DPFeasible.metric_shortcut
