import NodeTransfer
import FrontierGluing

namespace AIMath.TSP
open Relation
open scoped BigOperators
open TSPFrontierGluing

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
variable (src dst : E → V) (r : V)

noncomputable def childSet (S : Finset V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (CriticalChild src dst r S)

omit [DecidableEq E] in
@[simp] theorem mem_childSet {S C : Finset V} :
    C ∈ childSet src dst r S ↔ CriticalChild src dst r S C := by
  simp [childSet]

noncomputable def ownedEdges (S : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter (Interchild src dst r S)

omit [Fintype V] [DecidableEq E] in
@[simp] theorem mem_ownedEdges {S : Finset V} {e : E} :
    e ∈ ownedEdges src dst r S ↔ Interchild src dst r S e := by
  simp [ownedEdges]

/-- A full, contiguous traversal of the internal critical clusters. The
    frontier includes exactly the clusters opened and not yet processed. -/
structure GraphSchedule (N : ℕ) where
  node : ℕ → Finset V
  active : ℕ → Finset (Finset V)
  critical : ∀ n, n < N → RootedCritical src dst r (node n)
  size : ∀ n, n < N → 2 ≤ (node n).card
  active_zero : active 0 = {exterior {r}}
  active_next : ∀ n, n < N →
    active (n + 1) = (active n).erase (node n) ∪ childSet src dst r (node n)
  vertex : ∀ v, v ≠ r → ({v} : Finset V) ∈ active N
  parent_active : ∀ n, n < N → node n ∈ active n
  frontier_critical : ∀ n, n ≤ N → ∀ C ∈ active n, RootedCritical src dst r C
  no_descendant : ∀ n, n < N → ∀ C ∈ active n, ¬ C ⊂ node n
  no_repeat : ∀ i j, i < j → j < N → node i ≠ node j
  covers : ∀ S, RootedCritical src dst r S → 2 ≤ S.card → ∃ n < N, node n = S

structure SpanningEvenDistribution (H : Type) [Fintype H] where
  law : Law H
  mult : H → E → ℕ
  bound : ∀ h, 0 < law.weight h → ∀ e, mult h e ≤ 2
  connected : ∀ h, 0 < law.weight h → ∀ u v,
    ReflTransGen (selectedEdge src dst (mult h)) u v
  even : ∀ h, 0 < law.weight h → ∀ v, degree src dst (mult h) v % 2 = 0
  budget : ∀ e, (∑ h, law.weight h * (mult h e : ℚ)) ≤ 2 / 3

abbrev GraphStage := Stage (Finset V) E Mask (Multiplicities E)

noncomputable def graphNodeStage (singletonsTight : ∀ v, Tight src dst {v})
    (ports : CriticalPorts src dst r) (S : Finset V) (hS : RootedCritical src dst r S)
    (size : 2 ≤ S.card) : GraphStage (V := V) (E := E) := by
  classical
  exact {
    parent := S
    children := childSet src dst r S
    newEdges := ownedEdges src dst r S
    childMask := fun C p m => if hC : CriticalChild src dst r S C then
      childMaskAfter src dst r singletonsTight hS size ports ⟨C, hC⟩ p m else p
    edgeUse := fun _ m e => (m e).val
    legal := fun _ m => QuotientConnected src dst r (fun e => (m e).val) S
  }

noncomputable def defaultGraphStage :
    GraphStage (V := V) (E := E) where
  parent := ∅
  children := ∅
  newEdges := ∅
  childMask := fun _ p _ => p
  edgeUse := fun _ m e => (m e).val
  legal := fun _ _ => False

noncomputable def graphStages (singletonsTight : ∀ v, Tight src dst {v})
    (ports : CriticalPorts src dst r) {N : ℕ} (schedule : GraphSchedule src dst r N)
    (n : ℕ) : GraphStage (V := V) (E := E) :=
  if hn : n < N then
    graphNodeStage src dst r singletonsTight ports (schedule.node n)
      (schedule.critical n hn) (schedule.size n hn)
  else defaultGraphStage

noncomputable def rootAssignment (singletonsTight : ∀ v, Tight src dst {v})
    (ports : CriticalPorts src dst r) (outcome : RootDistribution.Pair) (e : E) : ℕ :=
  let top := rootedCritical_top src dst r (singletonsTight r)
  if he : e ∈ cutEdges src dst (exterior {r}) then
    RootDistribution.multiplicity outcome ((ports (exterior {r}) top).symm ⟨e, he⟩)
  else 0

theorem rootAssignment_mask (singletonsTight : ∀ v, Tight src dst {v})
    (ports : CriticalPorts src dst r) (outcome : RootDistribution.Pair) :
    graphMask src dst (ports (exterior {r}) (rootedCritical_top src dst r (singletonsTight r)))
      (rootAssignment src dst r singletonsTight ports outcome) = rootMask outcome := by
  funext i
  let p := ports (exterior {r}) (rootedCritical_top src dst r (singletonsTight r))
  have hp := (p i).property
  simp [graphMask, maskOf, rootMask, rootAssignment, p, hp]

theorem rootAssignment_boundaryDegree (singletonsTight : ∀ v, Tight src dst {v})
    (ports : CriticalPorts src dst r) (outcome : RootDistribution.Pair) :
    boundaryDegree src dst (rootAssignment src dst r singletonsTight ports outcome) {r} = 2 := by
  let p := ports (exterior {r}) (rootedCritical_top src dst r (singletonsTight r))
  have hsum : boundaryDegree src dst (rootAssignment src dst r singletonsTight ports outcome)
      (exterior {r}) = 2 := by
    rw [boundaryDegree_eq_port_sum src dst _ p, ← RootDistribution.degree_two outcome]
    apply Finset.sum_congr rfl
    intro i _
    have hp := (p i).property
    simp [rootAssignment, p, hp]
  simpa [boundaryDegree, cutEdges_exterior] using hsum

theorem rootAssignment_budget (singletonsTight : ∀ v, Tight src dst {v})
    (ports : CriticalPorts src dst r) (e : E) :
    (∑ h, RootDistribution.probability h *
      (rootAssignment src dst r singletonsTight ports h e : ℚ)) ≤ 2 / 3 := by
  by_cases he : e ∈ cutEdges src dst (exterior {r})
  · simp only [rootAssignment, dif_pos he]
    rw [RootDistribution.expected_multiplicity]
    norm_num
  · norm_num [rootAssignment, he]

theorem rootAssignment_bound (singletonsTight : ∀ v, Tight src dst {v})
    (ports : CriticalPorts src dst r) (h : RootDistribution.Pair) (e : E) :
    rootAssignment src dst r singletonsTight ports h e ≤ 2 := by
  dsimp [rootAssignment]
  split
  · rename_i he
    rcases RootDistribution.multiplicity_zero_or_one h
      ((ports (exterior {r}) (rootedCritical_top src dst r (singletonsTight r))).symm
        ⟨e, he⟩) with hh | hh <;> rw [hh] <;> decide
  · decide

noncomputable def initialGraphFrame (singletonsTight : ∀ v, Tight src dst {v})
    (ports : CriticalPorts src dst r) : Frame RootDistribution.Pair (Finset V) E Mask := by
  classical
  exact {
    law := ⟨RootDistribution.probability, RootDistribution.probability_nonneg,
      RootDistribution.normalized⟩
    assignment := rootAssignment src dst r singletonsTight ports
    masks := fun h S => if hS : RootedCritical src dst r S then
      graphMask src dst (ports S hS) (rootAssignment src dst r singletonsTight ports h)
      else fun _ => false
  }

theorem initialGraphFrame_valid (singletonsTight : ∀ v, Tight src dst {v})
    (ports : CriticalPorts src dst r) (distinguished : Finset V → Fin 3) :
    (initialGraphFrame src dst r singletonsTight ports).Valid {exterior {r}}
      (fun S => GoodMaskLaw (distinguished S)) := by
  classical
  refine ⟨?_, rootAssignment_budget src dst r singletonsTight ports, ?_⟩
  · intro S hS
    have hTop := rootedCritical_top src dst r (singletonsTight r)
    have heq := Finset.mem_singleton.mp hS
    subst S
    change GoodMaskLaw (distinguished (exterior {r})) (TSPGluing.marginal
      RootDistribution.probability (fun h =>
        (initialGraphFrame src dst r singletonsTight ports).masks h (exterior {r})))
    have hm : (fun h => (initialGraphFrame src dst r singletonsTight ports).masks h
        (exterior {r})) = rootMask := by
      funext h
      simpa [initialGraphFrame, hTop] using rootAssignment_mask src dst r singletonsTight ports h
    rw [hm, rootMaskLaw_is_marginal]
    exact rootMaskLaw_good _
  · intro h _ e
    exact rootAssignment_bound src dst r singletonsTight ports h e

theorem nodeStage_witness (singletonsTight : ∀ v, Tight src dst {v})
    (ports : CriticalPorts src dst r) (distinguished : Finset V → Fin 3)
    (available : HasNodeTransfer src dst r singletonsTight ports distinguished)
    {S : Finset V} (hS : RootedCritical src dst r S) (size : 2 ≤ S.card)
    {p : MaskLaw} (hp : GoodMaskLaw (distinguished S) p) :
    Nonempty (Transfer (graphNodeStage src dst r singletonsTight ports S hS size) p
      (fun C => GoodMaskLaw (distinguished C))) := by
  classical
  obtain ⟨w⟩ := available S hS size p hp
  refine ⟨⟨w.weights, w.nonneg, w.row, ?_, ?_, ?_, w.support⟩⟩
  · intro C hC
    have h : CriticalChild src dst r S C := mem_childSet src dst r |>.mp hC
    simpa [graphNodeStage, h] using w.child ⟨C, h⟩
  · intro e he
    exact w.bounded ⟨e, (mem_ownedEdges src dst r).mp he⟩
  · intro p' m _ e _
    exact Nat.le_of_lt_succ (m e).isLt

theorem positive_marginal_at_state {H : Type} [Fintype H]
    (law : Law H) (f : H → Mask) {h : H} (hp : 0 < law.weight h) :
    0 < TSPGluing.marginal law.weight f (f h) := by
  classical
  have hterm : law.weight h ≤ TSPGluing.marginal law.weight f (f h) := by
    unfold TSPGluing.marginal
    have hs := Finset.single_le_sum (s := (Finset.univ : Finset H))
      (f := fun k => if f k = f h then law.weight k else 0)
      (fun k _ => by
        change 0 ≤ (if f k = f h then law.weight k else 0)
        split_ifs <;> simp [law.nonneg]) (Finset.mem_univ h)
    simpa using hs
  exact hp.trans_le hterm

/-- Conditional on the local transfer laws, this theorem constructs one
    distribution satisfying every requested graph condition at once. -/
theorem spanning_even_of_node_transfers (singletonsTight : ∀ v, Tight src dst {v})
    (loopless : ∀ e, src e ≠ dst e) (ports : CriticalPorts src dst r)
    (distinguished : Finset V → Fin 3)
    (available : HasNodeTransfer src dst r singletonsTight ports distinguished)
    {N : ℕ} (schedule : GraphSchedule src dst r N) :
    Nonempty (SpanningEvenDistribution src dst
      (Hist RootDistribution.Pair (Multiplicities E) N)) := by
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
  have rootSelected (h) (hp : 0 < final.law.weight h) :
      ∃ e ∈ cutEdges src dst {r}, 0 < final.assignment h e := by
    have htwo := (terminal h hp le_rfl).1
    by_contra! hzero
    have hsum : boundaryDegree src dst (final.assignment h) {r} = 0 :=
      Finset.sum_eq_zero (fun e he => by have hz := hzero e he; omega)
    omega
  refine ⟨⟨final.law, final.assignment, hvalid.2.2, ?_, ?_, hvalid.2.1⟩⟩
  · intro h hp
    apply globally_connected_of_quotients src dst r singletonsTight _ _ (rootSelected h hp)
    intro S hS hsize
    obtain ⟨n, hn, hnode⟩ := schedule.covers S hS hsize
    rw [← hnode]
    exact (terminal h hp le_rfl).2.1 n hn
  · intro h hp v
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

end AIMath.TSP

#print axioms AIMath.TSP.rootAssignment_boundaryDegree
#print axioms AIMath.TSP.initialGraphFrame_valid
#print axioms AIMath.TSP.nodeStage_witness
#print axioms AIMath.TSP.spanning_even_of_node_transfers
