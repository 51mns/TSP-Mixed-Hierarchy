import CycleGraphTransfer
import GraphPortTransport
import HierarchySchedule

namespace AIMath.TSP

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (src dst : E → V) (r : V)

/-- One choice of cycle chart at each cycle node. The family's other
    internal nodes will be supplied by K5 charts. -/
abbrev CycleCharts := (S : Finset V) → Option (Σ k : ℕ, DoubledCycleQuotient src dst r S (k + 1))

variable {src dst r}
abbrev CutSizeAssumption (src dst : E → V) :=
  ∀ T : Finset V, T.Nonempty → (∃ v, v ∉ T) → 4 ≤ (cutEdges src dst T).card

namespace MixedCharts

variable (charts : CycleCharts src dst r)
variable (minCut : CutSizeAssumption src dst)

noncomputable def interior {S : Finset V} {k : ℕ}
    (q : DoubledCycleQuotient src dst r S (k + 1)) (i : Fin k) :
    Option (Σ m, DoubledCycleQuotient src dst r (q.pathBlock i.succ) m) :=
  (charts (q.pathBlock i.succ)).map (fun t => ⟨t.1 + 1, t.2⟩)

noncomputable def tracks {S : Finset V} (hS : RootedCritical src dst r S) {k : ℕ}
    (q : DoubledCycleQuotient src dst r S (k + 1)) :
    (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j) :=
  Classical.choose (q.chooseTracksForCycleChildren minCut hS (interior charts q))

theorem tracks_agree {S : Finset V} (hS : RootedCritical src dst r S) {k : ℕ}
    (q : DoubledCycleQuotient src dst r S (k + 1)) (i : Fin k)
    {l : ℕ} (inner : DoubledCycleQuotient src dst r (q.pathBlock i.succ) (l + 1))
    (hi : charts (q.pathBlock i.succ) = some ⟨l, inner⟩) :
    ∃ rows : Equiv.Perm (Fin 2),
      ∃ p : (Fin 2 × Fin 2) ≃ ↥(cutEdges src dst (q.pathBlock i.succ)),
        (∀ t, (tracks charts minCut hS q i.castSucc t).val = (p (rows t, 0)).val ∧
          (tracks charts minCut hS q i.succ t).val = (p (rows t, 1)).val) ∧
        ∀ a b, (p (a, b)).val ∈ blockEdges src dst
          (inner.blocks (adjacentBlock inner.outer a)).val
          (q.blocks (adjacentBlock (q.fromExterior i.succ) b)).val :=
  Classical.choose_spec (q.chooseTracksForCycleChildren minCut hS (interior charts q))
    i ⟨l + 1, inner⟩ (by simp [interior, hi])

omit [DecidableEq E] in
private theorem child_ne_top {S T : Finset V} (hS : RootedCritical src dst r S)
    (hchild : CriticalChild src dst r S T) :
    T ≠ exterior {r} := by
  intro he
  have hsub : S ⊆ exterior {r} := by
    intro v hv
    exact mem_exterior.mpr (by
      simp only [Finset.mem_singleton]
      intro h
      exact hS.1 (h ▸ hv))
  exact (Finset.ssubset_iff_subset_ne.mp hchild.2.1).2
    (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hchild.2.1).1 (he.symm ▸ hsub))

private abbrev ParentOf (T : Finset V) :=
  {S : Finset V // RootedCritical src dst r S ∧ CriticalChild src dst r S T}

omit [DecidableEq E] in
private theorem parents_unique (tight : ∀ v, Tight src dst {v})
    {T : Finset V} (A B : ParentOf (src := src) (dst := dst) (r := r) T) :
    A = B := by
  obtain ⟨_, _, uniq⟩ := critical_parent_exists_unique src dst r tight A.property.2.1
    (child_ne_top A.property.1 A.property.2)
  exact Subtype.ext ((uniq A.val A.property).trans (uniq B.val B.property).symm)

noncomputable def childChartAtParent {S T : Finset V} (hS : RootedCritical src dst r S)
    (q : Σ k, DoubledCycleQuotient src dst r S (k + 1))
    (hT : CriticalChild src dst r S T) : Fin 4 ≃ ↥(cutEdges src dst T) :=
  reindexChildPorts src dst r q.2.pathChildren (q.2.pathChildPorts (tracks charts minCut hS q.2)) ⟨T, hT⟩

private noncomputable def portsAtParent {T : Finset V}
    (hT : RootedCritical src dst r T) (A : ParentOf (src := src) (dst := dst) (r := r) T) :
    Fin 4 ≃ ↥(cutEdges src dst T) :=
  match charts A.val with
  | some q => childChartAtParent charts minCut A.property.1 q A.property.2
  | none => fourPorts src dst hT.2.1

noncomputable def portsFromParent {T : Finset V} (hT : RootedCritical src dst r T) :
    Fin 4 ≃ ↥(cutEdges src dst T) := by
  classical
  exact if h : Nonempty (ParentOf (src := src) (dst := dst) (r := r) T) then
    portsAtParent charts minCut hT (Classical.choice h)
  else fourPorts src dst hT.2.1

/-- A cycle uses its own end-pair chart. Every other cluster can take the
    ports set by its cycle parent, if it has one. -/
noncomputable def globalPorts : CriticalPorts src dst r :=
  fun T hT =>
    match charts T with
    | some q => q.2.pathParentPorts hT.2.1 (tracks charts minCut hT q.2)
    | none => portsFromParent charts minCut hT

def globalClass (T : Finset V) : Fin 3 :=
  match charts T with
  | some _ => 0
  | none => 1

theorem globalPorts_cycle {S : Finset V} (hS : RootedCritical src dst r S)
    {k : ℕ} (q : DoubledCycleQuotient src dst r S (k + 1))
    (h : charts S = some ⟨k, q⟩) :
    globalPorts charts minCut S hS = q.pathParentPorts hS.2.1 (tracks charts minCut hS q) := by
  simp [globalPorts, h]

theorem globalPorts_noncycle_child (tight : ∀ v, Tight src dst {v})
    {S : Finset V} (hS : RootedCritical src dst r S) {k : ℕ}
    (q : DoubledCycleQuotient src dst r S (k + 1))
    (h : charts S = some ⟨k, q⟩) (i : Fin k)
    (hn : charts (q.pathBlock i.succ) = none) :
    globalPorts charts minCut (q.pathBlock i.succ) (q.pathChild_critical i).1 =
      q.pathChildPorts (tracks charts minCut hS q) i := by
  classical
  let A : ParentOf (q.pathBlock i.succ) := ⟨S, hS, q.pathChild_critical i⟩
  simp only [globalPorts, hn, portsFromParent]
  split
  · rename_i hx
    have he : Classical.choice hx = A := parents_unique tight _ _
    change portsAtParent charts minCut (q.pathChild_critical i).1 (Classical.choice hx) = _
    rw [he]
    simp only [portsAtParent, A, h]
    exact reindexChildPorts_apply src dst r q.pathChildren _ i
  · rename_i hx
    exact (hx ⟨A⟩).elim

theorem cycleClassAction_same_half (σ : Equiv.Perm (Fin 4))
    (h : (σ 0).val < 2 ↔ (σ 2).val < 2) :
    portClassAction σ 1 = 0 := by
  apply pair_transport_unique (portClassAction_spec σ 1)
  have ht : ∀ τ : Equiv.Perm (Fin 4), ((τ 0).val < 2 ↔ (τ 2).val < 2) →
      renameMask τ (pairRepresentative 1) = pairRepresentative 0 ∨
        renameMask τ (pairRepresentative 1) = complementMask (pairRepresentative 0) := by
    decide
  exact ht σ h

theorem portClassAction_refl_apply (d : Fin 3) :
    portClassAction (Equiv.refl (Fin 4)) d = d := by
  apply pair_transport_unique (portClassAction_spec _ d)
  exact Or.inl rfl

end MixedCharts
end AIMath.TSP
