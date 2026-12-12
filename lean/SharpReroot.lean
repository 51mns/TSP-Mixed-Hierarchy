import K5Quotient
import Mathlib.SetTheory.Cardinal.Finite

namespace AIMath.TSP.SharpReroot

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

@[simp] theorem exterior_exterior (S : Finset V) : exterior (exterior S) = S := by
  ext v
  simp

/-- The four nonempty crossing regions are permuted by changing a shore. -/
theorem crosses_exterior_left (C S : Finset V) : Crosses (exterior C) S ↔ Crosses C S := by
  simp only [Crosses, mem_exterior, not_not]
  constructor
  · rintro ⟨⟨a, haC, haS⟩, ⟨b, hbC, hbS⟩, ⟨c, hcS, hcC⟩, ⟨d, hdC, hdS⟩⟩
    exact ⟨⟨c, hcC, hcS⟩, ⟨d, hdC, hdS⟩, ⟨a, haS, haC⟩, ⟨b, hbC, hbS⟩⟩
  · rintro ⟨⟨a, haC, haS⟩, ⟨b, hbC, hbS⟩, ⟨c, hcS, hcC⟩, ⟨d, hdC, hdS⟩⟩
    exact ⟨⟨c, hcC, hcS⟩, ⟨d, hdC, hdS⟩, ⟨a, haS, haC⟩, ⟨b, hbC, hbS⟩⟩

omit [DecidableEq V] [Fintype V] in
theorem crosses_comm (C S : Finset V) : Crosses C S ↔ Crosses S C := by
  constructor <;>
    rintro ⟨⟨a, haC, haS⟩, ⟨b, hbC, hbS⟩, ⟨c, hcS, hcC⟩, ⟨d, hdC, hdS⟩⟩ <;>
    exact ⟨⟨a, haS, haC⟩, ⟨c, hcS, hcC⟩, ⟨b, hbC, hbS⟩, ⟨d, hdS, hdC⟩⟩

theorem crosses_exterior_right (C S : Finset V) : Crosses C (exterior S) ↔ Crosses C S := by
  rw [crosses_comm, crosses_exterior_left, crosses_comm]

variable (src dst : E → V)

@[simp] theorem critical_exterior_iff (S : Finset V) :
    Critical src dst (exterior S) ↔ Critical src dst S := by
  constructor
  · intro h
    refine ⟨by simpa [Tight, cutEdges_exterior] using h.1, ?_⟩
    intro T hT hcross
    exact h.2 T hT ((crosses_exterior_left S T).mpr hcross)
  · intro h
    refine ⟨tight_exterior src dst h.1, ?_⟩
    intro T hT hcross
    exact h.2 T hT ((crosses_exterior_left S T).mp hcross)

/-- Orient an unoriented cut by choosing the shore avoiding the new root. -/
def reorientShore (r : V) (S : Finset V) : Finset V :=
  if r ∈ S then exterior S else S

@[simp] theorem root_not_mem_reorient (r : V) (S : Finset V) :
    r ∉ reorientShore r S := by
  by_cases h : r ∈ S <;> simp [reorientShore, h]

@[simp] theorem cutEdges_reorientShore (r : V) (S : Finset V) :
    cutEdges src dst (reorientShore r S) = cutEdges src dst S := by
  by_cases h : r ∈ S <;> simp [reorientShore, h, cutEdges_exterior]

@[simp] theorem critical_reorientShore_iff (r : V) (S : Finset V) :
    Critical src dst (reorientShore r S) ↔ Critical src dst S := by
  by_cases h : r ∈ S <;> simp [reorientShore, h, critical_exterior_iff]

/-- Exact reorientation equivalence, with no connectivity or regularity assumptions. -/
@[simp] theorem rootedCritical_reorientShore_iff (r : V) (S : Finset V) :
    RootedCritical src dst r (reorientShore r S) ↔ Critical src dst S := by
  simp [RootedCritical]

theorem reorient_inverse (oldRoot newRoot : V) (S : Finset V) (h : oldRoot ∉ S) :
    reorientShore oldRoot (reorientShore newRoot S) = S := by
  by_cases hn : newRoot ∈ S <;> simp [reorientShore, hn, h]

/-- Rooted critical shores at any two roots are canonically in bijection. -/
def rootedCriticalEquiv (oldRoot newRoot : V) :
    {S : Finset V // RootedCritical src dst oldRoot S} ≃
      {S : Finset V // RootedCritical src dst newRoot S} where
  toFun S := ⟨reorientShore newRoot S.val,
    (rootedCritical_reorientShore_iff src dst newRoot S.val).mpr S.property.2⟩
  invFun S := ⟨reorientShore oldRoot S.val,
    (rootedCritical_reorientShore_iff src dst oldRoot S.val).mpr S.property.2⟩
  left_inv S := Subtype.ext (reorient_inverse _ _ _ S.property.1)
  right_inv S := Subtype.ext (reorient_inverse _ _ _ S.property.1)


/-- Every critical cut has a shore within one incident block of a node.
    This is the root-independent separator property needed for rerooting. -/
theorem critical_shore_in_incident
    (oldRoot : V) (tight : ∀ v, Tight src dst {v}) {S C : Finset V}
    (parent : RootedCritical src dst oldRoot S) (size : 2 ≤ S.card)
    (critical : Critical src dst C) :
    ∃ B, (B = exterior S ∨ CriticalChild src dst oldRoot S B) ∧
      (C ⊆ B ∨ exterior C ⊆ B) := by
  let U := reorientShore oldRoot C
  have hU : RootedCritical src dst oldRoot U :=
    (rootedCritical_reorientShore_iff src dst oldRoot C).mpr critical
  have classified : ∃ B, (B = exterior S ∨ CriticalChild src dst oldRoot S B) ∧
      (U ⊆ B ∨ exterior U ⊆ B) := by
    by_cases meet : ∃ v ∈ U, v ∈ S
    · obtain ⟨v, hvU, hvS⟩ := meet
      rcases rootedCritical_laminar src dst oldRoot hU parent hvU hvS with small | large
      · by_cases same : U = S
        · exact ⟨exterior S, Or.inl rfl, Or.inr (by simp [same])⟩
        · have proper : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨small, same⟩
          obtain ⟨B, ⟨child, hvB⟩, _⟩ :=
            criticalChild_partition src dst oldRoot tight parent size hvS
          exact ⟨B, Or.inr child, Or.inl
            (rootedCritical_subset_child src dst oldRoot hU proper child hvU hvB)⟩
      · refine ⟨exterior S, Or.inl rfl, Or.inr ?_⟩
        intro v hv
        exact mem_exterior.mpr (fun hvS => (mem_exterior.mp hv) (large hvS))
    · refine ⟨exterior S, Or.inl rfl, Or.inl ?_⟩
      intro v hv
      exact mem_exterior.mpr (fun hvS => meet ⟨v, hv, hvS⟩)
  obtain ⟨B, incident, shore⟩ := classified
  refine ⟨B, incident, ?_⟩
  by_cases h : oldRoot ∈ C
  · simpa [U, reorientShore, h, or_comm] using shore
  · simpa [U, reorientShore, h] using shore


/-- A genuine K5 chart has a nonsingleton parent. -/
theorem k5_parent_size {oldRoot : V} {S : Finset V} (q : K5Quotient src dst oldRoot S) :
    2 ≤ S.card := by
  have child := (q.children 0).property
  have positive := Finset.card_pos.mpr (tight_nonempty src dst child.1.2.1)
  have smaller := Finset.card_lt_card child.2.1
  omega

/-- The frozen incidence definition covers every original vertex. -/
theorem k5_blocks_cover {oldRoot : V} {S : Finset V} (q : K5Quotient src dst oldRoot S)
    (tight : ∀ v, Tight src dst {v}) (v : V) :
    ∃ i, v ∈ (q.blocks i).val := by
  by_cases hv : v ∈ S
  · obtain ⟨B, ⟨child, hvB⟩, _⟩ :=
      criticalChild_partition src dst oldRoot tight q.parent (k5_parent_size src dst q) hv
    obtain ⟨i, hi⟩ := q.blocks.surjective ⟨B, Or.inr child⟩
    exact ⟨i, by simpa [hi] using hvB⟩
  · exact ⟨0, by rw [q.exterior_eq]; simpa using hv⟩

theorem k5_block_critical {oldRoot : V} {S : Finset V}
    (q : K5Quotient src dst oldRoot S) (i : Fin 5) :
    Critical src dst (q.blocks i).val := by
  rcases (q.blocks i).property with ext | child
  · rw [ext]
    exact (critical_exterior_iff src dst S).mpr q.parent.2
  · exact child.1.2

/-- Every critical cut has one shore contained in an actual K5 block. -/
theorem k5_critical_shore_in_block {oldRoot : V} {S C : Finset V}
    (q : K5Quotient src dst oldRoot S) (tight : ∀ v, Tight src dst {v})
    (critical : Critical src dst C) :
    ∃ i, C ⊆ (q.blocks i).val ∨ exterior C ⊆ (q.blocks i).val := by
  obtain ⟨B, incident, shore⟩ := critical_shore_in_incident src dst oldRoot tight
    q.parent (k5_parent_size src dst q) critical
  obtain ⟨i, hi⟩ := q.blocks.surjective ⟨B, incident⟩
  exact ⟨i, by simpa [hi] using shore⟩


/-- If the new root lies in block p, every other incident block is a
    maximal proper critical subset of the complement of p. -/
theorem k5_other_block_is_child {oldRoot newRoot : V} {S : Finset V}
    (q : K5Quotient src dst oldRoot S) (tight : ∀ v, Tight src dst {v})
    (p j : Fin 5) (root : newRoot ∈ (q.blocks p).val) (different : j ≠ p) :
    CriticalChild src dst newRoot (exterior (q.blocks p).val) (q.blocks j).val := by
  have subset (i : Fin 5) (hi : i ≠ p) :
      (q.blocks i).val ⊆ exterior (q.blocks p).val := by
    intro v hv
    exact mem_exterior.mpr (fun hp => Finset.disjoint_left.mp (q.blocks_disjoint hi) hv hp)
  have proper : (q.blocks j).val ⊂ exterior (q.blocks p).val := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset j different, ?_⟩
    intro same
    have small : ({p, j} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
      have h := Finset.card_insert_le p ({j} : Finset (Fin 5))
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h ⊢
      omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card small
    have hk' : k ≠ p ∧ k ≠ j := by simpa using hk
    obtain ⟨v, hv⟩ := tight_nonempty src dst (q.block_tight k)
    have hvj : v ∈ (q.blocks j).val := same.symm ▸ subset k hk'.1 hv
    exact Finset.disjoint_left.mp (q.blocks_disjoint hk'.2) hv hvj
  refine ⟨⟨?_, k5_block_critical src dst q j⟩, proper, ?_⟩
  · intro hj
    exact Finset.disjoint_left.mp (q.blocks_disjoint different) hj root
  · intro U critical childSubset childProper
    obtain ⟨i, within | outside⟩ :=
      k5_critical_shore_in_block src dst q tight critical.2
    · have sameIndex : i = j := by
        obtain ⟨v, hv⟩ := tight_nonempty src dst (q.block_tight j)
        by_contra differentIndex
        exact Finset.disjoint_left.mp (q.blocks_disjoint differentIndex) (within (childSubset hv)) hv
      exact Finset.Subset.antisymm (sameIndex ▸ within) childSubset
    · have pivotSubset : (q.blocks p).val ⊆ exterior U := by
        intro v hv
        exact mem_exterior.mpr (fun hu =>
          (mem_exterior.mp (childProper.1 hu)) hv)
      have sameIndex : i = p := by
        obtain ⟨v, hv⟩ := tight_nonempty src dst (q.block_tight p)
        by_contra differentIndex
        exact Finset.disjoint_left.mp (q.blocks_disjoint differentIndex) (outside (pivotSubset hv)) hv
      have reverse : exterior (q.blocks p).val ⊆ U := by
        intro v hv
        by_contra hu
        exact (mem_exterior.mp hv) (sameIndex ▸ outside (mem_exterior.mpr hu))
      exact (childProper.2 reverse).elim

/-- There are no extra children after changing which incident block is exterior. -/
theorem k5_new_children {oldRoot newRoot : V} {S C : Finset V}
    (q : K5Quotient src dst oldRoot S) (tight : ∀ v, Tight src dst {v})
    (p : Fin 5) (root : newRoot ∈ (q.blocks p).val) :
    CriticalChild src dst newRoot (exterior (q.blocks p).val) C ↔
      ∃ j, j ≠ p ∧ C = (q.blocks j).val := by
  constructor
  · intro child
    obtain ⟨v, hv⟩ := tight_nonempty src dst child.1.2.1
    obtain ⟨j, hvj⟩ := k5_blocks_cover src dst q tight v
    have different : j ≠ p := by
      intro same
      exact (mem_exterior.mp (child.2.1.1 hv)) (same ▸ hvj)
    refine ⟨j, different, ?_⟩
    exact criticalChildren_eq_of_intersect src dst newRoot child
      (k5_other_block_is_child src dst q tight p j root different) hv hvj
  · rintro ⟨j, different, rfl⟩
    exact k5_other_block_is_child src dst q tight p j root different

/-- Any root sees the same five incident blocks and the same labelled K5
    links. Only the block containing the root is made exterior. -/
noncomputable def rerootK5 {oldRoot newRoot : V} {S : Finset V}
    (q : K5Quotient src dst oldRoot S) (tight : ∀ v, Tight src dst {v})
    (p : Fin 5) (root : newRoot ∈ (q.blocks p).val) :
    K5Quotient src dst newRoot (exterior (q.blocks p).val) := by
  classical
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 p
  let f : Fin 5 → {T : Finset V // T = exterior (exterior (q.blocks p).val) ∨
      CriticalChild src dst newRoot (exterior (q.blocks p).val) T} := fun i =>
    ⟨(q.blocks (σ i)).val, by
      by_cases same : σ i = p
      · exact Or.inl (by simp [same])
      · exact Or.inr (k5_other_block_is_child src dst q tight p (σ i) root same)⟩
  have injective : Function.Injective f := by
    intro i j h
    apply σ.injective
    apply q.blocks.injective
    have hval : (f i).val = (f j).val := congrArg Subtype.val h
    exact Subtype.ext hval
  have surjective : Function.Surjective f := by
    intro B
    rcases B.property with outside | child
    · refine ⟨σ.symm p, ?_⟩
      apply Subtype.ext
      simpa [f] using (outside.trans (exterior_exterior _)).symm
    · obtain ⟨j, _, same⟩ := (k5_new_children src dst q tight p root).mp child
      exact ⟨σ.symm j, Subtype.ext (by simpa [f] using same.symm)⟩
  exact {
    parent := ⟨by simpa using root, (critical_exterior_iff src dst _).mpr
      (k5_block_critical src dst q p)⟩
    blocks := Equiv.ofBijective f ⟨injective, surjective⟩
    exterior_eq := by simp [Equiv.ofBijective, f, σ]
    link := by
      intro i j different
      exact q.link (fun same => different (σ.injective same))
  }

/-- A K5 critical quotient at one root persists at every root. -/
theorem k5_exists_at_every_root {oldRoot : V} {S : Finset V}
    (q : K5Quotient src dst oldRoot S) (tight : ∀ v, Tight src dst {v})
    (newRoot : V) : ∃ T, Nonempty (K5Quotient src dst newRoot T) := by
  obtain ⟨p, root⟩ := k5_blocks_cover src dst q tight newRoot
  exact ⟨exterior (q.blocks p).val, ⟨rerootK5 src dst q tight p root⟩⟩


/-- Two incident blocks of a fixed rooted node sharing a vertex coincide. -/
theorem incident_eq_of_intersect (r : V) {T B C : Finset V}
    (hB : B = exterior T ∨ CriticalChild src dst r T B)
    (hC : C = exterior T ∨ CriticalChild src dst r T C)
    {v : V} (hvB : v ∈ B) (hvC : v ∈ C) : B = C := by
  rcases hB with rfl | childB <;> rcases hC with rfl | childC
  · rfl
  · exact ((mem_exterior.mp hvB) (childC.2.1.1 hvC)).elim
  · exact ((mem_exterior.mp hvC) (childB.2.1.1 hvB)).elim
  · exact criticalChildren_eq_of_intersect src dst r childB childC hvB hvC

/-- Rerooting preserves the entire incident-block family, including the old exterior. -/
theorem k5_old_block_incident {oldRoot newRoot : V} {S : Finset V}
    (q : K5Quotient src dst oldRoot S) (tight : ∀ v, Tight src dst {v})
    (p j : Fin 5) (root : newRoot ∈ (q.blocks p).val) :
    (q.blocks j).val = exterior (exterior (q.blocks p).val) ∨
      CriticalChild src dst newRoot (exterior (q.blocks p).val) (q.blocks j).val := by
  by_cases same : j = p
  · exact Or.inl (by simp [same])
  · exact Or.inr (k5_other_block_is_child src dst q tight p j root same)

/-- Different old K5 nodes cannot merge when their incident blocks are rerooted. -/
theorem k5_reroot_parent_injective {oldRoot newRoot : V} {S T : Finset V}
    (qS : K5Quotient src dst oldRoot S) (qT : K5Quotient src dst oldRoot T)
    (tight : ∀ v, Tight src dst {v})
    (pS pT : Fin 5) (rootS : newRoot ∈ (qS.blocks pS).val)
    (rootT : newRoot ∈ (qT.blocks pT).val)
    (same : exterior (qS.blocks pS).val = exterior (qT.blocks pT).val) : S = T := by
  have incidentS := k5_old_block_incident src dst qS tight pS 0 rootS
  have incidentT := k5_old_block_incident src dst qT tight pT 0 rootT
  rw [← same] at incidentT
  have oldS : oldRoot ∈ (qS.blocks 0).val := by
    rw [qS.exterior_eq]
    exact mem_exterior.mpr qS.parent.1
  have oldT : oldRoot ∈ (qT.blocks 0).val := by
    rw [qT.exterior_eq]
    exact mem_exterior.mpr qT.parent.1
  have equal := incident_eq_of_intersect src dst newRoot incidentS incidentT oldS oldT
  rw [qS.exterior_eq, qT.exterior_eq] at equal
  have := congrArg exterior equal
  simpa using this

/-- Count actual parent shores admitting a K5 chart, rather than counting
    the possible labellings of their five quotient vertices. -/
def K5Node (root : V) := {S : Finset V // Nonempty (K5Quotient src dst root S)}

noncomputable def rerootNode (oldRoot newRoot : V) (tight : ∀ v, Tight src dst {v})
    (node : K5Node src dst oldRoot) : K5Node src dst newRoot := by
  let q := Classical.choice node.property
  let p := (k5_blocks_cover src dst q tight newRoot).choose
  have root : newRoot ∈ (q.blocks p).val :=
    (k5_blocks_cover src dst q tight newRoot).choose_spec
  exact ⟨exterior (q.blocks p).val, ⟨rerootK5 src dst q tight p root⟩⟩

theorem rerootNode_injective (oldRoot newRoot : V) (tight : ∀ v, Tight src dst {v}) :
    Function.Injective (rerootNode src dst oldRoot newRoot tight) := by
  intro A B same
  apply Subtype.ext
  let qA := Classical.choice A.property
  let qB := Classical.choice B.property
  let pA := (k5_blocks_cover src dst qA tight newRoot).choose
  let pB := (k5_blocks_cover src dst qB tight newRoot).choose
  apply k5_reroot_parent_injective src dst qA qB tight pA pB
    (k5_blocks_cover src dst qA tight newRoot).choose_spec
    (k5_blocks_cover src dst qB tight newRoot).choose_spec
  exact congrArg Subtype.val same

/-- The number of actual K5 critical nodes is independent of the root.
    Only singleton tightness is assumed; neither a mixed hierarchy nor a
    four-edge-connectivity assumption is needed for this invariance. -/
theorem k5_count_root_invariant (oldRoot newRoot : V) (tight : ∀ v, Tight src dst {v}) :
    Nat.card (K5Node src dst oldRoot) = Nat.card (K5Node src dst newRoot) := by
  letI : Finite (K5Node src dst oldRoot) := by unfold K5Node; infer_instance
  letI : Finite (K5Node src dst newRoot) := by unfold K5Node; infer_instance
  apply Nat.le_antisymm
  · exact Nat.card_le_card_of_injective _
      (rerootNode_injective src dst oldRoot newRoot tight)
  · exact Nat.card_le_card_of_injective _
      (rerootNode_injective src dst newRoot oldRoot tight)

end AIMath.TSP.SharpReroot

#print axioms AIMath.TSP.SharpReroot.crosses_exterior_left
#print axioms AIMath.TSP.SharpReroot.critical_exterior_iff
#print axioms AIMath.TSP.SharpReroot.rootedCriticalEquiv

#print axioms AIMath.TSP.SharpReroot.critical_shore_in_incident
#print axioms AIMath.TSP.SharpReroot.k5_other_block_is_child
#print axioms AIMath.TSP.SharpReroot.rerootK5
#print axioms AIMath.TSP.SharpReroot.k5_exists_at_every_root

#print axioms AIMath.TSP.SharpReroot.k5_reroot_parent_injective
#print axioms AIMath.TSP.SharpReroot.k5_count_root_invariant
