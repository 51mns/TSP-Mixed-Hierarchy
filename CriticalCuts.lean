import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Tauto

namespace AIMath.TSP

open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- An edge is represented by its ID. Its endpoint order is arbitrary. -/
def crossesBoundary (src dst : E → V) (S : Finset V) (e : E) : Prop :=
  (src e ∈ S ∧ dst e ∉ S) ∨ (dst e ∈ S ∧ src e ∉ S)

def joinsBlocks (src dst : E → V) (A D : Finset V) (e : E) : Prop :=
  (src e ∈ A ∧ dst e ∈ D) ∨ (dst e ∈ A ∧ src e ∈ D)

instance (src dst : E → V) (S : Finset V) (e : E) :
    Decidable (crossesBoundary src dst S e) := by
  unfold crossesBoundary
  infer_instance

instance (src dst : E → V) (A D : Finset V) (e : E) :
    Decidable (joinsBlocks src dst A D e) := by
  unfold joinsBlocks
  infer_instance

def cutEdges (src dst : E → V) (S : Finset V) : Finset E :=
  Finset.univ.filter (crossesBoundary src dst S)

def blockEdges (src dst : E → V) (A D : Finset V) : Finset E :=
  Finset.univ.filter (joinsBlocks src dst A D)

variable (src dst : E → V)

theorem cutEdges_reorient (S : Finset V) (flip : E → Bool) :
    cutEdges (fun e => if flip e then dst e else src e)
      (fun e => if flip e then src e else dst e) S = cutEdges src dst S := by
  ext e
  cases h : flip e <;> simp [cutEdges, crossesBoundary, h, or_comm]

theorem blockEdges_reorient (A D : Finset V) (flip : E → Bool) :
    blockEdges (fun e => if flip e then dst e else src e)
      (fun e => if flip e then src e else dst e) A D = blockEdges src dst A D := by
  ext e
  cases h : flip e <;> simp [blockEdges, joinsBlocks, h, or_comm]

/-- The cut identity counts every parallel edge separately. -/
theorem cutEdges_union_card {A D : Finset V} (hAD : Disjoint A D) :
    (cutEdges src dst (A ∪ D)).card + 2 * (blockEdges src dst A D).card =
      (cutEdges src dst A).card + (cutEdges src dst D).card := by
  have count (p : E → Prop) [DecidablePred p] :
      (Finset.univ.filter p).card = ∑ e, if p e then 1 else 0 := by
    exact Finset.natCast_card_filter p Finset.univ
  simp only [cutEdges, blockEdges, count, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hs : src e ∈ A → src e ∉ D := fun he => Finset.disjoint_left.mp hAD he
  have ht : dst e ∈ A → dst e ∉ D := fun he => Finset.disjoint_left.mp hAD he
  by_cases hsa : src e ∈ A <;> by_cases hsd : src e ∈ D <;>
    by_cases hta : dst e ∈ A <;> by_cases htd : dst e ∈ D <;>
    simp_all [crossesBoundary, joinsBlocks]

def Tight (S : Finset V) : Prop :=
  (cutEdges src dst S).card = 4

def Crosses (C S : Finset V) : Prop :=
  (∃ v ∈ C, v ∈ S) ∧ (∃ v ∈ C, v ∉ S) ∧
    (∃ v ∈ S, v ∉ C) ∧ (∃ v, v ∉ C ∧ v ∉ S)

def Critical (C : Finset V) : Prop :=
  Tight src dst C ∧ ∀ S, Tight src dst S → ¬ Crosses C S

/-- A critical block forbids two edges from a neighbouring tight block to
    the same tight sub-block, provided the other two crossing regions exist. -/
theorem critical_neighbor_at_most_one
    (minCut : ∀ S : Finset V, S.Nonempty → (∃ v, v ∉ S) →
      4 ≤ (cutEdges src dst S).card)
    {A C D : Finset V} (hA : Tight src dst A) (hC : Critical src dst C)
    (hD : Tight src dst D) (hAC : A ⊆ C) (hCD : Disjoint C D)
    (ha : A.Nonempty) (hd : D.Nonempty) (hInner : ∃ v ∈ C, v ∉ A)
    (hOuter : ∃ v, v ∉ C ∧ v ∉ D) :
    (blockEdges src dst A D).card ≤ 1 := by
  let S := A ∪ D
  obtain ⟨a, ha⟩ := ha
  obtain ⟨d, hd⟩ := hd
  obtain ⟨b, hb, hbA⟩ := hInner
  obtain ⟨z, hzC, hzD⟩ := hOuter
  have hzS : z ∉ S := by
    simp only [S, Finset.mem_union, not_or]
    exact ⟨fun h => hzC (hAC h), hzD⟩
  have hS := minCut S ⟨a, Finset.mem_union_left D ha⟩ ⟨z, hzS⟩
  have hAD := Finset.disjoint_of_subset_left hAC hCD
  have hCard := cutEdges_union_card src dst hAD
  unfold Tight at hA hD
  by_contra! hCount
  have hTight : Tight src dst S := by
    change (cutEdges src dst (A ∪ D)).card = 4
    change 4 ≤ (cutEdges src dst (A ∪ D)).card at hS
    omega
  apply hC.2 S hTight
  have hDisjoint := Finset.disjoint_left.mp hCD
  refine ⟨⟨a, hAC ha, Finset.mem_union_left D ha⟩, ⟨b, hb, ?_⟩,
    ⟨d, Finset.mem_union_right A hd, fun h => hDisjoint h hd⟩, ⟨z, hzC, hzS⟩⟩
  simp only [S, Finset.mem_union, not_or]
  exact ⟨hbA, hDisjoint hb⟩

theorem tight_nonempty {S : Finset V} (hS : Tight src dst S) : S.Nonempty := by
  by_contra h
  have hempty := Finset.not_nonempty_iff_eq_empty.mp h
  have he : cutEdges src dst (∅ : Finset V) = ∅ := by
    ext e
    simp [cutEdges, crossesBoundary]
  simp [Tight, hempty, he] at hS

theorem blockEdges_mono_left {A C D : Finset V} (hAC : A ⊆ C) :
    blockEdges src dst A D ⊆ blockEdges src dst C D := by
  intro e he
  simp only [blockEdges, Finset.mem_filter, Finset.mem_univ, true_and, joinsBlocks] at he ⊢
  rcases he with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · exact Or.inl ⟨hAC ha, hd⟩
  · exact Or.inr ⟨hAC ha, hd⟩

theorem blockEdges_disjoint_left {A B D : Finset V} (hAB : Disjoint A B)
    (hAD : Disjoint A D) :
    Disjoint (blockEdges src dst A D) (blockEdges src dst B D) := by
  apply Finset.disjoint_left.mpr
  intro e heA heB
  simp only [blockEdges, Finset.mem_filter, Finset.mem_univ, true_and, joinsBlocks] at heA heB
  rcases heA with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
    rcases heB with ⟨hb, hd'⟩ | ⟨hb, hd'⟩
  · exact Finset.disjoint_left.mp hAB ha hb
  · exact Finset.disjoint_left.mp hAD ha hd'
  · exact Finset.disjoint_left.mp hAD ha hd'
  · exact Finset.disjoint_left.mp hAB ha hb

/-- The two copies of a parent link meet the two end children once each.
    The quotient supplies the link cardinality and which child blocks can
    meet that link. Criticality forces its equal split. -/
theorem critical_neighbor_splits
    (minCut : ∀ S : Finset V, S.Nonempty → (∃ v, v ∉ S) →
      4 ≤ (cutEdges src dst S).card)
    {A B C D : Finset V} (hC : Critical src dst C)
    (hA : Tight src dst A) (hB : Tight src dst B) (hD : Tight src dst D)
    (hAC : A ⊆ C) (hBC : B ⊆ C) (hAB : Disjoint A B) (hCD : Disjoint C D)
    (hOuter : ∃ v, v ∉ C ∧ v ∉ D)
    (hLink : (blockEdges src dst C D).card = 2)
    (hEnds : ∀ e ∈ blockEdges src dst C D,
      e ∈ blockEdges src dst A D ∨ e ∈ blockEdges src dst B D) :
    (blockEdges src dst A D).card = 1 ∧ (blockEdges src dst B D).card = 1 := by
  have ha := tight_nonempty src dst hA
  have hb := tight_nonempty src dst hB
  have hd := tight_nonempty src dst hD
  have hNotA : ∃ v ∈ C, v ∉ A := by
    obtain ⟨b, hb⟩ := hb
    exact ⟨b, hBC hb, fun h => Finset.disjoint_left.mp hAB h hb⟩
  have hNotB : ∃ v ∈ C, v ∉ B := by
    obtain ⟨a, ha⟩ := ha
    exact ⟨a, hAC ha, Finset.disjoint_left.mp hAB ha⟩
  have maxA := critical_neighbor_at_most_one src dst minCut hA hC hD hAC hCD
    ha hd hNotA hOuter
  have maxB := critical_neighbor_at_most_one src dst minCut hB hC hD hBC hCD
    hb hd hNotB hOuter
  classical
  have hUnion : blockEdges src dst C D = blockEdges src dst A D ∪ blockEdges src dst B D := by
    ext e
    rw [Finset.mem_union]
    exact ⟨hEnds e, fun h => h.elim (fun he => blockEdges_mono_left src dst hAC he)
      (fun he => blockEdges_mono_left src dst hBC he)⟩
  rw [hUnion, Finset.card_union_of_disjoint
    (blockEdges_disjoint_left src dst hAB (Finset.disjoint_of_subset_left hAC hCD))] at hLink
  omega

/-- A neighbouring tight block witnesses the fourth region needed to apply
    the split lemma to the opposite link. -/
theorem critical_four_block_transversality
    (minCut : ∀ S : Finset V, S.Nonempty → (∃ v, v ∉ S) →
      4 ≤ (cutEdges src dst S).card)
    {A B C L R : Finset V} (hC : Critical src dst C)
    (hA : Tight src dst A) (hB : Tight src dst B)
    (hL : Tight src dst L) (hR : Tight src dst R)
    (hAC : A ⊆ C) (hBC : B ⊆ C) (hAB : Disjoint A B)
    (hCL : Disjoint C L) (hCR : Disjoint C R) (hLR : Disjoint L R)
    (hLink : ∀ D ∈ ({L, R} : Finset (Finset V)), (blockEdges src dst C D).card = 2)
    (hEnds : ∀ D ∈ ({L, R} : Finset (Finset V)), ∀ e ∈ blockEdges src dst C D,
      e ∈ blockEdges src dst A D ∨ e ∈ blockEdges src dst B D) :
    ∀ D ∈ ({L, R} : Finset (Finset V)),
      (blockEdges src dst A D).card = 1 ∧ (blockEdges src dst B D).card = 1 := by
  intro D hD
  rcases Finset.mem_insert.mp hD with h | h
  · subst D
    obtain ⟨r, hr⟩ := tight_nonempty src dst hR
    exact critical_neighbor_splits src dst minCut hC hA hB hL hAC hBC hAB hCL
      ⟨r, fun hc => Finset.disjoint_left.mp hCR hc hr,
        fun hl => Finset.disjoint_left.mp hLR hl hr⟩ (hLink L hD) (hEnds L hD)
  · have he : D = R := Finset.mem_singleton.mp h
    subst D
    obtain ⟨l, hl⟩ := tight_nonempty src dst hL
    exact critical_neighbor_splits src dst minCut hC hA hB hR hAC hBC hAB hCR
      ⟨l, fun hc => Finset.disjoint_left.mp hCL hc hl,
        Finset.disjoint_left.mp hLR hl⟩ (hLink R hD) (hEnds R hD)

section FiniteVertices

variable [Fintype V]

def exterior (C : Finset V) : Finset V := Finset.univ \ C

@[simp] theorem mem_exterior {C : Finset V} {v : V} :
    v ∈ exterior C ↔ v ∉ C := by
  simp [exterior]

theorem cutEdges_eq_blockEdges_exterior (C : Finset V) :
    cutEdges src dst C = blockEdges src dst C (exterior C) := by
  ext e
  simp [cutEdges, blockEdges, crossesBoundary, joinsBlocks]

theorem cutEdges_exterior (C : Finset V) :
    cutEdges src dst (exterior C) = cutEdges src dst C := by
  ext e
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, crossesBoundary,
    mem_exterior, not_not]
  tauto

theorem tight_exterior {C : Finset V} (hC : Tight src dst C) :
    Tight src dst (exterior C) := by
  simpa [Tight, cutEdges_exterior] using hC

variable [DecidableEq E]


/-- The two end links account for the entire cut by cardinality. -/
theorem boundary_eq_end_links {A B C : Finset V} (hC : Tight src dst C)
    (hAC : A ⊆ C) (hBC : B ⊆ C) (hAB : Disjoint A B)
    (hA : (blockEdges src dst A (exterior C)).card = 2)
    (hB : (blockEdges src dst B (exterior C)).card = 2) :
    blockEdges src dst A (exterior C) ∪ blockEdges src dst B (exterior C) =
      cutEdges src dst C := by
  classical
  have hExt : Disjoint A (exterior C) :=
    Finset.disjoint_left.mpr fun _ ha he => (mem_exterior.mp he) (hAC ha)
  apply Finset.eq_of_subset_of_card_le
  · rw [cutEdges_eq_blockEdges_exterior]
    exact Finset.union_subset (blockEdges_mono_left src dst hAC)
      (blockEdges_mono_left src dst hBC)
  · rw [Finset.card_union_of_disjoint (blockEdges_disjoint_left src dst hAB hExt), hA, hB]
    exact le_of_eq hC

/-- All four cells have one edge. The local assumptions are exactly the link
    counts and block relationships supplied by the adjoining cycle quotients. -/
theorem critical_transversality_of_link_counts
    (minCut : ∀ S : Finset V, S.Nonempty → (∃ v, v ∉ S) →
      4 ≤ (cutEdges src dst S).card)
    {A B C L R : Finset V} (hC : Critical src dst C)
    (hA : Tight src dst A) (hB : Tight src dst B)
    (hL : Tight src dst L) (hR : Tight src dst R)
    (hAC : A ⊆ C) (hBC : B ⊆ C) (hAB : Disjoint A B)
    (hCL : Disjoint C L) (hCR : Disjoint C R) (hLR : Disjoint L R)
    (hEndA : (blockEdges src dst A (exterior C)).card = 2)
    (hEndB : (blockEdges src dst B (exterior C)).card = 2)
    (hLink : ∀ D ∈ ({L, R} : Finset (Finset V)), (blockEdges src dst C D).card = 2) :
    ∀ D ∈ ({L, R} : Finset (Finset V)),
      (blockEdges src dst A D).card = 1 ∧ (blockEdges src dst B D).card = 1 := by
  apply critical_four_block_transversality src dst minCut hC hA hB hL hR
    hAC hBC hAB hCL hCR hLR hLink
  intro D hD e he
  have hCD : Disjoint C D := by
    rcases Finset.mem_insert.mp hD with h | h
    · simpa [h] using hCL
    · simpa [Finset.mem_singleton.mp h] using hCR
  have hExt : D ⊆ exterior C :=
    fun _ hd => mem_exterior.mpr fun hc => Finset.disjoint_left.mp hCD hc hd
  have hCut : e ∈ cutEdges src dst C := by
    rw [cutEdges_eq_blockEdges_exterior]
    simp only [blockEdges, Finset.mem_filter, Finset.mem_univ, true_and, joinsBlocks] at he ⊢
    exact he.elim (fun h => Or.inl ⟨h.1, hExt h.2⟩) (fun h => Or.inr ⟨h.1, hExt h.2⟩)
  rw [← boundary_eq_end_links src dst hC.1 hAC hBC hAB hEndA hEndB, Finset.mem_union] at hCut
  have transfer {X : Finset V} (hXC : X ⊆ C)
      (hx : e ∈ blockEdges src dst X (exterior C)) : e ∈ blockEdges src dst X D := by
    simp only [blockEdges, Finset.mem_filter, Finset.mem_univ, true_and, joinsBlocks] at he hx ⊢
    rcases hx with ⟨hs, _⟩ | ⟨ht, _⟩ <;> rcases he with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact Or.inl ⟨hs, hd⟩
    · exact (Finset.disjoint_left.mp hCD (hXC hs) hd).elim
    · exact (Finset.disjoint_left.mp hCD (hXC ht) hd).elim
    · exact Or.inr ⟨ht, hd⟩
  exact hCut.elim (fun h => Or.inl (transfer hAC h)) (fun h => Or.inr (transfer hBC h))

end FiniteVertices

/-- A tight cut admits four distinct ports, indexed by the original edge IDs. -/
noncomputable def fourPorts {C : Finset V} (hC : Tight src dst C) :
    Fin 4 ≃ ↥(cutEdges src dst C) :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hC)).symm

/-- Two enumerations of a tight cut differ only by a port permutation. -/
theorem fourPorts_perm {C : Finset V} (p q : Fin 4 ≃ ↥(cutEdges src dst C)) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, p i = q (σ i) := by
  exact ⟨p.trans q.symm, fun i => (q.apply_symm_apply (p i)).symm⟩

end AIMath.TSP

#print axioms AIMath.TSP.critical_neighbor_at_most_one
#print axioms AIMath.TSP.fourPorts
#print axioms AIMath.TSP.fourPorts_perm
#print axioms AIMath.TSP.critical_four_block_transversality
#print axioms AIMath.TSP.critical_transversality_of_link_counts
