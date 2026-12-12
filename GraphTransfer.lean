import LocalTransfer
import CriticalHierarchy
import DegreeParity
import SelectedConnectivity
import Mathlib.Data.Fintype.Powerset

namespace AIMath.TSP
open Relation
open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable (src dst : E → V) (r : V)

abbrev GraphChild (S : Finset V) := {C : Finset V // CriticalChild src dst r S C}

theorem GraphChild.subset {S : Finset V} (C : GraphChild src dst r S) : C.val ⊆ S :=
  (Finset.ssubset_iff_subset_ne.mp C.property.2.1).1

theorem GraphChild.card_lt {S : Finset V} (C : GraphChild src dst r S) :
    C.val.card < S.card := Finset.card_lt_card C.property.2.1

theorem GraphChild.eq_of_common_vertex {S : Finset V} {A B : GraphChild src dst r S}
    {v : V} (ha : v ∈ A.val) (hb : v ∈ B.val) : A = B :=
  Subtype.ext (criticalChildren_eq_of_intersect src dst r A.property B.property ha hb)

def Interchild (S : Finset V) (e : E) : Prop :=
  ∃ A B : GraphChild src dst r S, A ≠ B ∧ joinsBlocks src dst A.val B.val e

theorem interchild_in_cluster {S : Finset V} {e : E}
    (h : Interchild src dst r S e) : src e ∈ S ∧ dst e ∈ S := by
  obtain ⟨A, B, _, h | h⟩ := h
  · exact ⟨GraphChild.subset src dst r A h.1, GraphChild.subset src dst r B h.2⟩
  · exact ⟨GraphChild.subset src dst r B h.2, GraphChild.subset src dst r A h.1⟩

theorem interchild_not_boundary {S : Finset V} {e : E}
    (h : Interchild src dst r S e) : e ∉ cutEdges src dst S := by
  obtain ⟨hs, hd⟩ := interchild_in_cluster src dst r h
  simp [cutEdges, crossesBoundary, hs, hd]

theorem child_cut_from_parent_or_interchild
    (singletonsTight : ∀ v, Tight src dst {v}) {S : Finset V}
    (hS : RootedCritical src dst r S) (hsize : 2 ≤ S.card)
    (C : GraphChild src dst r S) {e : E} (h : e ∈ cutEdges src dst C.val) :
    e ∈ cutEdges src dst S ∨ Interchild src dst r S e := by
  have hC := GraphChild.subset src dst r C
  have side (u v : V) (hu : u ∈ C.val) (hv : v ∉ C.val)
      (hends : (src e = u ∧ dst e = v) ∨ (dst e = u ∧ src e = v)) :
      e ∈ cutEdges src dst S ∨ Interchild src dst r S e := by
    by_cases hvS : v ∈ S
    · obtain ⟨D, ⟨hD, hvD⟩, _⟩ :=
        criticalChild_partition src dst r singletonsTight hS hsize hvS
      have hne : C ≠ (⟨D, hD⟩ : GraphChild src dst r S) := by
        intro heq
        exact hv ((congrArg Subtype.val heq).symm ▸ hvD)
      refine Or.inr ⟨C, ⟨D, hD⟩, hne, ?_⟩
      rcases hends with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · exact Or.inl ⟨hs.symm ▸ hu, hd.symm ▸ hvD⟩
      · exact Or.inr ⟨hd.symm ▸ hu, hs.symm ▸ hvD⟩
    · apply Or.inl
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hends with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · exact Or.inl ⟨hs.symm ▸ hC hu, hd.symm ▸ hvS⟩
      · exact Or.inr ⟨hd.symm ▸ hC hu, hs.symm ▸ hvS⟩
  rcases (Finset.mem_filter.mp h).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact side (src e) (dst e) hu hv (Or.inl ⟨rfl, rfl⟩)
  · exact side (dst e) (src e) hu hv (Or.inr ⟨rfl, rfl⟩)

/-- Quotient adjacency carries a positive original edge ID. -/
def graphChildAdj (mult : E → ℕ) {S : Finset V}
    (A B : GraphChild src dst r S) : Prop :=
  A ≠ B ∧ ∃ e, 0 < mult e ∧ joinsBlocks src dst A.val B.val e

def QuotientConnected (mult : E → ℕ) (S : Finset V) : Prop :=
  ∀ A B : GraphChild src dst r S, ReflTransGen (graphChildAdj src dst r mult) A B

theorem quotientConnected_congr {m n : E → ℕ} {S : Finset V}
    (agree : ∀ e, Interchild src dst r S e → n e = m e)
    (conn : QuotientConnected src dst r m S) :
    QuotientConnected src dst r n S := by
  intro A B
  apply ReflTransGen.mono _ (conn A B)
  rintro X Y ⟨hne, e, hpos, hjoin⟩
  exact ⟨hne, e, by rwa [agree e ⟨X, Y, hne, hjoin⟩], hjoin⟩

/-- Connectivity of every selected interchild quotient lifts to connectivity
    inside any cluster, by induction on the number of original vertices. -/
theorem connected_inside_of_quotients
    (singletonsTight : ∀ v, Tight src dst {v}) (mult : E → ℕ)
    (hquot : ∀ S, RootedCritical src dst r S → 2 ≤ S.card →
      QuotientConnected src dst r mult S)
    {S : Finset V} (hS : RootedCritical src dst r S) :
    ∀ x y, x ∈ S → y ∈ S →
      ReflTransGen (TSPHierarchy.inside (selectedEdge src dst mult) (fun v => v ∈ S)) x y := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro x y hx hy
    by_cases hxy : x = y
    · subst y
      exact .refl
    have hsize : 2 ≤ S.card := by
      have hsub : ({x, y} : Finset V) ⊆ S := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      simpa [hxy] using Finset.card_le_card hsub
    have cover (v : V) (hv : v ∈ S) :
        ∃ C : GraphChild src dst r S, v ∈ C.val := by
      obtain ⟨C, ⟨hC, hvC⟩, _⟩ :=
        criticalChild_partition src dst r singletonsTight hS hsize hv
      exact ⟨⟨C, hC⟩, hvC⟩
    let part (v : V) : GraphChild src dst r S :=
      if hv : v ∈ S then (cover v hv).choose else (cover x hx).choose
    have belongs (v : V) (hv : v ∈ S) : v ∈ (part v).val := by
      simp only [part, dif_pos hv]
      exact (cover v hv).choose_spec
    apply TSPHierarchy.lift_inside (selectedEdge src dst mult) part
      (graphChildAdj src dst r mult) _ _ (hquot S hS hsize (part x) (part y)) x y hx hy rfl rfl
    · intro u v hu hv he
      have bu := belongs u hu
      have bv := belongs v hv
      rw [← he] at bv
      have hchild := ih (part u).val (part u).property.2.1 (part u).property.1 u v bu bv
      exact TSPHierarchy.path_mono _ (fun _ h => GraphChild.subset src dst r (part u) h) hchild
    · rintro A B ⟨_, e, hpos, hab | hab⟩
      · have hs := GraphChild.subset src dst r A hab.1
        have hd := GraphChild.subset src dst r B hab.2
        exact ⟨src e, dst e, hs, hd,
          GraphChild.eq_of_common_vertex src dst r (belongs _ hs) hab.1,
          GraphChild.eq_of_common_vertex src dst r (belongs _ hd) hab.2,
          e, hpos, Or.inl ⟨rfl, rfl⟩⟩
      · have hd := GraphChild.subset src dst r A hab.1
        have hs := GraphChild.subset src dst r B hab.2
        exact ⟨dst e, src e, hd, hs,
          GraphChild.eq_of_common_vertex src dst r (belongs _ hd) hab.1,
          GraphChild.eq_of_common_vertex src dst r (belongs _ hs) hab.2,
          e, hpos, Or.inr ⟨rfl, rfl⟩⟩

theorem globally_connected_of_quotients [Fintype V]
    (singletonsTight : ∀ v, Tight src dst {v}) (mult : E → ℕ)
    (hquot : ∀ S, RootedCritical src dst r S → 2 ≤ S.card →
      QuotientConnected src dst r mult S)
    (rootEdge : ∃ e ∈ cutEdges src dst {r}, 0 < mult e) :
    ∀ x y, ReflTransGen (selectedEdge src dst mult) x y := by
  have hTop := rootedCritical_top src dst r (singletonsTight r)
  obtain ⟨e, he, hm⟩ := rootEdge
  have he' : (src e = r ∧ dst e ≠ r) ∨ (dst e = r ∧ src e ≠ r) := by
    simpa [crossesBoundary] using (Finset.mem_filter.mp he).2
  have attach : ∃ u, u ≠ r ∧ selectedEdge src dst mult r u := by
    rcases he' with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact ⟨dst e, ht, e, hm, Or.inl ⟨hs, rfl⟩⟩
    · exact ⟨src e, hs, e, hm, Or.inr ⟨ht, rfl⟩⟩
  obtain ⟨u, hu, hru⟩ := attach
  have fromRoot (v : V) : ReflTransGen (selectedEdge src dst mult) r v := by
    by_cases hv : v = r
    · subst v
      exact .refl
    · have hu' : u ∈ exterior ({r} : Finset V) := by simpa using hu
      have hv' : v ∈ exterior ({r} : Finset V) := by simpa using hv
      exact (ReflTransGen.single hru).trans
        ((connected_inside_of_quotients src dst r singletonsTight mult hquot hTop u v hu' hv').mono
          (fun _ _ h => h.2.2))
  intro x y
  have rx := fromRoot x
  have xr : ReflTransGen (selectedEdge src dst mult) x r := by
    induction rx with
    | refl => exact .refl
    | tail _ h ih => exact (ReflTransGen.single (selectedEdge_symm src dst mult h)).trans ih
  exact xr.trans (fromRoot y)

def graphMask {S : Finset V} (ports : Fin 4 ≃ ↥(cutEdges src dst S))
    (mult : E → ℕ) : Mask :=
  maskOf (fun i => mult (ports i).val)

theorem even_boundary_of_graphMask {S : Finset V} (ports : Fin 4 ≃ ↥(cutEdges src dst S))
    (mult : E → ℕ) (h : EvenMask (graphMask src dst ports mult)) :
    boundaryDegree src dst mult S % 2 = 0 := by
  have hp := (evenMask_maskOf_iff (fun i => mult (ports i).val)).mp h
  rw [boundaryDegree_eq_port_sum src dst mult ports, Finset.sum_nat_mod]
  exact hp

end AIMath.TSP

#print axioms AIMath.TSP.child_cut_from_parent_or_interchild
#print axioms AIMath.TSP.connected_inside_of_quotients
#print axioms AIMath.TSP.globally_connected_of_quotients
#print axioms AIMath.TSP.even_boundary_of_graphMask
