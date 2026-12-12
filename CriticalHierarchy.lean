import CriticalCuts
import Hierarchy
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

namespace AIMath.TSP

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable (src dst : E → V) (r : V)

def RootedCritical (S : Finset V) : Prop :=
  r ∉ S ∧ Critical src dst S

def CriticalChild (S T : Finset V) : Prop :=
  RootedCritical src dst r T ∧ T ⊂ S ∧
    ∀ U, RootedCritical src dst r U → T ⊆ U → U ⊂ S → U = T

theorem rootedCritical_laminar {S T : Finset V}
    (hS : RootedCritical src dst r S) (hT : RootedCritical src dst r T)
    {v : V} (hvS : v ∈ S) (hvT : v ∈ T) : S ⊆ T ∨ T ⊆ S := by
  by_contra! hn
  exact hS.2.2 T hT.2.1
    ⟨⟨v, hvS, hvT⟩, Finset.not_subset.mp hn.1, Finset.not_subset.mp hn.2,
      ⟨r, hS.1, hT.1⟩⟩

theorem rootedCritical_singleton {v : V} (hvr : v ≠ r)
    (hTight : Tight src dst {v}) : RootedCritical src dst r {v} := by
  refine ⟨fun hr => hvr (Finset.mem_singleton.mp hr).symm, hTight, ?_⟩
  intro T _ hCross
  obtain ⟨a, ha, haT⟩ := hCross.1
  obtain ⟨b, hb, hbT⟩ := hCross.2.1
  have eq : b = a := (Finset.mem_singleton.mp hb).trans (Finset.mem_singleton.mp ha).symm
  exact hbT (eq ▸ haT)

/-- The complement of the root is the top critical set when the root
    has four incident copies. -/
theorem rootedCritical_top [Fintype V] (hRoot : Tight src dst {r}) :
    RootedCritical src dst r (exterior {r}) := by
  refine ⟨by simp, tight_exterior src dst hRoot, ?_⟩
  intro T _ hCross
  obtain ⟨a, ha, haOut⟩ := hCross.2.2.1
  obtain ⟨b, hbOut, hb⟩ := hCross.2.2.2
  have eq : b = a := by
    simp only [mem_exterior, not_not, Finset.mem_singleton] at haOut hbOut
    exact hbOut.trans haOut.symm
  exact hb (eq ▸ ha)

theorem criticalChildren_eq_of_intersect {S T U : Finset V}
    (hT : CriticalChild src dst r S T) (hU : CriticalChild src dst r S U)
    {v : V} (hvT : v ∈ T) (hvU : v ∈ U) : T = U := by
  rcases rootedCritical_laminar src dst r hT.1 hU.1 hvT hvU with h | h
  · exact (hT.2.2 U hU.1 h hU.2.1).symm
  · exact hU.2.2 T hT.1 h hT.2.1

/-- Maximal proper rooted critical subsets partition every nonsingleton
    rooted critical set. Each vertex supplies a singleton candidate. -/
theorem criticalChild_partition
    (singletonsTight : ∀ v : V, Tight src dst {v}) {S : Finset V}
    (hS : RootedCritical src dst r S) (hSize : 2 ≤ S.card)
    {v : V} (hv : v ∈ S) :
    ∃! T, CriticalChild src dst r S T ∧ v ∈ T := by
  classical
  let candidates := S.powerset.filter
    (fun T => RootedCritical src dst r T ∧ T ⊂ S ∧ v ∈ T)
  have hSingleton : ({v} : Finset V) ⊆ S := by simpa using hv
  have hProper : ({v} : Finset V) ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hSingleton, ?_⟩
    intro he
    rw [← he, Finset.card_singleton] at hSize
    omega
  have hNonempty : candidates.Nonempty := by
    refine ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSingleton, ?_⟩⟩
    exact ⟨rootedCritical_singleton src dst r
      (fun eq => hS.1 (eq ▸ hv)) (singletonsTight v), hProper, Finset.mem_singleton_self v⟩
  obtain ⟨T, hT, hMax⟩ := Finset.exists_max_image candidates Finset.card hNonempty
  obtain ⟨hCrit, hSmall, hvt⟩ := (Finset.mem_filter.mp hT).2
  have hChild : CriticalChild src dst r S T := by
    refine ⟨hCrit, hSmall, ?_⟩
    intro U hU hTU hUS
    have hu : U ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.ssubset_iff_subset_ne.mp hUS).1, hU, hUS, hTU hvt⟩
    exact (Finset.eq_of_subset_of_card_le hTU (hMax U hu)).symm
  exact ⟨T, ⟨hChild, hvt⟩, fun U hU =>
    criticalChildren_eq_of_intersect src dst r hU.1 hChild hU.2 hvt⟩

/-- A proper rooted critical subset lies in the child containing any one
    of its vertices. -/
theorem rootedCritical_subset_child {S T U : Finset V} {x : V}
    (hT : RootedCritical src dst r T) (hTS : T ⊂ S)
    (hU : CriticalChild src dst r S U) (hxT : x ∈ T) (hxU : x ∈ U) :
    T ⊆ U := by
  rcases rootedCritical_laminar src dst r hT hU.1 hxT hxU with h | h
  · exact h
  · exact (hU.2.2 T hT h hTS).le

/-- An original edge away from the root is assigned to exactly one
    interchild quotient. Here only its endpoints are used, so parallel edge
    IDs share a cluster but each remains a separate assigned edge. -/
theorem unique_interchild_cluster [Fintype V]
    (singletonsTight : ∀ v : V, Tight src dst {v}) {x y : V}
    (hxy : x ≠ y) (hx : x ≠ r) (hy : y ≠ r) :
    ∃! S, RootedCritical src dst r S ∧
      ∃ A B, CriticalChild src dst r S A ∧ CriticalChild src dst r S B ∧
        x ∈ A ∧ y ∈ B ∧ A ≠ B := by
  classical
  let F := (Finset.univ : Finset V).powerset.filter (RootedCritical src dst r)
  have hF (S : Finset V) : S ∈ F ↔ RootedCritical src dst r S := by
    simp [F]
  have hTop := rootedCritical_top src dst r (singletonsTight r)
  have hxTop : x ∈ exterior ({r} : Finset V) := by simpa using hx
  have hyTop : y ∈ exterior ({r} : Finset V) := by simpa using hy
  obtain ⟨S, ⟨hSF, hxS, hyS, hleast⟩, _⟩ :=
    TSPHierarchy.unique_owner F x y ⟨exterior {r}, (hF _).2 hTop, hxTop, hyTop⟩
      (fun T hTF U hUF hxT hxU =>
        rootedCritical_laminar src dst r ((hF T).1 hTF) ((hF U).1 hUF) hxT hxU)
  have hS := (hF S).1 hSF
  have hsize : 2 ≤ S.card := by
    have hsub : ({x, y} : Finset V) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxS
      · exact hyS
    have hcard := Finset.card_le_card hsub
    simpa [hxy] using hcard
  obtain ⟨A, ⟨hA, hxA⟩, _⟩ := criticalChild_partition src dst r singletonsTight hS hsize hxS
  obtain ⟨B, ⟨hB, hyB⟩, _⟩ := criticalChild_partition src dst r singletonsTight hS hsize hyS
  have hAB : A ≠ B := by
    intro he
    have hsubset := hleast A ((hF A).2 hA.1) hxA (he.symm ▸ hyB)
    exact (Finset.ssubset_iff_subset_ne.mp hA.2.1).2
      (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hA.2.1).1 hsubset)
  refine ⟨S, ⟨hS, A, B, hA, hB, hxA, hyB, hAB⟩, ?_⟩
  rintro T ⟨hT, C, D, hC, hD, hxC, hyD, hCD⟩
  have hST := hleast T ((hF T).2 hT)
    ((Finset.ssubset_iff_subset_ne.mp hC.2.1).1 hxC)
    ((Finset.ssubset_iff_subset_ne.mp hD.2.1).1 hyD)
  by_contra hTS
  have hSproper := Finset.ssubset_iff_subset_ne.mpr ⟨hST, Ne.symm hTS⟩
  have hSC := rootedCritical_subset_child src dst r hS hSproper hC hxS hxC
  exact hCD (criticalChildren_eq_of_intersect src dst r hC hD (hSC hyS) hyD)

/-- Every cluster owning a boundary edge is a strict ancestor of that
    boundary, so decreasing cluster size processes the owner first. -/
theorem boundary_owner_strict_ancestor {C S : Finset V} {x y : V}
    (hC : RootedCritical src dst r C) (hS : RootedCritical src dst r S)
    (hxC : x ∈ C) (hyC : y ∉ C) (hxS : x ∈ S) (hyS : y ∈ S) :
    C ⊂ S := by
  rcases rootedCritical_laminar src dst r hC hS hxC hxS with h | h
  · exact (Finset.ssubset_iff_of_subset h).2 ⟨y, hyS, hyC⟩
  · exact (hyC (h hyS)).elim

end AIMath.TSP

#print axioms AIMath.TSP.rootedCritical_laminar
#print axioms AIMath.TSP.criticalChild_partition
#print axioms AIMath.TSP.unique_interchild_cluster
#print axioms AIMath.TSP.boundary_owner_strict_ancestor
