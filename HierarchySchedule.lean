import CriticalHierarchy
import Mathlib.Data.Finset.Card

namespace AIMath.TSP

variable {V E : Type*} [DecidableEq V] [Fintype E] [Fintype V]
variable (src dst : E → V) (r : V)

/-- The finite family of rooted critical regions, represented as a finset. -/
noncomputable def rootedCriticalFamily : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (RootedCritical src dst r)

/-- The zero-based rank counts strict ancestors, ordered by decreasing size. -/
noncomputable def criticalStageRank (S : Finset V) : ℕ := by
  classical
  exact (rootedCriticalFamily src dst r).filter (fun T => S.card < T.card) |>.card

/-- Stage zero is reserved for edges incident to the distinguished root. -/
noncomputable def criticalStage (S : Finset V) : ℕ :=
  criticalStageRank src dst r S * (Fintype.card (Finset V) + 1) +
    (Fintype.equivFin (Finset V) S).val + 1

theorem criticalStageRank_lt_of_card_lt {C S : Finset V}
    (hC : RootedCritical src dst r C) (hS : RootedCritical src dst r S)
    (hsize : C.card < S.card) :
    criticalStageRank src dst r S < criticalStageRank src dst r C := by
  classical
  let F := rootedCriticalFamily src dst r
  let largeS := F.filter (fun T => S.card < T.card)
  let largeC := F.filter (fun T => C.card < T.card)
  have hSF : S ∈ F := by
    simp [F, rootedCriticalFamily, hS]
  have hCF : C ∈ F := by
    simp [F, rootedCriticalFamily, hC]
  have hsub : largeS ⊆ largeC := by
    intro T hT
    simp only [largeS, largeC, Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, lt_trans hsize hT.2⟩
  have hSlargeC : S ∈ largeC := by
    simp [largeC, hSF, hsize]
  have hSnotLargeS : S ∉ largeS := by
    simp [largeS, hSF]
  have hss : largeS ⊂ largeC :=
    (Finset.ssubset_iff_of_subset hsub).2 ⟨S, hSlargeC, hSnotLargeS⟩
  have hcard := Finset.card_lt_card hss
  simpa [criticalStageRank, F, largeS, largeC] using hcard

/-- Every strict ancestor is scheduled before the region it contains. -/
theorem criticalStage_lt_of_strict_ancestor {C S : Finset V}
    (hC : RootedCritical src dst r C) (hS : RootedCritical src dst r S)
    (hCS : C ⊂ S) :
    criticalStage src dst r S < criticalStage src dst r C := by
  have hsize : C.card < S.card := Finset.card_lt_card hCS
  have hrank := criticalStageRank_lt_of_card_lt src dst r hC hS hsize
  simp only [criticalStage]
  have hcode : (Fintype.equivFin (Finset V) C).val < Fintype.card (Finset V) :=
    (Fintype.equivFin (Finset V) C).2
  have hcodeS : (Fintype.equivFin (Finset V) S).val < Fintype.card (Finset V) :=
    (Fintype.equivFin (Finset V) S).2
  have hbase : 0 < Fintype.card (Finset V) + 1 := by omega
  have hrankNat : criticalStageRank src dst r S + 1 ≤ criticalStageRank src dst r C := by omega
  nlinarith

/-- Every rooted critical set below the exterior has a unique immediate
    rooted critical parent. -/
theorem critical_parent_exists_unique
    (singletonsTight : ∀ v : V, Tight src dst {v})
    {C : Finset V} (hC : RootedCritical src dst r C)
    (hCtop : C ≠ exterior {r}) :
    ∃! S, RootedCritical src dst r S ∧ CriticalChild src dst r S C := by
  classical
  let F := (Finset.univ : Finset V).powerset.filter (RootedCritical src dst r)
  let candidates := F.filter (fun S => C ⊂ S)
  have hF (S : Finset V) : S ∈ F ↔ RootedCritical src dst r S := by
    simp [F]
  have hCext : C ⊆ exterior ({r} : Finset V) := by
    intro v hv
    simp only [mem_exterior, Finset.mem_singleton]
    intro hvr
    exact hC.1 (hvr ▸ hv)
  have hCproper : C ⊂ exterior ({r} : Finset V) := by
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hCext, hCtop⟩
  have hTop : RootedCritical src dst r (exterior {r}) :=
    rootedCritical_top src dst r (singletonsTight r)
  have hCandidates : candidates.Nonempty := by
    refine ⟨exterior {r}, Finset.mem_filter.mpr ⟨(hF _).2 hTop, hCproper⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image candidates Finset.card hCandidates
  have hSmem := Finset.mem_filter.mp hS
  have hScrit := (hF S).1 hSmem.1
  have hChild : CriticalChild src dst r S C := by
    refine ⟨hC, hSmem.2, ?_⟩
    intro U hU hCU hUS
    by_contra hne
    have hUC : C ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hCU, Ne.symm hne⟩
    have hUmem : U ∈ candidates := by
      exact Finset.mem_filter.mpr ⟨(hF U).2 hU, hUC⟩
    have hminCard := hmin U hUmem
    have hlt := Finset.card_lt_card hUS
    omega
  refine ⟨S, ⟨hScrit, hChild⟩, ?_⟩
  intro T hT
  obtain ⟨v, hv⟩ := tight_nonempty src dst hC.2.1
  rcases rootedCritical_laminar src dst r hT.1 hScrit
      (hT.2.2.1.1 hv) (hChild.2.1.1 hv) with hTS | hST
  · by_contra hne
    have hTproper : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hne⟩
    have hTC := hChild.2.2 T hT.1 hT.2.2.1.1 hTproper
    have hbad : C ⊂ C := by simpa [hTC] using hT.2.2.1
    exact (Finset.ssubset_iff_subset_ne.mp hbad).2 rfl
  · by_contra hne
    have hSproper : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hST, fun he => hne he.symm⟩
    have hSC := hT.2.2.2 S hScrit hChild.2.1.1 hSproper
    have hbad : C ⊂ C := by simpa [hSC] using hChild.2.1
    exact (Finset.ssubset_iff_subset_ne.mp hbad).2 rfl

/-- A scheduled edge is either a root edge at stage zero or an edge owned
    by the unique smallest critical region separating its endpoints. -/
inductive ScheduledEdgeOwner (e : E) : Type where
  | root (incident : src e = r ∨ dst e = r)
  | interchild (srcAway : src e ≠ r) (dstAway : dst e ≠ r)
      (distinct : src e ≠ dst e)
      (owner : ∃! S, RootedCritical src dst r S ∧
        ∃ A B, CriticalChild src dst r S A ∧ CriticalChild src dst r S B ∧
          src e ∈ A ∧ dst e ∈ B ∧ A ≠ B)

namespace ScheduledEdgeOwner

noncomputable def stage {e : E} : ScheduledEdgeOwner src dst r e → ℕ
  | .root _ => 0
  | .interchild _ _ _ owner => criticalStage src dst r owner.choose

theorem root_stage {e : E} (h : src e = r ∨ dst e = r) :
    stage (src := src) (dst := dst) (r := r) (.root h) = 0 := rfl

theorem interchild_stage_pos {e : E}
    (hsrc : src e ≠ r) (hdst : dst e ≠ r) (hxy : src e ≠ dst e)
    (owner : ∃! S, RootedCritical src dst r S ∧
      ∃ A B, CriticalChild src dst r S A ∧ CriticalChild src dst r S B ∧
        src e ∈ A ∧ dst e ∈ B ∧ A ≠ B) :
    0 < stage (src := src) (dst := dst) (r := r)
      (.interchild hsrc hdst hxy owner) := by
  simp [stage, criticalStage]

/-- The endpoint assumptions supplied by the graph ensure every edge has a
    root or interchild owner. Parallel edges retain their own edge identifiers. -/
theorem exists_of_no_loops
    (singletonsTight : ∀ v : V, Tight src dst {v})
    (noLoops : ∀ e : E, src e ≠ dst e) (e : E) :
    Nonempty (ScheduledEdgeOwner src dst r e) := by
  classical
  by_cases hroot : src e = r ∨ dst e = r
  · exact ⟨.root hroot⟩
  · have hsrc : src e ≠ r := fun h => hroot (Or.inl h)
    have hdst : dst e ≠ r := fun h => hroot (Or.inr h)
    exact ⟨.interchild hsrc hdst (noLoops e)
      (unique_interchild_cluster src dst r singletonsTight
        (noLoops e) hsrc hdst)⟩

/-- If a critical region is crossed by an edge owned at a larger region,
    the owner stage is strictly earlier. -/
theorem boundary_owner_stage_earlier {C S : Finset V} {x y : V}
    (hC : RootedCritical src dst r C) (hS : RootedCritical src dst r S)
    (hxC : x ∈ C) (hyC : y ∉ C) (hxS : x ∈ S) (hyS : y ∈ S) :
    criticalStage src dst r S < criticalStage src dst r C := by
  apply criticalStage_lt_of_strict_ancestor src dst r hC hS
  exact boundary_owner_strict_ancestor src dst r hC hS hxC hyC hxS hyS

end ScheduledEdgeOwner

#print axioms AIMath.TSP.criticalStageRank_lt_of_card_lt
#print axioms AIMath.TSP.criticalStage_lt_of_strict_ancestor
#print axioms AIMath.TSP.critical_parent_exists_unique
#print axioms AIMath.TSP.ScheduledEdgeOwner.exists_of_no_loops
#print axioms AIMath.TSP.ScheduledEdgeOwner.boundary_owner_stage_earlier

end AIMath.TSP
