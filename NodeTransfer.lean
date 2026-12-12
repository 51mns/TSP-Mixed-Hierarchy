import GraphTransfer

namespace AIMath.TSP
open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable (src dst : E → V) (r : V)

/-- Global multiplicity vectors retain the original indexing, even where
    an outcome of a single node uses only a subset of the edges. -/
abbrev Multiplicities (E : Type*) := E → Fin 3

abbrev CriticalPorts :=
  ∀ S : Finset V, RootedCritical src dst r S → Fin 4 ≃ ↥(cutEdges src dst S)

/-- Extend the port chart of one node and its immediate children to a full
    port assignment. Only these entries are consulted by its local law. -/
noncomputable def localChartPorts {S : Finset V}
    (parent : Fin 4 ≃ ↥(cutEdges src dst S))
    (children : (C : GraphChild src dst r S) → Fin 4 ≃ ↥(cutEdges src dst C.val)) :
    CriticalPorts src dst r := by
  classical
  intro T hT
  exact if eq : T = S then eq.symm ▸ parent
    else if child : CriticalChild src dst r S T then children ⟨T, child⟩
    else fourPorts src dst hT.2.1

@[simp] theorem localChartPorts_parent {S : Finset V} (hS : RootedCritical src dst r S)
    (p : Fin 4 ≃ ↥(cutEdges src dst S))
    (children : (C : GraphChild src dst r S) → Fin 4 ≃ ↥(cutEdges src dst C.val)) :
    localChartPorts src dst r p children S hS = p := by
  simp [localChartPorts]

@[simp] theorem localChartPorts_child {S : Finset V}
    (p : Fin 4 ≃ ↥(cutEdges src dst S))
    (children : (C : GraphChild src dst r S) → Fin 4 ≃ ↥(cutEdges src dst C.val))
    (C : GraphChild src dst r S) :
    localChartPorts src dst r p children C.val C.property.1 = children C := by
  have hne := (Finset.ssubset_iff_subset_ne.mp C.property.2.1).2
  simp [localChartPorts, hne, C.property]

noncomputable def reindexChildPorts {S : Finset V} {I : Type*}
    (map : I ≃ GraphChild src dst r S)
    (ports : (i : I) → Fin 4 ≃ ↥(cutEdges src dst (map i).val))
    (C : GraphChild src dst r S) : Fin 4 ≃ ↥(cutEdges src dst C.val) :=
  (map.apply_symm_apply C) ▸ ports (map.symm C)

@[simp] theorem reindexChildPorts_apply {S : Finset V} {I : Type*}
    (map : I ≃ GraphChild src dst r S)
    (ports : (i : I) → Fin 4 ≃ ↥(cutEdges src dst (map i).val)) (i : I) :
    reindexChildPorts src dst r map ports (map i) = ports i := by
  have transport {j : I} (h : j = i) : ((congrArg map h) ▸ ports j) = ports i := by
    subst j
    rfl
  exact transport (map.symm_apply_apply i)

/-- Embed an assignment on the owned copies into the finite global
    multiplicity type used by the conditional sampler. -/
noncomputable def embedOwned (S : Finset V)
    (localUse : {e // Interchild src dst r S e} → Fin 3) : Multiplicities E := by
  classical
  exact fun e => if h : Interchild src dst r S e then localUse ⟨e, h⟩ else 0

@[simp] theorem embedOwned_at {S : Finset V}
    (localUse : {e // Interchild src dst r S e} → Fin 3)
    (e : {e // Interchild src dst r S e}) :
    embedOwned src dst r S localUse e.val = localUse e := by
  simp [embedOwned, e.property]

noncomputable def writeInterchild (S : Finset V) (old : E → ℕ)
    (localUse : Multiplicities E) : E → ℕ := by
  classical
  exact fun e => if Interchild src dst r S e then (localUse e).val else old e

theorem writeInterchild_owned {S : Finset V} (old : E → ℕ) (localUse : Multiplicities E)
    {e : E} (he : Interchild src dst r S e) :
    writeInterchild src dst r S old localUse e = (localUse e).val := by
  simp [writeInterchild, he]

theorem writeInterchild_other {S : Finset V} (old : E → ℕ) (localUse : Multiplicities E)
    {e : E} (he : ¬ Interchild src dst r S e) :
    writeInterchild src dst r S old localUse e = old e := by
  simp [writeInterchild, he]

theorem mask_preserved_of_no_owned_edge {S C : Finset V}
    (p : Fin 4 ≃ ↥(cutEdges src dst C)) (old : E → ℕ) (localUse : Multiplicities E)
    (h : ∀ e ∈ cutEdges src dst C, ¬ Interchild src dst r S e) :
    graphMask src dst p (writeInterchild src dst r S old localUse) =
      graphMask src dst p old := by
  funext i
  simp only [graphMask, maskOf]
  exact congrArg (fun n : ℕ => decide (n % 2 = 1))
    (writeInterchild_other src dst r old localUse (h _ (p i).property))

/-- A boundary crossing outside a processed cluster cannot use a freshly
    assigned edge of that cluster. Laminarity reduces this to endpoint membership. -/
theorem no_interchild_on_non_descendant_boundary {S C : Finset V}
    (hS : RootedCritical src dst r S) (hC : RootedCritical src dst r C)
    (notDescendant : ¬ C ⊂ S) {e : E} (he : e ∈ cutEdges src dst C) :
    ¬ Interchild src dst r S e := by
  intro hi
  obtain ⟨hs, ht⟩ := interchild_in_cluster src dst r hi
  have impossible (u v : V) (hu : u ∈ S) (hv : v ∈ S)
      (hcu : u ∈ C) (hcv : v ∉ C) : False := by
    rcases rootedCritical_laminar src dst r hS hC hu hcu with h | h
    · exact hcv (h hv)
    · have eql : C = S := by
        by_contra hn
        exact notDescendant (Finset.ssubset_iff_subset_ne.mpr ⟨h, hn⟩)
      exact hcv (eql ▸ hv)
  rcases (Finset.mem_filter.mp he).2 with ⟨hcs, hct⟩ | ⟨hct, hcs⟩
  · exact impossible _ _ hs ht hcs hct
  · exact impossible _ _ ht hs hct hcs

theorem no_interchild_between_owners {S T : Finset V}
    (hS : RootedCritical src dst r S) (hT : RootedCritical src dst r T)
    (different : S ≠ T) {e : E} (he : Interchild src dst r S e) :
    ¬ Interchild src dst r T e := by
  intro ht
  have orient (U : Finset V) (hu : Interchild src dst r U e) :
      ∃ A B : GraphChild src dst r U, A ≠ B ∧ src e ∈ A.val ∧ dst e ∈ B.val := by
    obtain ⟨A, B, hab, he | he⟩ := hu
    · exact ⟨A, B, hab, he.1, he.2⟩
    · exact ⟨B, A, Ne.symm hab, he.2, he.1⟩
  obtain ⟨A, B, hab, hxA, hyB⟩ := orient S he
  obtain ⟨C, D, hcd, hxC, hyD⟩ := orient T ht
  have hxS := GraphChild.subset src dst r A hxA
  have hxT := GraphChild.subset src dst r C hxC
  rcases rootedCritical_laminar src dst r hS hT hxS hxT with h | h
  · have hp := Finset.ssubset_iff_subset_ne.mpr ⟨h, different⟩
    have hSC := rootedCritical_subset_child src dst r hS hp C.property hxS hxC
    exact hcd (GraphChild.eq_of_common_vertex src dst r
      (hSC (GraphChild.subset src dst r B hyB)) hyD)
  · have hp := Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm different⟩
    have hTA := rootedCritical_subset_child src dst r hT hp A.property hxT hxA
    exact hab (GraphChild.eq_of_common_vertex src dst r
      (hTA (GraphChild.subset src dst r D hyD)) hyB)

section ChildMask
variable (singletonsTight : ∀ v, Tight src dst {v}) {S : Finset V}
variable (hS : RootedCritical src dst r S) (size : 2 ≤ S.card)
variable (ports : CriticalPorts src dst r)

/-- If a child's port is not local, it has an exact index in the parent's cut. -/
def inheritedParentPort (C : GraphChild src dst r S) (i : Fin 4)
    (h : ¬ Interchild src dst r S (ports C.val C.property.1 i).val) :
    ↥(cutEdges src dst S) :=
  ⟨(ports C.val C.property.1 i).val,
    (child_cut_from_parent_or_interchild src dst r singletonsTight hS size C
      (ports C.val C.property.1 i).property).resolve_right h⟩

noncomputable def childMaskAfter (C : GraphChild src dst r S)
    (incoming : Mask) (localUse : Multiplicities E) : Mask := by
  classical
  exact fun i => if h : Interchild src dst r S (ports C.val C.property.1 i).val
    then decide ((localUse (ports C.val C.property.1 i).val).val % 2 = 1)
    else incoming ((ports S hS).symm
      (inheritedParentPort src dst r singletonsTight hS size ports C i h))

theorem childMaskAfter_actual (C : GraphChild src dst r S) (old : E → ℕ)
    (localUse : Multiplicities E) :
    childMaskAfter src dst r singletonsTight hS size ports C
      (graphMask src dst (ports S hS) old) localUse =
    graphMask src dst (ports C.val C.property.1) (writeInterchild src dst r S old localUse) := by
  classical
  funext i
  unfold childMaskAfter
  by_cases he : Interchild src dst r S (ports C.val C.property.1 i).val
  · simp [he, graphMask, maskOf, writeInterchild]
  · simp [he, graphMask, maskOf, writeInterchild, inheritedParentPort]

end ChildMask

/-- The certificate interface used by the global proof. It names actual
    edges and actual child-port enumerations of the input graph. -/
def HasNodeTransfer [Fintype V] [DecidableEq E] (singletonsTight : ∀ v, Tight src dst {v})
    (ports : CriticalPorts src dst r) (distinguished : Finset V → Fin 3) : Prop :=
  ∀ S (hS : RootedCritical src dst r S) (size : 2 ≤ S.card)
    (p : MaskLaw), GoodMaskLaw (distinguished S) p →
    Nonempty (LocalTransferLaw p (fun C : GraphChild src dst r S => distinguished C.val)
      (childMaskAfter src dst r singletonsTight hS size ports)
      (fun (m : Multiplicities E) (e : {e // Interchild src dst r S e}) => (m e.val).val)
      (fun _ m => QuotientConnected src dst r (fun e => (m e).val) S))

end AIMath.TSP

#print axioms AIMath.TSP.no_interchild_on_non_descendant_boundary
#print axioms AIMath.TSP.no_interchild_between_owners
#print axioms AIMath.TSP.childMaskAfter_actual
