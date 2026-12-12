import CriticalCuts
import Hierarchy

namespace AIMath.TSP

open Relation

variable {V E : Type*}

/-- Adjacency in the support of the labelled multiplicity vector. -/
def selectedEdge (src dst : E → V) (mult : E → ℕ) (u v : V) : Prop :=
  ∃ e, 0 < mult e ∧ ((src e = u ∧ dst e = v) ∨ (dst e = u ∧ src e = v))

theorem selectedEdge_symm (src dst : E → V) (mult : E → ℕ) :
    Symmetric (selectedEdge src dst mult) := by
  rintro u v ⟨e, he, h | h⟩
  · exact ⟨e, he, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨e, he, Or.inl ⟨h.2, h.1⟩⟩

/-- The selected quotient contains exactly the adjacencies witnessed by
    positive original edge IDs with endpoints inside this cluster. -/
def selectedQuotient (src dst : E → V) (mult : E → ℕ) (S : V → Prop)
    {k : ℕ} (part : V → Fin k) (a b : Fin k) : Prop :=
  ∃ u v, S u ∧ S v ∧ part u = a ∧ part v = b ∧ selectedEdge src dst mult u v

/-- A hierarchy of quotient-support connectivity witnesses. -/
inductive SelectedHierarchy (src dst : E → V) (mult : E → ℕ) : (V → Prop) → Prop where
  | leaf (v : V) : SelectedHierarchy src dst mult (fun u => u = v)
  | node {S : V → Prop} {k : ℕ} (part : V → Fin k)
      (conn : ∀ a b, ReflTransGen (selectedQuotient src dst mult S part) a b)
      (children : ∀ i : Fin k, SelectedHierarchy src dst mult (fun v => S v ∧ part v = i)) :
      SelectedHierarchy src dst mult S

theorem SelectedHierarchy.lift {src dst : E → V} {mult : E → ℕ} {S : V → Prop}
    (h : SelectedHierarchy src dst mult S) :
    TSPHierarchy.ConnectedHierarchy (selectedEdge src dst mult) S := by
  induction h with
  | leaf v => exact .leaf v
  | @node S k part conn _ ih =>
    exact .node k part (selectedQuotient src dst mult S part) (fun _ _ h => h) conn ih

variable [DecidableEq V] [Fintype E]

theorem SelectedHierarchy.connected_from_root
    {src dst : E → V} {mult : E → ℕ} (r : V)
    (h : SelectedHierarchy src dst mult (fun v => v ≠ r))
    (hroot : ∃ e ∈ cutEdges src dst {r}, 0 < mult e) :
    ∀ v, ReflTransGen (selectedEdge src dst mult) r v := by
  obtain ⟨e, he, hm⟩ := hroot
  have he' := (Finset.mem_filter.mp he).2
  have hcross : (src e = r ∧ dst e ≠ r) ∨ (dst e = r ∧ src e ≠ r) := by
    simpa [crossesBoundary] using he'
  have attach : ∃ u, u ≠ r ∧ selectedEdge src dst mult r u := by
    rcases hcross with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact ⟨dst e, ht, e, hm, Or.inl ⟨hs, rfl⟩⟩
    · exact ⟨src e, hs, e, hm, Or.inr ⟨ht, rfl⟩⟩
  obtain ⟨u, hu, hru⟩ := attach
  intro v
  by_cases hv : v = r
  · rw [hv]
  · have path := TSPHierarchy.internally_connected _ h.lift u v hu hv
    exact (ReflTransGen.single hru).trans (path.mono (fun _ _ hab => hab.2.2))

theorem SelectedHierarchy.spanning_connected
    {src dst : E → V} {mult : E → ℕ} (r : V)
    (h : SelectedHierarchy src dst mult (fun v => v ≠ r))
    (hroot : ∃ e ∈ cutEdges src dst {r}, 0 < mult e) :
    ∀ u v, ReflTransGen (selectedEdge src dst mult) u v := by
  intro u v
  have ru := h.connected_from_root r hroot u
  have rv := h.connected_from_root r hroot v
  have ur : ReflTransGen (selectedEdge src dst mult) u r := by
    induction ru with
    | refl => exact .refl
    | tail _ he ih => exact (ReflTransGen.single (selectedEdge_symm src dst mult he)).trans ih
  exact ur.trans rv

end AIMath.TSP

#print axioms AIMath.TSP.SelectedHierarchy.spanning_connected
