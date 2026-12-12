import CriticalCuts
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace AIMath.TSP
open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E]

def boundaryDegree (src dst : E → V) (m : E → ℕ) (S : Finset V) : ℕ :=
  ∑ e ∈ cutEdges src dst S, m e

def internalMass (src dst : E → V) (m : E → ℕ) (S : Finset V) : ℕ :=
  ∑ e, if src e ∈ S ∧ dst e ∈ S then m e else 0

/-- A loop contributes twice, as required by the degree convention. -/
def degree (src dst : E → V) (m : E → ℕ) (v : V) : ℕ :=
  ∑ e, ((if src e = v then m e else 0) + (if dst e = v then m e else 0))

variable (src dst : E → V) (m : E → ℕ)

theorem singleton_boundary_degree (loopless : ∀ e, src e ≠ dst e) (v : V) :
    boundaryDegree src dst m {v} = degree src dst m v := by
  simp only [boundaryDegree, cutEdges, Finset.sum_filter, degree]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : src e = v <;> by_cases ht : dst e = v
  · exact False.elim (loopless e (hs.trans ht.symm))
  · simp [crossesBoundary, hs, ht]
  · simp [crossesBoundary, hs, ht]
  · simp [crossesBoundary, hs, ht]

/-- Every internal edge copy contributes twice and every boundary copy once. -/
theorem weighted_handshake (S : Finset V) :
    (∑ v ∈ S, degree src dst m v) =
      boundaryDegree src dst m S + 2 * internalMass src dst m S := by
  simp only [degree, boundaryDegree, cutEdges, Finset.sum_filter, internalMass]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_add_distrib]
  simp only [eq_comm, Finset.sum_ite_eq']
  by_cases hs : src e ∈ S <;> by_cases ht : dst e ∈ S <;>
    simp [crossesBoundary, hs, ht, two_mul]

theorem boundary_even_of_degrees_even (S : Finset V)
    (h : ∀ v ∈ S, degree src dst m v % 2 = 0) :
    boundaryDegree src dst m S % 2 = 0 := by
  have hs : (∑ v ∈ S, degree src dst m v) % 2 = 0 := by
    rw [Finset.sum_nat_mod]
    simp [Finset.sum_congr rfl h]
  rw [weighted_handshake src dst m S] at hs
  omega

/-- The port enumeration is a bijection on edge IDs, including parallel copies. -/
theorem boundaryDegree_eq_port_sum {S : Finset V}
    (p : Fin 4 ≃ ↥(cutEdges src dst S)) :
    boundaryDegree src dst m S = ∑ i, m (p i).val := by
  rw [p.sum_comp (fun e => m e.val)]
  exact (Finset.sum_subtype (cutEdges src dst S) (fun _ => Iff.rfl) m)

theorem positive_even_boundary_of_ports {S : Finset V}
    (p : Fin 4 ≃ ↥(cutEdges src dst S))
    (hp : (∑ i, m (p i).val % 2) % 2 = 0)
    (hn : ∃ i, 0 < m (p i).val) :
    0 < boundaryDegree src dst m S ∧ boundaryDegree src dst m S % 2 = 0 := by
  rw [boundaryDegree_eq_port_sum src dst m p]
  constructor
  · obtain ⟨i, hi⟩ := hn
    have hle : m (p i).val ≤ ∑ j, m (p j).val :=
      Finset.single_le_sum (f := fun j => m (p j).val)
        (fun j _ => Nat.zero_le (m (p j).val)) (Finset.mem_univ i)
    exact lt_of_lt_of_le hi hle
  · rw [Finset.sum_nat_mod]
    exact hp

/-- At a singleton, the propagated boundary invariant is the vertex invariant. -/
theorem positive_even_degree_of_singleton_ports
    (loopless : ∀ e, src e ≠ dst e) (v : V)
    (p : Fin 4 ≃ ↥(cutEdges src dst {v}))
    (hp : (∑ i, m (p i).val % 2) % 2 = 0)
    (hn : ∃ i, 0 < m (p i).val) :
    0 < degree src dst m v ∧ degree src dst m v % 2 = 0 := by
  rw [← singleton_boundary_degree src dst m loopless v]
  exact positive_even_boundary_of_ports src dst m p hp hn

theorem singleton_tight_of_degree_four (loopless : ∀ e, src e ≠ dst e)
    (v : V) (h : degree src dst (fun _ => 1) v = 4) : Tight src dst {v} := by
  rw [← singleton_boundary_degree src dst (fun _ => 1) loopless] at h
  simpa [Tight, boundaryDegree] using h

end AIMath.TSP

#print axioms AIMath.TSP.weighted_handshake
#print axioms AIMath.TSP.boundary_even_of_degrees_even
#print axioms AIMath.TSP.positive_even_degree_of_singleton_ports
