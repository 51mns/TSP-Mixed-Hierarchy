import K5Quotient
import Mathlib.Logic.Equiv.Fin.Basic

namespace AIMath.TSP

variable {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {src dst : E → V} {r : V} {S : Finset V}

/-- Lift an arbitrary permutation of the four successors to `Fin 5`, fixing
zero. -/
def fixZeroLift (e : Fin 4 ≃ Fin 4) : Fin 5 ≃ Fin 5 :=
  { toFun := Fin.cases 0 (fun i => (e i).succ)
    invFun := Fin.cases 0 (fun i => (e.symm i).succ)
    left_inv := by
      intro i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        simp
    right_inv := by
      intro i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        simp }

@[simp] theorem fixZeroLift_zero (e : Fin 4 ≃ Fin 4) : fixZeroLift e 0 = 0 := by
  simp [fixZeroLift]

@[simp] theorem fixZeroLift_succ (e : Fin 4 ≃ Fin 4) (i : Fin 4) :
    fixZeroLift e i.succ = (e i).succ := by
  simp [fixZeroLift]

namespace K5Quotient

variable (q : K5Quotient src dst r S)

private theorem edgeBetween_eq_reindexed (q' : K5Quotient src dst r S)
    (ρ : Fin 5 ≃ Fin 5)
    (hblocks : ∀ i, (q'.blocks i).val = (q.blocks (ρ i)).val)
    (i j : Fin 5) (hij : i ≠ j) :
    edgeBetween q' i j hij = edgeBetween q (ρ i) (ρ j)
      (fun h => hij (ρ.injective h)) := by
  let hρ : ρ i ≠ ρ j := fun h => hij (ρ.injective h)
  have hleft := edgeBetween_mem q' i j hij
  have hright := edgeBetween_mem q (ρ i) (ρ j) hρ
  rw [hblocks i, hblocks j] at hleft
  obtain ⟨_, hone⟩ := Finset.card_eq_one.mp (q.link hρ)
  rw [hone] at hleft hright
  exact (Finset.mem_singleton.mp hleft).trans (Finset.mem_singleton.mp hright).symm

/-- Reordering a K5 chart's four non-exterior blocks realizes any requested
parent-port enumeration. -/
theorem exists_with_parentPorts (q : K5Quotient src dst r S)
    (p : Fin 4 ≃ ↥(cutEdges src dst S)) :
    ∃ q' : K5Quotient src dst r S, q'.parentPorts = p := by
  classical
  let e : Fin 4 ≃ Fin 4 := p.trans q.parentPorts.symm
  let ρ : Fin 5 ≃ Fin 5 := fixZeroLift e
  have hρzero : ρ 0 = 0 := fixZeroLift_zero e
  have hρsucc (i : Fin 4) : ρ i.succ = (q.parentPorts.symm (p i)).succ := by
    simp [ρ, e, fixZeroLift_succ]
  let q' : K5Quotient src dst r S := {
    parent := q.parent
    blocks := ρ.trans q.blocks
    exterior_eq := by
      change (q.blocks (ρ 0)).val = exterior S
      rw [hρzero]
      exact q.exterior_eq
    link := by
      intro i j hij
      change (blockEdges src dst (q.blocks (ρ i)).val (q.blocks (ρ j)).val).card = 1
      exact q.link (fun heq => hij (ρ.injective heq))
  }
  have hblocks (i : Fin 5) : (q'.blocks i).val = (q.blocks (ρ i)).val := rfl
  refine ⟨q', ?_⟩
  ext i
  rw [q'.parentPorts_val]
  have hne : (0 : Fin 5) ≠ i.succ := Fin.ne_succAbove 0 i
  have hedge := edgeBetween_eq_reindexed q q' ρ hblocks 0 i.succ hne
  let oldPort := q.parentPorts.symm (p i)
  have hmemReindexed := q.edgeBetween_mem (ρ 0) (ρ i.succ)
    (fun h => hne (ρ.injective h))
  have hmemDesired := q.edgeBetween_mem 0 oldPort.succ
    (Fin.ne_succAbove 0 oldPort)
  have hmemReindexed' : edgeBetween q (ρ 0) (ρ i.succ)
      (fun h => hne (ρ.injective h)) ∈
        blockEdges src dst (q.blocks 0).val (q.blocks oldPort.succ).val := by
    simpa [hρzero, hρsucc, oldPort] using hmemReindexed
  have hsuc : (0 : Fin 5).succAbove oldPort = oldPort.succ := by
    apply Fin.ext
    simp
  obtain ⟨edge, hsingle⟩ := Finset.card_eq_one.mp (q.link (Fin.ne_succAbove 0 oldPort))
  have hsingle' : blockEdges src dst (q.blocks 0).val
      (q.blocks oldPort.succ).val = {edge} := by
    simpa [hsuc] using hsingle
  rw [hsingle'] at hmemReindexed' hmemDesired
  have hRhs := (Finset.mem_singleton.mp hmemReindexed').trans
    (Finset.mem_singleton.mp hmemDesired).symm
  rw [hRhs] at hedge
  rw [hedge]
  have hport := q.parentPorts_val oldPort
  rw [Equiv.apply_symm_apply] at hport
  exact hport.symm

end K5Quotient
end AIMath.TSP

#print axioms AIMath.TSP.K5Quotient.exists_with_parentPorts
