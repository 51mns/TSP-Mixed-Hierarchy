import K5GraphTransfer
import K5Rechart
import GraphPortTransport

namespace AIMath.TSP
open TSPK5

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {src dst : E → V} {r : V} {S : Finset V}

/-- K5 accepts a good incoming law in any pairing class, and each child
    may independently require any of its three pairing classes. -/
theorem K5Quotient.transfer
    (q : K5Quotient src dst r S) (singletonsTight : ∀ v, Tight src dst {v})
    (size : 2 ≤ S.card) (ports : CriticalPorts src dst r)
    (d : GraphChild src dst r S → Fin 3)
    {p : MaskLaw} {rootClass : Fin 3} (hp : GoodMaskLaw rootClass p) :
    Nonempty (LocalTransferLaw p d
      (childMaskAfter src dst r singletonsTight q.parent size ports)
      (fun (m : Multiplicities E) (e : {e // Interchild src dst r S e}) => (m e.val).val)
      (fun _ m => QuotientConnected src dst r (fun e => (m e).val) S)) := by
  obtain ⟨σ, hs⟩ := hp.toCanonical
  obtain ⟨q', hq'⟩ := q.exists_with_parentPorts (σ.symm.trans (ports S q.parent))
  let old := canonicalK5Ports q'
  let toNew (C : GraphChild src dst r S) :=
    (old C.val C.property.1).trans (ports C.val C.property.1).symm
  let chosen (C : GraphChild src dst r S) := (portClassAction (toNew C)).symm (d C)
  obtain ⟨sample⟩ := k5CanonicalTransfer_native q' singletonsTight size chosen hs
  let w := LocalTransferLaw.renameGraphPorts src dst r singletonsTight q'.parent size old ports sample
  have hroot : (old S q'.parent).trans (ports S q'.parent).symm = σ.symm := by
    have hp' : old S q'.parent = q'.parentPorts := by simp [old, canonicalK5Ports]
    rw [hp', hq']
    ext i
    simp
  have hinput : renamedLaw ((old S q'.parent).trans (ports S q'.parent).symm)
      (renamedLaw σ p) = p := by
    rw [hroot]
    exact renamedLaw_cancel σ p
  have houtput : (fun C => portClassAction (toNew C) (chosen C)) = d := by
    funext C
    exact Equiv.apply_symm_apply _ _
  exact ⟨hinput ▸ houtput ▸ w⟩

end AIMath.TSP

#print axioms AIMath.TSP.K5Quotient.transfer
