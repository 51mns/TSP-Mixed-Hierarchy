import K5ActualMask
import K5RootLaw
import OutcomeTransfer
import TransferTransport

namespace TSPK5
open AIMath.TSP
open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {src dst : E → V} {r : V} {S : Finset V}
variable (q : K5Quotient src dst r S)

/-- A row of the finite K5 table supplies a graph-level local transfer
    when the computed child mask laws satisfy their designated invariants. -/
noncomputable def certificateGraphTransfer
    (singletonsTight : ∀ v, Tight src dst {v}) (size : 2 ≤ S.card)
    (ports : CriticalPorts src dst r)
    (parentOrder : ports S q.parent = q.parentPorts)
    (childOrder : ∀ a, ports (q.children a).val (q.children a).property.1 = q.childPorts a)
    (selectedClass : GraphChild src dst r S → Fin 3)
    (cert : Certificate) (valid : validCertificate cert = true)
    (childGood : ∀ a, GoodMaskLaw (selectedClass (q.children a)) (childOutcomeLaw cert a)) :
    LocalTransferLaw (rootOutcomeLaw cert) selectedClass
      (childMaskAfter src dst r singletonsTight q.parent size ports)
      (fun (m : Multiplicities E) (e : {e // Interchild src dst r S e}) => (m e.val).val)
      (fun _ m => QuotientConnected src dst r (fun e => (m e).val) S) := by
  classical
  let emit := graphOutcomeVector q cert valid
  let next := childMaskAfter src dst r singletonsTight q.parent size ports
  let use (m : Multiplicities E) (e : {e // Interchild src dst r S e}) := (m e.val).val
  let legal (_ : Mask) (m : Multiplicities E) := QuotientConnected src dst r (fun e => (m e).val) S
  let w : LocalTransferLaw (rootOutcomeLaw cert) selectedClass
      (fun i p o => next i p (emit o)) (fun o e => use (emit o) e) (fun p o => legal p (emit o)) :=
    LocalTransferLaw.ofOutcomes (outcomeProbability cert) (outcomeRootMask cert)
      (rootOutcomeLaw cert) selectedClass _ _ _
      (fun o => le_of_lt (valid_certificate_outcome_probability_positive cert valid o))
      (fun _ => rfl)
      (fun o _ => certificate_graph_quotient_connected q cert valid o)
      (by
        intro i
        obtain ⟨a, rfl⟩ := q.children.surjective i
        have heq : (fun m => ∑ o : Outcome cert, if (next (q.children a)
            (outcomeRootMask cert o) (emit o)) = m then outcomeProbability cert o else 0) =
            childOutcomeLaw cert a := by
          funext m
          apply Finset.sum_congr rfl
          intro o _
          have h := certificate_graph_child_mask q singletonsTight size ports parentOrder childOrder
            cert valid o a
          simp [next, emit, h]
        rw [heq]
        exact childGood a)
      (fun e => certificate_graph_edge_budget q cert valid e)
  exact w.pushOutcome emit next use legal (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ h => h)

def childLabelList (d : Child → Fin 3) : List ℕ :=
  [(d 0).val, (d 1).val, (d 2).val, (d 3).val]

theorem childLabelList_getD (d : Child → Fin 3) (a : Child) :
    (childLabelList d).getD a.val 3 = (d a).val := by
  fin_cases a <;> rfl

theorem canonicalKey_mem (root : Fin 3) (d : Child → Fin 3) :
    (root.val, childLabelList d) ∈ allKeys := by
  unfold allKeys
  refine List.mem_flatMap.mpr ⟨root.val, List.mem_range.mpr root.isLt, ?_⟩
  refine List.mem_flatMap.mpr ⟨(d 0).val, List.mem_range.mpr (d 0).isLt, ?_⟩
  refine List.mem_flatMap.mpr ⟨(d 1).val, List.mem_range.mpr (d 1).isLt, ?_⟩
  refine List.mem_flatMap.mpr ⟨(d 2).val, List.mem_range.mpr (d 2).isLt, ?_⟩
  exact List.mem_map.mpr ⟨(d 3).val, List.mem_range.mpr (d 3).isLt, rfl⟩

theorem k5CanonicalTransfer
    (singletonsTight : ∀ v, Tight src dst {v}) (size : 2 ≤ S.card)
    (ports : CriticalPorts src dst r)
    (parentOrder : ports S q.parent = q.parentPorts)
    (childOrder : ∀ a, ports (q.children a).val (q.children a).property.1 = q.childPorts a)
    (selectedClass : GraphChild src dst r S → Fin 3)
    {p : MaskLaw} (hp : GoodMaskLaw 2 p) :
    Nonempty (LocalTransferLaw p selectedClass
      (childMaskAfter src dst r singletonsTight q.parent size ports)
      (fun (m : Multiplicities E) (e : {e // Interchild src dst r S e}) => (m e.val).val)
      (fun _ m => QuotientConnected src dst r (fun e => (m e).val) S)) := by
  let d := fun a => selectedClass (q.children a)
  have basis (i : Fin 3) : Nonempty (LocalTransferLaw
      (classLaw (certificateRootClasses i.val)) selectedClass
      (childMaskAfter src dst r singletonsTight q.parent size ports)
      (fun (m : Multiplicities E) (e : {e // Interchild src dst r S e}) => (m e.val).val)
      (fun _ m => QuotientConnected src dst r (fun e => (m e).val) S)) := by
    obtain ⟨cert, _, he, valid⟩ := certificate_exists_for_every_input _ (canonicalKey_mem i d)
    have hroot : cert.root = i.val := congrArg Prod.fst he
    have hlabels : cert.labels = childLabelList d := congrArg Prod.snd he
    have hchild (a : Child) : GoodMaskLaw (selectedClass (q.children a)) (childOutcomeLaw cert a) := by
      apply valid_certificate_child_goodMaskLaw cert valid
      rw [hlabels, childLabelList_getD]
    have w := certificateGraphTransfer q singletonsTight size ports parentOrder childOrder
      selectedClass cert valid hchild
    have hlaw := valid_certificate_root_law cert valid
    rw [hroot] at hlaw
    exact ⟨hlaw ▸ w⟩
  obtain ⟨A⟩ := basis 0
  obtain ⟨B⟩ := basis 1
  obtain ⟨C⟩ := basis 2
  exact ⟨LocalTransferLaw.ofCanonicalVertices hp A B C⟩

/-- Native chart of the K5 node. All other clusters can retain arbitrary
    cut enumerations while using this one-node transfer. -/
noncomputable def canonicalK5Ports : CriticalPorts src dst r :=
  localChartPorts src dst r q.parentPorts
    (reindexChildPorts src dst r q.children q.childPorts)

theorem k5CanonicalTransfer_native
    (singletonsTight : ∀ v, Tight src dst {v}) (size : 2 ≤ S.card)
    (selectedClass : GraphChild src dst r S → Fin 3) {p : MaskLaw} (hp : GoodMaskLaw 2 p) :
    Nonempty (LocalTransferLaw p selectedClass
      (childMaskAfter src dst r singletonsTight q.parent size (canonicalK5Ports q))
      (fun (m : Multiplicities E) (e : {e // Interchild src dst r S e}) => (m e.val).val)
      (fun _ m => QuotientConnected src dst r (fun e => (m e).val) S)) := by
  apply k5CanonicalTransfer q singletonsTight size (canonicalK5Ports q) _ _ selectedClass hp
  · simp [canonicalK5Ports]
  · intro a
    simp only [canonicalK5Ports, localChartPorts_child, reindexChildPorts_apply]

end TSPK5

#print axioms TSPK5.certificateGraphTransfer
#print axioms TSPK5.k5CanonicalTransfer
#print axioms TSPK5.k5CanonicalTransfer_native
