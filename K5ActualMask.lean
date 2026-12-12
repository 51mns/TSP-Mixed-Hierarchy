import K5GraphSupport

namespace TSPK5

open AIMath.TSP

theorem checker_lookup (m : List ℕ) (a b : Fin 5) (i : Fin 6)
    (h : (edgeAt i.val).1 = a.val ∧ (edgeAt i.val).2 = b.val) :
    edgeMultiplicity m a.val b.val = m.getD i.val 0 := by
  have hf : ∀ (a b : Fin 5) (i : Fin 6),
      (edgeAt i.val).1 = a.val ∧ (edgeAt i.val).2 = b.val →
      (List.range 6).find? (fun i =>
        let (u, v) := edgeAt i
        (a.val == u && b.val == v) || (a.val == v && b.val == u)) = some i.val := by
    decide
  unfold edgeMultiplicity
  rw [hf a b i h]

theorem checker_lookup_symm (m : List ℕ) (u v : ℕ) :
    edgeMultiplicity m u v = edgeMultiplicity m v u := by
  unfold edgeMultiplicity
  congr 1
  congr 1
  funext i
  obtain ⟨a, b⟩ := edgeAt i
  simp [Bool.and_comm, Bool.or_comm]

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {src dst : E → V} {r : V} {S : Finset V}
variable (q : K5Quotient src dst r S)

omit [DecidableEq E] in
theorem graphOutcomeVector_between (cert : Certificate) (valid : validCertificate cert = true)
    (o : Outcome cert) (a b : Child) (h : a ≠ b) :
    (graphOutcomeVector q cert valid o
      (q.edgeBetween a.succ b.succ (K5Quotient.succ_ne h))).val =
      edgeMultiplicity (outcomeTerm cert o).multiplicities a.succ.val b.succ.val := by
  have sorted (u v : Child) (huv : u < v) :
      (graphOutcomeVector q cert valid o
        (q.edgeBetween u.succ v.succ (K5Quotient.succ_ne (ne_of_lt huv)))).val =
        edgeMultiplicity (outcomeTerm cert o).multiplicities u.succ.val v.succ.val := by
    let pair : ChildPair := ⟨(u, v), huv⟩
    let i := checkerChildPairs.symm pair
    have hpair : checkerChildPair i = pair := checkerChildPairs.apply_symm_apply pair
    have he : (checkerGraphEdges q i).val =
        q.edgeBetween u.succ v.succ (K5Quotient.succ_ne (ne_of_lt huv)) := by
      change (graphEdgeOfPair q (checkerChildPair i)).val = _
      rw [hpair]
      rfl
    have hout := graphOutcomeVector_at q cert valid o i
    rw [he] at hout
    have hvals := checkerChildPair_vals i
    rw [hpair] at hvals
    have hget := checker_lookup (outcomeTerm cert o).multiplicities u.succ v.succ i hvals
    rw [hget, ← outcomeVector_val cert valid o i, hout]
  rcases lt_or_gt_of_ne h with hh | hh
  · exact sorted a b hh
  · rw [q.edgeBetween_symm _ _ (K5Quotient.succ_ne h)]
    rw [checker_lookup_symm]
    exact sorted b a hh

omit [DecidableEq E] in
/-- When the graph uses the K5 chart's canonical port orders, the finite
    certificate's predicted child masks are exactly the inherited parent
    bits and the parities of the actual chosen edge IDs. -/
theorem certificate_graph_child_mask
    (singletonsTight : ∀ v, Tight src dst {v}) (size : 2 ≤ S.card)
    (ports : CriticalPorts src dst r)
    (parentOrder : ports S q.parent = q.parentPorts)
    (childOrder : ∀ a, ports (q.children a).val (q.children a).property.1 = q.childPorts a)
    (cert : Certificate) (valid : validCertificate cert = true) (o : Outcome cert) (a : Child) :
    childMaskAfter src dst r singletonsTight q.parent size ports (q.children a)
      (outcomeRootMask cert o) (graphOutcomeVector q cert valid o) =
      outcomeChildMask cert a o := by
  classical
  funext b
  let C := q.children a
  let e := (ports C.val C.property.1 b).val
  let neighbor : Fin 5 := a.succ.succAbove b
  have hEdge : e = q.edgeBetween a.succ neighbor (Fin.ne_succAbove a.succ b) := by
    change (ports (q.children a).val (q.children a).property.1 b).val = _
    rw [childOrder a, q.childPorts_val]
  by_cases hz : neighbor = 0
  · have hb : b = 0 := by
      have hn := Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero a)
      exact Fin.succAbove_right_injective (hz.trans hn.symm)
    have parentEdge : e = (q.parentPorts a).val := by
      rw [hEdge, q.parentPorts_val]
      have he : a.succ ≠ (0 : Fin 5) := Fin.succ_ne_zero a
      calc
        q.edgeBetween a.succ neighbor (Fin.ne_succAbove a.succ b) =
            q.edgeBetween a.succ 0 he := by subst b; simp [neighbor, hz]
        _ = _ := q.edgeBetween_symm _ _ he
    have heCut : e ∈ cutEdges src dst S := parentEdge.symm ▸ (q.parentPorts a).property
    have hnot : ¬ Interchild src dst r S e :=
      fun h => interchild_not_boundary src dst r h heCut
    have hInherited :
        inheritedParentPort src dst r singletonsTight q.parent size ports C b hnot =
          q.parentPorts a := Subtype.ext parentEdge
    have haBit := (child_inherited_port_is_parent_bit cert a o).symm
    rw [← hb] at haBit
    change (childMaskAfter src dst r singletonsTight q.parent size ports C
      (outcomeRootMask cert o) (graphOutcomeVector q cert valid o)) b = _
    simpa [childMaskAfter, parentOrder, hnot, hInherited, e] using haBit
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hz
    have han : a ≠ j := by
      intro he
      apply Fin.ne_succAbove a.succ b
      exact (congrArg Fin.succ he).trans hj
    have eqE : e = q.edgeBetween a.succ j.succ (K5Quotient.succ_ne han) := by
      rw [hEdge]
      congr
      exact hj.symm
    have hjoin := (Finset.mem_filter.mp
      (q.edgeBetween_mem a.succ j.succ (K5Quotient.succ_ne han))).2
    have hOwned : Interchild src dst r S e := by
      refine ⟨C, q.children j, fun he => han (q.children.injective he), ?_⟩
      rw [eqE]
      exact hjoin
    have hmult := graphOutcomeVector_between q cert valid o a j han
    rw [← eqE] at hmult
    change (childMaskAfter src dst r singletonsTight q.parent size ports C
      (outcomeRootMask cert o) (graphOutcomeVector q cert valid o)) b = _
    rw [outcomeChildMask_bit]
    change Interchild src dst r S (ports C.val C.property.1 b).val at hOwned
    simp only [childMaskAfter, dif_pos hOwned]
    change decide ((graphOutcomeVector q cert valid o e).val % 2 = 1) =
      portOdd (outcomeTerm cert o).multiplicities a.succ.val neighbor.val
    rw [← hj]
    simp [portOdd, hmult]
    by_cases h : edgeMultiplicity (outcomeTerm cert o).multiplicities
      (a.val + 1) (j.val + 1) % 2 = 1 <;> simp [h]

end TSPK5

#print axioms TSPK5.graphOutcomeVector_between
#print axioms TSPK5.certificate_graph_child_mask
