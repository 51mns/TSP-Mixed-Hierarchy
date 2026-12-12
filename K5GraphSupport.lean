import K5Quotient
import K5SemanticBits
import NodeTransfer

namespace TSPK5

open AIMath.TSP
open Relation
open scoped BigOperators

abbrev ChildPair := {p : Child × Child // p.1 < p.2}

def checkerChildPair (i : Fin 6) : ChildPair := by
  have h : ∀ i : Fin 6,
      1 ≤ (edgeAt i.val).1 ∧ (edgeAt i.val).1 < (edgeAt i.val).2 ∧
        (edgeAt i.val).2 ≤ 4 := by decide
  let u := (edgeAt i.val).1
  let v := (edgeAt i.val).2
  have hi := h i
  exact ⟨(⟨u - 1, by dsimp [u, v] at *; omega⟩, ⟨v - 1, by dsimp [v] at *; omega⟩),
    by change u - 1 < v - 1; dsimp [u, v] at *; omega⟩

theorem checkerChildPair_vals : ∀ i : Fin 6,
    (edgeAt i.val).1 = (checkerChildPair i).val.1.val + 1 ∧
      (edgeAt i.val).2 = (checkerChildPair i).val.2.val + 1 := by decide

noncomputable def checkerChildPairs : Fin 6 ≃ ChildPair :=
  Equiv.ofBijective checkerChildPair (by decide)

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {src dst : E → V} {r : V} {S : Finset V}
variable (q : K5Quotient src dst r S)

/-- The six numeric certificate coordinates refer to the six original
    edge IDs between pairs of distinct child blocks. -/
noncomputable def graphEdgeOfPair (p : ChildPair) : {e // Interchild src dst r S e} :=
  let a := p.val.1
  let b := p.val.2
  let h := K5Quotient.succ_ne (ne_of_lt p.property)
  ⟨q.edgeBetween a.succ b.succ h,
    (q.interchild_iff_childPair _).2 ⟨a, b, p.property, rfl⟩⟩

omit [DecidableEq E] in
theorem graphEdgeOfPair_joins (p : ChildPair) :
    joinsBlocks src dst (q.children p.val.1).val (q.children p.val.2).val
      (graphEdgeOfPair q p).val :=
  (Finset.mem_filter.mp (q.edgeBetween_mem _ _ (K5Quotient.succ_ne (ne_of_lt p.property)))).2

omit [DecidableEq E] in
theorem graphEdgeOfPair_injective : Function.Injective (graphEdgeOfPair q) := by
  intro p s hp
  have he : (graphEdgeOfPair q p).val = (graphEdgeOfPair q s).val := congrArg Subtype.val hp
  obtain ⟨left, right⟩ := q.childPairEdge_injective p.property s.property he
  exact Subtype.ext (Prod.ext left right)

omit [DecidableEq E] in
theorem graphEdgeOfPair_surjective : Function.Surjective (graphEdgeOfPair q) := by
  intro e
  obtain ⟨a, b, h, he⟩ := (q.interchild_iff_childPair e.val).1 e.property
  exact ⟨⟨(a, b), h⟩, Subtype.ext he.symm⟩

noncomputable def checkerGraphEdges : Fin 6 ≃ {e // Interchild src dst r S e} :=
  checkerChildPairs.trans
    (Equiv.ofBijective (graphEdgeOfPair q) ⟨graphEdgeOfPair_injective q, graphEdgeOfPair_surjective q⟩)

omit [DecidableEq E] in
theorem checkerGraphEdges_joins (i : Fin 6) :
    joinsBlocks src dst (q.children (checkerChildPair i).val.1).val
      (q.children (checkerChildPair i).val.2).val (checkerGraphEdges q i).val :=
  graphEdgeOfPair_joins q (checkerChildPair i)

noncomputable def graphOutcomeVector (cert : Certificate) (valid : validCertificate cert = true)
    (o : Outcome cert) : Multiplicities E :=
  embedOwned src dst r S (fun e => outcomeVector cert valid o ((checkerGraphEdges q).symm e))

omit [DecidableEq E] in
theorem graphOutcomeVector_at (cert : Certificate) (valid : validCertificate cert = true)
    (o : Outcome cert) (i : Fin 6) :
    graphOutcomeVector q cert valid o (checkerGraphEdges q i).val = outcomeVector cert valid o i := by
  simp [graphOutcomeVector]

omit [DecidableEq E] in
theorem certificate_graph_edge_budget (cert : Certificate) (valid : validCertificate cert = true)
    (e : {e // Interchild src dst r S e}) :
    (∑ o : Outcome cert, outcomeProbability cert o *
      ((graphOutcomeVector q cert valid o e.val).val : ℚ)) ≤ 2 / 3 := by
  let i := (checkerGraphEdges q).symm e
  have he : checkerGraphEdges q i = e := (checkerGraphEdges q).apply_symm_apply e
  rw [← he]
  simp only [graphOutcomeVector_at, outcomeVector_val]
  exact certificate_expected_edge_bound cert valid i

omit [DecidableEq E] in
theorem certificate_graph_quotient_connected (cert : Certificate)
    (valid : validCertificate cert = true) (o : Outcome cert) :
    QuotientConnected src dst r (fun e => (graphOutcomeVector q cert valid o e).val) S := by
  let adj := childAdjacency (outcomeTerm cert o).multiplicities
  let actual := graphChildAdj src dst r (fun e => (graphOutcomeVector q cert valid o e).val) (S := S)
  have maps (a b : Child) (h : adj a b) : actual (q.children a) (q.children b) := by
    obtain ⟨j, hj, hpos, hends⟩ := h
    let i : Fin 6 := ⟨j, hj⟩
    let u := (checkerChildPair i).val.1
    let v := (checkerChildPair i).val.2
    have huv : u < v := (checkerChildPair i).property
    have vals := checkerChildPair_vals i
    have hGraph := checkerGraphEdges_joins q i
    have hm : 0 < (graphOutcomeVector q cert valid o (checkerGraphEdges q i).val).val := by
      rw [graphOutcomeVector_at, outcomeVector_val]
      exact hpos
    have hab : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
      rcases hends with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨Fin.ext (by have := vals.1; dsimp [u, i] at *; omega),
          Fin.ext (by have := vals.2; dsimp [v, i] at *; omega)⟩
      · exact Or.inr ⟨Fin.ext (by have := vals.1; dsimp [u, i] at *; omega),
          Fin.ext (by have := vals.2; dsimp [v, i] at *; omega)⟩
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← ha, ← hb]
      exact ⟨fun h => (ne_of_lt huv) (q.children.injective h),
        (checkerGraphEdges q i).val, hm, hGraph⟩
    · rw [← ha, ← hb]
      exact ⟨fun h => (ne_of_lt huv) (q.children.injective h.symm),
        (checkerGraphEdges q i).val, hm,
        hGraph.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  have reach (a b : Child) : ReflTransGen actual (q.children a) (q.children b) := by
    have hp := valid_certificate_outcomes_reachable cert valid o a b
    induction hp with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (maps _ _ e)
  intro A B
  exact (q.children.apply_symm_apply A) ▸ (q.children.apply_symm_apply B) ▸
    reach (q.children.symm A) (q.children.symm B)

end TSPK5

#print axioms TSPK5.certificate_graph_edge_budget
#print axioms TSPK5.certificate_graph_quotient_connected
