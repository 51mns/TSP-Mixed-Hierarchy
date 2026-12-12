import GraphTransfer
import CycleQuotient

namespace AIMath.TSP

variable {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable (src dst : E → V) (r : V)

/-- A K5 quotient chart has one exterior block and four critical children.
    Every pair of distinct quotient vertices is joined by exactly one original
    edge ID; the edge ID retains parallel-edge identity and endpoint order is
    immaterial through `joinsBlocks`. -/
structure K5Quotient (S : Finset V) where
  parent : RootedCritical src dst r S
  blocks : Fin 5 ≃ {T : Finset V // T = exterior S ∨ CriticalChild src dst r S T}
  exterior_eq : (blocks 0).val = exterior S
  link : ∀ {i j : Fin 5}, i ≠ j →
    (blockEdges src dst (blocks i).val (blocks j).val).card = 1

namespace K5Quotient

variable {src dst r S}
variable (q : K5Quotient src dst r S)

/-- Choose the unique labelled original edge between two quotient blocks. -/
noncomputable def edgeBetween (i j : Fin 5) (hij : i ≠ j) : E :=
  Classical.choose (Finset.card_eq_one.mp (q.link hij))

omit [DecidableEq E] in
theorem edgeBetween_mem (i j : Fin 5) (hij : i ≠ j) :
    edgeBetween q i j hij ∈ blockEdges src dst (q.blocks i).val (q.blocks j).val := by
  have hs := Classical.choose_spec (Finset.card_eq_one.mp (q.link hij))
  exact hs ▸ Finset.mem_singleton_self _

omit [DecidableEq E] in
/-- Reversing the quotient pair leaves the chosen edge ID unchanged. -/
theorem edgeBetween_symm (i j : Fin 5) (hij : i ≠ j) :
    edgeBetween q i j hij = edgeBetween q j i hij.symm := by
  have hx := edgeBetween_mem q i j hij
  have hy := edgeBetween_mem q j i hij.symm
  rw [blockEdges_symm] at hy
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp (q.link hij)
  rw [he] at hx hy
  exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm

omit [DecidableEq E] in
theorem child_at_succ (i : Fin 4) :
    CriticalChild src dst r S (q.blocks i.succ).val := by
  rcases (q.blocks i.succ).property with hext | hchild
  · have hi : i.succ ≠ (0 : Fin 5) := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hb : q.blocks i.succ = q.blocks 0 :=
      Subtype.ext (hext.trans q.exterior_eq.symm)
    exact (hi (q.blocks.injective hb)).elim
  · exact hchild

/-- The four non-exterior quotient vertices are exactly the graph children. -/
noncomputable def children : Fin 4 ≃ GraphChild src dst r S := by
  classical
  let f : Fin 4 → GraphChild src dst r S := fun i =>
    ⟨(q.blocks i.succ).val, q.child_at_succ i⟩
  have hsurj : Function.Surjective f := by
    intro C
    let i : Fin 5 := q.blocks.symm ⟨C.val, Or.inr C.property⟩
    have hidx : i ≠ 0 := by
      intro hiz
      have hblock : q.blocks i = ⟨C.val, Or.inr C.property⟩ :=
        q.blocks.apply_symm_apply ⟨C.val, Or.inr C.property⟩
      have heq : C.val = exterior S := by
        have := congrArg Subtype.val (hiz ▸ hblock)
        simpa [q.exterior_eq] using this.symm
      have hrC : r ∉ C.val := C.property.1.1
      have hrExt : r ∈ exterior S := mem_exterior.mpr q.parent.1
      exact hrC (heq.symm ▸ hrExt)
    have hval : i.val ≠ 0 := by
      intro hz
      apply hidx
      exact Fin.ext hz
    let j : Fin 4 := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hj : j.succ = i := by
      apply Fin.ext
      dsimp [j]
      omega
    refine ⟨j, ?_⟩
    apply Subtype.ext
    have hblock := q.blocks.apply_symm_apply ⟨C.val, Or.inr C.property⟩
    have hval := congrArg Subtype.val hblock
    change (q.blocks i).val = C.val at hval
    change (q.blocks j.succ).val = C.val
    calc
      (q.blocks j.succ).val = (q.blocks i).val := by rw [hj]
      _ = C.val := hval
  have hinj : Function.Injective f := by
    intro i j hij
    have hb : q.blocks i.succ = q.blocks j.succ := by
      apply Subtype.ext
      exact congrArg (fun C : GraphChild src dst r S => C.val) hij
    have hblocks : i.succ = j.succ := q.blocks.injective hb
    apply Fin.ext
    have hval := congrArg Fin.val hblocks
    simpa using hval
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

omit [DecidableEq E] in
theorem blocks_disjoint {i j : Fin 5} (hij : i ≠ j) :
    Disjoint (q.blocks i).val (q.blocks j).val := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  have hblocks : (q.blocks i).val ≠ (q.blocks j).val := by
    intro he
    exact hij (q.blocks.injective (Subtype.ext he))
  rcases (q.blocks i).property with hext | hchild
  · rcases (q.blocks j).property with hext' | hchild'
    · exact hblocks (hext.trans hext'.symm)
    · exact (mem_exterior.mp (hext ▸ hi))
        ((Finset.ssubset_iff_subset_ne.mp hchild'.2.1).1 hj)
  · rcases (q.blocks j).property with hext | hchild'
    · exact (mem_exterior.mp (hext ▸ hj))
        ((Finset.ssubset_iff_subset_ne.mp hchild.2.1).1 hi)
    · exact hblocks (criticalChildren_eq_of_intersect src dst r hchild hchild' hi hj)

omit [DecidableEq E] in
theorem block_tight (i : Fin 5) : Tight src dst (q.blocks i).val := by
  rcases (q.blocks i).property with hext | hchild
  · rw [hext]
    exact tight_exterior src dst q.parent.2.1
  · exact hchild.1.2.1

omit [DecidableEq E] in
/-- The unique pair edge at a pivot block is a boundary edge of that block. -/
theorem edgeBetween_mem_cut (i j : Fin 5) (hij : i ≠ j) :
    edgeBetween q i j hij ∈ cutEdges src dst (q.blocks i).val := by
  have hj := edgeBetween_mem q i j hij
  have hjoin := (Finset.mem_filter.mp hj).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have hdis := q.blocks_disjoint hij
  rcases hjoin with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · exact Or.inl ⟨hs, fun h => Finset.disjoint_left.mp hdis h ht⟩
  · exact Or.inr ⟨ht, fun h => Finset.disjoint_left.mp hdis h hs⟩

/-- Each block's four cut ports are ordered by its four other vertices in
    increasing `Fin` order (`succAbove`). -/
noncomputable def portsAt (i : Fin 5) : Fin 4 ≃ ↥(cutEdges src dst (q.blocks i).val) := by
  classical
  let f : Fin 4 → ↥(cutEdges src dst (q.blocks i).val) := fun j =>
    ⟨edgeBetween q i (i.succAbove j) (Fin.ne_succAbove i j),
      q.edgeBetween_mem_cut i (i.succAbove j) (Fin.ne_succAbove i j)⟩
  have hinj : Function.Injective f := by
    intro j j' h
    have he : edgeBetween q i (i.succAbove j) (Fin.ne_succAbove i j) =
        edgeBetween q i (i.succAbove j') (Fin.ne_succAbove i j') := congrArg Subtype.val h
    have hj := (Finset.mem_filter.mp
      (edgeBetween_mem q i (i.succAbove j) (Fin.ne_succAbove i j))).2
    have hj' := (Finset.mem_filter.mp
      (edgeBetween_mem q i (i.succAbove j') (Fin.ne_succAbove i j'))).2
    rw [← he] at hj'
    have sameNeighbor (x : V) (hx : x ∈ (q.blocks (i.succAbove j)).val)
        (hy : x ∈ (q.blocks (i.succAbove j')).val) : j = j' := by
      have hne : i.succAbove j = i.succAbove j' := by
        by_contra hne
        exact Finset.disjoint_left.mp (q.blocks_disjoint hne) hx hy
      exact Fin.succAbove_right_injective hne
    rcases hj with ⟨hs, ht⟩ | ⟨ht, hs⟩ <;>
      rcases hj' with ⟨hs', ht'⟩ | ⟨ht', hs'⟩
    · exact sameNeighbor _ ht ht'
    · exact (Finset.disjoint_left.mp (q.blocks_disjoint (Fin.ne_succAbove i j')) hs hs').elim
    · exact (Finset.disjoint_left.mp (q.blocks_disjoint (Fin.ne_succAbove i j)) hs' hs).elim
    · exact sameNeighbor _ hs hs'
  have hcard : Fintype.card (Fin 4) =
      Fintype.card ↥(cutEdges src dst (q.blocks i).val) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact (q.block_tight i).symm
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)

omit [DecidableEq E] in
@[simp] theorem children_val (i : Fin 4) :
    (q.children i).val = (q.blocks i.succ).val := rfl

/-- Parent ports use the same increasing-neighbour convention as `portsAt`.
    The exterior block's cut is identified with the parent cut. -/
noncomputable def parentPorts : Fin 4 ≃ ↥(cutEdges src dst S) := by
  classical
  let p := q.portsAt (0 : Fin 5)
  have heq : cutEdges src dst (q.blocks 0).val = cutEdges src dst S := by
    rw [q.exterior_eq]
    exact cutEdges_exterior src dst S
  let f : Fin 4 → ↥(cutEdges src dst S) := fun i =>
    ⟨(p i).val, heq ▸ (p i).property⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have hval : (p i).val = (p j).val := by
        change (f i).val = (f j).val
        exact congrArg Subtype.val hij
      exact p.injective (Subtype.ext hval)
    · intro e
      obtain ⟨i, hi⟩ := p.surjective ⟨e.val, heq.symm ▸ e.property⟩
      refine ⟨i, ?_⟩
      apply Subtype.ext
      change (p i).val = e.val
      exact congrArg Subtype.val hi
  exact Equiv.ofBijective f hbij

/-- A child cut uses the increasing order of all quotient vertices except
    that child, including the parent exterior as the first possible neighbour. -/
noncomputable def childPorts (i : Fin 4) :
    Fin 4 ≃ ↥(cutEdges src dst (q.children i).val) := by
  simpa only [children_val] using q.portsAt i.succ

omit [DecidableEq E] in
@[simp] theorem parentPorts_val (a : Fin 4) :
    (q.parentPorts a).val =
      edgeBetween q 0 a.succ (Fin.ne_succAbove (0 : Fin 5) a) := by
  simp [parentPorts, portsAt]

omit [DecidableEq E] in
@[simp] theorem childPorts_val (i a : Fin 4) :
    (q.childPorts i a).val =
      edgeBetween q i.succ (i.succ.succAbove a) (Fin.ne_succAbove i.succ a) := by
  simp [childPorts, portsAt]

theorem succ_ne {i j : Fin 4} (h : i ≠ j) : i.succ ≠ j.succ :=
  fun he => h (Fin.succ_injective _ he)

omit [DecidableEq E] in
theorem children_disjoint {i j : Fin 4} (h : i ≠ j) :
    Disjoint (q.children i).val (q.children j).val :=
  q.blocks_disjoint (succ_ne h)

omit [DecidableEq E] in
/-- Distinct increasing child pairs have distinct labelled K5 edges. -/
theorem childPairEdge_injective {i j i' j' : Fin 4}
    (hij : i < j) (hij' : i' < j')
    (he : edgeBetween q i.succ j.succ (succ_ne (ne_of_lt hij)) =
      edgeBetween q i'.succ j'.succ (succ_ne (ne_of_lt hij'))) :
    i = i' ∧ j = j' := by
  have hjoin := (Finset.mem_filter.mp
    (edgeBetween_mem q i.succ j.succ (succ_ne (ne_of_lt hij)))).2
  have hjoin' := (Finset.mem_filter.mp
    (edgeBetween_mem q i'.succ j'.succ (succ_ne (ne_of_lt hij')))).2
  rw [← he] at hjoin'
  have same (a b : Fin 4) {v : V}
      (ha : v ∈ (q.blocks a.succ).val) (hb : v ∈ (q.blocks b.succ).val) : a = b := by
    by_contra hne
    exact Finset.disjoint_left.mp (q.children_disjoint hne) ha hb
  rcases hjoin with ⟨hs, ht⟩ | ⟨ht, hs⟩ <;>
    rcases hjoin' with ⟨hs', ht'⟩ | ⟨ht', hs'⟩
  · exact ⟨same i i' hs hs', same j j' ht ht'⟩
  · have hi := same i j' hs hs'
    have hj := same j i' ht ht'
    subst i'
    subst j'
    omega
  · have hj := same j i' hs hs'
    have hi := same i j' ht ht'
    subst i'
    subst j'
    omega
  · exact ⟨same i i' ht ht', same j j' hs hs'⟩

omit [DecidableEq E] in
/-- The edges owned by a node are precisely the six unique links between its
    four child blocks. The index order is canonical; `i < j` selects each
    unordered pair once. -/
theorem interchild_iff_childPair (e : E) :
    Interchild src dst r S e ↔
      ∃ i j : Fin 4, ∃ hij : i < j,
        e = edgeBetween q i.succ j.succ (succ_ne (ne_of_lt hij)) := by
  classical
  constructor
  · rintro ⟨A, B, hAB, hjoin⟩
    let i := q.children.symm A
    let j := q.children.symm B
    have hij : i ≠ j := by
      intro heq
      apply hAB
      exact (q.children.apply_symm_apply A).symm.trans
        ((congrArg q.children heq).trans (q.children.apply_symm_apply B))
    have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
    have hAi : (q.blocks i.succ).val = A.val := by
      change (q.children i).val = A.val
      exact congrArg Subtype.val (q.children.apply_symm_apply A)
    have hBj : (q.blocks j.succ).val = B.val := by
      change (q.children j).val = B.val
      exact congrArg Subtype.val (q.children.apply_symm_apply B)
    have hmem : e ∈ blockEdges src dst (q.blocks i.succ).val (q.blocks j.succ).val := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hAi, hBj]
      exact hjoin
    have heEdge : edgeBetween q i.succ j.succ hne ∈
        blockEdges src dst (q.blocks i.succ).val (q.blocks j.succ).val :=
      edgeBetween_mem q _ _ hne
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (q.link hne)
    rw [hx] at hmem heEdge
    have heq : e = edgeBetween q i.succ j.succ hne :=
      (Finset.mem_singleton.mp hmem).trans (Finset.mem_singleton.mp heEdge).symm
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨i, j, hlt, ?_⟩
      exact heq
    · refine ⟨j, i, hgt, ?_⟩
      calc
        e = edgeBetween q i.succ j.succ hne := heq
        _ = edgeBetween q j.succ i.succ hne.symm := edgeBetween_symm q _ _ hne
  · rintro ⟨i, j, hij, rfl⟩
    have hne : i.succ ≠ j.succ := fun h => (ne_of_lt hij) (Fin.succ_injective _ h)
    have hjoin := (Finset.mem_filter.mp (edgeBetween_mem q i.succ j.succ hne)).2
    exact ⟨q.children i, q.children j, fun h => (ne_of_lt hij) (q.children.injective h),
      by simpa [children_val] using hjoin⟩

end K5Quotient

end AIMath.TSP
