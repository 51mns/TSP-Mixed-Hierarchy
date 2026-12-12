import CriticalHierarchy
import Mathlib.Data.Fintype.Prod

namespace AIMath.TSP

variable {V E : Type*} [DecidableEq V] [Fintype E]

def nextBlock {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

def prevBlock {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val = 0 then ⟨n - 1, by have := i.isLt; omega⟩
  else ⟨i.val - 1, by have := i.isLt; omega⟩

theorem next_prevBlock {n : ℕ} (i : Fin n) : nextBlock (prevBlock i) = i := by
  have hi := i.isLt
  apply Fin.ext
  by_cases hz : i.val = 0
  · have hw : ¬ n - 1 + 1 < n := by omega
    simp [prevBlock, nextBlock, hz, hw]
  · have hw : i.val - 1 + 1 < n := by omega
    simpa [prevBlock, nextBlock, hz, hw] using (show (i.val - 1 + 1) = i.val by omega)

theorem prevBlock_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : prevBlock i ≠ i := by
  intro he
  have h := congrArg Fin.val he
  have hi := i.isLt
  unfold prevBlock at h
  split at h <;> simp_all <;> omega

theorem nextBlock_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : nextBlock i ≠ i := by
  intro he
  have h := congrArg Fin.val he
  have hi := i.isLt
  unfold nextBlock at h
  split at h
  · change i.val + 1 = i.val at h
    omega
  · change 0 = i.val at h
    omega

theorem prevBlock_ne_nextBlock {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    prevBlock i ≠ nextBlock i := by
  intro he
  have h := congrArg Fin.val he
  have hi := i.isLt
  unfold prevBlock nextBlock at h
  split at h <;> split at h <;> simp_all <;> omega

/-- Choose a predecessor (index zero) or a successor (index one). -/
def adjacentBlock {n : ℕ} (i : Fin n) (side : Fin 2) : Fin n :=
  if side = 0 then prevBlock i else nextBlock i

theorem adjacentBlock_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (side : Fin 2) :
    adjacentBlock i side ≠ i := by
  unfold adjacentBlock
  split
  · exact prevBlock_ne hn i
  · exact nextBlock_ne hn i

theorem adjacentBlock_injective {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    Function.Injective (adjacentBlock i) := by
  intro a b h
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · exact ha.trans hb.symm
  · exact (prevBlock_ne_nextBlock hn i (by simpa [adjacentBlock, ha, hb] using h)).elim
  · exact (prevBlock_ne_nextBlock hn i (by simpa [adjacentBlock, ha, hb] using h.symm)).elim
  · apply Fin.ext
    have ha' : a.val ≠ 0 := fun h => ha (Fin.ext h)
    have hb' : b.val ≠ 0 := fun h => hb (Fin.ext h)
    have ha2 := a.isLt
    have hb2 := b.isLt
    omega

theorem blockEdges_symm (src dst : E → V) (A D : Finset V) :
    blockEdges src dst A D = blockEdges src dst D A := by
  ext e
  simp only [blockEdges, Finset.mem_filter, Finset.mem_univ, true_and, joinsBlocks]
  tauto

variable [Fintype V]

/-- The cyclic order of the actual quotient blocks. A link counts original
    edge IDs with endpoints in consecutive blocks, even for parallel copies. -/
structure DoubledCycleQuotient
    (src dst : E → V) (r : V) (S : Finset V) (n : ℕ) where
  length : 3 ≤ n
  outer : Fin n
  blocks : Fin n ≃ {T : Finset V // T = exterior S ∨ CriticalChild src dst r S T}
  outer_eq : (blocks outer).val = exterior S
  link : ∀ i, (blockEdges src dst (blocks i).val (blocks (nextBlock i)).val).card = 2

namespace DoubledCycleQuotient

variable {src dst : E → V} {r : V} {S : Finset V} {n : ℕ}
variable (q : DoubledCycleQuotient src dst r S n)

theorem child {i : Fin n} (hi : i ≠ q.outer) :
    CriticalChild src dst r S (q.blocks i).val := by
  rcases (q.blocks i).property with h | h
  · exact (hi (q.blocks.injective (Subtype.ext (h.trans q.outer_eq.symm)))).elim
  · exact h

theorem tight (hS : RootedCritical src dst r S) (i : Fin n) :
    Tight src dst (q.blocks i).val := by
  rcases (q.blocks i).property with h | h
  · rw [h]
    exact tight_exterior src dst hS.2.1
  · exact h.1.2.1

theorem disjoint {i j : Fin n} (hij : i ≠ j) :
    Disjoint (q.blocks i).val (q.blocks j).val := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  have bothChildren (X Y : Finset V) (hX : X = exterior S)
      (hY : Y = exterior S ∨ CriticalChild src dst r S Y) (different : X ≠ Y)
      (hx : v ∈ X) (hy : v ∈ Y) : False := by
    rcases hY with h | h
    · exact different (hX.trans h.symm)
    · exact (mem_exterior.mp (hX ▸ hx)) ((Finset.ssubset_iff_subset_ne.mp h.2.1).1 hy)
  have diff : (q.blocks i).val ≠ (q.blocks j).val :=
    fun h => hij (q.blocks.injective (Subtype.ext h))
  rcases (q.blocks i).property with h | h
  · exact bothChildren _ _ h (q.blocks j).property diff hi hj
  · rcases (q.blocks j).property with h' | h'
    · exact bothChildren _ _ h' (Or.inr h) (Ne.symm diff) hj hi
    · exact diff (criticalChildren_eq_of_intersect src dst r h h' hi hj)

theorem link_prev (i : Fin n) :
    (blockEdges src dst (q.blocks i).val (q.blocks (prevBlock i)).val).card = 2 := by
  rw [blockEdges_symm]
  simpa only [next_prevBlock] using q.link (prevBlock i)

/-- The inner and outer cyclic orders determine the four blocks. Each pair
    from an outer neighbor splits across the two ends of the inner cycle. -/
theorem child_transversality [DecidableEq E]
    (minCut : ∀ T : Finset V, T.Nonempty → (∃ v, v ∉ T) →
      4 ≤ (cutEdges src dst T).card)
    (hS : RootedCritical src dst r S)
    {i : Fin n} (hi : i ≠ q.outer) {m : ℕ}
    (inner : DoubledCycleQuotient src dst r (q.blocks i).val m) :
    ∀ D ∈ ({(q.blocks (prevBlock i)).val, (q.blocks (nextBlock i)).val} :
          Finset (Finset V)),
      (blockEdges src dst (inner.blocks (prevBlock inner.outer)).val D).card = 1 ∧
        (blockEdges src dst (inner.blocks (nextBlock inner.outer)).val D).card = 1 := by
  have hC := (q.child hi).1
  have hA := inner.child (prevBlock_ne inner.length inner.outer)
  have hB := inner.child (nextBlock_ne inner.length inner.outer)
  have endA := inner.link_prev inner.outer
  have endB := inner.link inner.outer
  rw [inner.outer_eq, blockEdges_symm] at endA endB
  apply critical_transversality_of_link_counts src dst minCut hC.2
    hA.1.2.1 hB.1.2.1 (q.tight hS _) (q.tight hS _)
    (Finset.ssubset_iff_subset_ne.mp hA.2.1).1 (Finset.ssubset_iff_subset_ne.mp hB.2.1).1
    (inner.disjoint (prevBlock_ne_nextBlock inner.length inner.outer))
    (q.disjoint (Ne.symm (prevBlock_ne q.length i)))
    (q.disjoint (Ne.symm (nextBlock_ne q.length i)))
    (q.disjoint (prevBlock_ne_nextBlock q.length i)) endA endB
  intro D hD
  rcases Finset.mem_insert.mp hD with h | h
  · rw [h]
    exact q.link_prev i
  · rw [Finset.mem_singleton.mp h]
    exact q.link i

/-- The actual four edge IDs, ordered by their inner and outer sides. This
    gives both quotient views a shared port enumeration. -/
theorem child_ports [DecidableEq E]
    (minCut : ∀ T : Finset V, T.Nonempty → (∃ v, v ∉ T) →
      4 ≤ (cutEdges src dst T).card)
    (hS : RootedCritical src dst r S)
    {i : Fin n} (hi : i ≠ q.outer) {m : ℕ}
    (inner : DoubledCycleQuotient src dst r (q.blocks i).val m) :
    ∃ p : (Fin 2 × Fin 2) ≃ ↥(cutEdges src dst (q.blocks i).val), ∀ a b,
      (p (a, b)).val ∈ blockEdges src dst
        (inner.blocks (adjacentBlock inner.outer a)).val
        (q.blocks (adjacentBlock i b)).val := by
  classical
  let A := fun a : Fin 2 => (inner.blocks (adjacentBlock inner.outer a)).val
  let D := fun b : Fin 2 => (q.blocks (adjacentBlock i b)).val
  let C := (q.blocks i).val
  have hA (a : Fin 2) : A a ⊆ C :=
    (Finset.ssubset_iff_subset_ne.mp
      (inner.child (adjacentBlock_ne inner.length inner.outer a)).2.1).1
  have hD (b : Fin 2) : Disjoint C (D b) :=
    q.disjoint (Ne.symm (adjacentBlock_ne q.length i b))
  have hcount (a b : Fin 2) : (blockEdges src dst (A a) (D b)).card = 1 := by
    have hmem : D b ∈ ({(q.blocks (prevBlock i)).val, (q.blocks (nextBlock i)).val} :
        Finset (Finset V)) := by
      by_cases hb : b = 0 <;> simp [D, adjacentBlock, hb]
    have h := q.child_transversality minCut hS hi inner (D b) hmem
    by_cases ha : a = 0
    · simpa [A, adjacentBlock, ha] using h.1
    · simpa [A, adjacentBlock, ha] using h.2
  have hnonempty (a b : Fin 2) : (blockEdges src dst (A a) (D b)).Nonempty :=
    Finset.card_pos.mp (by rw [hcount]; decide)
  let port (ab : Fin 2 × Fin 2) : E := (hnonempty ab.1 ab.2).choose
  have hport (a b : Fin 2) : port (a, b) ∈ blockEdges src dst (A a) (D b) :=
    (hnonempty a b).choose_spec
  have hjoin (a b : Fin 2) : joinsBlocks src dst (A a) (D b) (port (a, b)) :=
    (Finset.mem_filter.mp (hport a b)).2
  have hboundary (a b : Fin 2) : port (a, b) ∈ cutEdges src dst C := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hjoin a b with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact Or.inl ⟨hA a hs, fun h => Finset.disjoint_left.mp (hD b) h ht⟩
    · exact Or.inr ⟨hA a hs, fun h => Finset.disjoint_left.mp (hD b) h ht⟩
  let f (ab : Fin 2 × Fin 2) : ↥(cutEdges src dst C) :=
    ⟨port ab, hboundary ab.1 ab.2⟩
  have hInject : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ heq
    have he : port (a, b) = port (a', b') := congrArg Subtype.val heq
    have hadd : src (port (a, b)) ∈ A a ∧ dst (port (a, b)) ∈ D b ∨
        dst (port (a, b)) ∈ A a ∧ src (port (a, b)) ∈ D b := hjoin a b
    have hadd' := hjoin a' b'
    rw [← he] at hadd'
    have sameLeft (v : V) (ha : v ∈ A a) (hb : v ∈ A a') : a = a' := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (inner.disjoint (fun h => hne (adjacentBlock_injective inner.length inner.outer h))) ha hb
    have sameRight (v : V) (ha : v ∈ D b) (hb : v ∈ D b') : b = b' := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (q.disjoint (fun h => hne (adjacentBlock_injective q.length i h))) ha hb
    rcases hadd with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hadd' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · exact Prod.ext (sameLeft _ ha ha') (sameRight _ hb hb')
    · exact (Finset.disjoint_left.mp (hD b') (hA a ha) hb').elim
    · exact (Finset.disjoint_left.mp (hD b') (hA a ha) hb').elim
    · exact Prod.ext (sameLeft _ ha ha') (sameRight _ hb hb')
  have hCard : Fintype.card (Fin 2 × Fin 2) = Fintype.card ↥(cutEdges src dst C) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    exact (q.child hi).1.2.1.symm
  let equiv := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hInject, hCard⟩)
  exact ⟨equiv, hport⟩

end DoubledCycleQuotient
end AIMath.TSP

#print axioms AIMath.TSP.DoubledCycleQuotient.child_transversality
#print axioms AIMath.TSP.DoubledCycleQuotient.child_ports
