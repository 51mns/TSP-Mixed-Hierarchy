import CycleQuotient
import NodeTransfer
import TrackOrdering
import Mathlib.Logic.Equiv.Fin.Rotate

namespace AIMath.TSP

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable {src dst : E → V} {r : V} {S : Finset V} {k : ℕ}

theorem nextBlock_eq_rotate {n : ℕ} (i : Fin (n + 1)) :
    nextBlock i = finRotate (n + 1) i := by
  apply Fin.ext
  rw [coe_finRotate]
  have hi := i.isLt
  by_cases h : i = Fin.last n
  · subst i
    simp [nextBlock]
  · have hlt : i.val + 1 < n + 1 := by
      have hn : i.val ≠ n := fun he => h (Fin.ext he)
      omega
    simp [nextBlock, h, hlt]

namespace DoubledCycleQuotient

variable (q : DoubledCycleQuotient src dst r S (k + 1))

/-- Rotate the chart so the exterior occupies index zero. All remaining
    indices are ordered along the path of children. -/
def fromExterior : Equiv.Perm (Fin (k + 1)) := Equiv.addRight q.outer

@[simp] theorem fromExterior_zero : q.fromExterior 0 = q.outer := zero_add _

theorem fromExterior_next (i : Fin (k + 1)) :
    q.fromExterior (nextBlock i) = nextBlock (q.fromExterior i) := by
  simp only [fromExterior, Equiv.coe_addRight, nextBlock_eq_rotate, finRotate_succ_apply]
  ac_rfl

theorem nextBlock_castSucc (i : Fin k) : nextBlock i.castSucc = i.succ := by
  have h : i.val < k := i.isLt
  apply Fin.ext
  simp [nextBlock, Nat.succ_lt_succ h]

theorem nextBlock_last : nextBlock (Fin.last k) = 0 := by
  simp [nextBlock_eq_rotate]

def pathBlock (i : Fin (k + 1)) : Finset V := (q.blocks (q.fromExterior i)).val

@[simp] theorem pathBlock_zero : q.pathBlock 0 = exterior S := by
  simp [pathBlock, q.outer_eq]

theorem pathBlock_disjoint {i j : Fin (k + 1)} (h : i ≠ j) :
    Disjoint (q.pathBlock i) (q.pathBlock j) :=
  q.disjoint (fun he => h (q.fromExterior.injective he))

theorem pathChild_critical (i : Fin k) : CriticalChild src dst r S (q.pathBlock i.succ) := by
  apply q.child
  intro he
  have h' := q.fromExterior.injective (he.trans q.fromExterior_zero.symm)
  exact Fin.succ_ne_zero i h'

noncomputable def pathChildren : Fin k ≃ GraphChild src dst r S := by
  refine Equiv.ofBijective (fun i => ⟨q.pathBlock i.succ, q.pathChild_critical i⟩) ⟨?_, ?_⟩
  · intro i j he
    have hp : q.pathBlock i.succ = q.pathBlock j.succ := congrArg (fun C : GraphChild src dst r S => C.val) he
    have hq := q.blocks.injective (Subtype.ext hp)
    exact Fin.succ_injective _ (q.fromExterior.injective hq)
  · intro C
    let b := q.blocks.symm ⟨C.val, Or.inr C.property⟩
    let j := q.fromExterior.symm b
    have hj : q.pathBlock j = C.val := by simp [pathBlock, j, b]
    have hne : j ≠ 0 := by
      intro he
      have hc : C.val = exterior S := hj.symm.trans (he ▸ q.pathBlock_zero)
      obtain ⟨v, hv⟩ := tight_nonempty src dst C.property.1.2.1
      have hs := GraphChild.subset src dst r C hv
      have hout : v ∈ exterior S := hc ▸ hv
      exact (mem_exterior.mp hout) hs
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hne
    refine ⟨i, Subtype.ext ?_⟩
    change q.pathBlock i.succ = C.val
    rw [hi, hj]

/-- The j-th link starts at index j. Link 0 and link k touch the exterior;
    links strictly between them are the internal edges chosen at this node. -/
def pathLink (j : Fin (k + 1)) : Finset E :=
  blockEdges src dst (q.pathBlock j) (q.pathBlock (nextBlock j))

theorem pathLink_card (j : Fin (k + 1)) : (q.pathLink j).card = 2 := by
  simpa [pathLink, pathBlock, q.fromExterior_next] using q.link (q.fromExterior j)

theorem leftLink_edges (i : Fin k) :
    q.pathLink i.castSucc = blockEdges src dst (q.pathBlock i.castSucc) (q.pathBlock i.succ) := by
  simp [pathLink, nextBlock_castSucc]

theorem lastLink_edges :
    q.pathLink (Fin.last k) = blockEdges src dst (q.pathBlock (Fin.last k)) (exterior S) := by
  simp [pathLink, nextBlock_last]

/-- Both incident two-edge links exhaust the tight boundary of this child. -/
theorem child_boundary_eq_links [DecidableEq E] (i : Fin k) :
    cutEdges src dst (q.pathBlock i.succ) = q.pathLink i.castSucc ∪ q.pathLink i.succ := by
  classical
  have hlt := i.isLt
  have hca : i.castSucc ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hbc : nextBlock i.succ ≠ i.succ := nextBlock_ne q.length _
  have hac : i.castSucc ≠ nextBlock i.succ := by
    intro he
    have hf := congrArg Fin.val he
    unfold nextBlock at hf
    split at hf
    · change i.val = i.val + 1 + 1 at hf
      omega
    · rename_i hn
      change i.val = 0 at hf
      change ¬ i.val + 1 + 1 < k + 1 at hn
      have hk : 2 ≤ k := by have := q.length; omega
      omega
  have hLeft := q.pathBlock_disjoint hca.symm
  have hRight := q.pathBlock_disjoint hbc.symm
  have hLR := q.pathBlock_disjoint hac
  rw [q.leftLink_edges, blockEdges_symm src dst (q.pathBlock i.castSucc), pathLink]
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · apply Finset.union_subset
    · intro e he
      have hjoin := (Finset.mem_filter.mp he).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hjoin with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · exact Or.inl ⟨hs, fun hm => Finset.disjoint_left.mp hLeft hm hd⟩
      · exact Or.inr ⟨hd, fun hm => Finset.disjoint_left.mp hLeft hm hs⟩
    · intro e he
      have hjoin := (Finset.mem_filter.mp he).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hjoin with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · exact Or.inl ⟨hs, fun hm => Finset.disjoint_left.mp hRight hm hd⟩
      · exact Or.inr ⟨hd, fun hm => Finset.disjoint_left.mp hRight hm hs⟩
  · have hdis : Disjoint
        (blockEdges src dst (q.pathBlock i.succ) (q.pathBlock i.castSucc))
        (blockEdges src dst (q.pathBlock i.succ) (q.pathBlock (nextBlock i.succ))) := by
      rw [blockEdges_symm src dst (q.pathBlock i.succ) (q.pathBlock i.castSucc),
        blockEdges_symm src dst (q.pathBlock i.succ) (q.pathBlock (nextBlock i.succ))]
      exact blockEdges_disjoint_left src dst hLR hLeft.symm
    have hleft : (blockEdges src dst (q.pathBlock i.succ) (q.pathBlock i.castSucc)).card = 2 := by
      rw [blockEdges_symm src dst (q.pathBlock i.succ), ← q.leftLink_edges]
      exact q.pathLink_card _
    have hright := q.pathLink_card i.succ
    change (blockEdges src dst (q.pathBlock i.succ) (q.pathBlock (nextBlock i.succ))).card = 2
      at hright
    have htight := (q.pathChild_critical i).1.2.1
    rw [Finset.card_union_of_disjoint hdis, hleft, hright]
    exact le_of_eq htight

theorem pathBlock_eq_of_common_vertex {i j : Fin (k + 1)} {v : V}
    (hi : v ∈ q.pathBlock i) (hj : v ∈ q.pathBlock j) : i = j := by
  by_contra hn
  exact Finset.disjoint_left.mp (q.pathBlock_disjoint hn) hi hj

theorem pathChild_of_ne_zero {i : Fin (k + 1)} (h : i ≠ 0) :
    CriticalChild src dst r S (q.pathBlock i) := by
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr h
  exact hj ▸ q.pathChild_critical j

theorem nextBlock_eq_zero_iff (i : Fin (k + 1)) :
    nextBlock i = 0 ↔ i = Fin.last k := by
  rw [nextBlock_eq_rotate, ← finRotate_last]
  exact (finRotate _).injective.eq_iff

theorem pathLink_mem_iff_internal {j : Fin (k + 1)} {e : E}
    (he : e ∈ q.pathLink j) :
    Interchild src dst r S e ↔ j ≠ 0 ∧ j ≠ Fin.last k := by
  have hjoin := (Finset.mem_filter.mp he).2
  constructor
  · intro hin
    have ends := interchild_in_cluster src dst r hin
    have outside : ∀ D, joinsBlocks src dst (exterior S) D e → False := by
      intro D h
      rcases h with ⟨hs, _⟩ | ⟨ht, _⟩
      · exact (mem_exterior.mp hs) ends.1
      · exact (mem_exterior.mp ht) ends.2
    constructor
    · intro hz
      subst j
      rw [q.pathBlock_zero] at hjoin
      exact outside _ hjoin
    · intro hl
      subst j
      rw [nextBlock_last, q.pathBlock_zero] at hjoin
      exact outside _ (hjoin.elim (fun h => Or.inr ⟨h.2, h.1⟩)
        (fun h => Or.inl ⟨h.2, h.1⟩))
  · rintro ⟨h0, hl⟩
    let A : GraphChild src dst r S := ⟨q.pathBlock j, q.pathChild_of_ne_zero h0⟩
    let B : GraphChild src dst r S :=
      ⟨q.pathBlock (nextBlock j), q.pathChild_of_ne_zero (fun h =>
        hl ((nextBlock_eq_zero_iff j).mp h))⟩
    have hne : A ≠ B := by
      intro h
      obtain ⟨v, hv⟩ := tight_nonempty src dst A.property.1.2.1
      have eq : q.pathBlock j = q.pathBlock (nextBlock j) :=
        congrArg (fun C : GraphChild src dst r S => C.val) h
      exact nextBlock_ne q.length j (q.pathBlock_eq_of_common_vertex hv (eq ▸ hv)).symm
    exact ⟨A, B, hne, hjoin⟩

theorem pathLink_unique {j l : Fin (k + 1)} {e : E}
    (hj : e ∈ q.pathLink j) (hl : e ∈ q.pathLink l) : j = l := by
  have cannot_swap (a b : Fin (k + 1)) (h₁ : a = nextBlock b) (h₂ : b = nextBlock a) :
      False := by
    have hp : prevBlock b = a := by
      have h := (next_prevBlock b).trans h₂
      apply (finRotate (k + 1)).injective
      simpa only [nextBlock_eq_rotate] using h
    exact prevBlock_ne_nextBlock q.length b (hp.trans h₁)
  rcases (Finset.mem_filter.mp hj).2 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
    rcases (Finset.mem_filter.mp hl).2 with ⟨hs', ht'⟩ | ⟨hs', ht'⟩
  · exact q.pathBlock_eq_of_common_vertex hs hs'
  · exact (cannot_swap j l (q.pathBlock_eq_of_common_vertex hs ht')
      (q.pathBlock_eq_of_common_vertex hs' ht)).elim
  · exact (cannot_swap j l (q.pathBlock_eq_of_common_vertex hs ht')
      (q.pathBlock_eq_of_common_vertex hs' ht)).elim
  · exact q.pathBlock_eq_of_common_vertex hs hs'

/-- Each owned original edge occurs in a unique link of the cut-open
    doubled cycle, and this link is internal. -/
theorem interchild_has_unique_pathLink [DecidableEq E] {e : E}
    (he : Interchild src dst r S e) :
    ∃! j, e ∈ q.pathLink j ∧ j ≠ 0 ∧ j ≠ Fin.last k := by
  obtain ⟨A, B, hab, hjoin⟩ := he
  have other (v : V) (hv : v ∈ B.val) : v ∉ A.val :=
    fun ha => hab (GraphChild.eq_of_common_vertex src dst r ha hv)
  have hcut : e ∈ cutEdges src dst A.val := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hjoin with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁, other _ h₂⟩
    · exact Or.inr ⟨h₁, other _ h₂⟩
  let i := q.pathChildren.symm A
  have hi : q.pathBlock i.succ = A.val :=
    congrArg (fun C : GraphChild src dst r S => C.val) (q.pathChildren.apply_symm_apply A)
  rw [← hi, q.child_boundary_eq_links i, Finset.mem_union] at hcut
  have chooseLink (j : Fin (k + 1)) (hj : e ∈ q.pathLink j) :
      ∃! j, e ∈ q.pathLink j ∧ j ≠ 0 ∧ j ≠ Fin.last k := by
    exact ⟨j, ⟨hj, (q.pathLink_mem_iff_internal hj).1 ⟨A, B, hab, hjoin⟩⟩,
      fun l h => q.pathLink_unique h.1 hj⟩
  exact hcut.elim (chooseLink i.castSucc) (chooseLink i.succ)

theorem parent_boundary_eq_end_links [DecidableEq E] (hS : Tight src dst S) :
    cutEdges src dst S = q.pathLink 0 ∪ q.pathLink (Fin.last k) := by
  have hnt : nextBlock (0 : Fin (k + 1)) ≠ (Fin.last k) := by
    have hk : 2 ≤ k := by have := q.length; omega
    intro he
    have hn : (0 : Fin (k + 1)).val + 1 < k + 1 := by
      simp only [Fin.val_zero]
      omega
    have hv := congrArg Fin.val he
    rw [nextBlock, dif_pos hn] at hv
    change 1 = k at hv
    omega
  have hfirst := (q.pathChild_of_ne_zero (nextBlock_ne q.length 0)).2.1
  have hlastIdx : (Fin.last k : Fin (k + 1)) ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    have hk : 2 ≤ k := by have := q.length; omega
    simp at hv
    omega
  have hlast := (q.pathChild_of_ne_zero hlastIdx).2.1
  have hfirstLink : q.pathLink 0 =
      blockEdges src dst (q.pathBlock (nextBlock 0)) (exterior S) := by
    rw [pathLink, q.pathBlock_zero, blockEdges_symm]
  rw [hfirstLink, q.lastLink_edges]
  symm
  apply boundary_eq_end_links src dst hS
    (Finset.ssubset_iff_subset_ne.mp hfirst).1 (Finset.ssubset_iff_subset_ne.mp hlast).1
    (q.pathBlock_disjoint hnt)
  · rw [← hfirstLink]
    exact q.pathLink_card 0
  · rw [← q.lastLink_edges]
    exact q.pathLink_card _

theorem fromExterior_prev_child (i : Fin k) :
    prevBlock (q.fromExterior i.succ) = q.fromExterior i.castSucc := by
  apply (finRotate (k + 1)).injective
  rw [← nextBlock_eq_rotate, ← nextBlock_eq_rotate, next_prevBlock,
    ← q.fromExterior_next, nextBlock_castSucc]

noncomputable def orderedPathLink (j : Fin (k + 1)) : Fin 2 ≃ ↥(q.pathLink j) :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (q.pathLink_card j))).symm

/-- The transverse enumeration of a cycle child gives compatible
    two-element enumerations of the actual left and right link IDs. -/
theorem cycle_child_link_orderings [DecidableEq E]
    (minCut : ∀ T : Finset V, T.Nonempty → (∃ v, v ∉ T) →
      4 ≤ (cutEdges src dst T).card)
    (hS : RootedCritical src dst r S) (i : Fin k) {m : ℕ}
    (inner : DoubledCycleQuotient src dst r (q.pathBlock i.succ) m) :
    ∃ p : (Fin 2 × Fin 2) ≃ ↥(cutEdges src dst (q.pathBlock i.succ)),
      ∃ left : Fin 2 ≃ ↥(q.pathLink i.castSucc), ∃ right : Fin 2 ≃ ↥(q.pathLink i.succ),
        (∀ a, (left a).val = (p (a, 0)).val ∧ (right a).val = (p (a, 1)).val) ∧
        ∀ a b, (p (a, b)).val ∈ blockEdges src dst
          (inner.blocks (adjacentBlock inner.outer a)).val
          (q.blocks (adjacentBlock (q.fromExterior i.succ) b)).val := by
  classical
  have houter : q.fromExterior i.succ ≠ q.outer := by
    intro he
    exact Fin.succ_ne_zero i (q.fromExterior.injective (he.trans q.fromExterior_zero.symm))
  obtain ⟨p, hp⟩ := q.child_ports minCut hS houter inner
  have innerSubset (a : Fin 2) :
      (inner.blocks (adjacentBlock inner.outer a)).val ⊆ q.pathBlock i.succ :=
    (Finset.ssubset_iff_subset_ne.mp
      (inner.child (adjacentBlock_ne inner.length inner.outer a)).2.1).1
  have hleft (a : Fin 2) : (p (a, 0)).val ∈ q.pathLink i.castSucc := by
    have he := blockEdges_mono_left src dst (innerSubset a) (hp a 0)
    rw [q.leftLink_edges, blockEdges_symm src dst (q.pathBlock i.castSucc)]
    simpa only [adjacentBlock, if_pos rfl, q.fromExterior_prev_child, pathBlock] using he
  have hright (a : Fin 2) : (p (a, 1)).val ∈ q.pathLink i.succ := by
    have he := blockEdges_mono_left src dst (innerSubset a) (hp a 1)
    simpa only [pathLink, pathBlock, q.fromExterior_next, adjacentBlock,
      if_neg (by decide : (1 : Fin 2) ≠ 0)] using he
  have linkEquiv (j : Fin (k + 1)) (b : Fin 2)
      (hs : ∀ a, (p (a, b)).val ∈ q.pathLink j) :
      ∃ f : Fin 2 ≃ ↥(q.pathLink j), ∀ a, (f a).val = (p (a, b)).val := by
    let f (a : Fin 2) : ↥(q.pathLink j) := ⟨(p (a, b)).val, hs a⟩
    have hinj : Function.Injective f := by
      intro a a' he
      have hv : (p (a, b)).val = (p (a', b)).val :=
        congrArg (fun e : ↥(q.pathLink j) => e.val) he
      have hh := p.injective (Subtype.ext hv)
      exact congrArg Prod.fst hh
    have hcard : Fintype.card (Fin 2) = Fintype.card ↥(q.pathLink j) := by
      rw [Fintype.card_fin, Fintype.card_coe, q.pathLink_card]
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩),
      fun _ => rfl⟩
  obtain ⟨l, hl⟩ := linkEquiv i.castSucc 0 hleft
  obtain ⟨r', hr'⟩ := linkEquiv i.succ 1 hright
  exact ⟨p, l, r', fun a => ⟨hl a, hr' a⟩, hp⟩

/-- Positive use on each internal doubled link connects the original
    child quotient. This supplies the graph support field of a cycle law. -/
theorem quotientConnected_of_positive_internal_links (mult : E → ℕ)
    (positive : ∀ j : Fin (k + 1), j ≠ 0 → j ≠ Fin.last k →
      ∃ e ∈ q.pathLink j, 0 < mult e) :
    QuotientConnected src dst r mult S := by
  let relation := graphChildAdj src dst r mult (S := S)
  have step (i : Fin k) (hi : i.val + 1 < k) :
      relation (q.pathChildren i) (q.pathChildren ⟨i.val + 1, hi⟩) := by
    let j : Fin k := ⟨i.val + 1, hi⟩
    have hjne : i.succ ≠ Fin.last k := by
      intro he
      have hv := congrArg Fin.val he
      change i.val + 1 = k at hv
      omega
    have nextS : nextBlock i.succ = j.succ := by
      apply Fin.ext
      have h : i.succ.val + 1 < k + 1 := by exact Nat.succ_lt_succ hi
      rw [nextBlock, dif_pos h]
      rfl
    obtain ⟨e, he, hp⟩ := positive i.succ (Fin.succ_ne_zero _) hjne
    have hJ := (Finset.mem_filter.mp he).2
    rw [nextS] at hJ
    have hn : q.pathChildren i ≠ q.pathChildren j := by
      intro he
      have hv := congrArg Fin.val (q.pathChildren.injective he)
      change i.val = i.val + 1 at hv
      omega
    exact ⟨hn, e, hp, hJ⟩
  have sym : Symmetric relation := by
    rintro A B ⟨hne, e, hpos, hj | hj⟩
    · exact ⟨Ne.symm hne, e, hpos, Or.inr ⟨hj.2, hj.1⟩⟩
    · exact ⟨Ne.symm hne, e, hpos, Or.inl ⟨hj.2, hj.1⟩⟩
  let zero : Fin k := ⟨0, by have := q.length; omega⟩
  have fromFirst (n : ℕ) : ∀ hn : n < k,
      Relation.ReflTransGen relation (q.pathChildren zero) (q.pathChildren ⟨n, hn⟩) := by
    induction n with
    | zero => intro hn; exact .refl
    | succ n ih =>
      intro hn
      have hn' : n < k := Nat.lt_of_succ_lt hn
      exact (ih hn').tail (step ⟨n, hn'⟩ hn)
  intro A B
  have head (C : GraphChild src dst r S) :
      Relation.ReflTransGen relation (q.pathChildren zero) C := by
    let i := q.pathChildren.symm C
    simpa [i] using fromFirst i.val i.isLt
  have ha := head A
  have reverse : Relation.ReflTransGen relation A (q.pathChildren zero) := by
    induction ha with
    | refl => exact .refl
    | tail _ he ih => exact (Relation.ReflTransGen.single (sym he)).trans ih
  exact reverse.trans (head B)

def internalLinkIndex (i : Fin (k - 1)) : Fin (k + 1) :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

theorem internalLinkIndex_ne_zero (i : Fin (k - 1)) :
    internalLinkIndex i ≠ (0 : Fin (k + 1)) := by
  intro he
  have h := congrArg Fin.val he
  change i.val + 1 = 0 at h
  omega

theorem internalLinkIndex_ne_last (i : Fin (k - 1)) :
    internalLinkIndex i ≠ Fin.last k := by
  intro he
  have h := congrArg Fin.val he
  have hi := i.isLt
  change i.val + 1 = k at h
  omega

theorem internalLinkIndex_injective : Function.Injective (@internalLinkIndex k) := by
  intro a b h
  have he := congrArg Fin.val h
  change a.val + 1 = b.val + 1 at he
  exact Fin.ext (by omega)

theorem internalLinkIndex_exists {j : Fin (k + 1)}
    (h0 : j ≠ 0) (hl : j ≠ Fin.last k) :
    ∃ i : Fin (k - 1), internalLinkIndex i = j := by
  have hj := j.isLt
  have hpos : j.val ≠ 0 := fun h => h0 (Fin.ext h)
  have hlast : j.val ≠ k := fun h => hl (Fin.ext h)
  refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
  change j.val - 1 + 1 = j.val
  omega

/-- Enumerate all original owned copies by the ordered internal links and
    their two tracks. The order within a link can be chosen compatibly
    across the child path. -/
noncomputable def ownedPathEdgeEquiv [DecidableEq E]
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j)) :
    (Fin (k - 1) × Fin 2) ≃ {e // Interchild src dst r S e} := by
  let f (a : Fin (k - 1) × Fin 2) : {e // Interchild src dst r S e} :=
    let e := labels (internalLinkIndex a.1) a.2
    ⟨e.val, (q.pathLink_mem_iff_internal e.property).2
      ⟨internalLinkIndex_ne_zero a.1, internalLinkIndex_ne_last a.1⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have he : (labels (internalLinkIndex i) a).val = (labels (internalLinkIndex j) b).val :=
      congrArg (fun e : {e // Interchild src dst r S e} => e.val) h
    have hi := (labels (internalLinkIndex i) a).property
    have hj := (labels (internalLinkIndex j) b).property
    have hs := q.pathLink_unique hi (he.symm ▸ hj)
    have hij := internalLinkIndex_injective hs
    subst j
    exact Prod.ext rfl ((labels (internalLinkIndex i)).injective (Subtype.ext he))
  · intro e
    obtain ⟨j, ⟨he, hz, hl⟩, _⟩ := q.interchild_has_unique_pathLink e.property
    obtain ⟨i, hi⟩ := internalLinkIndex_exists hz hl
    subst j
    let target : ↥(q.pathLink (internalLinkIndex i)) := ⟨e.val, he⟩
    exact ⟨(i, (labels (internalLinkIndex i)).symm target),
      Subtype.ext (congrArg (fun e : ↥(q.pathLink (internalLinkIndex i)) => e.val)
        ((labels (internalLinkIndex i)).apply_symm_apply target))⟩

theorem ownedPathEdgeEquiv_at [DecidableEq E]
    (labels : (j : Fin (k + 1)) → Fin 2 ≃ ↥(q.pathLink j))
    (i : Fin (k - 1)) (t : Fin 2) :
    (q.ownedPathEdgeEquiv labels (i, t)).val = (labels (internalLinkIndex i) t).val := rfl

end DoubledCycleQuotient
end AIMath.TSP

#print axioms AIMath.TSP.DoubledCycleQuotient.pathChildren
#print axioms AIMath.TSP.DoubledCycleQuotient.child_boundary_eq_links
#print axioms AIMath.TSP.DoubledCycleQuotient.interchild_has_unique_pathLink
#print axioms AIMath.TSP.DoubledCycleQuotient.parent_boundary_eq_end_links
#print axioms AIMath.TSP.DoubledCycleQuotient.cycle_child_link_orderings
#print axioms AIMath.TSP.DoubledCycleQuotient.quotientConnected_of_positive_internal_links
#print axioms AIMath.TSP.DoubledCycleQuotient.ownedPathEdgeEquiv
