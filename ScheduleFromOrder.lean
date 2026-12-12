import GlobalDistribution

namespace AIMath.TSP

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
variable (src dst : E → V) (r : V)

abbrev InternalCluster :=
  {S : Finset V // RootedCritical src dst r S ∧ 2 ≤ S.card}

omit [Fintype V] [DecidableEq E] in
theorem criticalChild_parent_size {S C : Finset V}
    (hC : CriticalChild src dst r S C) : 2 ≤ S.card := by
  have hpos := Finset.card_pos.mpr (tight_nonempty src dst hC.1.2.1)
  have hlt := Finset.card_lt_card hC.2.1
  omega

omit [DecidableEq E] in
theorem rootedCritical_subset_top {S : Finset V} (hS : RootedCritical src dst r S) :
    S ⊆ exterior {r} := by
  intro v hv
  apply mem_exterior.mpr
  intro hr
  have eq := Finset.mem_singleton.mp hr
  exact hS.1 (eq ▸ hv)

/-- A sorted enumeration and the immediate-parent property supply every
    prerequisite of the graph-specific finite conditional sampling theorem. -/
noncomputable def scheduleOfOrdering {N : ℕ}
    (rootTight : Tight src dst {r})
    (singletonsTight : ∀ v, Tight src dst {v})
    (hasParent : ∀ C, RootedCritical src dst r C → C ≠ exterior {r} →
      ∃ S, RootedCritical src dst r S ∧ CriticalChild src dst r S C)
    (order : Fin N ≃ InternalCluster src dst r)
    (earlier : ∀ i j, (order j).val ⊂ (order i).val → i < j) :
    GraphSchedule src dst r N := by
  classical
  let top := exterior ({r} : Finset V)
  let node (n : ℕ) := if hn : n < N then (order ⟨n, hn⟩).val else ∅
  let Born (n : ℕ) (C : Finset V) : Prop := C = top ∨
    ∃ j : Fin N, j.val < n ∧ CriticalChild src dst r (order j).val C
  let Done (n : ℕ) (C : Finset V) : Prop :=
    ∃ j : Fin N, j.val < n ∧ (order j).val = C
  let active (n : ℕ) := Finset.univ.filter (fun C => Born n C ∧ ¬ Done n C)
  have mem (n : ℕ) (C : Finset V) : C ∈ active n ↔ Born n C ∧ ¬ Done n C := by
    simp [active]
  have atNode (n : ℕ) (hn : n < N) : node n = (order ⟨n, hn⟩).val := by
    simp [node, hn]
  have hcritical (n : ℕ) (hn : n < N) : RootedCritical src dst r (node n) :=
    atNode n hn ▸ (order ⟨n, hn⟩).property.1
  have hsize (n : ℕ) (hn : n < N) : 2 ≤ (node n).card :=
    atNode n hn ▸ (order ⟨n, hn⟩).property.2
  have htop : RootedCritical src dst r top := rootedCritical_top src dst r rootTight
  have bornCrit (n : ℕ) (C : Finset V) (hC : Born n C) : RootedCritical src dst r C := by
    rcases hC with h | ⟨j, hj, hc⟩
    · exact h ▸ htop
    · exact hc.1
  have orderInjective {i j : Fin N} (h : (order i).val = (order j).val) : i = j :=
    order.injective (Subtype.ext h)
  have hBorn (n : ℕ) (hn : n < N) (C : Finset V) :
      Born (n + 1) C ↔ Born n C ∨ CriticalChild src dst r (node n) C := by
    constructor
    · rintro (h | ⟨j, hj, hc⟩)
      · exact Or.inl (Or.inl h)
      · by_cases he : j.val = n
        · have hjn : j = ⟨n, hn⟩ := Fin.ext he
          exact Or.inr ((atNode n hn).symm ▸ (hjn ▸ hc))
        · exact Or.inl (Or.inr ⟨j, by omega, hc⟩)
    · rintro ((h | ⟨j, hj, hc⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, hc⟩
      · exact Or.inr ⟨⟨n, hn⟩, by simp, atNode n hn ▸ h⟩
  have hDone (n : ℕ) (hn : n < N) (C : Finset V) :
      Done (n + 1) C ↔ Done n C ∨ C = node n := by
    constructor
    · rintro ⟨j, hj, hc⟩
      by_cases he : j.val = n
      · have hjn : j = ⟨n, hn⟩ := Fin.ext he
        exact Or.inr ((hjn ▸ hc).symm.trans (atNode n hn).symm)
      · exact Or.inl ⟨j, by omega, hc⟩
    · rintro (⟨j, hj, hc⟩ | h)
      · exact ⟨j, by omega, hc⟩
      · exact ⟨⟨n, hn⟩, by simp, (atNode n hn).symm.trans h.symm⟩
  have newNotDone (n : ℕ) (hn : n < N) (C : Finset V)
      (hC : CriticalChild src dst r (node n) C) : ¬ Done (n + 1) C := by
    rintro ⟨j, hj, he⟩
    have hs : (order j).val ⊂ (order ⟨n, hn⟩).val :=
      he.symm ▸ (atNode n hn ▸ hC.2.1)
    have hl := earlier ⟨n, hn⟩ j hs
    have hn' : n < j.val := hl
    omega
  refine {
    node := node
    active := active
    critical := hcritical
    size := hsize
    active_zero := ?_
    active_next := ?_
    vertex := ?_
    parent_active := ?_
    frontier_critical := ?_
    no_descendant := ?_
    no_repeat := ?_
    covers := ?_
  }
  · ext C
    rw [mem, Finset.mem_singleton]
    have nDone : ¬ Done 0 C := by
      rintro ⟨j, hj, _⟩
      omega
    simp only [nDone, not_false_eq_true, and_true]
    change (C = top ∨ ∃ j : Fin N, j.val < 0 ∧ _) ↔ C = top
    simp
  · intro n hn
    ext C
    rw [mem, hBorn n hn, hDone n hn, Finset.mem_union, Finset.mem_erase, mem, mem_childSet]
    by_cases hc : CriticalChild src dst r (node n) C
    · have hd : ¬ (Done n C ∨ C = node n) := fun he =>
        newNotDone n hn C hc ((hDone n hn C).2 he)
      simp [hc, hd]
    · simp only [hc, or_false]
      constructor
      · rintro ⟨hb, hd⟩
        exact ⟨fun h => hd (Or.inr h), hb, fun h => hd (Or.inl h)⟩
      · rintro ⟨he, hb, hd⟩
        exact ⟨hb, fun h => h.elim hd he⟩
  · intro v hv
    rw [mem]
    have hC := rootedCritical_singleton src dst r hv (singletonsTight v)
    constructor
    · by_cases he : ({v} : Finset V) = top
      · exact Or.inl he
      · obtain ⟨S, hS, hc⟩ := hasParent {v} hC he
        let j := order.symm ⟨S, hS, criticalChild_parent_size src dst r hc⟩
        have hj : (order j).val = S :=
          congrArg Subtype.val (order.apply_symm_apply ⟨S, hS, criticalChild_parent_size src dst r hc⟩)
        exact Or.inr ⟨j, j.isLt, hj.symm ▸ hc⟩
    · rintro ⟨j, _, hj⟩
      have hcard := (order j).property.2
      rw [hj, Finset.card_singleton] at hcard
      omega
  · intro n hn
    rw [mem]
    constructor
    · by_cases he : node n = top
      · exact Or.inl he
      · obtain ⟨S, hS, hc⟩ := hasParent (node n) (hcritical n hn) he
        let j := order.symm ⟨S, hS, criticalChild_parent_size src dst r hc⟩
        have hj : (order j).val = S :=
          congrArg Subtype.val (order.apply_symm_apply ⟨S, hS, criticalChild_parent_size src dst r hc⟩)
        have hb := earlier j ⟨n, hn⟩ (hj.symm ▸ (atNode n hn ▸ hc.2.1))
        exact Or.inr ⟨j, hb, hj.symm ▸ hc⟩
    · rintro ⟨j, hj, he⟩
      have heq := orderInjective (he.trans (atNode n hn))
      have hval : j.val = n := congrArg Fin.val heq
      omega
  · intro n _ C hC
    exact bornCrit n C ((mem n C).1 hC).1
  · intro n hn C hC hproper
    rcases ((mem n C).1 hC).1 with hTop | ⟨j, hj, hchild⟩
    · have hsub := rootedCritical_subset_top src dst r (hcritical n hn)
      exact (Finset.ssubset_iff_subset_ne.mp hproper).2
        (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hproper).1 (hTop.symm ▸ hsub))
    · have hCroot := hchild.1
      have hsmall := (Finset.ssubset_iff_subset_ne.mp hproper).1
      obtain ⟨v, hv⟩ := tight_nonempty src dst hCroot.2.1
      have hjS := rootedCritical_laminar src dst r (order j).property.1 (hcritical n hn)
        ((Finset.ssubset_iff_subset_ne.mp hchild.2.1).1 hv) (hsmall hv)
      have neq : (order j).val ≠ node n := by
        intro he
        have heq := orderInjective (he.trans (atNode n hn))
        have hval : j.val = n := congrArg Fin.val heq
        omega
      rcases hjS with h | h
      · have hh := earlier ⟨n, hn⟩ j (atNode n hn ▸ Finset.ssubset_iff_subset_ne.mpr ⟨h, neq⟩)
        have hn' : n < j.val := hh
        omega
      · have hp : node n ⊂ (order j).val := Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm neq⟩
        have eq := hchild.2.2 (node n) (hcritical n hn) hsmall hp
        exact (Finset.ssubset_iff_subset_ne.mp hproper).2 eq.symm
  · intro i j hij hj he
    have hi : i < N := hij.trans hj
    have eq := orderInjective ((atNode i hi).symm.trans (he.trans (atNode j hj)))
    have hn' : i = j := congrArg Fin.val eq
    omega
  · intro S hS hSsize
    let j := order.symm ⟨S, hS, hSsize⟩
    exact ⟨j.val, j.isLt, (atNode j.val j.isLt).trans
      (congrArg Subtype.val (order.apply_symm_apply ⟨S, hS, hSsize⟩))⟩

end AIMath.TSP

#print axioms AIMath.TSP.scheduleOfOrdering
