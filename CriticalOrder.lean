import HierarchySchedule
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort

namespace AIMath.TSP

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable (src dst : E → V) (r : V)

/-- The nonsingleton rooted critical regions that form the internal hierarchy. -/
abbrev CriticalOrderNode :=
  {S : Finset V // RootedCritical src dst r S ∧ 2 ≤ S.card}

/-- A private wrapper gives the scheduling order its own `LT` instance; the
target subtype already carries the usual subset order. -/
structure CriticalOrderRankedNode where
  node : CriticalOrderNode src dst r

noncomputable def criticalOrderRankedNodeEquiv :
    CriticalOrderRankedNode src dst r ≃ CriticalOrderNode src dst r where
  toFun := CriticalOrderRankedNode.node
  invFun := fun S => ⟨S⟩
  left_inv := by intro S; cases S; rfl
  right_inv := by intro S; rfl

/-- The key orders larger regions first (ancestors have smaller ranks). The
second coordinate is a finite tie-breaker, so this key is injective. -/
noncomputable def criticalOrderKey (S : CriticalOrderRankedNode src dst r) :
    ℕ ×ₗ Fin (Fintype.card (Finset V)) :=
  toLex
    (criticalStageRank src dst r S.node.1, Fintype.equivFin (Finset V) S.node.1)

theorem criticalOrderKey_injective :
    Function.Injective (criticalOrderKey src dst r) := by
  intro S T h
  have hp :
      (criticalStageRank src dst r S.node.1, Fintype.equivFin (Finset V) S.node.1) =
      (criticalStageRank src dst r T.node.1, Fintype.equivFin (Finset V) T.node.1) :=
    (toLex (α := ℕ × Fin (Fintype.card (Finset V)))).injective h
  have hcode : Fintype.equivFin (Finset V) S.node.1 =
      Fintype.equivFin (Finset V) T.node.1 := congrArg Prod.snd hp
  have hsets : S.node.1 = T.node.1 := (Fintype.equivFin (Finset V)).injective hcode
  cases S with
  | mk s =>
    cases T with
    | mk t =>
      simp only [CriticalOrderRankedNode.mk.injEq]
      apply Subtype.ext
      exact hsets

/-- Lift the lexicographic key to a linear order on hierarchy nodes. -/
noncomputable abbrev criticalOrderLinearOrder :
    LinearOrder (CriticalOrderRankedNode src dst r) :=
  LinearOrder.lift' (criticalOrderKey src dst r)
    (criticalOrderKey_injective src dst r)

theorem criticalOrderKey_lt_of_strict_ancestor {C S : Finset V}
    (hC : RootedCritical src dst r C) (hS : RootedCritical src dst r S)
    (hCsize : 2 ≤ C.card) (hSsize : 2 ≤ S.card) (hCS : C ⊂ S) :
    criticalOrderKey src dst r ⟨⟨S, hS, hSsize⟩⟩ <
      criticalOrderKey src dst r ⟨⟨C, hC, hCsize⟩⟩ := by
  have hsize : C.card < S.card := Finset.card_lt_card hCS
  have hrank := criticalStageRank_lt_of_card_lt src dst r hC hS hsize
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hrank)

/-- A contiguous finite enumeration of all nonsingleton rooted critical
regions, with every strict ancestor assigned a smaller index than its child. -/
theorem exists_criticalOrder_enumeration :
    ∃ N : ℕ, ∃ e : Fin N ≃ CriticalOrderNode src dst r,
      ∀ {C S : Finset V} (hC : RootedCritical src dst r C)
        (hS : RootedCritical src dst r S) (hCsize : 2 ≤ C.card)
        (hSsize : 2 ≤ S.card),
        C ⊂ S →
        (e.symm ⟨S, hS, hSsize⟩).val < (e.symm ⟨C, hC, hCsize⟩).val := by
  classical
  letI : LinearOrder (CriticalOrderRankedNode src dst r) :=
    criticalOrderLinearOrder src dst r
  letI : Fintype (CriticalOrderNode src dst r) := Fintype.ofFinite _
  letI : Fintype (CriticalOrderRankedNode src dst r) :=
    Fintype.ofEquiv (CriticalOrderNode src dst r)
      (criticalOrderRankedNodeEquiv src dst r).symm
  let o := Fintype.orderIsoFinOfCardEq (CriticalOrderRankedNode src dst r) rfl
  let e := o.toEquiv.trans (criticalOrderRankedNodeEquiv src dst r)
  refine ⟨Fintype.card (CriticalOrderRankedNode src dst r), e, ?_⟩
  intro C S hC hS hCsize hSsize hCS
  have hkey := criticalOrderKey_lt_of_strict_ancestor
    src dst r hC hS hCsize hSsize hCS
  have hnodes :
      (⟨⟨S, hS, hSsize⟩⟩ : CriticalOrderRankedNode src dst r) <
        (⟨⟨C, hC, hCsize⟩⟩ : CriticalOrderRankedNode src dst r) := by
    change criticalOrderKey src dst r ⟨⟨S, hS, hSsize⟩⟩ <
      criticalOrderKey src dst r ⟨⟨C, hC, hCsize⟩⟩
    exact hkey
  have hindex :
      o.symm (⟨⟨S, hS, hSsize⟩⟩ : CriticalOrderRankedNode src dst r) <
        o.symm (⟨⟨C, hC, hCsize⟩⟩ : CriticalOrderRankedNode src dst r) :=
    o.symm.strictMono hnodes
  simpa only [e, Equiv.symm_trans_apply, criticalOrderRankedNodeEquiv, o,
    Fin.lt_iff_val_lt_val] using hindex

end AIMath.TSP
