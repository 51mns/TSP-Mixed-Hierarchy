import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

namespace TSPHierarchy
open Relation

variable {V : Type*} (edge : V → V → Prop)

def inside (S : V → Prop) : V → V → Prop :=
  fun x y => S x ∧ S y ∧ edge x y

theorem path_mono {S T : V → Prop} (hst : ∀ v, S v → T v)
    {x y : V} (p : ReflTransGen (inside edge S) x y) :
    ReflTransGen (inside edge T) x y := by
  induction p with
  | refl => exact ReflTransGen.refl
  | tail _ h ih =>
    exact ih.tail ⟨hst _ h.1, hst _ h.2.1, h.2.2⟩

-- All branches use a finite child index set. The recursive witness gives
-- internally connected child pieces, not merely reachability through the
-- ambient graph. Each quotient edge must lift to a selected edge inside S.
inductive ConnectedHierarchy (edge : V → V → Prop) : (V → Prop) → Prop where
  | leaf (a : V) : ConnectedHierarchy edge (fun x => x = a)
  | node {S : V → Prop} (k : ℕ) (part : V → Fin k)
      (qedge : Fin k → Fin k → Prop)
      (lift : ∀ a b, qedge a b →
        ∃ x y, S x ∧ S y ∧ part x = a ∧ part y = b ∧ edge x y)
      (conn : ∀ a b, ReflTransGen qedge a b)
      (children : ∀ i : Fin k, ConnectedHierarchy edge (fun v => S v ∧ part v = i)) :
      ConnectedHierarchy edge S

theorem lift_inside {S : V → Prop} {C : Type*}
    (part : V → C) (qedge : C → C → Prop)
    (fiber : ∀ x y, S x → S y → part x = part y →
      ReflTransGen (inside edge S) x y)
    (lift : ∀ a b, qedge a b →
      ∃ x y, S x ∧ S y ∧ part x = a ∧ part y = b ∧ edge x y)
    {a b : C} (path : ReflTransGen qedge a b) :
    ∀ x y, S x → S y → part x = a → part y = b →
      ReflTransGen (inside edge S) x y := by
  induction path with
  | refl =>
    intro x y hx hy px py
    exact fiber x y hx hy (px.trans py.symm)
  | @tail b c path e ih =>
    intro x y hx hy px py
    obtain ⟨u, v, su, sv, pu, pv, huv⟩ := lift b c e
    exact (ih x u hx su px pu).trans
      ((ReflTransGen.single ⟨su, sv, huv⟩).trans
        (fiber v y sv hy (pv.trans py.symm)))

theorem internally_connected {S : V → Prop} (h : ConnectedHierarchy edge S) :
    ∀ x y, S x → S y → ReflTransGen (inside edge S) x y := by
  induction h with
  | leaf a =>
    intro x y hx hy
    have eq : x = y := hx.trans hy.symm
    rw [eq]
  | @node S k part qedge lift conn children ih =>
    intro x y hx hy
    apply lift_inside edge part qedge _ lift (conn (part x) (part y)) x y hx hy rfl rfl
    intro u v su sv e
    have p := ih (part u) u v ⟨su, rfl⟩ ⟨sv, e.symm⟩
    exact path_mono edge (fun _ h => h.1) p

-- Four actual nonnegative multiplicities have positive even total whenever
-- their parity-mask cardinality is even and one incident edge is present.
theorem positive_even_boundary (a b c d : ℕ)
    (hp : (a % 2 + b % 2 + c % 2 + d % 2) % 2 = 0)
    (hn : 0 < a ∨ 0 < b ∨ 0 < c ∨ 0 < d) :
    0 < a+b+c+d ∧ (a+b+c+d) % 2 = 0 := by
  omega

-- The smallest cluster containing both endpoints is unique in a finite
-- laminar family. The existence of a top cluster supplies hnonempty.
theorem unique_owner [DecidableEq V] (F : Finset (Finset V)) (x y : V)
    (hnonempty : ∃ S ∈ F, x ∈ S ∧ y ∈ S)
    (hlam : ∀ S ∈ F, ∀ T ∈ F, x ∈ S → x ∈ T → S ⊆ T ∨ T ⊆ S) :
    ∃! S, S ∈ F ∧ x ∈ S ∧ y ∈ S ∧
      (∀ T ∈ F, x ∈ T → y ∈ T → S ⊆ T) := by
  let cand := F.filter (fun S => x ∈ S ∧ y ∈ S)
  have hc : cand.Nonempty := by
    obtain ⟨S, hS, hx, hy⟩ := hnonempty
    exact ⟨S, Finset.mem_filter.mpr ⟨hS, hx, hy⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image cand Finset.card hc
  have hs := Finset.mem_filter.mp hS
  have hleast : ∀ T ∈ F, x ∈ T → y ∈ T → S ⊆ T := by
    intro T hT hx hy
    rcases hlam S hs.1 T hT hs.2.1 hx with h | h
    · exact h
    · have hcard := hmin T (Finset.mem_filter.mpr ⟨hT, hx, hy⟩)
      have e : T = S := Finset.eq_of_subset_of_card_le h hcard
      exact e ▸ Finset.Subset.rfl
  refine ⟨S, ⟨hs.1, hs.2.1, hs.2.2, hleast⟩, ?_⟩
  intro T ht
  exact Finset.Subset.antisymm (ht.2.2.2 S hs.1 hs.2.1 hs.2.2)
    (hleast T ht.1 ht.2.1 ht.2.2.1)

end TSPHierarchy

#print axioms TSPHierarchy.internally_connected
#print axioms TSPHierarchy.positive_even_boundary
#print axioms TSPHierarchy.unique_owner
