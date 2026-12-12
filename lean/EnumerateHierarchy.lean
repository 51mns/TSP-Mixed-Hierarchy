import CutSignatures
import CriticalHierarchy

/-!
A finite reference recognizer for the critical shores and their hierarchy.
The search space is the fourth power of the labelled edge type.  It never
ranges over all vertex subsets.  The input includes a rooted tree basis.
-/
namespace AIMath.TSP.CutSignatures
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable (src dst : E → V) (B : RootedSubtreeBasis src dst)

abbrev Quad (E : Type) := E × E × E × E

def validQuad (p : Quad E) : Prop :=
  let (a, b, c, d) := p
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    ∀ f : E, pairSignature src dst B a b f = pairSignature src dst B c d f

instance (p : Quad E) : Decidable (validQuad src dst B p) := by
  unfold validQuad
  dsimp
  infer_instance

def quads : Finset (Quad E) := Finset.univ.filter (validQuad src dst B)

def shore (p : Quad E) : Finset V :=
  recoveredShore src dst B (fourEdges p.1 p.2.1 p.2.2.1 p.2.2.2)

def tightFamily : Finset (Finset V) := (quads src dst B).image (shore src dst B)

theorem recover_own_cut {S : Finset V} (h : B.root ∉ S) :
    recoveredShore src dst B (cutEdges src dst S) = S := by
  ext v
  simp only [recoveredShore, Finset.mem_filter, Finset.mem_univ, true_and,
    treePotential_cutPath, bit, if_neg h, add_zero]
  by_cases hv : v ∈ S <;> simp [hv]

theorem mem_tightFamily {S : Finset V} :
    S ∈ tightFamily src dst B ↔ B.root ∉ S ∧ Tight src dst S := by
  rw [tightFamily, Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b,c,d⟩, mem, rfl⟩
    obtain ⟨hab, hac, had, hbc, hbd, hcd, eq⟩ := (Finset.mem_filter.mp mem).2
    obtain ⟨T, avoids, tight, ht⟩ := pairMatch_recovers_tight src dst B
      hab hac had hbc hbd hcd (funext eq)
    change B.root ∉ recoveredShore src dst B (fourEdges a b c d) ∧
      Tight src dst (recoveredShore src dst B (fourEdges a b c d))
    rw [← ht, recover_own_cut src dst B avoids]
    exact ⟨avoids, tight⟩
  · rintro ⟨avoids, tight⟩
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,eq,matchPair⟩ :=
      tight_has_pairMatch src dst B tight
    refine ⟨(a,b,c,d), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hab, hac, had, hbc, hbd, hcd, congrFun matchPair⟩, ?_⟩
    change recoveredShore src dst B (fourEdges a b c d) = S
    rw [← eq, recover_own_cut src dst B avoids]

instance decCross (S T : Finset V) : Decidable (Crosses S T) := by
  unfold Crosses
  infer_instance

def criticalFamily : Finset (Finset V) :=
  let tight := tightFamily src dst B
  tight.filter fun S => ∀ T ∈ tight, ¬ Crosses S T

theorem mem_criticalFamily {S : Finset V} :
    S ∈ criticalFamily src dst B ↔ RootedCritical src dst B.root S := by
  simp only [criticalFamily, Finset.mem_filter, mem_tightFamily, RootedCritical,
    critical_iff_rooted_tight_nonCrossing src dst B, and_imp, and_assoc]

def childrenOf (S : Finset V) : Finset (Finset V) :=
  let family := criticalFamily src dst B
  family.filter fun T => T ⊂ S ∧ ∀ U ∈ family, T ⊆ U → U ⊂ S → U = T

theorem mem_childrenOf {S T : Finset V} :
    T ∈ childrenOf src dst B S ↔ CriticalChild src dst B.root S T := by
  simp only [childrenOf, Finset.mem_filter, mem_criticalFamily, CriticalChild]

omit [Fintype V] in
theorem quads_bound : (quads src dst B).card ≤ (Fintype.card E)^4 := by
  have h := Finset.card_filter_le Finset.univ (validQuad src dst B)
  rw [Finset.card_univ] at h
  apply h.trans
  simp only [Quad, Fintype.card_prod]
  exact le_of_eq (by ring)

theorem tightFamily_bound : (tightFamily src dst B).card ≤ (Fintype.card E)^4 :=
  Finset.card_image_le.trans (quads_bound src dst B)

theorem criticalFamily_bound : (criticalFamily src dst B).card ≤ (Fintype.card E)^4 :=
  (Finset.card_filter_le _ _).trans (tightFamily_bound src dst B)

end AIMath.TSP.CutSignatures
#print axioms AIMath.TSP.CutSignatures.mem_tightFamily
#print axioms AIMath.TSP.CutSignatures.mem_criticalFamily
#print axioms AIMath.TSP.CutSignatures.mem_childrenOf
#print axioms AIMath.TSP.CutSignatures.criticalFamily_bound
