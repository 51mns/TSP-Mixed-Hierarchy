import CriticalCuts
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace AIMath.TSP.CutSignatures

variable {V E : Type*} [DecidableEq V] [Fintype V]
  [DecidableEq E] [Fintype E]

abbrev F2 := ZMod 2

/-- The characteristic-two encoding of a proposition. -/
def bit (p : Prop) [Decidable p] : F2 := if p then 1 else 0

def separates (subtree : E → Finset V) (u v : V) (e : E) : Prop :=
  (u ∈ subtree e ∧ v ∉ subtree e) ∨ (v ∈ subtree e ∧ u ∉ subtree e)

instance (subtree : E → Finset V) (u v : V) (e : E) :
    Decidable (separates subtree u v e) := by
  unfold separates
  infer_instance

/-- The rooted-tree potential of an edge set: XOR of the rooted subtree masks
    for its selected tree edges.  We use `ZMod 2` so the XOR is a finite sum. -/
def treePotential (treeEdges : Finset E) (subtree : E → Finset V)
    (X : Finset E) (v : V) : F2 :=
  ∑ e ∈ X, if e ∈ treeEdges ∧ v ∈ subtree e then 1 else 0

def treeAdjacent (src dst : E → V) (treeEdges : Finset E) (u v : V) : Prop :=
  ∃ e, e ∈ treeEdges ∧
    ((src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u))

/-- A rooted spanning-tree cut basis. `treeStep` says a tree edge's endpoints
    are separated by exactly its own rooted subtree among the tree masks;
    `spanning` says the selected tree edges reach every vertex from the root.
    Together with `rootAvoids`, these structural facts imply the usual path
    parity identity (`treePotential_cutPath` below). -/
structure RootedSubtreeBasis (src dst : E → V) where
  root : V
  treeEdges : Finset E
  subtree : E → Finset V
  rootAvoids : ∀ e ∈ treeEdges, root ∉ subtree e
  treeStep : ∀ t ∈ treeEdges, ∀ e,
    (e ∈ treeEdges ∧ separates subtree (src t) (dst t) e) ↔ e = t
  spanning : ∀ v, Relation.ReflTransGen (treeAdjacent src dst treeEdges) root v

variable (src dst : E → V)

/-- One labelled edge's fundamental-cycle signature. A chord contributes its
    own coordinate; a tree edge contributes to a chord exactly when its
    rooted subtree separates the chord endpoints. -/
def edgeSignature (B : RootedSubtreeBasis src dst) (e : E) : E → F2 :=
  fun f => if f ∈ B.treeEdges then 0 else
    (if e = f then 1 else 0) +
      (if e ∈ B.treeEdges ∧ separates B.subtree (src f) (dst f) e then 1 else 0)

/-- The signature of a labelled edge set is the XOR (sum in `F₂`) of its
    individual edge signatures. -/
def signature (B : RootedSubtreeBasis src dst) (X : Finset E) : E → F2 :=
  fun f => ∑ e ∈ X, edgeSignature src dst B e f

/-- The chord-coordinate incidence mismatch for a set against its recovered
    rooted shore. -/
def mismatch (B : RootedSubtreeBasis src dst) (X : Finset E) (f : E) : F2 :=
  if f ∈ B.treeEdges then 0 else
    bit (f ∈ X) + treePotential B.treeEdges B.subtree X (src f) +
      treePotential B.treeEdges B.subtree X (dst f)

lemma bit_eq_one_iff (p : Prop) [Decidable p] : bit p = 1 ↔ p := by
  by_cases hp : p <;> simp [bit, hp]

lemma bit_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    bit P = bit Q := by
  by_cases hp : P
  · have hq := h.mp hp
    simp [bit, hp, hq]
  · have hq : ¬ Q := fun hq => hp (h.mpr hq)
    simp [bit, hp, hq]

lemma bit_of_zmod_eq_self (x : F2) : bit (x = 1) = x := by
  fin_cases x <;> norm_num [bit]

lemma add_self (x : F2) : x + x = 0 := by
  have h : (2 : F2) = 0 := ZMod.natCast_self 2
  calc
    x + x = (2 : F2) * x := by ring
    _ = 0 := by rw [h]; simp

lemma add3_zero_iff (a b c : F2) : a + b + c = 0 ↔ b + c = a := by
  constructor
  · intro h
    have ha := add_self a
    calc
      b + c = (a + a) + (b + c) := by rw [ha]; simp
      _ = a + (a + b + c) := by abel
      _ = a := by rw [h]; simp
  · intro h
    calc
      a + b + c = a + (b + c) := by abel
      _ = a + a := by rw [h]
      _ = 0 := add_self a

lemma four_sum_zero_iff_pair_eq (a b c d : F2) :
    a + b + c + d = 0 ↔ a + b = c + d := by
  constructor
  · intro h
    calc
      a + b = (a + b) + (a + b + c + d) := by rw [h]; simp
      _ = c + d := by
        calc
          (a + b) + (a + b + c + d) = (a + a) + (b + b) + (c + d) := by abel
          _ = c + d := by rw [add_self a, add_self b]; simp
  · intro h
    calc
      a + b + c + d = (a + b) + (c + d) := by abel
      _ = (a + b) + (a + b) := by rw [h.symm]
      _ = 0 := add_self _

lemma bit_separates_add (P Q : Prop) [Decidable P] [Decidable Q] :
    bit P + bit Q = bit ((P ∧ ¬ Q) ∨ (Q ∧ ¬ P)) := by
  by_cases hP : P <;> by_cases hQ : Q <;>
    simp [bit, hP, hQ]
  exact add_self 1

omit [Fintype V] [Fintype E] in
lemma treePotential_add (B : RootedSubtreeBasis src dst) (X : Finset E)
    (u v : V) :
    treePotential B.treeEdges B.subtree X u +
      treePotential B.treeEdges B.subtree X v =
    ∑ e ∈ X,
      if e ∈ B.treeEdges ∧ separates B.subtree u v e then 1 else 0 := by
  unfold treePotential
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases ht : e ∈ B.treeEdges
  · simp only [ht, true_and]
    simpa [bit, separates] using
      (bit_separates_add (u ∈ B.subtree e) (v ∈ B.subtree e))
  · simp [ht]

omit [Fintype V] [Fintype E] in
lemma signature_eq_mismatch (B : RootedSubtreeBasis src dst)
    (X : Finset E) (f : E) : signature src dst B X f = mismatch src dst B X f := by
  by_cases hf : f ∈ B.treeEdges
  · simp [signature, edgeSignature, mismatch, hf]
  · simp only [signature, edgeSignature, hf, ↓reduceIte, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq']
    rw [(treePotential_add src dst B X (src f) (dst f)).symm]
    simp only [mismatch, hf, ↓reduceIte, bit]
    ring

omit [Fintype V] [Fintype E] in
lemma treePotential_treeStep (B : RootedSubtreeBasis src dst) (X : Finset E)
    {t : E} (ht : t ∈ B.treeEdges) :
    treePotential B.treeEdges B.subtree X (src t) +
      treePotential B.treeEdges B.subtree X (dst t) = bit (t ∈ X) := by
  have hsum :
      (∑ e ∈ X,
        if e ∈ B.treeEdges ∧ separates B.subtree (src t) (dst t) e then (1 : F2) else 0) =
        ∑ e ∈ X, if e = t then (1 : F2) else 0 := by
    apply Finset.sum_congr rfl
    intro e he
    simp only [B.treeStep t ht e]
  calc
    treePotential B.treeEdges B.subtree X (src t) +
        treePotential B.treeEdges B.subtree X (dst t) =
      ∑ e ∈ X,
        if e ∈ B.treeEdges ∧ separates B.subtree (src t) (dst t) e then 1 else 0 :=
          treePotential_add src dst B X (src t) (dst t)
    _ = ∑ e ∈ X, if e = t then 1 else 0 := hsum
    _ = bit (t ∈ X) := by rw [Finset.sum_ite_eq']; simp [bit]

lemma add_cross_equal (a b c d : F2) (h : a + b = c + d) : a + c = b + d := by
  calc
    a + c = a + (b + b) + c := by rw [add_self b]; simp
    _ = (a + b) + (b + c) := by abel
    _ = (c + d) + (b + c) := by rw [h]
    _ = b + d + (c + c) := by abel
    _ = b + d := by rw [add_self c]; simp

omit [Fintype V] [DecidableEq E] [Fintype E] in
lemma crossesBoundary_bit (S : Finset V) (e : E) :
    bit (AIMath.TSP.crossesBoundary src dst S e) =
      bit (src e ∈ S) + bit (dst e ∈ S) := by
  change bit ((src e ∈ S ∧ dst e ∉ S) ∨ (dst e ∈ S ∧ src e ∉ S)) = _
  exact (bit_separates_add (src e ∈ S) (dst e ∈ S)).symm

omit [Fintype V] [Fintype E] in
lemma treePotential_root (B : RootedSubtreeBasis src dst) (X : Finset E) :
    treePotential B.treeEdges B.subtree X B.root = 0 := by
  unfold treePotential
  apply Finset.sum_eq_zero
  intro e he
  by_cases ht : e ∈ B.treeEdges
  · simp [ht, B.rootAvoids e ht]
  · simp [ht]

omit [Fintype V] in
/-- Connectivity propagates the endpoint parity law from each tree edge to
    every vertex. This derives the path parity premise from the tree masks. -/
theorem treePotential_cutPath (B : RootedSubtreeBasis src dst) (S : Finset V) (v : V) :
    treePotential B.treeEdges B.subtree (AIMath.TSP.cutEdges src dst S) v =
      bit (v ∈ S) + bit (B.root ∈ S) := by
  let defect := fun w =>
    treePotential B.treeEdges B.subtree (AIMath.TSP.cutEdges src dst S) w + bit (w ∈ S)
  have hlocal {t : E} (ht : t ∈ B.treeEdges) : defect (src t) = defect (dst t) := by
    dsimp [defect]
    have hp := treePotential_treeStep src dst B (AIMath.TSP.cutEdges src dst S) ht
    have hmem : t ∈ AIMath.TSP.cutEdges src dst S ↔
        AIMath.TSP.crossesBoundary src dst S t := by simp [AIMath.TSP.cutEdges]
    have hb : bit (t ∈ AIMath.TSP.cutEdges src dst S) =
        bit (src t ∈ S) + bit (dst t ∈ S) := by
      calc
        bit (t ∈ AIMath.TSP.cutEdges src dst S) =
            bit (AIMath.TSP.crossesBoundary src dst S t) := bit_congr hmem
        _ = bit (src t ∈ S) + bit (dst t ∈ S) := crossesBoundary_bit src dst S t
    have hparity := hp.trans hb
    exact add_cross_equal _ _ _ _ hparity
  have hadj {u w : V} (h : treeAdjacent src dst B.treeEdges u w) : defect u = defect w := by
    rcases h with ⟨e, he, hends⟩
    rcases hends with ⟨hu, hw⟩ | ⟨hw, hu⟩
    · subst u
      subst w
      exact hlocal he
    · subst u
      subst w
      exact (hlocal he).symm
  have hconst : ∀ w, Relation.ReflTransGen (treeAdjacent src dst B.treeEdges) B.root w →
      defect B.root = defect w := by
    intro w hpath
    induction hpath with
    | refl => rfl
    | @tail a b _ edge ih => exact ih.trans (hadj edge)
  have hroot : defect B.root = bit (B.root ∈ S) := by
    dsimp [defect]
    rw [treePotential_root src dst B (AIMath.TSP.cutEdges src dst S)]
    simp
  have hvalue := hconst v (B.spanning v)
  rw [hroot] at hvalue
  have hsum : treePotential B.treeEdges B.subtree
      (AIMath.TSP.cutEdges src dst S) v + bit (v ∈ S) + bit (B.root ∈ S) = 0 := by
    calc
      treePotential B.treeEdges B.subtree (AIMath.TSP.cutEdges src dst S) v +
          bit (v ∈ S) + bit (B.root ∈ S) =
        bit (B.root ∈ S) + bit (B.root ∈ S) := by rw [hvalue]
      _ = 0 := add_self _
  exact ((add3_zero_iff _ _ _).1 hsum).symm

omit [Fintype V] [DecidableEq E] [Fintype E] in
lemma crossesBoundary_iff_values (S : Finset V) (e : E) :
    AIMath.TSP.crossesBoundary src dst S e ↔
      bit (src e ∈ S) + bit (dst e ∈ S) = 1 := by
  constructor
  · intro h
    rw [← crossesBoundary_bit src dst S e]
    exact (bit_eq_one_iff (AIMath.TSP.crossesBoundary src dst S e)).2 h
  · intro h
    have hb : bit (AIMath.TSP.crossesBoundary src dst S e) = 1 := by
      rw [crossesBoundary_bit src dst S e]
      exact h
    exact (bit_eq_one_iff _).1 hb

def recoveredShore (B : RootedSubtreeBasis src dst) (X : Finset E) : Finset V :=
  Finset.univ.filter (fun v => treePotential B.treeEdges B.subtree X v = 1)

omit [Fintype E] in
lemma recovered_root_avoided (B : RootedSubtreeBasis src dst) (X : Finset E) :
    B.root ∉ recoveredShore src dst B X := by
  classical
  simp only [recoveredShore, Finset.mem_filter, Finset.mem_univ, true_and]
  have hz := treePotential_root src dst B X
  rw [hz]
  norm_num

omit [Fintype E] in
lemma recovered_boundary_iff (B : RootedSubtreeBasis src dst) (X : Finset E)
    (hSig : ∀ f, f ∉ B.treeEdges → signature src dst B X f = 0) (e : E) :
    AIMath.TSP.crossesBoundary src dst (recoveredShore src dst B X) e ↔ e ∈ X := by
  classical
  rw [crossesBoundary_iff_values]
  have hu : src e ∈ recoveredShore src dst B X ↔
      treePotential B.treeEdges B.subtree X (src e) = 1 := by
    simp [recoveredShore]
  have hv : dst e ∈ recoveredShore src dst B X ↔
      treePotential B.treeEdges B.subtree X (dst e) = 1 := by
    simp [recoveredShore]
  rw [bit_congr hu, bit_congr hv,
    bit_of_zmod_eq_self (treePotential B.treeEdges B.subtree X (src e)),
    bit_of_zmod_eq_self (treePotential B.treeEdges B.subtree X (dst e))]
  by_cases ht : e ∈ B.treeEdges
  · rw [treePotential_treeStep src dst B X ht]
    exact bit_eq_one_iff (e ∈ X)
  · have hs := hSig e ht
    rw [signature_eq_mismatch src dst B X e] at hs
    simp only [mismatch, ht, ↓reduceIte] at hs
    have hv : treePotential B.treeEdges B.subtree X (src e) +
        treePotential B.treeEdges B.subtree X (dst e) = bit (e ∈ X) := by
      exact (add3_zero_iff _ _ _).1 hs
    rw [hv]
    exact bit_eq_one_iff (e ∈ X)

/-- Exact recognition theorem: all off-tree fundamental-cycle mismatch
    coordinates vanish iff the selected edge IDs are one cut. The returned
    shore excludes the root, fixing the complement ambiguity. -/
theorem signature_zero_iff_rooted_cut (B : RootedSubtreeBasis src dst)
    (X : Finset E) :
    (∀ f, f ∉ B.treeEdges → signature src dst B X f = 0) ↔
      ∃ S : Finset V, B.root ∉ S ∧ AIMath.TSP.cutEdges src dst S = X := by
  constructor
  · intro hSig
    refine ⟨recoveredShore src dst B X, recovered_root_avoided src dst B X, ?_⟩
    ext e
    simp only [AIMath.TSP.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact recovered_boundary_iff src dst B X hSig e
  · rintro ⟨S, _hroot, hcut⟩ f hf
    have hmem : f ∈ AIMath.TSP.cutEdges src dst S ↔
        AIMath.TSP.crossesBoundary src dst S f := by
      simp [AIMath.TSP.cutEdges]
    have hcutbit : bit (f ∈ AIMath.TSP.cutEdges src dst S) =
        bit (src f ∈ S) + bit (dst f ∈ S) := by
      calc
        bit (f ∈ AIMath.TSP.cutEdges src dst S) =
            bit (AIMath.TSP.crossesBoundary src dst S f) := bit_congr hmem
        _ = bit (src f ∈ S) + bit (dst f ∈ S) := crossesBoundary_bit src dst S f
    have hpathU := treePotential_cutPath src dst B S (src f)
    have hpathV := treePotential_cutPath src dst B S (dst f)
    have hmis : mismatch src dst B (AIMath.TSP.cutEdges src dst S) f = 0 := by
      simp only [mismatch, hf, ↓reduceIte]
      rw [hcutbit, hpathU, hpathV]
      calc
        bit (src f ∈ S) + bit (dst f ∈ S) +
            (bit (src f ∈ S) + bit (B.root ∈ S)) +
            (bit (dst f ∈ S) + bit (B.root ∈ S)) =
              (bit (src f ∈ S) + bit (src f ∈ S)) +
                (bit (dst f ∈ S) + bit (dst f ∈ S)) +
                (bit (B.root ∈ S) + bit (B.root ∈ S)) := by abel
        _ = 0 := by
          calc
            (bit (src f ∈ S) + bit (src f ∈ S)) +
                (bit (dst f ∈ S) + bit (dst f ∈ S)) +
                (bit (B.root ∈ S) + bit (B.root ∈ S)) =
              0 + 0 + 0 := by
                rw [add_self (bit (src f ∈ S)), add_self (bit (dst f ∈ S)),
                  add_self (bit (B.root ∈ S))]
            _ = 0 := by simp
    have hsig : signature src dst B (AIMath.TSP.cutEdges src dst S) f = 0 := by
      calc
        signature src dst B (AIMath.TSP.cutEdges src dst S) f =
            mismatch src dst B (AIMath.TSP.cutEdges src dst S) f :=
              signature_eq_mismatch src dst B _ f
        _ = 0 := hmis
    simpa [hcut] using hsig

def fourEdges (a b c d : E) : Finset E := {a, b, c, d}

def pairSignature (B : RootedSubtreeBasis src dst) (a b : E) : E → F2 :=
  fun f => edgeSignature src dst B a f + edgeSignature src dst B b f

def PairMatch (B : RootedSubtreeBasis src dst) (a b c d : E) : Prop :=
  pairSignature src dst B a b = pairSignature src dst B c d

omit [Fintype V] [Fintype E] in
lemma signature_four_edges (B : RootedSubtreeBasis src dst) (a b c d : E)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (f : E) :
    signature src dst B (fourEdges a b c d) f =
      edgeSignature src dst B a f + edgeSignature src dst B b f +
        edgeSignature src dst B c f + edgeSignature src dst B d f := by
  classical
  simp [signature, fourEdges, hab, hac, had, hbc, hbd, hcd]
  ring

omit [Fintype V] [Fintype E] in
lemma signature_two_edges (B : RootedSubtreeBasis src dst) (a b : E)
    (hab : a ≠ b) (f : E) :
    signature src dst B {a, b} f =
      edgeSignature src dst B a f + edgeSignature src dst B b f := by
  classical
  simp [signature, hab]

lemma two_sum_zero_iff_equal (a b : F2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = a + 0 := by simp
      _ = a + (a + b) := by rw [h]
      _ = (a + a) + b := by abel
      _ = b := by rw [add_self a]; simp
  · rintro rfl
    exact add_self _

/-- Distinct edges have equal fundamental-cycle signatures exactly when the
    two labelled IDs form a cut. This is the 2-cut collision rejected by the
    Python preprocessing step. -/
theorem equal_signatures_iff_two_cut (B : RootedSubtreeBasis src dst)
    {a b : E} (hab : a ≠ b) :
    edgeSignature src dst B a = edgeSignature src dst B b ↔
      ∃ S : Finset V, B.root ∉ S ∧ AIMath.TSP.cutEdges src dst S = {a, b} := by
  constructor
  · intro heq
    have hzero : ∀ f, f ∉ B.treeEdges → signature src dst B {a, b} f = 0 := by
      intro f hf
      rw [signature_two_edges src dst B a b hab f]
      have heqf := congrFun heq f
      exact (two_sum_zero_iff_equal _ _).2 heqf
    exact (signature_zero_iff_rooted_cut src dst B {a, b}).1 hzero
  · rintro ⟨S, hroot, hcut⟩
    funext f
    by_cases hf : f ∈ B.treeEdges
    · simp [edgeSignature, hf]
    · have hzero := (signature_zero_iff_rooted_cut src dst B {a, b}).2
        ⟨S, hroot, hcut⟩ f hf
      rw [signature_two_edges src dst B a b hab f] at hzero
      exact (two_sum_zero_iff_equal _ _).1 hzero

/-- A collision of pair signatures on four distinct labelled IDs certifies
    that precisely those IDs are the boundary of a root-avoiding tight shore. -/
theorem pairMatch_recovers_tight (B : RootedSubtreeBasis src dst)
    {a b c d : E} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hm : PairMatch src dst B a b c d) :
    ∃ S : Finset V, B.root ∉ S ∧ AIMath.TSP.Tight src dst S ∧
      AIMath.TSP.cutEdges src dst S = fourEdges a b c d := by
  classical
  let X := fourEdges a b c d
  have hzero : ∀ f, f ∉ B.treeEdges → signature src dst B X f = 0 := by
    intro f hf
    have hp : edgeSignature src dst B a f + edgeSignature src dst B b f =
        edgeSignature src dst B c f + edgeSignature src dst B d f := by
      simpa [pairSignature] using congrFun hm f
    have hfour := signature_four_edges src dst B a b c d hab hac had hbc hbd hcd f
    calc
      signature src dst B X f =
          edgeSignature src dst B a f + edgeSignature src dst B b f +
            edgeSignature src dst B c f + edgeSignature src dst B d f := hfour
      _ = 0 := (four_sum_zero_iff_pair_eq _ _ _ _).2 hp
  obtain ⟨S, hr, hcut⟩ := (signature_zero_iff_rooted_cut src dst B X).1 hzero
  refine ⟨S, hr, ?_, hcut⟩
  change (AIMath.TSP.cutEdges src dst S).card = 4
  rw [hcut]
  simp [X, fourEdges, hab, hac, had, hbc, hbd, hcd]

/-- Every cardinality-four cut induces a pair-signature collision; the four
    IDs are the original labelled ports, so parallel edges remain distinct. -/
theorem tight_has_pairMatch (B : RootedSubtreeBasis src dst) {S : Finset V}
    (hT : AIMath.TSP.Tight src dst S) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      AIMath.TSP.cutEdges src dst S = fourEdges a b c d ∧
      PairMatch src dst B a b c d := by
  classical
  have hcard : (AIMath.TSP.cutEdges src dst S).card = 4 := hT
  rcases Finset.card_eq_four.mp hcard with
    ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcut⟩
  obtain ⟨T, hroot, hTcut⟩ : ∃ T : Finset V, B.root ∉ T ∧
      AIMath.TSP.cutEdges src dst T = AIMath.TSP.cutEdges src dst S := by
    by_cases hr : B.root ∈ S
    · refine ⟨AIMath.TSP.exterior S, ?_, AIMath.TSP.cutEdges_exterior src dst S⟩
      simp [AIMath.TSP.exterior, hr]
    · exact ⟨S, hr, rfl⟩
  have hsig : ∀ f, f ∉ B.treeEdges →
      signature src dst B (AIMath.TSP.cutEdges src dst S) f = 0 := by
    intro f hf
    have hzero := (signature_zero_iff_rooted_cut src dst B
      (AIMath.TSP.cutEdges src dst S)).2 ⟨T, hroot, hTcut⟩ f hf
    exact hzero
  have hcutQuad : AIMath.TSP.cutEdges src dst S = fourEdges a b c d := by
    simpa [fourEdges] using hcut
  have hpair : PairMatch src dst B a b c d := by
    funext f
    by_cases hf : f ∈ B.treeEdges
    · simp [pairSignature, edgeSignature, hf]
    · have hz := hsig f hf
      rw [hcutQuad] at hz
      rw [signature_four_edges src dst B a b c d hab hac had hbc hbd hcd f] at hz
      have hpairf := (four_sum_zero_iff_pair_eq _ _ _ _).1 hz
      simpa [pairSignature] using hpairf
  exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, by simpa [fourEdges] using hcut, hpair⟩

theorem crosses_exterior_iff (C S : Finset V) :
    AIMath.TSP.Crosses C (AIMath.TSP.exterior S) ↔ AIMath.TSP.Crosses C S := by
  simp only [AIMath.TSP.Crosses, AIMath.TSP.mem_exterior, not_not]
  constructor
  · rintro ⟨⟨a, haC, haNotS⟩, ⟨b, hbC, hbS⟩,
      ⟨c, hcNotS, hcNotC⟩, ⟨d, hdNotC, hdS⟩⟩
    exact ⟨⟨b, hbC, hbS⟩, ⟨a, haC, haNotS⟩,
      ⟨d, hdS, hdNotC⟩, ⟨c, hcNotC, hcNotS⟩⟩
  · rintro ⟨⟨a, haC, haS⟩, ⟨b, hbC, hbNotS⟩,
      ⟨c, hcS, hcNotC⟩, ⟨d, hdNotC, hdNotS⟩⟩
    exact ⟨⟨b, hbC, hbNotS⟩, ⟨a, haC, haS⟩,
      ⟨d, hdNotS, hdNotC⟩, ⟨c, hcNotC, hcS⟩⟩

omit [DecidableEq E] in
/-- Criticality can be checked against only root-avoiding tight shores:
    any tight shore containing the root can be replaced by its exterior, which
    has the same boundary and the same crossing behavior. -/
theorem critical_iff_rooted_tight_nonCrossing (B : RootedSubtreeBasis src dst)
    {C : Finset V} :
    AIMath.TSP.Critical src dst C ↔
      AIMath.TSP.Tight src dst C ∧
        ∀ S, B.root ∉ S → AIMath.TSP.Tight src dst S →
          ¬ AIMath.TSP.Crosses C S := by
  constructor
  · intro hC
    exact ⟨hC.1, fun S _ hS => hC.2 S hS⟩
  · rintro ⟨hC, hNo⟩
    refine ⟨hC, ?_⟩
    intro S hS hcross
    by_cases hroot : B.root ∈ S
    · have hExteriorRoot : B.root ∉ AIMath.TSP.exterior S := by
        simp [AIMath.TSP.exterior, hroot]
      exact hNo (AIMath.TSP.exterior S) hExteriorRoot
        (AIMath.TSP.tight_exterior src dst hS)
        ((crosses_exterior_iff C S).2 hcross)
    · exact hNo S hroot hS hcross

#print axioms signature_eq_mismatch
#print axioms treePotential_treeStep
#print axioms treePotential_cutPath
#print axioms signature_zero_iff_rooted_cut
#print axioms equal_signatures_iff_two_cut
#print axioms pairMatch_recovers_tight
#print axioms tight_has_pairMatch
#print axioms critical_iff_rooted_tight_nonCrossing

end AIMath.TSP.CutSignatures
