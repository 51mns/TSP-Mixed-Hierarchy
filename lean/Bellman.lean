import MixedSupport

/-!
A certificate for the deterministic, rooted mixed-hierarchy optimizer.
An entry is indexed by the SET of odd labelled boundary IDs. The finite local
inequalities never ask for neighbor connectivity through the exterior. Feasible
multiplicities attaining the certified lower bound are globally minimizing in
the support-compatible domain, hence inherit the mixed theorem's tour bound.
-/
namespace AIMath.TSP.Bellman
open scoped BigOperators

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

noncomputable def charge (w : E → ℝ) (m : E → ℕ) (A : Finset E) : ℝ :=
  ∑ e ∈ A, w e * (m e : ℝ)

variable (src dst : E → V) (r : V)

def inner (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => src e ∈ S ∧ dst e ∈ S

def state (S : Finset V) (m : E → ℕ) : Finset E :=
  (cutEdges src dst S).filter fun e => m e % 2 = 1

omit [Fintype V] [DecidableEq E] in
@[simp] theorem mem_inner {S : Finset V} {e : E} :
    e ∈ inner src dst S ↔ src e ∈ S ∧ dst e ∈ S := by simp [inner]

omit [Fintype V] [DecidableEq E] in
theorem inner_mono {A B : Finset V} (sub : A ⊆ B) :
    inner src dst A ⊆ inner src dst B := by
  intro e he
  rw [mem_inner] at he ⊢
  exact ⟨sub he.1, sub he.2⟩

omit [Fintype V] [DecidableEq E] in
theorem child_inner_not_owned {S C : Finset V} (hc : CriticalChild src dst r S C)
    {e : E} (he : e ∈ inner src dst C) : ¬ Interchild src dst r S e := by
  rw [mem_inner] at he
  rintro ⟨A, B, hab, h | h⟩
  · exact hab (Subtype.ext ((criticalChildren_eq_of_intersect src dst r A.property hc h.1 he.1).trans
      (criticalChildren_eq_of_intersect src dst r B.property hc h.2 he.2).symm))
  · exact hab (Subtype.ext ((criticalChildren_eq_of_intersect src dst r A.property hc h.1 he.2).trans
      (criticalChildren_eq_of_intersect src dst r B.property hc h.2 he.1).symm))

omit [DecidableEq E] in
theorem children_disjoint (S : Finset V) :
    (↑(childSet src dst r S) : Set (Finset V)).PairwiseDisjoint (inner src dst) := by
  intro A ha B hb hne
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  exact hne (criticalChildren_eq_of_intersect src dst r
    ((mem_childSet src dst r).mp ha) ((mem_childSet src dst r).mp hb)
    ((mem_inner src dst).mp he).1 ((mem_inner src dst).mp hf).1)

theorem inner_partition (tight : ∀ v, Tight src dst {v}) {S : Finset V}
    (hs : RootedCritical src dst r S) (size : 2 ≤ S.card) :
    inner src dst S = ownedEdges src dst r S ∪
      (childSet src dst r S).biUnion (inner src dst) := by
  ext e
  rw [Finset.mem_union, mem_ownedEdges, Finset.mem_biUnion]
  constructor
  · intro he
    obtain ⟨hx, hy⟩ := (mem_inner src dst).mp he
    obtain ⟨A, ⟨ha, hxA⟩, _⟩ := criticalChild_partition src dst r tight hs size hx
    obtain ⟨B, ⟨hb, hyB⟩, _⟩ := criticalChild_partition src dst r tight hs size hy
    by_cases hab : A = B
    · subst B
      exact Or.inr ⟨A, (mem_childSet src dst r).mpr ha, (mem_inner src dst).mpr ⟨hxA, hyB⟩⟩
    · exact Or.inl ⟨⟨A, ha⟩, ⟨B, hb⟩, fun eq => hab (congrArg Subtype.val eq),
        Or.inl ⟨hxA, hyB⟩⟩
  · rintro (owned | ⟨C, hc, he⟩)
    · exact (mem_inner src dst).mpr (interchild_in_cluster src dst r owned)
    · exact inner_mono src dst ((mem_childSet src dst r).mp hc).2.1.1 he

theorem split_charge (tight : ∀ v, Tight src dst {v}) {S : Finset V}
    (hs : RootedCritical src dst r S) (size : 2 ≤ S.card) (w : E → ℝ) (m : E → ℕ) :
    charge w m (inner src dst S) = charge w m (ownedEdges src dst r S) +
      ∑ C ∈ childSet src dst r S, charge w m (inner src dst C) := by
  have disj : Disjoint (ownedEdges src dst r S) ((childSet src dst r S).biUnion (inner src dst)) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    obtain ⟨C, hc, hin⟩ := Finset.mem_biUnion.mp hf
    exact child_inner_not_owned src dst r ((mem_childSet src dst r).mp hc) hin
      ((mem_ownedEdges src dst r).mp he)
  unfold charge
  rw [inner_partition src dst r tight hs size, Finset.sum_union disj,
      Finset.sum_biUnion (children_disjoint src dst r S)]

theorem root_charge (loopless : ∀ e, src e ≠ dst e) (w : E → ℝ) (m : E → ℕ) :
    multiplicityCost w m = charge w m (cutEdges src dst {r}) +
      charge w m (inner src dst (exterior {r})) := by
  have part : Finset.univ = cutEdges src dst {r} ∪ inner src dst (exterior {r}) := by
    ext e
    have h := loopless e
    simp only [Finset.mem_univ, Finset.mem_union, cutEdges, Finset.mem_filter,
      crossesBoundary, mem_inner, mem_exterior, Finset.mem_singleton, true_and, true_iff]
    by_cases x : src e = r <;> by_cases y : dst e = r <;> simp_all
  have disj : Disjoint (cutEdges src dst {r}) (inner src dst (exterior {r})) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hi
    obtain ⟨hx, hy⟩ := (mem_inner src dst).mp hi
    rcases (Finset.mem_filter.mp he).2 with h | h
    · exact (mem_exterior.mp hx) h.1
    · exact (mem_exterior.mp hy) h.1
  unfold multiplicityCost charge
  rw [part, Finset.sum_union disj]

/-- The matrix is sparse: only even subsets of a tight four-ID cut are queried. -/
abbrev Table (V E : Type) := Finset V → Finset E → ℝ

/-- The local checks have no global optimality hypothesis. A step only reads
    m on the cut (mod 2) and on the owned IDs. Every child boundary ID belongs
    to one of these two groups by child_cut_from_parent_or_interchild. -/
structure Lower (w : E → ℝ) (F : Table V E) (bound : ℝ) : Prop where
  leaf : ∀ S, RootedCritical src dst r S → S.card = 1 → ∀ m : E → ℕ,
    boundaryDegree src dst m S % 2 = 0 → F S (state src dst S m) ≤ 0
  step : ∀ S, RootedCritical src dst r S → 2 ≤ S.card → ∀ m : E → ℕ,
    (∀ e, m e ≤ 2) → QuotientConnected src dst r m S →
    boundaryDegree src dst m S % 2 = 0 →
    (∀ C ∈ childSet src dst r S, boundaryDegree src dst m C % 2 = 0) →
    F S (state src dst S m) ≤ charge w m (ownedEdges src dst r S) +
      ∑ C ∈ childSet src dst r S, F C (state src dst C m)
  root : ∀ m : E → ℕ, (∀ e, m e ≤ 2) → boundaryDegree src dst m {r} = 2 →
    (∀ e ∈ cutEdges src dst {r}, m e ≤ 1) →
    bound ≤ charge w m (cutEdges src dst {r}) +
      F (exterior {r}) (state src dst (exterior {r}) m)

variable {w : E → ℝ} {F : Table V E} {bound : ℝ}

/-- Telescoping a local lower bound over one critical subtree. -/
theorem Lower.subtree (cert : Lower src dst r w F bound)
    (loopless : ∀ e, src e ≠ dst e) (tight : ∀ v, Tight src dst {v})
    {m : E → ℕ} (valid : DPFeasible src dst r m)
    {S : Finset V} (hs : RootedCritical src dst r S) :
    F S (state src dst S m) ≤ charge w m (inner src dst S) := by
  have parity (A : Finset V) : boundaryDegree src dst m A % 2 = 0 :=
    boundary_even_of_degrees_even src dst m A (fun v _ => valid.even v)
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases size : 2 ≤ S.card
    · rw [split_charge src dst r tight hs size]
      refine (cert.step S hs size m valid.bound
        (valid.local_connected S hs size) (parity S) (fun C _ => parity C)).trans ?_
      refine add_le_add le_rfl (Finset.sum_le_sum ?_)
      intro C hc
      have child := (mem_childSet src dst r).mp hc
      exact ih C child.2.1 child.1
    · have pos := Finset.card_pos.mpr (tight_nonempty src dst hs.2.1)
      have one : S.card = 1 := by omega
      have empty : inner src dst S = ∅ := by
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp one
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        rw [hv, mem_inner, Finset.mem_singleton, Finset.mem_singleton] at he
        exact loopless e (he.1.trans he.2.symm)
      rw [empty]
      simpa [charge] using cert.leaf S hs one m (parity S)

theorem Lower.sound (cert : Lower src dst r w F bound)
    (loopless : ∀ e, src e ≠ dst e) (tight : ∀ v, Tight src dst {v})
    (m : E → ℕ) (valid : DPFeasible src dst r m) : bound ≤ multiplicityCost w m := by
  rw [root_charge src dst r loopless]
  exact (cert.root m valid.bound valid.root_degree valid.root_bound).trans
    (add_le_add le_rfl (cert.subtree src dst r loopless tight valid
      (rootedCritical_top src dst r (tight r))))

/-- A feasible reconstruction meeting the Bellman lower bound is optimal
    in the DP domain. This argument does not assume a mixed hierarchy. -/
theorem certified_minimum (loopless : ∀ e, src e ≠ dst e)
    (tight : ∀ v, Tight src dst {v}) {m : E → ℕ}
    (cert : Lower src dst r w F (multiplicityCost w m)) :
    ∀ n, DPFeasible src dst r n → multiplicityCost w m ≤ multiplicityCost w n :=
  cert.sound src dst r loopless tight

/-- The local certificate and a feasible output suffice for the deterministic
    tour-cost guarantee, with no premise that the solver found the minimum. -/
theorem certified_four_thirds [Nontrivial V]
    (loopless : ∀ e, src e ≠ dst e)
    (regular : ∀ v, degree src dst (fun _ => 1) v = 4)
    (minCut : CutSizeAssumption src dst) (mixed : MixedCriticalQuotients src dst r)
    (cost : V → V → ℝ) (symmetric : ∀ u v, cost u v = cost v u)
    (triangle : ∀ u v z, cost u z ≤ cost u v + cost v z)
    (nonnegative : ∀ u v, 0 ≤ cost u v)
    (m : E → ℕ) (valid : DPFeasible src dst r m)
    (cert : Lower src dst r (fun e => cost (src e) (dst e)) F
      (multiplicityCost (fun e => cost (src e) (dst e)) m)) :
    ∃ tail : List V, (r :: tail).Nodup ∧ (∀ v, v ∈ r :: tail) ∧
      TSPCostBridge.routeCost cost r tail r ≤ multiplicityCost (fun e => cost (src e) (dst e)) m ∧
      multiplicityCost (fun e => cost (src e) (dst e)) m ≤ (4 / 3 : ℝ) *
        hkObjective (Sym2.lift ⟨cost, symmetric⟩)
          (TSPCostBridge.halfCopySolution (edgePair src dst)) := by
  let tight := fun v => singleton_tight_of_degree_four src dst loopless v (regular v)
  obtain ⟨tail, nodup, visits, shortcut⟩ :=
    valid.metric_shortcut src dst r tight cost symmetric triangle
  exact ⟨tail, nodup, visits, shortcut,
    mixed_minimum_cost_le_four_thirds_halfCopy src dst r loopless regular minCut mixed cost
      symmetric nonnegative m valid (certified_minimum src dst r loopless tight cert)⟩

end AIMath.TSP.Bellman

#print axioms AIMath.TSP.Bellman.inner_partition
#print axioms AIMath.TSP.Bellman.Lower.sound
#print axioms AIMath.TSP.Bellman.certified_minimum
#print axioms AIMath.TSP.Bellman.certified_four_thirds
