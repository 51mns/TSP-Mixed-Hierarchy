import Mathlib.Data.List.MinMax
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic

/-!
# A four-state dynamic program for mixed TSP child paths

A state is the parity of the two possible parallel links at one boundary.
The physical multiplicities of a positive link are in `{0,1,2}² \\ {(0,0)}`.
The dynamic program uses exact rational costs and `none` for infeasibility.
-/

namespace AIMath.MixedTSP.ChainDP

/-- The two parity bits on a boundary: one for each of two possible links. -/
abbrev State := Fin 2 × Fin 2

/-- A physical multiplicity on one link. -/
abbrev Multiplicity := Fin 3

/-- The multiplicities of the two possible links between consecutive children. -/
abbrev LinkChoice := Multiplicity × Multiplicity

/-- The parity of one multiplicity. -/
def multiplicityParity (m : Multiplicity) : Fin 2 :=
  ⟨m.val % 2, Nat.mod_lt _ (by decide)⟩

/-- The two-bit parity represented by a physical pair of multiplicities. -/
def linkParity (m : LinkChoice) : State :=
  (multiplicityParity m.1, multiplicityParity m.2)

/-- A physical link is positive when at least one multiplicity is nonzero. -/
def isPositiveLink (m : LinkChoice) : Prop := m.1.val + m.2.val > 0

/-- The explicit list of all eight positive pairs in `{0,1,2}²`. -/
def positiveLinks : List LinkChoice :=
  [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

theorem positiveLinks_length : positiveLinks.length = 8 := rfl

theorem positiveLinks_complete (m : LinkChoice) :
    isPositiveLink m ↔ m ∈ positiveLinks := by
  classical
  rcases m with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [isPositiveLink, positiveLinks]

/-- Each of the four parity states is represented by a positive physical link. -/
theorem everyStateHasPositiveLink (s : State) :
    ∃ m ∈ positiveLinks, linkParity m = s := by
  rcases s with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · exact ⟨(0, 2), by decide, by decide⟩
  · exact ⟨(0, 1), by decide, by decide⟩
  · exact ⟨(1, 0), by decide, by decide⟩
  · exact ⟨(1, 1), by decide, by decide⟩

/-- The explicit state enumeration materializes exactly four parity states. -/
def stateList : List State := [(0, 0), (0, 1), (1, 0), (1, 1)]

theorem stateList_length : stateList.length = 4 := rfl

theorem state_mem (s : State) : s ∈ stateList := by
  rcases s with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [stateList]

/-- Convert a `WithTop` minimum to an option, with top representing infeasibility. -/
def topToOption (x : WithTop ℚ) : Option ℚ :=
  match x with
  | ⊤ => none
  | (c : ℚ) => some c

theorem topToOption_eq_none_iff (x : WithTop ℚ) :
    topToOption x = none ↔ x = ⊤ := by
  cases x <;> simp [topToOption]

theorem topToOption_eq_some_iff (x : WithTop ℚ) (c : ℚ) :
    topToOption x = some c ↔ x = (c : WithTop ℚ) := by
  cases x <;> simp [topToOption]

/-- Executable exact minimum of an optional-cost list; empty means infeasible. -/
def bestList (xs : List (Option ℚ)) : Option ℚ :=
  topToOption (xs.filterMap id).minimum

theorem bestList_eq_none_iff (xs : List (Option ℚ)) :
    bestList xs = none ↔ xs.filterMap id = [] := by
  rw [bestList, topToOption_eq_none_iff, List.minimum_eq_top]

theorem bestList_eq_some_iff (xs : List (Option ℚ)) (c : ℚ) :
    bestList xs = some c ↔
      c ∈ xs.filterMap id ∧ ∀ d ∈ xs.filterMap id, c ≤ d := by
  rw [bestList, topToOption_eq_some_iff, List.minimum_eq_coe_iff]

theorem mem_map_filterMap_iff {α : Type} (xs : List α)
    (f : α → Option ℚ) (c : ℚ) :
    c ∈ (xs.map f).filterMap id ↔ ∃ a ∈ xs, f a = some c := by
  simp

/-- Minimize an optional cost over the four boundary states. -/
def best (f : State → Option ℚ) : Option ℚ := bestList (stateList.map f)

theorem best_eq_some_iff (f : State → Option ℚ) (c : ℚ) :
    best f = some c ↔
      (∃ s, f s = some c) ∧ ∀ s d, f s = some d → c ≤ d := by
  rw [best, bestList_eq_some_iff]
  have hmem (d : ℚ) : d ∈ (stateList.map f).filterMap id ↔ ∃ s, f s = some d := by
    rw [mem_map_filterMap_iff]
    constructor
    · rintro ⟨s, _, hs⟩
      exact ⟨s, hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, state_mem s, hs⟩
  constructor
  · rintro ⟨hc, hmin⟩
    constructor
    · exact hmem c |>.mp hc
    · intro s d hsd
      exact hmin d (hmem d |>.mpr ⟨s, hsd⟩)
  · rintro ⟨⟨s, hs⟩, hmin⟩
    refine ⟨hmem c |>.mpr ⟨s, hs⟩, ?_⟩
    intro d hd
    rcases hmem d |>.mp hd with ⟨s, hs⟩
    exact hmin s d hs

theorem best_eq_none_iff (f : State → Option ℚ) :
    best f = none ↔ ∀ s, f s = none := by
  rw [best, bestList_eq_none_iff]
  constructor
  · intro hempty s
    cases hs : f s with
    | none => rfl
    | some c =>
      have hc : c ∈ (stateList.map f).filterMap id :=
        mem_map_filterMap_iff _ _ _ |>.mpr ⟨s, state_mem s, hs⟩
      rw [hempty] at hc
      simp at hc
  · intro hall
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    rcases mem_map_filterMap_iff _ _ _ |>.mp hc with ⟨s, _, hs⟩
    simp [hall s] at hs

/-- Minimum cost among positive physical multiplicities in parity class `s`. -/
def physicalLinkCost (rawCost : LinkChoice → ℚ) : State → Option ℚ :=
  fun s => bestList (positiveLinks.map fun m =>
    if linkParity m = s then some (rawCost m) else none)

theorem physicalLinkCost_eq_some_iff (rawCost : LinkChoice → ℚ)
    (s : State) (c : ℚ) :
    physicalLinkCost rawCost s = some c ↔
      (∃ m ∈ positiveLinks, linkParity m = s ∧ rawCost m = c) ∧
      ∀ m ∈ positiveLinks, linkParity m = s → c ≤ rawCost m := by
  rw [physicalLinkCost, bestList_eq_some_iff]
  have hmem (d : ℚ) :
      d ∈ (positiveLinks.map (fun m =>
        if linkParity m = s then some (rawCost m) else none)).filterMap id ↔
      ∃ m ∈ positiveLinks, linkParity m = s ∧ rawCost m = d := by
    rw [mem_map_filterMap_iff]
    constructor
    · rintro ⟨m, hm, hval⟩
      by_cases hp : linkParity m = s
      · simp [hp] at hval
        exact ⟨m, hm, hp, hval⟩
      · simp [hp] at hval
    · rintro ⟨m, hm, hp, hcost⟩
      exact ⟨m, hm, by simp [hp, hcost]⟩
  constructor
  · rintro ⟨hc, hmin⟩
    constructor
    · exact hmem c |>.mp hc
    · intro m hm hp
      exact hmin (rawCost m) (hmem (rawCost m) |>.mpr ⟨m, hm, hp, rfl⟩)
  · rintro ⟨⟨m, hm, hp, hcost⟩, hmin⟩
    refine ⟨hmem c |>.mpr ⟨m, hm, hp, hcost⟩, ?_⟩
    intro d hd
    rcases hmem d |>.mp hd with ⟨m, hm, hp, hcost⟩
    exact hcost ▸ hmin m hm hp

theorem physicalLinkCost_reachable (rawCost : LinkChoice → ℚ) (s : State) :
    ∃ c, physicalLinkCost rawCost s = some c := by
  obtain ⟨m, hm, hp⟩ := everyStateHasPositiveLink s
  let xs := positiveLinks.map (fun m' =>
    if linkParity m' = s then some (rawCost m') else none)
  have hmem : rawCost m ∈ xs.filterMap id := by
    dsimp [xs]
    exact mem_map_filterMap_iff _ _ _ |>.mpr ⟨m, hm, by simp [hp]⟩
  have hne : xs.filterMap id ≠ [] := List.ne_nil_of_mem hmem
  cases hmin : (xs.filterMap id).minimum with
  | top =>
    have heq : xs.filterMap id = [] := List.minimum_eq_top.mp hmin
    exact (hne heq).elim
  | coe c =>
    refine ⟨c, ?_⟩
    change topToOption ((xs.filterMap id).minimum) = some c
    rw [hmin]
    rfl

/-- A child cost table; `none` denotes a parity pair the child cannot realize. -/
abbrev ChildCost := State → State → Option ℚ

/-- Cost of selecting an internal link with the indexed parity. -/
abbrev LinkCost := State → Option ℚ

/-- A chain is built by repeatedly appending one link and one child. -/
inductive Chain : Type where
  | one : ChildCost → Chain
  | snoc : Chain → LinkCost → ChildCost → Chain

/-- Add optional costs, propagating infeasibility. -/
def addOpt : Option ℚ → Option ℚ → Option ℚ
  | some a, some b => some (a + b)
  | _, _ => none

/-! A row stores all four entries as data, rather than as a recomputed function. -/
structure Row where
  v00 : Option ℚ
  v01 : Option ℚ
  v10 : Option ℚ
  v11 : Option ℚ
  deriving Repr

def rowGet (row : Row) (s : State) : Option ℚ :=
  if s.1.val = 0 then
    if s.2.val = 0 then row.v00 else row.v01
  else if s.2.val = 0 then row.v10 else row.v11

/-- Tabulate all four boundary values in a concrete tuple. -/
def rowTabulate (f : State → Option ℚ) : Row :=
  { v00 := f (0, 0), v01 := f (0, 1), v10 := f (1, 0), v11 := f (1, 1) }

@[simp] theorem rowGet_tabulate (f : State → Option ℚ) (s : State) :
    rowGet (rowTabulate f) s = f s := by
  rcases s with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [rowGet, rowTabulate]

/-- Build one concrete four-entry row per appended child. -/
def computeRow : Chain → State → Row
  | .one child, left => rowTabulate (child left)
  | .snoc prev link child, left =>
      let prevRow := computeRow prev left
      rowTabulate (fun right => best (fun mid =>
        addOpt (addOpt (rowGet prevRow mid) (link mid)) (child mid right)))

/-- The computed chain cost between its fixed left and right boundary states. -/
def dp (path : Chain) (left right : State) : Option ℚ :=
  rowGet (computeRow path left) right

@[simp] theorem dp_one (child : ChildCost) (left right : State) :
    dp (.one child) left right = child left right := by
  simp [dp, computeRow]

@[simp] theorem dp_snoc (prev : Chain) (link : LinkCost) (child : ChildCost)
    (left right : State) :
    dp (.snoc prev link child) left right =
      best (fun mid => addOpt (addOpt (dp prev left mid) (link mid))
        (child mid right)) := by
  simp [dp, computeRow]

/-- An exhaustive feasible path choice, retaining each chosen internal parity state. -/
inductive Feasible : Chain → State → State → ℚ → Prop where
  | one {child left right cost} :
      child left right = some cost → Feasible (.one child) left right cost
  | snoc {prev link child left mid right prefixCost linkCost childCost} :
      Feasible prev left mid prefixCost →
      link mid = some linkCost →
      child mid right = some childCost →
      Feasible (.snoc prev link child) left right
        (prefixCost + linkCost + childCost)

/-- A finite chain is reachable exactly when its computed value is not `none`. -/
theorem dp_reachable (path : Chain) :
    ∀ left right, (∃ c, Feasible path left right c) ↔ dp path left right ≠ none := by
  induction path with
  | one child =>
      intro left right
      rw [dp_one]
      constructor
      · rintro ⟨c, h⟩
        cases h with
        | one hcost => rw [hcost]; simp
      · intro h
        cases hv : child left right with
        | none => exact (h hv).elim
        | some c => exact ⟨c, Feasible.one hv⟩
  | snoc prev link child ih =>
      intro left right
      rw [dp_snoc]
      let f : State → Option ℚ := fun mid =>
        addOpt (addOpt (dp prev left mid) (link mid)) (child mid right)
      change (∃ c, Feasible (.snoc prev link child) left right c) ↔ best f ≠ none
      constructor
      · rintro ⟨_, hvalid⟩
        cases hvalid with
        | snoc hprefix hlink hchild =>
          rename_i mid prefixCost linkCost childCost
          have hprev : dp prev left mid ≠ none :=
            (ih left mid).mp ⟨prefixCost, hprefix⟩
          obtain ⟨pc, hpc⟩ : ∃ pc, dp prev left mid = some pc := by
            cases hv : dp prev left mid with
            | none => exact (hprev hv).elim
            | some pc => exact ⟨pc, rfl⟩
          have hcandidate : f mid ≠ none := by
            simp [f, addOpt, hpc, hlink, hchild]
          intro hnone
          exact hcandidate ((best_eq_none_iff f).mp hnone mid)
      · intro hnonempty
        cases hb : best f with
        | none => exact (hnonempty hb).elim
        | some total =>
          obtain ⟨⟨mid, hcandidate⟩, _⟩ :=
            (best_eq_some_iff f total).mp hb
          cases hp : dp prev left mid with
          | none => simp [f, hp, addOpt] at hcandidate
          | some pc =>
            cases hl : link mid with
            | none => simp [f, hp, hl, addOpt] at hcandidate
            | some lc =>
              cases hc : child mid right with
              | none => simp [f, hp, hl, hc, addOpt] at hcandidate
              | some cc =>
                have hprev : dp prev left mid ≠ none := by simp [hp]
                obtain ⟨prefixCost, hprefix⟩ := (ih left mid).mpr hprev
                exact ⟨prefixCost + lc + cc,
                  Feasible.snoc hprefix hl hc⟩

/-- Every value emitted by the dynamic program is feasible and minimal. -/
theorem dp_sound : ∀ (path : Chain) (left right : State) (c : ℚ),
    dp path left right = some c →
      Feasible path left right c ∧
        ∀ d, Feasible path left right d → c ≤ d := by
  intro path
  induction path with
  | one child =>
      intro left right c h
      rw [dp_one] at h
      refine ⟨Feasible.one h, ?_⟩
      intro d hd
      cases hd with
      | one hd =>
        have hEq : c = d := Option.some.inj (h.symm.trans hd)
        simp [hEq]
  | snoc prev link child ih =>
      intro left right c h
      rw [dp_snoc] at h
      let f : State → Option ℚ := fun mid =>
        addOpt (addOpt (dp prev left mid) (link mid)) (child mid right)
      obtain ⟨⟨mid, hcandidate⟩, hmin⟩ :=
        (best_eq_some_iff f c).mp h
      cases hp : dp prev left mid with
      | none => simp [f, hp, addOpt] at hcandidate
      | some pc =>
        cases hl : link mid with
        | none => simp [f, hp, hl, addOpt] at hcandidate
        | some lc =>
          cases hc : child mid right with
          | none => simp [f, hp, hl, hc, addOpt] at hcandidate
          | some cc =>
            have hsum : pc + lc + cc = c := by
              simpa [f, addOpt, hp, hl, hc] using hcandidate
            obtain ⟨hprefix, hprefixMin⟩ := ih left mid pc hp
            refine ⟨?_, ?_⟩
            · simpa [hsum] using (Feasible.snoc hprefix hl hc)
            · intro d hd
              cases hd with
              | snoc hpath hlink hchild =>
                rename_i mid' prefixCost linkCost' childCost'
                have hrowNon : dp prev left mid' ≠ none :=
                  (dp_reachable prev left mid').mp ⟨prefixCost, hpath⟩
                cases hrow : dp prev left mid' with
                | none => exact (hrowNon hrow).elim
                | some pval =>
                  obtain ⟨_, hrowMin⟩ := ih left mid' pval hrow
                  have hcandidate' :
                      f mid' = some (pval + linkCost' + childCost') := by
                    simp [f, addOpt, hrow, hlink, hchild]
                  have hle := hmin mid' _ hcandidate'
                  have hprefixLe := hrowMin prefixCost hpath
                  linarith

/-- A feasible path is optimal exactly when the DP returns that cost. -/
theorem dp_eq_some_iff (path : Chain) (left right : State) (c : ℚ) :
    dp path left right = some c ↔
      Feasible path left right c ∧
        ∀ d, Feasible path left right d → c ≤ d := by
  constructor
  · exact dp_sound path left right c
  · rintro ⟨hpath, hmin⟩
    have hreachable := (dp_reachable path left right).mp ⟨c, hpath⟩
    cases hdp : dp path left right with
    | none => exact (hreachable hdp).elim
    | some optimum =>
      obtain ⟨hoptPath, hoptMin⟩ := dp_sound path left right optimum hdp
      have h₁ := hoptMin c hpath
      have h₂ := hmin optimum hoptPath
      have heq : optimum = c := le_antisymm h₁ h₂
      simp [heq]

/-- Infeasible endpoints are represented exactly by `none`. -/
theorem dp_none_iff (path : Chain) (left right : State) :
    dp path left right = none ↔ ¬ ∃ c, Feasible path left right c := by
  constructor
  · intro h ⟨c, hpath⟩
    have hne := (dp_reachable path left right).mp ⟨c, hpath⟩
    rw [h] at hne
    exact hne rfl
  · intro h
    cases hdp : dp path left right with
    | none => rfl
    | some c =>
      have hpath := (dp_reachable path left right).mpr (by simp [hdp])
      exact (h hpath).elim

/-! A small executable evaluation exercises two path extensions and both endpoints. -/
def smokeChild : ChildCost := fun _ _ => some 1
def smokeLink : LinkCost := fun _ => some 2
def smokePath : Chain := .snoc (.snoc (.one smokeChild) smokeLink smokeChild)
  smokeLink smokeChild

#eval dp smokePath (0, 0) (1, 1)

#print axioms dp_reachable
#print axioms dp_eq_some_iff
#print axioms dp_none_iff
#print axioms physicalLinkCost_eq_some_iff

end AIMath.MixedTSP.ChainDP
