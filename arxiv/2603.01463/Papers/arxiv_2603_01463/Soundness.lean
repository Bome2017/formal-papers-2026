module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Norman, Jeremy Avigad, "Implementing
   Dependent Type Theory Inhabitation and Unification", arXiv:2603.01463,
   https://arxiv.org/abs/2603.01463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01463.Search

/-!
# Soundness of Canonical-min Search for Inhabitation and Unification

Formalizes the search-state invariants and soundness theorems for Canonical-min's depth-first
search (`dfs`) and iterative deepening (`iddfs`) procedures on dependent type theory inhabitation
and unification (`main.tex:71, 86, 398-536, 566, 610`).

## Main definitions

- `Papers.arxiv_2603_01463.TreeUnique`: tree-disjointness of reachable metavariables.
- `Papers.arxiv_2603_01463.SearchStateInv`: full state invariant preserved by `extend` and
  candidate assignment steps.
- `Papers.arxiv_2603_01463.AllActiveConstraintsSatisfied`: satisfaction of every constraint
  postponed on an unassigned reachable metavariable.
- `Papers.arxiv_2603_01463.InitialInhabitationProblem`,
  `Papers.arxiv_2603_01463.InitialUnificationProblem`: well-formed initial problem specifications.
- `Papers.arxiv_2603_01463.solveInhabitationDfs`,
  `Papers.arxiv_2603_01463.solveInhabitationIddfs`,
  `Papers.arxiv_2603_01463.solveUnificationDfs`,
  `Papers.arxiv_2603_01463.solveUnificationIddfs`: end-to-end solver entrypoints.

## Main results

- `Papers.arxiv_2603_01463.searchStateInv_extend`,
  `Papers.arxiv_2603_01463.searchStateInv_step`: invariant preservation across capacity extensions
  and candidate branching steps.
- `Papers.arxiv_2603_01463.collectDfsAux_sound_core`,
  `Papers.arxiv_2603_01463.collectIddfs_sound_core`: general constraint-satisfaction soundness of
  `dfs` and `iddfs` for any `ValidHeuristic`.
- `Papers.arxiv_2603_01463.dfs_inhabitation_sound`,
  `Papers.arxiv_2603_01463.iddfs_inhabitation_sound`,
  `Papers.arxiv_2603_01463.canonicalMin_inhabitation_sound`: inhabitation soundness.
- `Papers.arxiv_2603_01463.dfs_unification_sound`,
  `Papers.arxiv_2603_01463.iddfs_unification_sound`,
  `Papers.arxiv_2603_01463.canonicalMin_unification_sound`: unification soundness.
-/

public section

namespace Papers.arxiv_2603_01463

/-! ### Tree Uniqueness and Search State Invariant -/

/-- Reachable metavariables under `root` in `ρ` form a tree with pairwise distinct child IDs,
unique parents, and no incoming edge to `root`. -/
structure TreeUnique (ρ : Env) (root : MVar) : Prop where
  /-- Children of any assigned reachable metavariable have pairwise distinct IDs. -/
  args_nodup : ∀ m assn, MVar.Reachable ρ root m → Env.lookup ρ m = some assn →
    ∀ (i j : Nat) (c₁ c₂ : MVar),
      assn.args[i]? = some c₁ → assn.args[j]? = some c₂ → c₁.id = c₂.id → i = j
  /-- No two distinct reachable metavariables share a child metavariable. -/
  parent_unique : ∀ m₁ m₂ a₁ a₂ c,
    MVar.Reachable ρ root m₁ → MVar.Reachable ρ root m₂ →
    Env.lookup ρ m₁ = some a₁ → Env.lookup ρ m₂ = some a₂ →
    c ∈ a₁.args → c ∈ a₂.args → m₁ = m₂
  /-- `root` does not appear as a child of any reachable metavariable. -/
  root_no_parent : ∀ m assn, MVar.Reachable ρ root m → Env.lookup ρ m = some assn →
    root ∉ assn.args

/-- Full search state invariant maintained throughout `dfs` and `iddfs` for root metavariable
`root` and next fresh slot offset `pos`. -/
structure SearchStateInv (root : MVar) (pos : Nat) (s : CanonicalState) : Prop where
  /-- Assignment and constraint bucket arrays have identical length. -/
  size_eq : s.assignments.size = s.constraints.size
  /-- Next fresh slot offset lies within current capacity. -/
  pos_le : pos ≤ s.assignments.size
  /-- Strict parent-to-child ID monotonicity below `pos`. -/
  mono : Env.StrictlyMonotoneIds s.assignments pos root
  /-- Reachable metavariables are uniquely determined by their `id`. -/
  id_inj : ∀ m₁ m₂, MVar.Reachable s.assignments root m₁ → MVar.Reachable s.assignments root m₂ →
    m₁.id = m₂.id → m₁ = m₂
  /-- Reachable metavariables form a tree without shared children. -/
  tree : TreeUnique s.assignments root
  /-- Every allocated slot from `pos` up to capacity is unassigned with an empty bucket. -/
  fresh : ∀ j, pos ≤ j → j < s.assignments.size →
    Env.lookupId s.assignments j = none ∧ s.constraints[j]? = some #[]
  /-- Every postponed constraint in the bucket of an unassigned reachable metavariable `m` is stuck
  on `m` and localized to `root` under `s.assignments`. -/
  buckets_ok : ∀ m, MVar.Reachable s.assignments root m → Env.lookup s.assignments m = none →
    ∀ c ∈ s.constraints[m.id]?.getD #[], c.stuck = m ∧ Constraint.Localized root s.assignments c

/-- Every slot at or above `pos` is unassigned (both inside capacity and out of bounds). -/
theorem SearchStateInv.fresh_lookupId {root : MVar} {pos : Nat} {s : CanonicalState}
    (hInv : SearchStateInv root pos s) :
    ∀ j ≥ pos, Env.lookupId s.assignments j = none := by
  intro j hj
  by_cases hlt : j < s.assignments.size
  · exact (hInv.fresh j hj hlt).1
  · exact Env.lookupId_eq_none_of_ge (Nat.le_of_not_lt hlt)

/-! ### Localization of `runConstraints` -/

private theorem runConstraintsList_localized {root : MVar} {ρ₀ ρ : Env}
    (hext : Env.Extends ρ₀ ρ) :
    ∀ {l : List Constraint} {acc res : Array Constraint},
      (∀ c ∈ acc, Env.lookup ρ c.stuck = none ∧ MVar.Reachable ρ root c.stuck ∧
        Constraint.Localized root ρ c) →
      (∀ c ∈ l, (Env.lookup ρ c.stuck).isSome ∧ Constraint.Localized root ρ₀ c) →
      runConstraintsList l acc ρ = some res →
      ∀ c' ∈ res, Env.lookup ρ c'.stuck = none ∧ MVar.Reachable ρ root c'.stuck ∧
        Constraint.Localized root ρ c'
  | [], acc, res, hacc, _, hrun => by
    simp only [runConstraintsList, Option.some.injEq] at hrun
    subst hrun
    exact hacc
  | c :: rest, acc, res, hacc, hl, hrun => by
    simp only [runConstraintsList] at hrun
    cases hc : c.continuation ρ with
    | none => rw [hc] at hrun; cases hrun
    | some out =>
      rw [hc] at hrun
      have ⟨hsome, hloc⟩ := hl c List.mem_cons_self
      apply runConstraintsList_localized hext ?_
        (fun x hx ↦ hl x (List.mem_cons_of_mem c hx)) hrun
      intro c' hc'
      rcases Array.mem_append.mp hc' with hOld | hNew
      · exact hacc c' hOld
      · exact hloc.step hext hsome hc c' hNew

/-- Executing localized constraints whose stuck metavariables are assigned under `ρ` produces
localized constraints stuck on unassigned reachable metavariables. -/
theorem runConstraints_localized {root : MVar} {ρ₀ ρ : Env} {cs res : Array Constraint}
    (hext : Env.Extends ρ₀ ρ)
    (hcs : ∀ c ∈ cs, (Env.lookup ρ c.stuck).isSome ∧ Constraint.Localized root ρ₀ c)
    (hrun : runConstraints cs ρ = some res) :
    ∀ c' ∈ res, Env.lookup ρ c'.stuck = none ∧ MVar.Reachable ρ root c'.stuck ∧
      Constraint.Localized root ρ c' :=
  runConstraintsList_localized hext (fun _ h ↦ by simp at h)
    (fun c hc ↦ hcs c (Array.mem_toList_iff.mp hc)) hrun

/-! ### Preservation of `SearchStateInv` under `extend`, `init`, and Candidate Steps -/

private theorem reachable_append_replicate_iff {ρ : Env} {k pos : Nat} {root : MVar}
    (hmono : Env.StrictlyMonotoneIds ρ pos root) (hpos : pos ≤ ρ.size) :
    ∀ m, MVar.Reachable (ρ ++ Array.replicate k none) root m ↔ MVar.Reachable ρ root m := by
  have hext : Env.Extends ρ (ρ ++ Array.replicate k none) :=
    Env.extends_append_replicate_none ρ k
  intro m
  constructor
  · intro hr
    induction hr with
    | refl => exact .refl
    | @child y c a hy ha hc ih =>
      have hyLt : y.id < ρ.size := Nat.lt_of_lt_of_le (hmono.1 y ih) hpos
      have hlook : Env.lookup (ρ ++ Array.replicate k none) y = Env.lookup ρ y := by
        rw [Env.lookup_eq_lookupId, Env.lookup_eq_lookupId, Env.lookupId_append_left hyLt]
      rw [hlook] at ha
      exact .child ih ha hc
  · exact MVar.Reachable.mono hext

/-- Extending capacity via `extend k` preserves `SearchStateInv`. -/
theorem searchStateInv_extend {root : MVar} {pos : Nat} {s : CanonicalState} (k : Nat)
    (hInv : SearchStateInv root pos s) :
    SearchStateInv root pos
      { assignments := s.assignments ++ Array.replicate k none
        constraints := s.constraints ++ Array.replicate k #[] } := by
  let sExt : CanonicalState :=
    { assignments := s.assignments ++ Array.replicate k none
      constraints := s.constraints ++ Array.replicate k #[] }
  have hext : Env.Extends s.assignments sExt.assignments :=
    Env.extends_append_replicate_none s.assignments k
  have hReachIff := reachable_append_replicate_iff (k := k) hInv.mono hInv.pos_le
  have hLookLt : ∀ j < s.assignments.size,
      Env.lookupId sExt.assignments j = Env.lookupId s.assignments j :=
    fun _ hj ↦ Env.lookupId_append_left hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hInv.size_eq]
  · simp only [Array.size_append, Array.size_replicate]
    have := hInv.pos_le
    omega
  · refine ⟨fun m hm ↦ hInv.mono.1 m ((hReachIff m).mp hm), fun m a c hm ha hc ↦ ?_⟩
    have hmOld := (hReachIff m).mp hm
    have hmLt : m.id < s.assignments.size := Nat.lt_of_lt_of_le (hInv.mono.1 m hmOld) hInv.pos_le
    have haOld : Env.lookup s.assignments m = some a := by
      rw [Env.lookup_eq_lookupId] at ha ⊢
      rw [← hLookLt m.id hmLt, ha]
    exact hInv.mono.2 m a c hmOld haOld hc
  · intro m₁ m₂ h1 h2 hid
    exact hInv.id_inj m₁ m₂ ((hReachIff m₁).mp h1) ((hReachIff m₂).mp h2) hid
  · refine ⟨?_, ?_, ?_⟩
    · intro m a hm ha i j c₁ c₂ h1 h2 hid
      have hmOld := (hReachIff m).mp hm
      have hmLt : m.id < s.assignments.size := Nat.lt_of_lt_of_le (hInv.mono.1 m hmOld) hInv.pos_le
      have haOld : Env.lookup s.assignments m = some a := by
        rw [Env.lookup_eq_lookupId] at ha ⊢; rw [← hLookLt m.id hmLt, ha]
      exact hInv.tree.args_nodup m a hmOld haOld i j c₁ c₂ h1 h2 hid
    · intro m₁ m₂ a₁ a₂ c h1 h2 ha1 ha2 hc1 hc2
      have h1Old := (hReachIff m₁).mp h1
      have h2Old := (hReachIff m₂).mp h2
      have h1Lt : m₁.id < s.assignments.size :=
        Nat.lt_of_lt_of_le (hInv.mono.1 m₁ h1Old) hInv.pos_le
      have h2Lt : m₂.id < s.assignments.size :=
        Nat.lt_of_lt_of_le (hInv.mono.1 m₂ h2Old) hInv.pos_le
      have ha1Old : Env.lookup s.assignments m₁ = some a₁ := by
        rw [Env.lookup_eq_lookupId] at ha1 ⊢; rw [← hLookLt m₁.id h1Lt, ha1]
      have ha2Old : Env.lookup s.assignments m₂ = some a₂ := by
        rw [Env.lookup_eq_lookupId] at ha2 ⊢; rw [← hLookLt m₂.id h2Lt, ha2]
      exact hInv.tree.parent_unique m₁ m₂ a₁ a₂ c h1Old h2Old ha1Old ha2Old hc1 hc2
    · intro m a hm ha
      have hmOld := (hReachIff m).mp hm
      have hmLt : m.id < s.assignments.size := Nat.lt_of_lt_of_le (hInv.mono.1 m hmOld) hInv.pos_le
      have haOld : Env.lookup s.assignments m = some a := by
        rw [Env.lookup_eq_lookupId] at ha ⊢; rw [← hLookLt m.id hmLt, ha]
      exact hInv.tree.root_no_parent m a hmOld haOld
  · intro j hjpos hjlt
    simp only [Array.size_append, Array.size_replicate] at hjlt
    by_cases hltOld : j < s.assignments.size
    · have hltCons : j < s.constraints.size := hInv.size_eq ▸ hltOld
      refine ⟨(hLookLt j hltOld).trans (hInv.fresh j hjpos hltOld).1, ?_⟩
      change (s.constraints ++ Array.replicate k #[])[j]? = some #[]
      rw [Array.getElem?_append_left hltCons]
      exact (hInv.fresh j hjpos hltOld).2
    · have hgeOld : s.assignments.size ≤ j := Nat.le_of_not_lt hltOld
      have hgeCons : s.constraints.size ≤ j := hInv.size_eq ▸ hgeOld
      have hsubCons : j - s.constraints.size < k := by have := hInv.size_eq; omega
      constructor
      · change Env.lookupId (s.assignments ++ Array.replicate k none) j = none
        rw [Env.lookupId_append_right hgeOld, Env.lookupId_replicate_none]
      · change (s.constraints ++ Array.replicate k #[])[j]? = some #[]
        rw [Array.getElem?_append_right hgeCons, Array.getElem?_replicate]
        simp [hsubCons]
  · intro m hm hnone c hc
    have hmOld := (hReachIff m).mp hm
    have hmLt : m.id < s.assignments.size := Nat.lt_of_lt_of_le (hInv.mono.1 m hmOld) hInv.pos_le
    have hmConsLt : m.id < s.constraints.size := hInv.size_eq ▸ hmLt
    have hnoneOld : Env.lookup s.assignments m = none := by
      rw [Env.lookup_eq_lookupId] at hnone ⊢
      rw [← hLookLt m.id hmLt, hnone]
    have hConsEq : sExt.constraints[m.id]? = s.constraints[m.id]? :=
      Array.getElem?_append_left hmConsLt
    rw [hConsEq] at hc
    have ⟨hstuck, hloc⟩ := hInv.buckets_ok m hmOld hnoneOld c hc
    exact ⟨hstuck, hloc.mono hext⟩

/-- Pushing initial localized constraints (whose stuck metavariables are unassigned and reachable
from `root`) into a clean base state establishes `SearchStateInv`. -/
theorem searchStateInv_push_init {root : MVar} {pos : Nat} {s₀ : CanonicalState}
    {initCs : Array Constraint}
    (hInv₀ : SearchStateInv root pos s₀)
    (hLoc : ∀ c ∈ initCs, Env.lookup s₀.assignments c.stuck = none ∧
      MVar.Reachable s₀.assignments root c.stuck ∧ Constraint.Localized root s₀.assignments c) :
    SearchStateInv root pos
      { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints } := by
  refine ⟨hInv₀.size_eq.trans (processList_size _ _ _).symm, hInv₀.pos_le, hInv₀.mono,
    hInv₀.id_inj, hInv₀.tree, ?_, ?_⟩
  · intro j hjpos hjlt
    have ⟨hNone, hEmp⟩ := hInv₀.fresh j hjpos hjlt
    refine ⟨hNone, ?_⟩
    rw [processList_push_mem_bucket hEmp]
    have hNil : initCs.toList.filter (fun c ↦ c.stuck.id == j) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c hc
      have ⟨_, hReachC, _⟩ := hLoc c (Array.mem_toList_iff.mp hc)
      have hlt : c.stuck.id < pos := hInv₀.mono.1 c.stuck hReachC
      simp only [beq_iff_eq]
      omega
    rw [hNil]
    rfl
  · intro m hm hnone c hc
    have hmLt : m.id < s₀.constraints.size :=
      hInv₀.size_eq ▸ Nat.lt_of_lt_of_le (hInv₀.mono.1 m hm) hInv₀.pos_le
    have hget : s₀.constraints[m.id]? = some s₀.constraints[m.id] := Array.getElem?_eq_getElem hmLt
    rw [mem_processList_push_iff hget] at hc
    rcases hc with hOld | ⟨hNew, hid⟩
    · exact hInv₀.buckets_ok m hm hnone c (by rw [hget]; exact hOld)
    · have ⟨_, hReachC, hLocC⟩ := hLoc c (Array.mem_toList_iff.mp hNew)
      exact ⟨hInv₀.id_inj c.stuck m hReachC hm hid, hLocC⟩

/-- Assigning an unassigned reachable metavariable `mvar` to a candidate `(assn, newCs)` produced
by `mvar.domain pos` and pushing `newCs` preserves `SearchStateInv` at `pos + assn.args.size`. -/
theorem searchStateInv_step {root mvar : MVar} {pos : Nat} {s : CanonicalState}
    {assn : Assignment} {newCs : Array Constraint}
    (hInv : SearchStateInv root pos s)
    (hreach : MVar.Reachable s.assignments root mvar)
    (hnone : Env.lookup s.assignments mvar = none)
    (hCand : assn ∈ domainCandidates mvar pos s.assignments.size)
    (hRun : runConstraints (s.constraints[mvar.id]?.getD #[])
      (s.assignments.setIfInBounds mvar.id (some assn)) = some newCs) :
    SearchStateInv root (pos + assn.args.size)
      { assignments := s.assignments.setIfInBounds mvar.id (some assn)
        constraints := processList (·.push ·) newCs.toList s.constraints } := by
  let ρ' : Env := s.assignments.setIfInBounds mvar.id (some assn)
  let s' : CanonicalState :=
    { assignments := ρ'
      constraints := processList (·.push ·) newCs.toList s.constraints }
  rcases (mem_domainCandidates_iff mvar pos s.assignments.size assn).mp hCand with
    ⟨_, ht, _, _, _, hargsEq⟩
  have hmvarLt : mvar.id < pos := hInv.mono.1 mvar hreach
  have hmvarLtSz : mvar.id < s.assignments.size := Nat.lt_of_lt_of_le hmvarLt hInv.pos_le
  have hext : Env.Extends s.assignments ρ' := Env.extends_setIfInBounds_of_none hnone
  have hStepMono :=
    strictlyMonotoneIds_assign_candidate hInv.mono hInv.pos_le hInv.fresh_lookupId hreach hCand
  dsimp only at hStepMono
  have hReachChar :=
    reachable_assign_candidate hInv.mono hInv.pos_le hInv.fresh_lookupId hreach hCand
  have hLocNew : ∀ c' ∈ newCs,
      Env.lookup ρ' c'.stuck = none ∧ MVar.Reachable ρ' root c'.stuck ∧
      Constraint.Localized root ρ' c' := by
    apply runConstraints_localized hext _ hRun
    intro c hc
    have ⟨hstuck, hloc⟩ := hInv.buckets_ok mvar hreach hnone c hc
    refine ⟨?_, hloc⟩
    rw [hstuck]
    rw [Env.lookup_eq_lookupId, Env.lookupId_setIfInBounds_self hmvarLtSz]
    rfl
  have hIdInj : ∀ m₁ m₂, MVar.Reachable ρ' root m₁ → MVar.Reachable ρ' root m₂ →
      m₁.id = m₂.id → m₁ = m₂ := by
    intro m₁ m₂ h1 h2 hid
    rcases hReachChar m₁ h1 with h1Old | ⟨h1New, _⟩ <;>
      rcases hReachChar m₂ h2 with h2Old | ⟨h2New, _⟩
    · exact hInv.id_inj m₁ m₂ h1Old h2Old hid
    · have := hInv.mono.1 m₁ h1Old
      rcases mkChildMVars_mem (hargsEq ▸ h2New) with ⟨k, _, _, _, rfl⟩
      change m₁.id = pos + k at hid
      omega
    · have := hInv.mono.1 m₂ h2Old
      rcases mkChildMVars_mem (hargsEq ▸ h1New) with ⟨k, _, _, _, rfl⟩
      change pos + k = m₂.id at hid
      omega
    · rcases mkChildMVars_mem (hargsEq ▸ h1New) with ⟨k₁, _, inp₁, hi₁, rfl⟩
      rcases mkChildMVars_mem (hargsEq ▸ h2New) with ⟨k₂, _, inp₂, hi₂, rfl⟩
      change pos + k₁ = pos + k₂ at hid
      have hkEq : k₁ = k₂ := by omega
      subst hkEq
      rw [hi₁] at hi₂
      injection hi₂ with hInp
      subst hInp
      rfl
  have hTree : TreeUnique ρ' root := by
    refine ⟨?_, ?_, ?_⟩
    · intro m a hm ha i j c₁ c₂ hc₁ hc₂ hid
      rcases hReachChar m hm with hmOld | ⟨_, hmNone⟩
      · by_cases hmid : m.id = mvar.id
        · have hlook : Env.lookup ρ' m = some assn := by
            rw [Env.lookup_eq_lookupId, hmid]
            exact Env.lookupId_setIfInBounds_self hmvarLtSz (some assn)
          rw [hlook] at ha; injection ha with haEq; subst haEq
          rw [hargsEq, mkChildMVars_getElem?] at hc₁ hc₂
          cases hi₁ : ht.inputs[i]? with
          | none => rw [hi₁] at hc₁; cases hc₁
          | some inp₁ =>
            cases hi₂ : ht.inputs[j]? with
            | none => rw [hi₂] at hc₂; cases hc₂
            | some inp₂ =>
              rw [hi₁] at hc₁; rw [hi₂] at hc₂
              simp only [Option.map_some, Option.some.injEq] at hc₁ hc₂
              subst hc₁; subst hc₂
              change pos + i = pos + j at hid
              omega
        · have haOld : Env.lookup s.assignments m = some a := by
            rw [Env.lookup_eq_lookupId] at ha ⊢
            rw [← Env.lookupId_setIfInBounds_ne hmid (some assn), ha]
          exact hInv.tree.args_nodup m a hmOld haOld i j c₁ c₂ hc₁ hc₂ hid
      · rw [hmNone] at ha; cases ha
    · intro m₁ m₂ a₁ a₂ c h1 h2 ha1 ha2 hc1 hc2
      rcases hReachChar m₁ h1 with h1Old | ⟨_, h1None⟩
      · rcases hReachChar m₂ h2 with h2Old | ⟨_, h2None⟩
        · by_cases h1m : m₁.id = mvar.id
          · have hm1Eq : m₁ = mvar := hInv.id_inj m₁ mvar h1Old hreach h1m
            subst hm1Eq
            have hlook1 : Env.lookup ρ' m₁ = some assn := by
              rw [Env.lookup_eq_lookupId]
              exact Env.lookupId_setIfInBounds_self hmvarLtSz (some assn)
            rw [hlook1] at ha1; injection ha1 with ha1Eq; subst ha1Eq
            by_cases h2m : m₂.id = m₁.id
            · exact (hInv.id_inj m₂ m₁ h2Old hreach h2m).symm
            · have ha2Old : Env.lookup s.assignments m₂ = some a₂ := by
                rw [Env.lookup_eq_lookupId] at ha2 ⊢
                rw [← Env.lookupId_setIfInBounds_ne h2m (some assn), ha2]
              have hcOld : MVar.Reachable s.assignments root c := .child h2Old ha2Old hc2
              have hcLt : c.id < pos := hInv.mono.1 c hcOld
              rcases mkChildMVars_mem (hargsEq ▸ hc1) with ⟨k, _, _, _, rfl⟩
              change pos + k < pos at hcLt
              omega
          · have ha1Old : Env.lookup s.assignments m₁ = some a₁ := by
              rw [Env.lookup_eq_lookupId] at ha1 ⊢
              rw [← Env.lookupId_setIfInBounds_ne h1m (some assn), ha1]
            by_cases h2m : m₂.id = mvar.id
            · have hm2Eq : m₂ = mvar := hInv.id_inj m₂ mvar h2Old hreach h2m
              subst hm2Eq
              have hlook2 : Env.lookup ρ' m₂ = some assn := by
                rw [Env.lookup_eq_lookupId]
                exact Env.lookupId_setIfInBounds_self hmvarLtSz (some assn)
              rw [hlook2] at ha2; injection ha2 with ha2Eq; subst ha2Eq
              have hcOld : MVar.Reachable s.assignments root c := .child h1Old ha1Old hc1
              have hcLt : c.id < pos := hInv.mono.1 c hcOld
              rcases mkChildMVars_mem (hargsEq ▸ hc2) with ⟨k, _, _, _, rfl⟩
              change pos + k < pos at hcLt
              omega
            · have ha2Old : Env.lookup s.assignments m₂ = some a₂ := by
                rw [Env.lookup_eq_lookupId] at ha2 ⊢
                rw [← Env.lookupId_setIfInBounds_ne h2m (some assn), ha2]
              exact hInv.tree.parent_unique m₁ m₂ a₁ a₂ c h1Old h2Old ha1Old ha2Old hc1 hc2
        · rw [h2None] at ha2; cases ha2
      · rw [h1None] at ha1; cases ha1
    · intro m a hm ha hrootIn
      rcases hReachChar m hm with hmOld | ⟨_, hmNone⟩
      · by_cases hmid : m.id = mvar.id
        · have hlook : Env.lookup ρ' m = some assn := by
            rw [Env.lookup_eq_lookupId, hmid]
            exact Env.lookupId_setIfInBounds_self hmvarLtSz (some assn)
          rw [hlook] at ha; injection ha with haEq; subst haEq
          have hrootLt : root.id < pos := hInv.mono.1 root .refl
          rcases mkChildMVars_mem (hargsEq ▸ hrootIn) with ⟨k, _, _, _, hEq⟩
          have hid : root.id = pos + k := congrArg MVar.id hEq
          omega
        · have haOld : Env.lookup s.assignments m = some a := by
            rw [Env.lookup_eq_lookupId] at ha ⊢
            rw [← Env.lookupId_setIfInBounds_ne hmid (some assn), ha]
          exact hInv.tree.root_no_parent m a hmOld haOld hrootIn
      · rw [hmNone] at ha; cases ha
  refine ⟨?_, hStepMono.1, hStepMono.2.2, hIdInj, hTree, ?_, ?_⟩
  · simp only [Array.size_setIfInBounds, processList_size]
    exact hInv.size_eq
  · intro j hjpos hjlt
    have hjltOld : j < s.assignments.size := by
      simpa only [s', ρ', Array.size_setIfInBounds] using hjlt
    have ⟨_, hEmp⟩ := hInv.fresh j (by omega) hjltOld
    refine ⟨hStepMono.2.1 j hjpos, ?_⟩
    change (processList (·.push ·) newCs.toList s.constraints)[j]? = some #[]
    rw [processList_push_mem_bucket hEmp]
    have hNil : newCs.toList.filter (fun c ↦ c.stuck.id == j) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c hc
      have ⟨_, hReachC, _⟩ := hLocNew c (Array.mem_toList_iff.mp hc)
      have hlt : c.stuck.id < pos + assn.args.size := hStepMono.2.2.1 c.stuck hReachC
      simp only [beq_iff_eq]
      omega
    rw [hNil]
    rfl
  · intro m hm hnoneM c hc
    have hmLt : m.id < s.constraints.size :=
      hInv.size_eq ▸ Nat.lt_of_lt_of_le (hStepMono.2.2.1 m hm) (by
        simpa only [ρ', Array.size_setIfInBounds] using hStepMono.1)
    have hget : s.constraints[m.id]? = some s.constraints[m.id] := Array.getElem?_eq_getElem hmLt
    change c ∈ (processList (·.push ·) newCs.toList s.constraints)[m.id]?.getD #[] at hc
    rw [mem_processList_push_iff hget] at hc
    rcases hc with hOld | ⟨hNew, hid⟩
    · rcases hReachChar m hm with hmOld | ⟨hmNew, _⟩
      · have hneMvar : m.id ≠ mvar.id := by
          intro hEq
          have hlook : Env.lookup ρ' m = some assn := by
            rw [Env.lookup_eq_lookupId, hEq]
            exact Env.lookupId_setIfInBounds_self hmvarLtSz (some assn)
          rw [hlook] at hnoneM; cases hnoneM
        have hnoneOld : Env.lookup s.assignments m = none := by
          rw [Env.lookup_eq_lookupId] at hnoneM ⊢
          rw [← Env.lookupId_setIfInBounds_ne hneMvar (some assn), hnoneM]
        have ⟨hstuck, hloc⟩ := hInv.buckets_ok m hmOld hnoneOld c (by rw [hget]; exact hOld)
        exact ⟨hstuck, hloc.mono hext⟩
      · rcases mkChildMVars_mem (hargsEq ▸ hmNew) with ⟨k, _, _, _, rfl⟩
        have hltOld : pos + k < s.assignments.size := hInv.size_eq.symm ▸ hmLt
        have hEmp := (hInv.fresh (pos + k) (by omega) hltOld).2
        change s.constraints[pos + k]? = some s.constraints[pos + k] at hget
        rw [hget] at hEmp
        injection hEmp with hEqArr
        change c ∈ s.constraints[pos + k] at hOld
        rw [hEqArr] at hOld
        simp at hOld
    · have ⟨_, hReachC, hLocC⟩ := hLocNew c (Array.mem_toList_iff.mp hNew)
      exact ⟨hIdInj c.stuck m hReachC hm hid, hLocC⟩

/-! ### General Constraint-Satisfaction Soundness of `dfs` and `iddfs` -/

/-- Environment `ρ` satisfies every postponed constraint stored at every unassigned metavariable
reachable from `root` in state `s`. -/
def AllActiveConstraintsSatisfied (root : MVar) (s : CanonicalState) (ρ : Env) : Prop :=
  ∀ m, MVar.Reachable s.assignments root m → Env.lookup s.assignments m = none →
    ∀ c ∈ s.constraints[m.id]?.getD #[], Constraint.Satisfied ρ c

private theorem allActiveConstraintsSatisfied_of_extend {root : MVar} {pos : Nat}
    {s : CanonicalState} {k : Nat} {ρ : Env}
    (hInv : SearchStateInv root pos s)
    (hSat : AllActiveConstraintsSatisfied root
      { assignments := s.assignments ++ Array.replicate k none
        constraints := s.constraints ++ Array.replicate k #[] } ρ) :
    AllActiveConstraintsSatisfied root s ρ := by
  intro m hm hnone c hc
  have hReachIff := reachable_append_replicate_iff (k := k) hInv.mono hInv.pos_le
  have hmLt : m.id < s.assignments.size := Nat.lt_of_lt_of_le (hInv.mono.1 m hm) hInv.pos_le
  have hmConsLt : m.id < s.constraints.size := hInv.size_eq ▸ hmLt
  have hnoneExt : Env.lookup (s.assignments ++ Array.replicate k none) m = none := by
    rw [Env.lookup_eq_lookupId, Env.lookupId_append_left hmLt, ← Env.lookup_eq_lookupId]
    exact hnone
  have hcExt : c ∈ (s.constraints ++ Array.replicate k #[])[m.id]?.getD #[] := by
    rw [Array.getElem?_append_left hmConsLt]; exact hc
  exact hSat m ((hReachIff m).mpr hm) hnoneExt c hcExt

/-- Core soundness theorem for `collectDfsAux`: every solution environment newly produced by
`collectDfsAux` extends `s.assignments`, completely assigns `root`, and satisfies all active
postponed constraints of `s`. -/
theorem collectDfsAux_sound_core {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) (root : MVar) :
    ∀ (depth : Nat) (entropy : ℚ) (pos : Nat) (sols : Array Env) (s : CanonicalState),
      SearchStateInv root pos s →
      let (sols', _) := (collectDfsAux select root depth entropy pos sols).run s
      ∀ ρ ∈ sols', ρ ∈ sols ∨
        (Env.Extends s.assignments ρ ∧ MVar.AllAssigned ρ root ∧
          AllActiveConstraintsSatisfied root s ρ)
  | 0, _, _, sols, s, _ => fun ρ hρ ↦ Or.inl hρ
  | depth + 1, entropy, pos, sols, s, hInv => by
    have hmonoSz : Env.StrictlyMonotoneIds s.assignments s.assignments.size root :=
      hInv.mono.mono hInv.pos_le
    have hPres := hSel.preserves_state root s
    cases hselRun : (select root).run s with
    | mk selRes s1 =>
      rw [hselRun] at hPres
      dsimp only at hPres
      rcases hPres.symm with rfl
      rcases selRes with ⟨opt, predicted⟩
      cases opt with
      | none =>
        rw [collectDfsAux_succ_none_run select root depth entropy pos sols s s predicted hselRun]
        have hAll : MVar.AllAssigned s.assignments root :=
          hSel.none_implies_allAssigned root s hmonoSz (by rw [hselRun])
        intro ρ hρ
        rcases Array.mem_push.mp hρ with hOld | rfl
        · exact Or.inl hOld
        · refine Or.inr ⟨Env.Extends.refl _, hAll, fun m hm hnone c _ ↦ ?_⟩
          have hsome := (MVar.AllAssigned.of_reachable hAll hm).isSome
          rw [hnone] at hsome
          cases hsome
      | some p =>
        rcases p with ⟨mvar, isR⟩
        have ⟨hreach, hnone⟩ := hSel.some_spec root s mvar isR hmonoSz (by rw [hselRun])
        by_cases hlt : entropy < predicted
        · rw [collectDfsAux_succ_prune_run select root depth entropy pos sols s s mvar isR
            predicted hselRun hlt]
          exact fun ρ hρ ↦ Or.inl hρ
        · have hdomSpec := mvar_domain_spec mvar pos s
          cases hdomRun : (mvar.domain pos).run s with
          | mk dom sDom =>
            rw [hdomRun] at hdomSpec
            dsimp only at hdomSpec
            rcases hdomSpec with ⟨hDomCons, hDomSz, hDomNe, _, hDomMem⟩
            have hLoop : ∀ (l : List (Assignment × Array Constraint)) (acc : Array Env)
                (st : CanonicalState),
                (∀ x ∈ l, x ∈ dom) →
                st.constraints = s.constraints →
                st.assignments.size = s.assignments.size →
                (∀ j, j ≠ mvar.id →
                  Env.lookupId st.assignments j = Env.lookupId s.assignments j) →
                let (acc', _) :=
                  (collectDfsLoop (collectDfsAux select root depth)
                    entropy pos dom.size mvar l acc).run st
                ∀ ρ ∈ acc', ρ ∈ acc ∨
                  (Env.Extends s.assignments ρ ∧ MVar.AllAssigned ρ root ∧
                    AllActiveConstraintsSatisfied root s ρ) := by
              intro l
              induction l with
              | nil =>
                intro acc st _ _ _ _ ρ hρ
                exact Or.inl hρ
              | cons pair rest ih =>
                rcases pair with ⟨assn, cs⟩
                intro acc st hlMem hstCons hstSz hstNe
                let stPush : CanonicalState :=
                  { assignments := st.assignments.setIfInBounds mvar.id (some assn)
                    constraints := processList (·.push ·) cs.toList st.constraints }
                have hAssignEq :
                    stPush.assignments = s.assignments.setIfInBounds mvar.id (some assn) := by
                  apply Array.ext'
                  apply List.ext_getElem?
                  intro j
                  simp only [Array.getElem?_toList, stPush]
                  by_cases hjlt : j < s.assignments.size
                  · have hjltSt : j < st.assignments.size := hstSz ▸ hjlt
                    by_cases hjm : j = mvar.id
                    · subst hjm; simp [hjlt, hjltSt]
                    · have h1 := Env.lookupId_setIfInBounds_ne hjm (ρ := st.assignments) (some assn)
                      have h2 := Env.lookupId_setIfInBounds_ne hjm (ρ := s.assignments) (some assn)
                      have hEqId := h1.trans ((hstNe j hjm).trans h2.symm)
                      cases hg1 : (st.assignments.setIfInBounds mvar.id (some assn))[j]? with
                      | none =>
                        have := Array.getElem?_eq_none_iff.mp hg1
                        rw [Array.size_setIfInBounds, hstSz] at this; omega
                      | some o1 =>
                        cases hg2 : (s.assignments.setIfInBounds mvar.id (some assn))[j]? with
                        | none =>
                          have := Array.getElem?_eq_none_iff.mp hg2
                          rw [Array.size_setIfInBounds] at this; omega
                        | some o2 =>
                          rw [Env.lookupId_of_getElem? hg1, Env.lookupId_of_getElem? hg2] at hEqId
                          rw [hEqId]
                  · have h1 : (st.assignments.setIfInBounds mvar.id (some assn))[j]? = none := by
                      apply Array.getElem?_eq_none
                      rw [Array.size_setIfInBounds, hstSz]; omega
                    have h2 : (s.assignments.setIfInBounds mvar.id (some assn))[j]? = none := by
                      apply Array.getElem?_eq_none
                      rw [Array.size_setIfInBounds]; omega
                    rw [h1, h2]
                have hStPushEq : stPush =
                    { assignments := s.assignments.setIfInBounds mvar.id (some assn)
                      constraints := processList (·.push ·) cs.toList s.constraints } :=
                  CanonicalState.ext hAssignEq
                    (congrArg (processList (·.push ·) cs.toList) hstCons)
                have ⟨hCand, hRunCs⟩ :=
                  (hDomMem assn cs).mp (hlMem (assn, cs) List.mem_cons_self)
                have hInvPush : SearchStateInv root (pos + assn.args.size) stPush :=
                  hStPushEq ▸ searchStateInv_step hInv hreach hnone hCand hRunCs
                have hPresPush := collectDfsAux_preserves_state hSel root depth
                  (entropy / (dom.size : ℚ)) (pos + assn.args.size) acc stPush
                  hInvPush.pos_le hInvPush.fresh_lookupId hInvPush.mono
                have hSoundPush := collectDfsAux_sound_core hSel root depth
                  (entropy / (dom.size : ℚ)) (pos + assn.args.size) acc stPush hInvPush
                rw [collectDfsLoop_cons_run]
                dsimp only
                rw [show { assignments := st.assignments.setIfInBounds mvar.id (some assn)
                           constraints := processList (·.push ·) cs.toList st.constraints } =
                    stPush from rfl]
                cases hRecRun : (collectDfsAux select root depth (entropy / (dom.size : ℚ))
                    (pos + assn.args.size) acc).run stPush with
                | mk acc1 st1 =>
                  rw [hRecRun] at hPresPush hSoundPush
                  dsimp only at hPresPush hSoundPush
                  rcases hPresPush.1 with rfl
                  let stPop : CanonicalState :=
                    { stPush with
                      constraints :=
                        processList (fun arr _ ↦ arr.pop) cs.toList stPush.constraints }
                  have hPopCons : stPop.constraints = s.constraints := by
                    simp only [stPop, stPush, processList_push_pop]; exact hstCons
                  have hPopSz : stPop.assignments.size = s.assignments.size := by
                    simp only [stPop, stPush, Array.size_setIfInBounds]; exact hstSz
                  have hPopNe : ∀ j, j ≠ mvar.id →
                      Env.lookupId stPop.assignments j = Env.lookupId s.assignments j := by
                    intro j hj
                    simp only [stPop, stPush]
                    exact (Env.lookupId_setIfInBounds_ne hj (some assn)).trans (hstNe j hj)
                  have hTail := ih acc1 stPop
                    (fun x hx ↦ hlMem x (List.mem_cons_of_mem _ hx)) hPopCons hPopSz hPopNe
                  change let (acc', _) :=
                      (collectDfsLoop (collectDfsAux select root depth)
                        entropy pos dom.size mvar rest acc1).run stPop
                    ∀ ρ ∈ acc', ρ ∈ acc ∨
                      (Env.Extends s.assignments ρ ∧ MVar.AllAssigned ρ root ∧
                        AllActiveConstraintsSatisfied root s ρ)
                  cases hTailRun : (collectDfsLoop (collectDfsAux select root depth)
                      entropy pos dom.size mvar rest acc1).run stPop with
                  | mk acc2 st2 =>
                    rw [hTailRun] at hTail
                    dsimp only at hTail ⊢
                    intro ρ hρ
                    rcases hTail ρ hρ with hIn1 | hOk
                    · rcases hSoundPush ρ hIn1 with hInAcc | ⟨hExtPush, hAllPush, hSatPush⟩
                      · exact Or.inl hInAcc
                      · right
                        have hextStep : Env.Extends s.assignments stPush.assignments := by
                          rw [hAssignEq]
                          exact Env.extends_setIfInBounds_of_none hnone
                        refine ⟨hextStep.trans hExtPush, hAllPush, ?_⟩
                        intro m hm hnoneM c hc
                        by_cases hmid : m.id = mvar.id
                        · have hmEq : m = mvar := hInv.id_inj m mvar hm hreach hmid
                          subst hmEq
                          have hRunPush :
                              runConstraints (s.constraints[m.id]?.getD #[])
                                stPush.assignments = some cs := hAssignEq ▸ hRunCs
                          have hLocNew : ∀ c' ∈ cs,
                              Env.lookup stPush.assignments c'.stuck = none ∧
                              MVar.Reachable stPush.assignments root c'.stuck ∧
                              Constraint.Localized root stPush.assignments c' := by
                            apply runConstraints_localized hextStep _ hRunPush
                            intro c0 hc0
                            have ⟨hst0, hloc0⟩ := hInv.buckets_ok m hreach hnone c0 hc0
                            refine ⟨?_, hloc0⟩
                            rw [hst0, hAssignEq]
                            have hmLt : m.id < s.assignments.size :=
                              Nat.lt_of_lt_of_le (hInv.mono.1 m hreach) hInv.pos_le
                            rw [Env.lookup_eq_lookupId, Env.lookupId_setIfInBounds_self hmLt]
                            rfl
                          rcases (runConstraints_sound hRunPush).1 c hc with ⟨out, hcont, hout⟩
                          refine .step hExtPush hcont fun c' hc' ↦ ?_
                          have hc'In : c' ∈ cs := hout c' hc'
                          have ⟨hnoneC', hreachC', _⟩ := hLocNew c' hc'In
                          have hc'Lt : c'.stuck.id < s.constraints.size :=
                            hInv.size_eq ▸ Nat.lt_of_lt_of_le (hInvPush.mono.1 c'.stuck hreachC')
                              (by
                                rw [← hAssignEq] at *
                                simpa [stPush, hstSz] using hInvPush.pos_le)
                          have hget : s.constraints[c'.stuck.id]? =
                              some s.constraints[c'.stuck.id] := Array.getElem?_eq_getElem hc'Lt
                          have hMemBucket : c' ∈ stPush.constraints[c'.stuck.id]?.getD #[] := by
                            rw [hStPushEq]
                            dsimp only
                            rw [mem_processList_push_iff hget]
                            exact Or.inr ⟨Array.mem_toList_iff.mpr hc'In, rfl⟩
                          exact hSatPush c'.stuck hreachC' hnoneC' c' hMemBucket
                        · have hmReachPush : MVar.Reachable stPush.assignments root m :=
                            MVar.Reachable.mono hextStep hm
                          have hnonePush : Env.lookup stPush.assignments m = none := by
                            rw [hAssignEq, Env.lookup_eq_lookupId,
                              Env.lookupId_setIfInBounds_ne hmid (some assn),
                              ← Env.lookup_eq_lookupId, hnoneM]
                          have hmLt : m.id < s.constraints.size :=
                            hInv.size_eq ▸ Nat.lt_of_lt_of_le (hInv.mono.1 m hm) hInv.pos_le
                          have hget : s.constraints[m.id]? = some s.constraints[m.id] :=
                            Array.getElem?_eq_getElem hmLt
                          have hMemPush : c ∈ stPush.constraints[m.id]?.getD #[] := by
                            rw [hStPushEq]
                            dsimp only
                            rw [mem_processList_push_iff hget]
                            rw [hget] at hc
                            exact Or.inl hc
                          exact hSatPush m hmReachPush hnonePush c hMemPush
                    · exact Or.inr hOk
            have hLoopRes := hLoop dom.toList sols sDom
              (fun x hx ↦ Array.mem_toList_iff.mp hx) hDomCons hDomSz hDomNe
            rw [collectDfsAux_succ_branch_run select root depth entropy pos sols s s sDom mvar
              isR predicted dom hselRun hlt hdomRun]
            cases hLR : (collectDfsLoop (collectDfsAux select root depth)
                entropy pos dom.size mvar dom.toList sols).run sDom with
            | mk sols' st' =>
              rw [hLR] at hLoopRes
              exact hLoopRes

/-- Core soundness theorem for `collectIddfsLoop`: every solution newly produced across any number
of iterative deepening rounds extends `s.assignments`, completely assigns `root`, and satisfies
all active postponed constraints of `s`. -/
theorem collectIddfsLoop_sound_core {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) (root : MVar) (start : Nat) :
    ∀ (steps : Nat) (entropy : ℚ) (acc : Array Env) (s : CanonicalState),
      SearchStateInv root start s →
      let (sols', _) := (collectIddfsLoop select root start steps entropy acc).run s
      ∀ ρ ∈ sols', ρ ∈ acc ∨
        (Env.Extends s.assignments ρ ∧ MVar.AllAssigned ρ root ∧
          AllActiveConstraintsSatisfied root s ρ)
  | 0, _, acc, _, _ => fun ρ hρ ↦ Or.inl hρ
  | steps + 1, entropy, acc, s, hInv => by
    rw [collectIddfsLoop_succ_run]
    dsimp only
    let sExt : CanonicalState :=
      { assignments := s.assignments ++ Array.replicate 4 none
        constraints := s.constraints ++ Array.replicate 4 #[] }
    have hInvExt : SearchStateInv root start sExt := searchStateInv_extend 4 hInv
    have hext4 : Env.Extends s.assignments sExt.assignments :=
      Env.extends_append_replicate_none s.assignments 4
    have hPres := collectDfsAux_preserves_state hSel root (sExt.assignments.size + 1) entropy start
      acc sExt hInvExt.pos_le hInvExt.fresh_lookupId hInvExt.mono
    have hSound := collectDfsAux_sound_core hSel root (sExt.assignments.size + 1) entropy start
      acc sExt hInvExt
    cases hDfsRun : (collectDfsAux select root (sExt.assignments.size + 1) entropy start acc).run
        sExt with
    | mk acc1 s1 =>
      rw [hDfsRun] at hPres hSound
      dsimp only at hPres hSound
      rcases hPres.1 with rfl
      have hTail :=
        collectIddfsLoop_sound_core hSel root start steps (entropy * 3) acc1 sExt hInvExt
      cases hTailRun : (collectIddfsLoop select root start steps (entropy * 3) acc1).run sExt with
      | mk sols' s2 =>
        rw [hTailRun] at hTail
        dsimp only at hTail ⊢
        intro ρ hρ
        have hρ' : ρ ∈ sols' := by
          rw [StateT.run] at hTailRun
          simpa only [hTailRun] using hρ
        rcases hTail ρ hρ' with hIn1 | ⟨hExt1, hAll1, hSat1⟩
        · rcases hSound ρ hIn1 with hOld | ⟨hExt0, hAll0, hSat0⟩
          · exact Or.inl hOld
          · exact Or.inr ⟨hext4.trans hExt0, hAll0,
              allActiveConstraintsSatisfied_of_extend hInv hSat0⟩
        · exact Or.inr ⟨hext4.trans hExt1, hAll1,
            allActiveConstraintsSatisfied_of_extend hInv hSat1⟩

/-- Core soundness theorem for `collectIddfs`. -/
theorem collectIddfs_sound_core {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) {root : MVar} {s : CanonicalState} (steps : Nat)
    (hInv : SearchStateInv root s.assignments.size s) :
    ∀ ρ ∈ ((collectIddfs select root steps).run s).1,
      Env.Extends s.assignments ρ ∧ MVar.AllAssigned ρ root ∧
      AllActiveConstraintsSatisfied root s ρ := by
  intro ρ hρ
  rw [collectIddfs_run] at hρ
  have hCore := collectIddfsLoop_sound_core hSel root s.assignments.size steps 1000 #[] s hInv
  rcases hCore ρ hρ with hEmp | hOk
  · simp at hEmp
  · exact hOk

/-! ### Initial Problem Specifications and End-to-End Solvers -/

/-- Well-formed base state for initializing a Canonical-min search at `root` with fresh slot
offset `pos₀`. -/
structure BaseSearchProblem (root : MVar) (pos₀ : Nat) (s₀ : CanonicalState) : Prop where
  /-- Assignment and constraint arrays have equal length. -/
  size_eq : s₀.assignments.size = s₀.constraints.size
  /-- Fresh slot offset lies within capacity. -/
  pos_le : pos₀ ≤ s₀.assignments.size
  /-- Strict parent-to-child ID monotonicity below `pos₀`. -/
  mono : Env.StrictlyMonotoneIds s₀.assignments pos₀ root
  /-- Reachable metavariables have unique IDs. -/
  id_inj : ∀ m₁ m₂, MVar.Reachable s₀.assignments root m₁ → MVar.Reachable s₀.assignments root m₂ →
    m₁.id = m₂.id → m₁ = m₂
  /-- Reachable metavariables form a tree. -/
  tree : TreeUnique s₀.assignments root
  /-- All slots from `pos₀` up to capacity are unassigned. -/
  fresh_none : ∀ j, pos₀ ≤ j → j < s₀.assignments.size → Env.lookupId s₀.assignments j = none
  /-- All initial constraint buckets are empty before problem initialization. -/
  buckets_empty : ∀ j < s₀.constraints.size, s₀.constraints[j]? = some #[]

/-- A clean `BaseSearchProblem` satisfies `SearchStateInv`. -/
theorem BaseSearchProblem.toSearchStateInv {root : MVar} {pos₀ : Nat} {s₀ : CanonicalState}
    (h : BaseSearchProblem root pos₀ s₀) : SearchStateInv root pos₀ s₀ where
  size_eq := h.size_eq
  pos_le := h.pos_le
  mono := h.mono
  id_inj := h.id_inj
  tree := h.tree
  fresh := fun j hjpos hjlt ↦ ⟨h.fresh_none j hjpos hjlt, h.buckets_empty j (h.size_eq ▸ hjlt)⟩
  buckets_ok := fun m hm _ c hc ↦ by
    have hmLt : m.id < s₀.constraints.size :=
      h.size_eq ▸ Nat.lt_of_lt_of_le (h.mono.1 m hm) h.pos_le
    rw [h.buckets_empty m.id hmLt] at hc
    simp at hc

/-- Well-formed dependent type theory inhabitation problem for `{ mvar := root, es } : ty`
(`main.tex:71, 315-336`). -/
structure InitialInhabitationProblem (root : MVar) (es : List Block) (ty : Typ) (n₀ pos₀ : Nat)
    (s₀ : CanonicalState) : Prop where
  /-- Base search state invariants hold. -/
  base : BaseSearchProblem root pos₀ s₀
  /-- Every metavariable in `es` is either already assigned or reachable from `root`. -/
  es_mvars : BlockList.AllMVars (MVar.ClosedOrReachable s₀.assignments root) es
  /-- Every metavariable in `ty` is either already assigned or reachable from `root`. -/
  ty_mvars : ty.AllMVars (MVar.ClosedOrReachable s₀.assignments root)
  /-- All `Block.vars` identifiers in `es` are below `n₀`. -/
  es_ids : BlockList.BlockIdsLt n₀ es
  /-- All `Block.vars` identifiers in `ty` are below `n₀`. -/
  ty_ids : ty.BlockIdsLt n₀

/-- Well-formed dependent type theory unification problem `t₁ ≡ t₂` (`main.tex:71, 240-266`). -/
structure InitialUnificationProblem (root : MVar) (t₁ t₂ : Term) (n₀ pos₀ : Nat)
    (s₀ : CanonicalState) : Prop where
  /-- Base search state invariants hold. -/
  base : BaseSearchProblem root pos₀ s₀
  /-- Every metavariable in `t₁` is either already assigned or reachable from `root`. -/
  t1_mvars : t₁.AllMVars (MVar.ClosedOrReachable s₀.assignments root)
  /-- Every metavariable in `t₂` is either already assigned or reachable from `root`. -/
  t2_mvars : t₂.AllMVars (MVar.ClosedOrReachable s₀.assignments root)
  /-- All `Block.vars` identifiers in `t₁` are below `n₀`. -/
  t1_ids : t₁.BlockIdsLt n₀
  /-- All `Block.vars` identifiers in `t₂` are below `n₀`. -/
  t2_ids : t₂.BlockIdsLt n₀

/-- End-to-end depth-first search solver for DTT inhabitation `{ mvar := root, es } : ty`. -/
@[expose] def solveInhabitationDfs (select : MVar → CanonicalM Next) (fuel : Nat)
    (root : MVar) (es : List Block) (ty : Typ) (n₀ : Nat)
    (entropy : ℚ) (pos₀ : Nat) (s₀ : CanonicalState) : Array Env :=
  match checkFuel fuel { mvar := root, es } ty (n₀, #[]) s₀.assignments with
  | none => #[]
  | some ((), _, initCs) =>
    let sInit : CanonicalState :=
      { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }
    ((collectDfs select root entropy pos₀).run sInit).1

/-- End-to-end iterative-deepening solver for DTT inhabitation `{ mvar := root, es } : ty`. -/
@[expose] def solveInhabitationIddfs (select : MVar → CanonicalM Next) (fuel : Nat)
    (root : MVar) (es : List Block) (ty : Typ) (n₀ steps : Nat)
    (s₀ : CanonicalState) : Array Env :=
  match checkFuel fuel { mvar := root, es } ty (n₀, #[]) s₀.assignments with
  | none => #[]
  | some ((), _, initCs) =>
    let sInit : CanonicalState :=
      { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }
    ((collectIddfs select root steps).run sInit).1

/-- End-to-end depth-first search solver for DTT unification `t₁ ≡ t₂`. -/
@[expose] def solveUnificationDfs (select : MVar → CanonicalM Next) (fuel : Nat)
    (root : MVar) (t₁ t₂ : Term) (n₀ : Nat)
    (entropy : ℚ) (pos₀ : Nat) (s₀ : CanonicalState) : Array Env :=
  match termEqFuel fuel t₁ t₂ (n₀, #[]) s₀.assignments with
  | none => #[]
  | some ((), _, initCs) =>
    let sInit : CanonicalState :=
      { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }
    ((collectDfs select root entropy pos₀).run sInit).1

/-- End-to-end iterative-deepening solver for DTT unification `t₁ ≡ t₂`. -/
@[expose] def solveUnificationIddfs (select : MVar → CanonicalM Next) (fuel : Nat)
    (root : MVar) (t₁ t₂ : Term) (n₀ steps : Nat)
    (s₀ : CanonicalState) : Array Env :=
  match termEqFuel fuel t₁ t₂ (n₀, #[]) s₀.assignments with
  | none => #[]
  | some ((), _, initCs) =>
    let sInit : CanonicalState :=
      { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }
    ((collectIddfs select root steps).run sInit).1

theorem solveInhabitationDfs_eq_of_checkFuel {select : MVar → CanonicalM Next} {fuel : Nat}
    {root : MVar} {es : List Block} {ty : Typ} {n₀ n' : Nat} {initCs : Array Constraint}
    {entropy : ℚ} {pos₀ : Nat} {s₀ : CanonicalState}
    (hJ : checkFuel fuel { mvar := root, es } ty (n₀, #[]) s₀.assignments =
      some ((), n', initCs)) :
    solveInhabitationDfs select fuel root es ty n₀ entropy pos₀ s₀ =
      ((collectDfs select root entropy pos₀).run
        { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }).1 := by
  simp only [solveInhabitationDfs, hJ]

theorem solveInhabitationIddfs_eq_of_checkFuel {select : MVar → CanonicalM Next} {fuel : Nat}
    {root : MVar} {es : List Block} {ty : Typ} {n₀ n' steps : Nat} {initCs : Array Constraint}
    {s₀ : CanonicalState}
    (hJ : checkFuel fuel { mvar := root, es } ty (n₀, #[]) s₀.assignments =
      some ((), n', initCs)) :
    solveInhabitationIddfs select fuel root es ty n₀ steps s₀ =
      ((collectIddfs select root steps).run
        { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }).1 := by
  simp only [solveInhabitationIddfs, hJ]

theorem solveUnificationDfs_eq_of_termEqFuel {select : MVar → CanonicalM Next} {fuel : Nat}
    {root : MVar} {t₁ t₂ : Term} {n₀ n' : Nat} {initCs : Array Constraint}
    {entropy : ℚ} {pos₀ : Nat} {s₀ : CanonicalState}
    (hJ : termEqFuel fuel t₁ t₂ (n₀, #[]) s₀.assignments = some ((), n', initCs)) :
    solveUnificationDfs select fuel root t₁ t₂ n₀ entropy pos₀ s₀ =
      ((collectDfs select root entropy pos₀).run
        { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }).1 := by
  simp only [solveUnificationDfs, hJ]

theorem solveUnificationIddfs_eq_of_termEqFuel {select : MVar → CanonicalM Next} {fuel : Nat}
    {root : MVar} {t₁ t₂ : Term} {n₀ n' steps : Nat} {initCs : Array Constraint}
    {s₀ : CanonicalState}
    (hJ : termEqFuel fuel t₁ t₂ (n₀, #[]) s₀.assignments = some ((), n', initCs)) :
    solveUnificationIddfs select fuel root t₁ t₂ n₀ steps s₀ =
      ((collectIddfs select root steps).run
        { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }).1 := by
  simp only [solveUnificationIddfs, hJ]

/-! ### Inhabitation and Unification Soundness Theorems (`main.tex:71, 86, 566, 610`) -/

private theorem init_constraints_satisfied_of_active {root : MVar} {pos₀ : Nat}
    {s₀ : CanonicalState} {initCs : Array Constraint} {ρ : Env}
    (hInv₀ : SearchStateInv root pos₀ s₀)
    (hLoc : ∀ c ∈ initCs, Env.lookup s₀.assignments c.stuck = none ∧
      MVar.Reachable s₀.assignments root c.stuck ∧ Constraint.Localized root s₀.assignments c)
    (hSat : AllActiveConstraintsSatisfied root
      { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints } ρ) :
    ∀ c ∈ initCs, Constraint.Satisfied ρ c := by
  intro c hc
  have ⟨hnone, hreach, _⟩ := hLoc c hc
  have hcLt : c.stuck.id < s₀.constraints.size :=
    hInv₀.size_eq ▸ Nat.lt_of_lt_of_le (hInv₀.mono.1 c.stuck hreach) hInv₀.pos_le
  have hget : s₀.constraints[c.stuck.id]? = some s₀.constraints[c.stuck.id] :=
    Array.getElem?_eq_getElem hcLt
  have hMem : c ∈ (processList (·.push ·) initCs.toList s₀.constraints)[c.stuck.id]?.getD #[] := by
    rw [mem_processList_push_iff hget]
    exact Or.inr ⟨Array.mem_toList_iff.mpr hc, rfl⟩
  exact hSat c.stuck hreach hnone c hMem

/-- Soundness of `dfs` for dependent type theory inhabitation (`main.tex:71, 86, 566, 610`):
every assignment returned by `solveInhabitationDfs` extends `s₀.assignments`, completely assigns
`root`, and makes `{ mvar := root, es }` check against `ty`. -/
theorem dfs_inhabitation_sound {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) {fuel : Nat} {root : MVar} {es : List Block}
    {ty : Typ} {n₀ pos₀ : Nat} {entropy : ℚ} {s₀ : CanonicalState}
    (hInit : InitialInhabitationProblem root es ty n₀ pos₀ s₀) :
    ∀ ρ ∈ solveInhabitationDfs select fuel root es ty n₀ entropy pos₀ s₀,
      Env.Extends s₀.assignments ρ ∧ MVar.AllAssigned ρ root ∧
      GroundCheckH ρ fuel n₀ { mvar := root, es } ty ∧
      GroundCheck ρ n₀ { mvar := root, es } ty := by
  intro ρ hρ
  unfold solveInhabitationDfs at hρ
  cases hJ : checkFuel fuel { mvar := root, es } ty (n₀, #[]) s₀.assignments with
  | none => rw [hJ] at hρ; simp at hρ
  | some res =>
    rcases res with ⟨⟨⟩, n', initCs⟩
    rw [hJ] at hρ
    dsimp only at hρ
    have hJ' : checkFuel fuel { mvar := root, es } ty (n₀, #[]) s₀.assignments =
        some ((), n', #[] ++ initCs) := by simpa using hJ
    have hTermMVars : ({ mvar := root, es } : Term).AllMVars
        (MVar.ClosedOrReachable s₀.assignments root) :=
      ⟨Or.inr .refl, hInit.es_mvars⟩
    have hLoc : ∀ c ∈ initCs, Env.lookup s₀.assignments c.stuck = none ∧
        MVar.Reachable s₀.assignments root c.stuck ∧ Constraint.Localized root s₀.assignments c :=
      checkFuel_localized fuel hTermMVars hInit.ty_mvars hJ'
    have hInv₀ := hInit.base.toSearchStateInv
    have hInvInit := searchStateInv_push_init hInv₀ hLoc
    have hCore := collectDfsAux_sound_core hSel root (s₀.assignments.size + 1) entropy pos₀ #[]
      { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints } hInvInit
    have hρ' : ρ ∈ ((collectDfsAux select root (s₀.assignments.size + 1) entropy pos₀ #[]).run
        { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }).1 := hρ
    rcases hCore ρ hρ' with hEmp | ⟨hExt, hAll, hSat⟩
    · simp at hEmp
    · have hSatInit := init_constraints_satisfied_of_active hInv₀ hLoc hSat
      have hChk : GroundCheckH ρ fuel n₀ { mvar := root, es } ty :=
        (checkFuel_sound fuel hExt (t := { mvar := root, es }) hInit.es_ids hInit.ty_ids
          hJ hSatInit).1
      exact ⟨hExt, hAll, hChk, ⟨fuel, hChk⟩⟩

/-- Soundness of `iddfs` for dependent type theory inhabitation (`main.tex:71, 86, 566, 610`). -/
theorem iddfs_inhabitation_sound {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) {fuel : Nat} {root : MVar} {es : List Block}
    {ty : Typ} {n₀ steps : Nat} {s₀ : CanonicalState}
    (hInit : InitialInhabitationProblem root es ty n₀ s₀.assignments.size s₀) :
    ∀ ρ ∈ solveInhabitationIddfs select fuel root es ty n₀ steps s₀,
      Env.Extends s₀.assignments ρ ∧ MVar.AllAssigned ρ root ∧
      GroundCheckH ρ fuel n₀ { mvar := root, es } ty ∧
      GroundCheck ρ n₀ { mvar := root, es } ty := by
  intro ρ hρ
  unfold solveInhabitationIddfs at hρ
  cases hJ : checkFuel fuel { mvar := root, es } ty (n₀, #[]) s₀.assignments with
  | none => rw [hJ] at hρ; simp at hρ
  | some res =>
    rcases res with ⟨⟨⟩, n', initCs⟩
    rw [hJ] at hρ
    dsimp only at hρ
    have hJ' : checkFuel fuel { mvar := root, es } ty (n₀, #[]) s₀.assignments =
        some ((), n', #[] ++ initCs) := by simpa using hJ
    have hTermMVars : ({ mvar := root, es } : Term).AllMVars
        (MVar.ClosedOrReachable s₀.assignments root) :=
      ⟨Or.inr .refl, hInit.es_mvars⟩
    have hLoc : ∀ c ∈ initCs, Env.lookup s₀.assignments c.stuck = none ∧
        MVar.Reachable s₀.assignments root c.stuck ∧ Constraint.Localized root s₀.assignments c :=
      checkFuel_localized fuel hTermMVars hInit.ty_mvars hJ'
    have hInv₀ := hInit.base.toSearchStateInv
    have hInvInit := searchStateInv_push_init hInv₀ hLoc
    have ⟨hExt, hAll, hSat⟩ := collectIddfs_sound_core hSel steps hInvInit ρ hρ
    have hSatInit := init_constraints_satisfied_of_active hInv₀ hLoc hSat
    have hChk : GroundCheckH ρ fuel n₀ { mvar := root, es } ty :=
      (checkFuel_sound fuel hExt (t := { mvar := root, es }) hInit.es_ids hInit.ty_ids
        hJ hSatInit).1
    exact ⟨hExt, hAll, hChk, ⟨fuel, hChk⟩⟩

/-- Concrete soundness of Canonical-min (`next` + `iddfs`) for inhabitation. -/
theorem canonicalMin_inhabitation_sound {fuel : Nat} {root : MVar} {es : List Block}
    {ty : Typ} {n₀ steps : Nat} {s₀ : CanonicalState}
    (hInit : InitialInhabitationProblem root es ty n₀ s₀.assignments.size s₀) :
    ∀ ρ ∈ solveInhabitationIddfs next fuel root es ty n₀ steps s₀,
      Env.Extends s₀.assignments ρ ∧ MVar.AllAssigned ρ root ∧
      GroundCheck ρ n₀ { mvar := root, es } ty := by
  intro ρ hρ
  have ⟨hExt, hAll, _, hChk⟩ := iddfs_inhabitation_sound next_isValidHeuristic hInit ρ hρ
  exact ⟨hExt, hAll, hChk⟩

/-- Soundness of `dfs` for dependent type theory unification (`main.tex:71, 86, 566, 610`):
every assignment returned by `solveUnificationDfs` extends `s₀.assignments`, completely assigns
`root`, and makes `t₁` and `t₂` definitionally equal. -/
theorem dfs_unification_sound {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) {fuel : Nat} {root : MVar} {t₁ t₂ : Term}
    {n₀ pos₀ : Nat} {entropy : ℚ} {s₀ : CanonicalState}
    (hInit : InitialUnificationProblem root t₁ t₂ n₀ pos₀ s₀) :
    ∀ ρ ∈ solveUnificationDfs select fuel root t₁ t₂ n₀ entropy pos₀ s₀,
      Env.Extends s₀.assignments ρ ∧ MVar.AllAssigned ρ root ∧
      GroundTermEqH ρ fuel n₀ t₁ t₂ ∧
      GroundTermEq ρ n₀ t₁ t₂ := by
  intro ρ hρ
  unfold solveUnificationDfs at hρ
  cases hJ : termEqFuel fuel t₁ t₂ (n₀, #[]) s₀.assignments with
  | none => rw [hJ] at hρ; simp at hρ
  | some res =>
    rcases res with ⟨⟨⟩, n', initCs⟩
    rw [hJ] at hρ
    dsimp only at hρ
    have hJ' : termEqFuel fuel t₁ t₂ (n₀, #[]) s₀.assignments =
        some ((), n', #[] ++ initCs) := by simpa using hJ
    have hLoc : ∀ c ∈ initCs, Env.lookup s₀.assignments c.stuck = none ∧
        MVar.Reachable s₀.assignments root c.stuck ∧ Constraint.Localized root s₀.assignments c :=
      termEqFuel_localized hInit.t1_mvars hInit.t2_mvars hJ'
    have hInv₀ := hInit.base.toSearchStateInv
    have hInvInit := searchStateInv_push_init hInv₀ hLoc
    have hCore := collectDfsAux_sound_core hSel root (s₀.assignments.size + 1) entropy pos₀ #[]
      { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints } hInvInit
    have hρ' : ρ ∈ ((collectDfsAux select root (s₀.assignments.size + 1) entropy pos₀ #[]).run
        { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }).1 := hρ
    rcases hCore ρ hρ' with hEmp | ⟨hExt, hAll, hSat⟩
    · simp at hEmp
    · have hSatInit := init_constraints_satisfied_of_active hInv₀ hLoc hSat
      have hEq : GroundTermEqH ρ fuel n₀ t₁ t₂ :=
        (termEqFuel_sound hExt hInit.t1_ids hInit.t2_ids hJ hSatInit).1
      exact ⟨hExt, hAll, hEq, ⟨fuel, hEq⟩⟩

/-- Soundness of `iddfs` for dependent type theory unification (`main.tex:71, 86, 566, 610`). -/
theorem iddfs_unification_sound {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) {fuel : Nat} {root : MVar} {t₁ t₂ : Term}
    {n₀ steps : Nat} {s₀ : CanonicalState}
    (hInit : InitialUnificationProblem root t₁ t₂ n₀ s₀.assignments.size s₀) :
    ∀ ρ ∈ solveUnificationIddfs select fuel root t₁ t₂ n₀ steps s₀,
      Env.Extends s₀.assignments ρ ∧ MVar.AllAssigned ρ root ∧
      GroundTermEqH ρ fuel n₀ t₁ t₂ ∧
      GroundTermEq ρ n₀ t₁ t₂ := by
  intro ρ hρ
  unfold solveUnificationIddfs at hρ
  cases hJ : termEqFuel fuel t₁ t₂ (n₀, #[]) s₀.assignments with
  | none => rw [hJ] at hρ; simp at hρ
  | some res =>
    rcases res with ⟨⟨⟩, n', initCs⟩
    rw [hJ] at hρ
    dsimp only at hρ
    have hJ' : termEqFuel fuel t₁ t₂ (n₀, #[]) s₀.assignments =
        some ((), n', #[] ++ initCs) := by simpa using hJ
    have hLoc : ∀ c ∈ initCs, Env.lookup s₀.assignments c.stuck = none ∧
        MVar.Reachable s₀.assignments root c.stuck ∧ Constraint.Localized root s₀.assignments c :=
      termEqFuel_localized hInit.t1_mvars hInit.t2_mvars hJ'
    have hInv₀ := hInit.base.toSearchStateInv
    have hInvInit := searchStateInv_push_init hInv₀ hLoc
    have ⟨hExt, hAll, hSat⟩ := collectIddfs_sound_core hSel steps hInvInit ρ hρ
    have hSatInit := init_constraints_satisfied_of_active hInv₀ hLoc hSat
    have hEq : GroundTermEqH ρ fuel n₀ t₁ t₂ :=
      (termEqFuel_sound hExt hInit.t1_ids hInit.t2_ids hJ hSatInit).1
    exact ⟨hExt, hAll, hEq, ⟨fuel, hEq⟩⟩

/-- Concrete soundness of Canonical-min (`next` + `iddfs`) for unification. -/
theorem canonicalMin_unification_sound {fuel : Nat} {root : MVar} {t₁ t₂ : Term}
    {n₀ steps : Nat} {s₀ : CanonicalState}
    (hInit : InitialUnificationProblem root t₁ t₂ n₀ s₀.assignments.size s₀) :
    ∀ ρ ∈ solveUnificationIddfs next fuel root t₁ t₂ n₀ steps s₀,
      Env.Extends s₀.assignments ρ ∧ MVar.AllAssigned ρ root ∧
      GroundTermEq ρ n₀ t₁ t₂ := by
  intro ρ hρ
  have ⟨hExt, hAll, _, hEq⟩ := iddfs_unification_sound next_isValidHeuristic hInit ρ hρ
  exact ⟨hExt, hAll, hEq⟩

end Papers.arxiv_2603_01463

end
