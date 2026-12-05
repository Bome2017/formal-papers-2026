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

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2603_01463.Suspension
import Mathlib.Algebra.Order.Field.Rat

/-!
# Canonical-min Search Engine and Metavariable Selection Heuristic

Formalizes Section 5 (`\label{Search}`, `main.tex:398-536`) of Chase Norman and Jeremy Avigad,
*Implementing Dependent Type Theory Inhabitation and Unification* (`arXiv:2603.01463`):
`CanonicalState`, `CanonicalM`, `MVar.assign`, `process`, `capacity`, `extend`, `run`,
`MVar.domain`, metavariable selection `next` (with rigid-equation priority and rightmost
tie-breaking), `dfs`, and `iddfs`.

Note on entropy arithmetic: the source paper's Lean code uses IEEE-754 `Float` for `entropy`
(`main.tex:406-426, 508-516`). To establish exact arithmetic soundness and unboundedness of
`1000 * 3^k` without floating-point overflow, this formalization uses exact rational arithmetic
`ℚ` (`Rat`), which remains fully computable and executable in Lean 4.

## Main definitions

- `Papers.arxiv_2603_01463.CanonicalState`, `Papers.arxiv_2603_01463.CanonicalM`
  (`main.tex:432-436`).
- `Papers.arxiv_2603_01463.MVar.assign`, `Papers.arxiv_2603_01463.process`,
  `Papers.arxiv_2603_01463.capacity`, `Papers.arxiv_2603_01463.extend`,
  `Papers.arxiv_2603_01463.run` (`main.tex:440-476`).
- `Papers.arxiv_2603_01463.MVar.domain` (`main.tex:478-492`).
- `Papers.arxiv_2603_01463.Next`, `Papers.arxiv_2603_01463.next`,
  `Papers.arxiv_2603_01463.ValidHeuristic` (`main.tex:497-517`).
- `Papers.arxiv_2603_01463.dfsAux`, `Papers.arxiv_2603_01463.dfs`,
  `Papers.arxiv_2603_01463.iddfsSteps`, `Papers.arxiv_2603_01463.collectDfs`,
  `Papers.arxiv_2603_01463.collectIddfs` (`main.tex:403-429`).

## Main results

- `Papers.arxiv_2603_01463.process_push_pop`: backtracking constraint restoration invariant.
- `Papers.arxiv_2603_01463.mvar_domain_spec`: exact characterization of `MVar.domain` and its
  size bound `≤ lctxSlots m.lctx`.
- `Papers.arxiv_2603_01463.next_none_iff_allAssigned`: exact completeness condition from
  Section 5.1 (`main.tex:497`).
- `Papers.arxiv_2603_01463.next_prioritizes_rigid`: rigid-equation priority and rightmost
  tie-breaking (`main.tex:499-505`).
- `Papers.arxiv_2603_01463.next_isValidHeuristic`: Canonical-min's `next` satisfies all
  requirements of `ValidHeuristic` with entropy prediction bound `5 ^ τ.size`.
- `Papers.arxiv_2603_01463.collectDfsAux_preserves_state`: `dfs` restores `CanonicalState`
  identically on return.
-/

public section

namespace Papers.arxiv_2603_01463

/-! ### Search State and Primitive Operations (`main.tex:432-476`) -/

/-- State of the Canonical-min search monad (`main.tex:432-434`). -/
@[ext]
structure CanonicalState where
  /-- Assignment slots indexed by `MVar.id`. -/
  assignments : Array (Option Assignment) := #[]
  /-- Buckets of postponed constraints indexed by `c.stuck.id`. -/
  constraints : Array (Array Constraint) := #[]
  deriving Inhabited

/-- Search state monad (`main.tex:436`). -/
public abbrev CanonicalM := StateM CanonicalState

/-- Assign (or unassign) metavariable `m` in `CanonicalM` (`main.tex:440-441`). -/
@[expose] def MVar.assign (m : MVar) (assn : Option Assignment) : CanonicalM Unit :=
  modify fun s ↦ { s with assignments := s.assignments.setIfInBounds m.id assn }

/-- Pure helper updating the `constraints` bucket array for a list of constraints. -/
@[expose] def processList (f : Array Constraint → Constraint → Array Constraint)
    (cs : List Constraint) (arr : Array (Array Constraint)) : Array (Array Constraint) :=
  cs.foldl (fun a c ↦ a.modify c.stuck.id (f · c)) arr

/-- Update constraint buckets for all constraints in `cs` (`main.tex:445-449`). -/
@[expose] def process (f : Array Constraint → Constraint → Array Constraint)
    (cs : Array Constraint) : CanonicalM Unit :=
  modify fun s ↦ { s with constraints := processList f cs.toList s.constraints }

/-- Current capacity of the metavariable assignment array (`main.tex:453`). -/
@[expose] def capacity : CanonicalM Nat :=
  return (← get).assignments.size

/-- Extend the `assignments` and `constraints` arrays by `size` fresh slots (`main.tex:457-461`). -/
@[expose] def extend (size : Nat) : CanonicalM Unit :=
  modify fun s ↦ {
    assignments := s.assignments ++ Array.replicate size none
    constraints := s.constraints ++ Array.replicate size #[]
  }

/-- Run a read-only `ConstraintM` computation against the current assignments
(`main.tex:475-476`). -/
@[expose] def run {α : Type} (x : ConstraintM α) : CanonicalM (Option α) :=
  return x.run (← get).assignments

/-! ### Backtracking Invariants for `process` and `extend` -/

theorem processList_size (f : Array Constraint → Constraint → Array Constraint) :
    ∀ (cs : List Constraint) (arr : Array (Array Constraint)),
      (processList f cs arr).size = arr.size
  | [], _ => rfl
  | c :: rest, arr => by
    simp only [processList, List.foldl_cons]
    exact (processList_size f rest _).trans (Array.size_modify ..)

private theorem array_getElem?_modify {α : Type*} (arr : Array α) (i j : Nat) (f : α → α) :
    (arr.modify i f)[j]? = if i = j then (arr[j]?).map f else arr[j]? := by
  by_cases hj : j < arr.size
  · have hj' : j < (arr.modify i f).size := by rw [Array.size_modify]; exact hj
    rw [Array.getElem?_eq_getElem hj', Array.getElem?_eq_getElem hj, Array.getElem_modify]
    split <;> rfl
  · have hj' : (arr.modify i f).size ≤ j := by rw [Array.size_modify]; omega
    rw [Array.getElem?_eq_none hj', Array.getElem?_eq_none (Nat.le_of_not_lt hj)]
    split <;> rfl

private theorem processList_push_getElem? (k : Nat) :
    ∀ (cs : List Constraint) (arr : Array (Array Constraint)),
      (processList (·.push ·) cs arr)[k]? =
        (arr[k]?).map (· ++ (cs.filter (fun c ↦ c.stuck.id == k)).toArray)
  | [], arr => by simp [processList]
  | c :: rest, arr => by
    change (processList (·.push ·) rest (arr.modify c.stuck.id (·.push c)))[k]? = _
    rw [processList_push_getElem? k rest (arr.modify c.stuck.id (·.push c))]
    rw [array_getElem?_modify]
    by_cases heq : c.stuck.id = k
    · subst heq
      simp only [↓reduceIte, beq_self_eq_true, List.filter_cons_of_pos, Option.map_map]
      cases arr[c.stuck.id]? with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
        rw [Array.push_eq_append, Array.append_assoc]
        apply Array.toList_inj.mp
        simp [Array.toList_append]
    · have hbf : (c.stuck.id == k) = false := beq_false_of_ne heq
      simp only [heq, ↓reduceIte, List.filter_cons, hbf, Bool.false_eq_true]

private theorem repeat_succ_apply {α : Type*} (f : α → α) :
    ∀ (n : Nat) (a : α), Nat.repeat f (n + 1) a = Nat.repeat f n (f a)
  | 0, _ => rfl
  | n + 1, a => congrArg f (repeat_succ_apply f n a)

private theorem repeat_pop_append {α : Type*} :
    ∀ (l : List α) (a : Array α),
      Nat.repeat Array.pop l.length (a ++ l.toArray) = a
  | [], a => by simp [Nat.repeat]
  | x :: xs, a => by
    have hstep : a ++ (x :: xs).toArray = (a.push x) ++ xs.toArray := by
      apply Array.toList_inj.mp
      simp [Array.toList_append]
    rw [hstep, List.length_cons, Nat.repeat]
    have ih := repeat_pop_append xs (a.push x)
    rw [ih, Array.pop_push]

private theorem processList_pop_getElem? (k : Nat) :
    ∀ (cs : List Constraint) (arr : Array (Array Constraint)),
      (processList (fun a _ ↦ a.pop) cs arr)[k]? =
        (arr[k]?).map (Nat.repeat Array.pop (cs.filter (fun c ↦ c.stuck.id == k)).length)
  | [], arr => by simp [processList, Nat.repeat]
  | c :: rest, arr => by
    change (processList (fun a _ ↦ a.pop) rest (arr.modify c.stuck.id (fun a ↦ a.pop)))[k]? = _
    rw [processList_pop_getElem? k rest (arr.modify c.stuck.id (fun a ↦ a.pop))]
    rw [array_getElem?_modify]
    by_cases heq : c.stuck.id = k
    · subst heq
      simp only [↓reduceIte, beq_self_eq_true, List.filter_cons_of_pos, List.length_cons,
        Option.map_map]
      cases arr[c.stuck.id]? with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
        exact (repeat_succ_apply Array.pop _ a).symm
    · have hbf : (c.stuck.id == k) = false := beq_false_of_ne heq
      simp only [heq, ↓reduceIte, List.filter_cons, hbf, Bool.false_eq_true]

/-- Backtracking constraint restoration (`main.tex:425, 427, 445-449`): pushing any array of
constraints `cs` and subsequently popping `cs` restores `constraints` identically. -/
theorem processList_push_pop (cs : List Constraint) (arr : Array (Array Constraint)) :
    processList (fun a _ ↦ a.pop) cs (processList (·.push ·) cs arr) = arr := by
  apply Array.ext'
  apply List.ext_getElem?
  intro k
  simp only [Array.getElem?_toList]
  rw [processList_pop_getElem?, processList_push_getElem?, Option.map_map]
  cases arr[k]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    exact repeat_pop_append _ a

/-- Monadic version of `processList_push_pop`. -/
theorem process_push_pop (cs : Array Constraint) (s : CanonicalState) :
    ((process (·.push ·) cs *> process (fun a _ ↦ a.pop) cs).run s) = ((), s) := by
  change ((), { s with
    constraints :=
      processList (fun a _ ↦ a.pop) cs.toList (processList (·.push ·) cs.toList s.constraints) }) =
    ((), s)
  rw [processList_push_pop]

theorem processList_push_mem_bucket {cs : List Constraint} {arr : Array (Array Constraint)}
    {k : Nat} {a : Array Constraint} (hk : arr[k]? = some a) :
    (processList (·.push ·) cs arr)[k]? =
      some (a ++ (cs.filter (fun c ↦ c.stuck.id == k)).toArray) := by
  rw [processList_push_getElem?, hk]; rfl

theorem mem_processList_push_iff {cs : List Constraint} {arr : Array (Array Constraint)}
    {k : Nat} {a : Array Constraint} (hk : arr[k]? = some a) (c : Constraint) :
    c ∈ ((processList (·.push ·) cs arr)[k]?.getD #[]) ↔
      c ∈ a ∨ (c ∈ cs ∧ c.stuck.id = k) := by
  rw [processList_push_mem_bucket hk]
  simp only [Option.getD_some, Array.mem_append, List.mem_toArray, List.mem_filter, beq_iff_eq]

/-! ### Domain Enumeration (`MVar.domain`, `main.tex:478-492`) -/

/-- Fresh argument metavariables allocated for head type `headType` at slot offset `pos`
(`main.tex:483-486`). -/
@[expose] def mkChildMVars (m : MVar) (pos : Nat) (headType : TypeMVar) : Array MVar :=
  headType.inputs.zipIdx.map fun (input, k) ↦
    MVar.mk (pos + k) (input :: m.lctx) input.preferredNames

/-- All candidate head assignments for metavariable `m` from `m.lctx` within capacity `cap`
(`main.tex:480-487`). -/
@[expose] def domainCandidates (m : MVar) (pos cap : Nat) : List Assignment :=
  m.lctx.zipIdx.flatMap fun (blockType, debruijn) ↦
    blockType.inputs.toList.zipIdx.filterMap fun (headType, index) ↦
      if pos + headType.inputs.size > cap then none
      else some { debruijn, index, args := mkChildMVars m pos headType }

/-- Evaluate a list of candidate assignments for `m` against stuck constraints at `m.id`
(`main.tex:488-492`). -/
@[expose] def evalDomainCandidates (m : MVar) :
    List Assignment → Array (Assignment × Array Constraint) →
      CanonicalM (Array (Assignment × Array Constraint))
  | [], acc => return acc
  | assn :: rest, acc => do
    m.assign (some assn)
    let cs := (← get).constraints[m.id]?.getD #[]
    match ← run (runConstraints cs) with
    | some newCs => evalDomainCandidates m rest (acc.push (assn, newCs))
    | none => evalDomainCandidates m rest acc

/-- Compute all valid `(assignment, newConstraints)` pairs for metavariable `m` at fresh slot
offset `pos` (`main.tex:478-492`). -/
@[expose] def MVar.domain (m : MVar) (pos : Nat) :
    CanonicalM (Array (Assignment × Array Constraint)) := do
  let cap ← capacity
  evalDomainCandidates m (domainCandidates m pos cap) #[]

theorem mkChildMVars_size (m : MVar) (pos : Nat) (headType : TypeMVar) :
    (mkChildMVars m pos headType).size = headType.inputs.size := by
  simp [mkChildMVars]

theorem mkChildMVars_getElem? (m : MVar) (pos : Nat) (headType : TypeMVar) (k : Nat) :
    (mkChildMVars m pos headType)[k]? =
      (headType.inputs[k]?).map fun input ↦
        MVar.mk (pos + k) (input :: m.lctx) input.preferredNames := by
  simp only [mkChildMVars, Array.getElem?_map, Array.getElem?_zipIdx]
  cases h : headType.inputs[k]? with
  | none => rfl
  | some input => simp

theorem mkChildMVars_toList (m : MVar) (pos : Nat) (headType : TypeMVar) :
    (mkChildMVars m pos headType).toList =
      headType.inputs.toList.zipIdx.map fun (input, k) ↦
        MVar.mk (pos + k) (input :: m.lctx) input.preferredNames := by
  simp only [mkChildMVars, Array.toList_map, Array.toList_zipIdx]

private theorem length_filterMap_le {α β : Type*} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    cases f x with
    | none => exact Nat.le_trans ih (Nat.le_succ _)
    | some _ => simp only [List.length_cons]; exact Nat.succ_le_succ ih

theorem domainCandidates_length_le (m : MVar) (pos cap : Nat) :
    (domainCandidates m pos cap).length ≤ lctxSlots m.lctx := by
  simp only [domainCandidates]
  suffices ∀ (l : List TypeMVar) (start : Nat),
      (l.zipIdx start |>.flatMap fun p ↦
        p.1.inputs.toList.zipIdx.filterMap fun q ↦
          if pos + q.1.inputs.size > cap then none
          else some (Assignment.mk p.2 q.2 (mkChildMVars m pos q.1))).length ≤
        lctxSlots l from
    this m.lctx 0
  intro l
  induction l with
  | nil => intro _; simp [lctxSlots_nil]
  | cons bt rest ih =>
    intro start
    simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, lctxSlots_cons]
    have h1 := length_filterMap_le
      (fun q : TypeMVar × Nat ↦
        if pos + q.1.inputs.size > cap then none
        else some (Assignment.mk start q.2 (mkChildMVars m pos q.1)))
      bt.inputs.toList.zipIdx
    simp only [List.length_zipIdx, Array.length_toList] at h1
    have h2 := ih (start + 1)
    omega

private theorem mem_zipIdx_iff {α : Type*} {x : α} {k : Nat} :
    ∀ {l : List α} {start : Nat},
      (x, k) ∈ l.zipIdx start ↔ start ≤ k ∧ l[k - start]? = some x
  | [], start => by
    simp only [List.zipIdx_nil, List.not_mem_nil, List.getElem?_nil, reduceCtorEq, and_false]
  | a :: as, start => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq]
    rw [mem_zipIdx_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hge, hget⟩)
      · exact ⟨Nat.le_refl _, by simp⟩
      · have hsub : k - start = (k - (start + 1)) + 1 := by omega
        exact ⟨by omega, by rw [hsub, List.getElem?_cons_succ]; exact hget⟩
    · rintro ⟨hge, hget⟩
      by_cases hEq : k = start
      · subst hEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        exact Or.inl ⟨hget.symm, rfl⟩
      · right
        have hsub : k - start = (k - (start + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hget
        exact ⟨by omega, hget⟩

theorem mem_domainCandidates_iff (m : MVar) (pos cap : Nat) (assn : Assignment) :
    assn ∈ domainCandidates m pos cap ↔
      ∃ bt ht, m.lctx[assn.debruijn]? = some bt ∧ bt.inputs[assn.index]? = some ht ∧
        pos + ht.inputs.size ≤ cap ∧ assn.args = mkChildMVars m pos ht := by
  simp only [domainCandidates, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨⟨bt, d⟩, hbt, ⟨ht, idx⟩, hht, hsome⟩
    have ⟨_, hbtGet⟩ := mem_zipIdx_iff.mp hbt
    have ⟨_, hhtGet⟩ := mem_zipIdx_iff.mp hht
    simp only [Nat.sub_zero] at hbtGet hhtGet
    by_cases hcap : pos + ht.inputs.size > cap
    · simp [hcap] at hsome
    · simp only [hcap, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      refine ⟨bt, ht, hbtGet, ?_, by omega, rfl⟩
      simpa using hhtGet
  · rintro ⟨bt, ht, hbt, hht, hcap, hargs⟩
    refine ⟨(bt, assn.debruijn), mem_zipIdx_iff.mpr ⟨Nat.zero_le _, by simpa using hbt⟩,
      (ht, assn.index), mem_zipIdx_iff.mpr ⟨Nat.zero_le _, by simpa using hht⟩, ?_⟩
    have hnot : ¬(pos + ht.inputs.size > cap) := by omega
    simp only [hnot, ↓reduceIte, Option.some.injEq]
    cases assn
    simp only at hargs
    subst hargs
    rfl

private theorem evalDomainCandidates_spec (m : MVar) :
    ∀ (cands : List Assignment) (acc : Array (Assignment × Array Constraint)) (s : CanonicalState),
      let (res, s') := (evalDomainCandidates m cands acc).run s
      s'.constraints = s.constraints ∧
      s'.assignments.size = s.assignments.size ∧
      (∀ j, j ≠ m.id → Env.lookupId s'.assignments j = Env.lookupId s.assignments j) ∧
      res.size ≤ acc.size + cands.length ∧
      (∀ p ∈ res, p ∈ acc ∨
        (p.1 ∈ cands ∧
         runConstraints (s.constraints[m.id]?.getD #[])
           (s.assignments.setIfInBounds m.id (some p.1)) = some p.2)) ∧
      (∀ p ∈ acc, p ∈ res) ∧
      (∀ assn ∈ cands, ∀ cs,
        runConstraints (s.constraints[m.id]?.getD #[])
          (s.assignments.setIfInBounds m.id (some assn)) = some cs →
        (assn, cs) ∈ res)
  | [], acc, s => by
    refine ⟨rfl, rfl, fun _ _ ↦ rfl, by simp, fun p hp ↦ Or.inl hp, fun p hp ↦ hp,
      fun _ h ↦ by cases h⟩
  | assn :: rest, acc, s => by
    let s1 : CanonicalState :=
      { s with assignments := s.assignments.setIfInBounds m.id (some assn) }
    have hs1_set : ∀ (a : Assignment),
        s1.assignments.setIfInBounds m.id (some a) = s.assignments.setIfInBounds m.id (some a) := by
      intro a
      apply Array.ext'
      apply List.ext_getElem?
      intro j
      simp only [Array.getElem?_toList, s1, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
      by_cases hj : m.id = j
      · subst hj; simp
      · simp [hj]
    have hs1_ne : ∀ j, j ≠ m.id → Env.lookupId s1.assignments j = Env.lookupId s.assignments j :=
      fun j hne ↦ Env.lookupId_setIfInBounds_ne hne (some assn)
    have hstep :
        (evalDomainCandidates m (assn :: rest) acc).run s =
          match runConstraints (s.constraints[m.id]?.getD #[]) s1.assignments with
          | some newCs => (evalDomainCandidates m rest (acc.push (assn, newCs))).run s1
          | none => (evalDomainCandidates m rest acc).run s1 := by
      simp only [evalDomainCandidates, StateT.run, bind, StateT.bind, MVar.assign, modify,
        modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get,
        StateT.get, run, ReaderT.run, pure, StateT.pure, s1]
      cases runConstraints (s.constraints[m.id]?.getD #[])
        (s.assignments.setIfInBounds m.id (some assn)) <;> rfl
    rw [hstep]
    cases hrc : runConstraints (s.constraints[m.id]?.getD #[]) s1.assignments with
    | none =>
      have ih := evalDomainCandidates_spec m rest acc s1
      dsimp only at ih ⊢
      rcases ih with ⟨hc, hsz, hne, hlen, hmem, hacc, hcomp⟩
      refine ⟨hc, hsz.trans (Array.size_setIfInBounds ..),
        fun j hj ↦ (hne j hj).trans (hs1_ne j hj),
        by simp only [List.length_cons]; omega, ?_, hacc, ?_⟩
      · intro p hp
        rcases hmem p hp with hL | ⟨hm, hr⟩
        · exact Or.inl hL
        · rw [hs1_set] at hr
          exact Or.inr ⟨List.mem_cons_of_mem assn hm, hr⟩
      · intro a ha cs hrun
        rcases List.mem_cons.mp ha with rfl | ha'
        · rw [hrc] at hrun; cases hrun
        · exact hcomp a ha' cs (by rw [hs1_set]; exact hrun)
    | some newCs =>
      have ih := evalDomainCandidates_spec m rest (acc.push (assn, newCs)) s1
      dsimp only at ih ⊢
      rcases ih with ⟨hc, hsz, hne, hlen, hmem, hacc, hcomp⟩
      refine ⟨hc, hsz.trans (Array.size_setIfInBounds ..),
        fun j hj ↦ (hne j hj).trans (hs1_ne j hj),
        by simp only [Array.size_push, List.length_cons] at hlen ⊢; omega, ?_,
        fun p hp ↦ hacc p (Array.mem_push.mpr (Or.inl hp)), ?_⟩
      · intro p hp
        rcases hmem p hp with hL | ⟨hm, hr⟩
        · rcases Array.mem_push.mp hL with hAcc | rfl
          · exact Or.inl hAcc
          · exact Or.inr ⟨List.mem_cons_self, hrc⟩
        · rw [hs1_set] at hr
          exact Or.inr ⟨List.mem_cons_of_mem assn hm, hr⟩
      · intro a ha cs hrun
        rcases List.mem_cons.mp ha with rfl | ha'
        · rw [hrc] at hrun
          injection hrun with hEq
          subst hEq
          exact hacc (a, newCs) Array.mem_push_self
        · exact hcomp a ha' cs (by rw [hs1_set]; exact hrun)

/-- Exact specification of `MVar.domain` (`main.tex:478-492`). -/
theorem mvar_domain_spec (m : MVar) (pos : Nat) (s : CanonicalState) :
    let (dom, s') := (m.domain pos).run s
    s'.constraints = s.constraints ∧
    s'.assignments.size = s.assignments.size ∧
    (∀ j, j ≠ m.id → Env.lookupId s'.assignments j = Env.lookupId s.assignments j) ∧
    dom.size ≤ lctxSlots m.lctx ∧
    (∀ assn cs, (assn, cs) ∈ dom ↔
      assn ∈ domainCandidates m pos s.assignments.size ∧
      runConstraints (s.constraints[m.id]?.getD #[])
        (s.assignments.setIfInBounds m.id (some assn)) = some cs) := by
  have hspec := evalDomainCandidates_spec m (domainCandidates m pos s.assignments.size) #[] s
  dsimp only [MVar.domain, capacity] at hspec ⊢
  rcases hspec with ⟨hc, hsz, hne, hlen, hmem, _, hcomp⟩
  have hcandLe := domainCandidates_length_le m pos s.assignments.size
  refine ⟨hc, hsz, hne, by simp only [Array.size_empty, Nat.zero_add] at hlen; omega,
    fun assn cs ↦ ⟨fun hIn ↦ ?_, fun ⟨hCand, hRun⟩ ↦ hcomp assn hCand cs hRun⟩⟩
  rcases hmem (assn, cs) hIn with hEmp | hOk
  · simp at hEmp
  · exact hOk

/-! ### Metavariable Selection Heuristic (`next`, Section 5.1, `main.tex:495-526`) -/

/-- Compare two `(MVar × Bool)` pairs by rigidity flag (`main.tex:503-504`). -/
@[expose] def compareMVarRigid (a b : MVar × Bool) : Ordering :=
  compare a.2 b.2

/-- Compare two `Option (MVar × Bool)` candidates: `none < some _`, with `some` compared by
rigidity (`main.tex:503-513`). -/
@[expose] def compareOptMVar : Option (MVar × Bool) → Option (MVar × Bool) → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => compareMVarRigid a b

/-- Combine two candidate selections: prefer strictly higher priority, breaking ties rightmost
(`main.tex:513`). -/
@[expose] def pickNext (fst snd : Option (MVar × Bool)) : Option (MVar × Bool) :=
  if compareOptMVar fst snd == .gt then fst else snd

/-- Rigid-equation priority and rightmost tie-breaking (`main.tex:499-513`). -/
theorem next_prioritizes_rigid (m₁ m₂ : MVar) :
    pickNext (some (m₁, true)) (some (m₂, false)) = some (m₁, true) ∧
    pickNext (some (m₁, false)) (some (m₂, true)) = some (m₂, true) ∧
    pickNext (some (m₁, true)) (some (m₂, true)) = some (m₂, true) ∧
    pickNext (some (m₁, false)) (some (m₂, false)) = some (m₂, false) ∧
    pickNext (some (m₁, false)) none = some (m₁, false) ∧
    pickNext none (some (m₂, false)) = some (m₂, false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Return type of `next`: optional `(mvar, isRigid)` and predicted rational entropy
(`main.tex:508`). -/
public abbrev Next := Option (MVar × Bool) × ℚ

/-- Evaluate whether any constraint in `cs` is rigid under environment `ρ` (`main.tex:515`). -/
@[expose] def anyRigid (cs : Array Constraint) (ρ : Env) : Bool :=
  cs.any fun c ↦ (c.rigid.run ρ).getD false

/-- Fuel-bounded metavariable selection and entropy prediction (`main.tex:509-516`). -/
@[expose] def nextFuel : Nat → MVar → CanonicalM Next
  | 0, _ => return (none, 1)
  | fuel + 1, m => do
    let s ← get
    match Env.lookup s.assignments m with
    | some assn =>
      assn.args.toList.foldlM (init := (none, (1 : ℚ))) fun (fst, e1) child ↦ do
        let (snd, e2) ← nextFuel fuel child
        return (pickNext fst snd, e1 * e2)
    | none =>
      let isR := anyRigid (s.constraints[m.id]?.getD #[]) s.assignments
      return (some (m, isR), if isR then (1 : ℚ) else 5)

/-- Canonical-min metavariable selection heuristic using `capacity + 1` traversal depth
(`main.tex:509-516`). -/
@[expose] def next (m : MVar) : CanonicalM Next := do
  nextFuel ((← capacity) + 1) m

/-- Strict parent-to-child ID monotonicity below `bound`, ensuring acyclicity and termination
of `next` in `≤ bound` steps. -/
structure Env.StrictlyMonotoneIds (ρ : Env) (bound : Nat) (root : MVar) : Prop where
  /-- Every reachable metavariable has ID strictly below `bound`. -/
  id_lt : ∀ m, MVar.Reachable ρ root m → m.id < bound
  /-- Every child metavariable has ID strictly larger than its parent. -/
  child_lt : ∀ m assn c, MVar.Reachable ρ root m → Env.lookup ρ m = some assn → c ∈ assn.args →
    m.id < c.id

theorem Env.StrictlyMonotoneIds.mono {ρ : Env} {b₁ b₂ : Nat} {root : MVar}
    (h : Env.StrictlyMonotoneIds ρ b₁ root) (hle : b₁ ≤ b₂) :
    Env.StrictlyMonotoneIds ρ b₂ root :=
  ⟨fun m hm ↦ Nat.lt_of_lt_of_le (h.1 m hm) hle, h.2⟩

theorem Env.StrictlyMonotoneIds.child {ρ : Env} {bound : Nat} {m c : MVar} {assn : Assignment}
    (h : Env.StrictlyMonotoneIds ρ bound m) (hassn : Env.lookup ρ m = some assn)
    (hc : c ∈ assn.args) :
    Env.StrictlyMonotoneIds ρ bound c := by
  have hstep : ∀ x, MVar.Reachable ρ c x → MVar.Reachable ρ m x := by
    intro x hr
    induction hr with
    | refl => exact .child .refl hassn hc
    | child _ ha hm ih => exact .child ih ha hm
  exact ⟨fun x hx ↦ h.1 x (hstep x hx), fun x a y hx ha hy ↦ h.2 x a y (hstep x hx) ha hy⟩

/-- Partial agreement between assignment environment `ρ` and target syntax tree `τ` at `m`. -/
inductive Env.PartialMatches (ρ : Env) : MVar → SyntaxTree → Prop
  | unassigned {m : MVar} {τ : SyntaxTree}
      (hnone : Env.lookup ρ m = none)
      (hws : τ.WellScoped m.lctx) :
      Env.PartialMatches ρ m τ
  | assigned {m : MVar} {assn : Assignment} {args : Array SyntaxTree}
      (hassn : Env.lookup ρ m = some assn)
      (hws : (SyntaxTree.node assn.debruijn assn.index args).WellScoped m.lctx)
      (hsize : assn.args.size = args.size)
      (hargs : ∀ (i : Nat) (c : MVar) (t : SyntaxTree),
        assn.args[i]? = some c → args[i]? = some t → Env.PartialMatches ρ c t) :
      Env.PartialMatches ρ m (.node assn.debruijn assn.index args)

private theorem nextFuel_succ_run (fuel : Nat) (m : MVar) (s : CanonicalState) :
    (nextFuel (fuel + 1) m).run s =
      match Env.lookup s.assignments m with
      | some assn =>
        (assn.args.toList.foldlM (m := CanonicalM) (fun (fst, e1) child ↦ do
          let (snd, e2) ← nextFuel fuel child
          return (pickNext fst snd, e1 * e2)) (none, 1)).run s
      | none =>
        let isR := anyRigid (s.constraints[m.id]?.getD #[]) s.assignments
        ((some (m, isR), if isR then (1 : ℚ) else 5), s) := by
  simp only [nextFuel, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure]
  cases Env.lookup s.assignments m <;> rfl

theorem nextFuel_preserves_state :
    ∀ (fuel : Nat) (m : MVar) (s : CanonicalState), ((nextFuel fuel m).run s).2 = s
  | 0, _, _ => rfl
  | fuel + 1, m, s => by
    rw [nextFuel_succ_run]
    cases hm : Env.lookup s.assignments m with
    | none => rfl
    | some assn =>
      suffices ∀ (l : List MVar) (init : Next),
          ((l.foldlM (m := CanonicalM) (fun (fst, e1) child ↦ do
            let (snd, e2) ← nextFuel fuel child
            return (pickNext fst snd, e1 * e2)) init).run s).2 = s from
        this assn.args.toList (none, 1)
      intro l
      induction l with
      | nil => intro _; rfl
      | cons c cs ih =>
        intro ⟨fst, e1⟩
        simp only [List.foldlM_cons]
        change ((match (nextFuel fuel c).run s with
          | ((snd, e2), s1) =>
            (cs.foldlM (m := CanonicalM) (fun (f, e) ch ↦ do
              let (sn, e') ← nextFuel fuel ch
              return (pickNext f sn, e * e')) (pickNext fst snd, e1 * e2)).run s1).2) = s
        have hc := nextFuel_preserves_state fuel c s
        cases hrun : (nextFuel fuel c).run s with
        | mk res s1 =>
          rw [hrun] at hc
          dsimp only at hc
          subst hc
          exact ih (pickNext fst res.1, e1 * res.2)

private theorem pickNext_eq_none_iff (a b : Option (MVar × Bool)) :
    pickNext a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [pickNext, compareOptMVar]
  split <;> simp

private theorem pickNext_mem_some {a b : Option (MVar × Bool)} {x : MVar × Bool}
    (h : pickNext a b = some x) : a = some x ∨ b = some x := by
  unfold pickNext at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

private theorem nextFuel_spec :
    ∀ (fuel : Nat) {s : CanonicalState} {m : MVar} {bound : Nat},
      Env.StrictlyMonotoneIds s.assignments bound m →
      bound - m.id ≤ fuel →
      let res := ((nextFuel fuel m).run s).1
      (res.1 = none ↔ MVar.AllAssigned s.assignments m) ∧
      (res.1 = none → res.2 = 1) ∧
      (∀ mvar isR, res.1 = some (mvar, isR) →
        MVar.Reachable s.assignments m mvar ∧ Env.lookup s.assignments mvar = none) ∧
      (1 ≤ res.2)
  | 0, s, m, bound, hmono, hfuel => by
    have hlt := hmono.1 m .refl
    omega
  | fuel + 1, s, m, bound, hmono, hfuel => by
    dsimp only
    rw [nextFuel_succ_run]
    cases hm : Env.lookup s.assignments m with
    | none =>
      dsimp only
      refine ⟨⟨fun h ↦ (by cases h), fun ha ↦ by have hs := ha.isSome; rw [hm] at hs; cases hs⟩,
        fun h ↦ (by cases h), fun mvar isR h ↦ ?_, ?_⟩
      · injection h with hEq
        injection hEq with hmEq _
        subst hmEq
        exact ⟨.refl, hm⟩
      · split <;> decide
    | some assn =>
      dsimp only
      have hChildren : ∀ (l : List MVar) (init : Next),
          (∀ c ∈ l, c ∈ assn.args) →
          (∀ mvar isR, init.1 = some (mvar, isR) →
            MVar.Reachable s.assignments m mvar ∧ Env.lookup s.assignments mvar = none) →
          (init.1 = none → init.2 = 1) →
          1 ≤ init.2 →
          let res := ((l.foldlM (m := CanonicalM) (fun (fst, e1) child ↦ do
            let (snd, e2) ← nextFuel fuel child
            return (pickNext fst snd, e1 * e2)) init).run s).1
          (res.1 = none ↔ init.1 = none ∧ ∀ c ∈ l, MVar.AllAssigned s.assignments c) ∧
          (res.1 = none → res.2 = 1) ∧
          (∀ mvar isR, res.1 = some (mvar, isR) →
            MVar.Reachable s.assignments m mvar ∧ Env.lookup s.assignments mvar = none) ∧
          1 ≤ res.2 := by
        intro l
        induction l with
        | nil =>
          intro init _ hInitSome hInitOne hInitGe
          refine ⟨by simp [List.foldlM, pure, StateT.pure, StateT.run], hInitOne, hInitSome,
            hInitGe⟩
        | cons c cs ih =>
          intro ⟨fst, e1⟩ hmem hInitSome hInitOne hInitGe
          have hcMem : c ∈ assn.args := hmem c List.mem_cons_self
          have hltId : m.id < c.id := hmono.2 m assn c .refl hm hcMem
          have hcMono : Env.StrictlyMonotoneIds s.assignments bound c := hmono.child hm hcMem
          have hcFuel : bound - c.id ≤ fuel := by omega
          have hcSpec := nextFuel_spec fuel hcMono hcFuel
          have hcPres := nextFuel_preserves_state fuel c s
          have hfold :
              (((c :: cs).foldlM (m := CanonicalM) (fun (f, e) ch ↦ do
                let (sn, e') ← nextFuel fuel ch
                return (pickNext f sn, e * e')) (fst, e1)).run s).1 =
              ((cs.foldlM (m := CanonicalM) (fun (f, e) ch ↦ do
                let (sn, e') ← nextFuel fuel ch
                return (pickNext f sn, e * e'))
                  (pickNext fst ((nextFuel fuel c).run s).1.1,
                   e1 * ((nextFuel fuel c).run s).1.2)).run s).1 := by
            simp only [List.foldlM_cons]
            change ((match (nextFuel fuel c).run s with
              | ((snd, e2), s1) =>
                (cs.foldlM (m := CanonicalM) (fun (f, e) ch ↦ do
                  let (sn, e') ← nextFuel fuel ch
                  return (pickNext f sn, e * e')) (pickNext fst snd, e1 * e2)).run s1).1) = _
            cases hrun : (nextFuel fuel c).run s with
            | mk res s1 =>
              rw [hrun] at hcPres
              dsimp only at hcPres
              subst hcPres
              rfl
          dsimp only at hcSpec ⊢
          rw [hfold]
          have hCombSome : ∀ mvar isR,
              pickNext fst ((nextFuel fuel c).run s).1.1 = some (mvar, isR) →
              MVar.Reachable s.assignments m mvar ∧ Env.lookup s.assignments mvar = none := by
            intro mvar isR hp
            rcases pickNext_mem_some hp with hF | hS
            · exact hInitSome mvar isR hF
            · have ⟨hrc, hnc⟩ := hcSpec.2.2.1 mvar isR hS
              refine ⟨?_, hnc⟩
              clear ih hfold hcSpec hcMono hcPres hp hS hnc
              induction hrc with
              | refl => exact .child .refl hm hcMem
              | child _ ha' hm' ihc => exact .child ihc ha' hm'
          have hCombOne : pickNext fst ((nextFuel fuel c).run s).1.1 = none →
              e1 * ((nextFuel fuel c).run s).1.2 = 1 := by
            intro hp
            have ⟨h1, h2⟩ := (pickNext_eq_none_iff _ _).mp hp
            rw [show e1 = 1 from hInitOne h1, hcSpec.2.1 h2, mul_one]
          have hCombGe : (1 : ℚ) ≤ e1 * ((nextFuel fuel c).run s).1.2 := by
            calc (1 : ℚ) = 1 * 1 := (mul_one 1).symm
              _ ≤ e1 * ((nextFuel fuel c).run s).1.2 :=
                mul_le_mul hInitGe hcSpec.2.2.2 (by decide) (le_trans (by decide) hInitGe)
          have hRest := ih (pickNext fst ((nextFuel fuel c).run s).1.1,
            e1 * ((nextFuel fuel c).run s).1.2)
            (fun x hx ↦ hmem x (List.mem_cons_of_mem c hx)) hCombSome hCombOne hCombGe
          dsimp only at hRest
          refine ⟨?_, hRest.2.1, hRest.2.2.1, hRest.2.2.2⟩
          rw [hRest.1, pickNext_eq_none_iff, hcSpec.1]
          constructor
          · rintro ⟨⟨hf, hcA⟩, hcsA⟩
            exact ⟨hf, fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hcA) (hcsA x)⟩
          · rintro ⟨hf, hall⟩
            exact ⟨⟨hf, hall c List.mem_cons_self⟩,
              fun x hx ↦ hall x (List.mem_cons_of_mem c hx)⟩
      have hRes := hChildren assn.args.toList (none, 1)
        (fun c hc ↦ Array.mem_toList_iff.mp hc)
        (fun _ _ h ↦ by cases h) (fun _ ↦ rfl) (le_refl 1)
      dsimp only at hRes
      refine ⟨?_, hRes.2.1, hRes.2.2.1, hRes.2.2.2⟩
      rw [hRes.1]
      constructor
      · rintro ⟨_, hall⟩
        exact .node hm fun c hc ↦ hall c (Array.mem_toList_iff.mpr hc)
      · intro ha
        cases ha with
        | node hm' hargs =>
          rw [hm] at hm'; cases hm'
          exact ⟨rfl, fun c hc ↦ hargs c (Array.mem_toList_iff.mp hc)⟩

/-- Completeness condition of Canonical-min's `next` heuristic (`main.tex:497, 509-516`):
under acyclic monotone IDs, `next root` returns `none` if and only if every metavariable reachable
from `root` is assigned. -/
theorem next_none_iff_allAssigned {s : CanonicalState} {root : MVar}
    (hmono : Env.StrictlyMonotoneIds s.assignments s.assignments.size root) :
    ((next root).run s).1.1 = none ↔ MVar.AllAssigned s.assignments root :=
  (nextFuel_spec (s.assignments.size + 1) hmono (by omega)).1

private theorem nextFuel_nonneg :
    ∀ (fuel : Nat) (m : MVar) (s : CanonicalState), (0 : ℚ) ≤ ((nextFuel fuel m).run s).1.2
  | 0, _, _ => show (0 : ℚ) ≤ 1 by decide
  | fuel + 1, m, s => by
    rw [nextFuel_succ_run]
    cases Env.lookup s.assignments m with
    | none => dsimp only; split <;> decide
    | some a =>
      dsimp only
      suffices ∀ (l : List MVar) (acc : Next), 0 ≤ acc.2 →
          0 ≤ ((l.foldlM (m := CanonicalM) (fun (fst, e1) child ↦ do
            let (snd, e2) ← nextFuel fuel child
            return (pickNext fst snd, e1 * e2)) acc).run s).1.2 from
        this a.args.toList (none, 1) (by decide)
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons x xs ihx =>
        intro acc hacc
        have hxPres := nextFuel_preserves_state fuel x s
        have hfx :
            (((x :: xs).foldlM (m := CanonicalM) (fun (fst, e1) child ↦ do
              let (snd, e2) ← nextFuel fuel child
              return (pickNext fst snd, e1 * e2)) acc).run s).1.2 =
            ((xs.foldlM (m := CanonicalM) (fun (fst, e1) child ↦ do
              let (snd, e2) ← nextFuel fuel child
              return (pickNext fst snd, e1 * e2))
                (pickNext acc.1 ((nextFuel fuel x).run s).1.1,
                 acc.2 * ((nextFuel fuel x).run s).1.2)).run s).1.2 := by
          simp only [List.foldlM_cons]
          change ((match (nextFuel fuel x).run s with
            | ((snd, e2), s1) =>
              (xs.foldlM (m := CanonicalM) (fun (fst, e1) child ↦ do
                let (snd, e2) ← nextFuel fuel child
                return (pickNext fst snd, e1 * e2))
                  (pickNext acc.1 snd, acc.2 * e2)).run s1).1.2) = _
          cases hr : (nextFuel fuel x).run s with
          | mk res s1 =>
            rw [hr] at hxPres; dsimp only at hxPres; subst hxPres; rfl
        rw [hfx]
        exact ihx _ (mul_nonneg hacc (nextFuel_nonneg fuel x s))

private theorem nextFuel_pred_le :
    ∀ (fuel : Nat) {s : CanonicalState} {m : MVar} {τ : SyntaxTree},
      Env.PartialMatches s.assignments m τ →
      ((nextFuel fuel m).run s).1.2 ≤ (5 : ℚ) ^ τ.size
  | 0, _, _, τ, _ => by
    change (1 : ℚ) ≤ (5 : ℚ) ^ τ.size
    exact one_le_pow₀ (by decide)
  | fuel + 1, s, m, τ, hpm => by
    rw [nextFuel_succ_run]
    cases hpm with
    | @unassigned _ τ hnone _ =>
      rw [hnone]
      dsimp only
      have hpos := τ.size_pos
      have h5 : (5 : ℚ) ≤ (5 : ℚ) ^ τ.size := by
        calc (5 : ℚ) = (5 : ℚ) ^ 1 := (pow_one 5).symm
          _ ≤ (5 : ℚ) ^ τ.size := pow_le_pow_right₀ (by decide) hpos
      split
      · exact le_trans (by decide) h5
      · exact h5
    | @assigned _ assn args hassn _ hsize hargs =>
      rw [hassn]
      have hListBound : ∀ (cs : List MVar) (ts : List SyntaxTree) (init : Next),
          0 ≤ init.2 →
          cs.length = ts.length →
          (∀ (i : Nat) (c : MVar) (t : SyntaxTree),
            cs[i]? = some c → ts[i]? = some t → Env.PartialMatches s.assignments c t) →
          ((cs.foldlM (m := CanonicalM) (fun (fst, e1) child ↦ do
            let (snd, e2) ← nextFuel fuel child
            return (pickNext fst snd, e1 * e2)) init).run s).1.2 ≤
            init.2 * (5 : ℚ) ^ (SyntaxTree.listSize ts) := by
        intro cs
        induction cs with
        | nil =>
          intro ts init _ hlen _
          cases ts with
          | nil =>
            simp only [SyntaxTree.listSize, pow_zero, mul_one]
            exact le_refl _
          | cons _ _ => simp at hlen
        | cons c rest ih =>
          intro ts init hInitPos hlen hmatch
          cases ts with
          | nil => simp at hlen
          | cons t ts' =>
            have hcPres := nextFuel_preserves_state fuel c s
            have hfold :
                (((c :: rest).foldlM (m := CanonicalM) (fun (f, e) ch ↦ do
                  let (sn, e') ← nextFuel fuel ch
                  return (pickNext f sn, e * e')) init).run s).1.2 =
                ((rest.foldlM (m := CanonicalM) (fun (f, e) ch ↦ do
                  let (sn, e') ← nextFuel fuel ch
                  return (pickNext f sn, e * e'))
                    (pickNext init.1 ((nextFuel fuel c).run s).1.1,
                     init.2 * ((nextFuel fuel c).run s).1.2)).run s).1.2 := by
              simp only [List.foldlM_cons]
              change ((match (nextFuel fuel c).run s with
                | ((snd, e2), s1) =>
                  (rest.foldlM (m := CanonicalM) (fun (f, e) ch ↦ do
                    let (sn, e') ← nextFuel fuel ch
                    return (pickNext f sn, e * e'))
                      (pickNext init.1 snd, init.2 * e2)).run s1).1.2) = _
              cases hrun : (nextFuel fuel c).run s with
              | mk res s1 =>
                rw [hrun] at hcPres
                dsimp only at hcPres
                subst hcPres
                rfl
            rw [hfold]
            have hcMatch : Env.PartialMatches s.assignments c t := hmatch 0 c t rfl rfl
            have hcBound : ((nextFuel fuel c).run s).1.2 ≤ (5 : ℚ) ^ t.size :=
              nextFuel_pred_le fuel hcMatch
            have hcNonneg : (0 : ℚ) ≤ ((nextFuel fuel c).run s).1.2 := nextFuel_nonneg fuel c s
            have hRest := ih ts'
              (pickNext init.1 ((nextFuel fuel c).run s).1.1,
               init.2 * ((nextFuel fuel c).run s).1.2)
              (mul_nonneg hInitPos hcNonneg)
              (Nat.succ.inj hlen)
              (fun i c' t' hc' ht' ↦ hmatch (i + 1) c' t' hc' ht')
            calc _ ≤ (init.2 * ((nextFuel fuel c).run s).1.2) *
                    (5 : ℚ) ^ (SyntaxTree.listSize ts') := hRest
              _ ≤ (init.2 * (5 : ℚ) ^ t.size) * (5 : ℚ) ^ (SyntaxTree.listSize ts') :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcBound hInitPos)
                  (pow_nonneg (by decide) _)
              _ = init.2 * (5 : ℚ) ^ (SyntaxTree.listSize (t :: ts')) := by
                simp only [SyntaxTree.listSize, pow_add, mul_assoc]
      have hRes := hListBound assn.args.toList args.toList (none, 1) (by decide)
        (by simpa using hsize)
        (fun i c t hc ht ↦ hargs i c t (by simpa using hc) (by simpa using ht))
      rw [one_mul] at hRes
      calc _ ≤ (5 : ℚ) ^ (SyntaxTree.listSize args.toList) := hRes
        _ ≤ (5 : ℚ) ^ (SyntaxTree.node assn.debruijn assn.index args).size := by
          simp only [SyntaxTree.size]
          exact pow_le_pow_right₀ (by decide) (Nat.le_add_left _ 1)

/-! ### Abstract Valid Selection Heuristic Interface (`main.tex:497`) -/

/-- Specification of any valid metavariable selection heuristic `select` (`main.tex:497`):
it preserves `CanonicalState`, returns `none` iff all reachable metavariables are assigned,
selects an unassigned reachable metavariable when returning `some`, and has entropy predictions
bounded by `predBound τ` along any compatible finite tree `τ`. -/
structure ValidHeuristic (select : MVar → CanonicalM Next) (predBound : SyntaxTree → ℚ) : Prop where
  /-- `select` does not modify `CanonicalState`. -/
  preserves_state : ∀ root s, ((select root).run s).2 = s
  /-- `select` returns `none` only when all metavariables reachable from `root` are assigned. -/
  none_implies_allAssigned : ∀ root s,
    Env.StrictlyMonotoneIds s.assignments s.assignments.size root →
    ((select root).run s).1.1 = none → MVar.AllAssigned s.assignments root
  /-- Whenever `select` returns `some (mvar, _)`, `mvar` is unassigned and reachable from `root`. -/
  some_spec : ∀ root s mvar isR,
    Env.StrictlyMonotoneIds s.assignments s.assignments.size root →
    ((select root).run s).1.1 = some (mvar, isR) →
    MVar.Reachable s.assignments root mvar ∧ Env.lookup s.assignments mvar = none
  /-- Predicted entropy along any partial match of `τ` is bounded by `predBound τ`. -/
  pred_le : ∀ root s τ,
    Env.PartialMatches s.assignments root τ →
    ((select root).run s).1.2 ≤ predBound τ
  /-- `predBound τ` is positive. -/
  predBound_pos : ∀ τ, (0 : ℚ) < predBound τ

/-- Canonical-min's `next` heuristic satisfies `ValidHeuristic` with prediction bound `5 ^ τ.size`
(`main.tex:497-516`). -/
theorem next_isValidHeuristic : ValidHeuristic next (fun τ ↦ (5 : ℚ) ^ τ.size) where
  preserves_state := fun root s ↦ nextFuel_preserves_state (s.assignments.size + 1) root s
  none_implies_allAssigned := fun root s hmono hnone ↦
    (next_none_iff_allAssigned hmono).mp hnone
  some_spec := fun root s mvar isR hmono hsome ↦
    (nextFuel_spec (s.assignments.size + 1) hmono (by omega)).2.2.1 mvar isR hsome
  pred_le := fun root s τ hpm ↦
    nextFuel_pred_le (s.assignments.size + 1) hpm
  predBound_pos := fun τ ↦ pow_pos (by decide) _

/-! ### Depth-First Search and Iterative Deepening (`dfs`, `iddfs`, `main.tex:403-429`) -/

/-- General monadic depth-first search with explicit recursion depth bound (`main.tex:417-428`).
When invoked with `depth := (← capacity) + 1`, `depth = 0` is provably unreachable on acyclic
metavariable states because each recursive call assigns a previously unassigned slot. -/
@[expose] def dfsAux {m : Type → Type} [Monad m] [MonadLiftT CanonicalM m]
    (select : MVar → CanonicalM Next) (root : MVar) (cb step : m Unit) :
    Nat → ℚ → Nat → m Unit
  | 0, _, _ => pure ()
  | depth + 1, entropy, pos => do
    step
    match ← (select root : CanonicalM Next) with
    | (none, _) => cb
    | (some (mvar, _), predicted) =>
      if entropy < predicted then
        pure ()
      else
        let dom ← (mvar.domain pos : CanonicalM _)
        for (assn, cs) in dom do
          (mvar.assign (some assn) : CanonicalM Unit)
          (process (·.push ·) cs : CanonicalM Unit)
          dfsAux select root cb step depth (entropy / (dom.size : ℚ)) (pos + assn.args.size)
          (process (fun arr _ ↦ arr.pop) cs : CanonicalM Unit)
        (mvar.assign none : CanonicalM Unit)

/-- Depth-first search using `capacity + 1` as depth bound (`main.tex:417-428`). -/
@[expose] def dfs {m : Type → Type} [Monad m] [MonadLiftT CanonicalM m]
    (select : MVar → CanonicalM Next) (root : MVar) (cb step : m Unit)
    (entropy : ℚ) (pos : Nat) : m Unit := do
  let cap ← (capacity : CanonicalM Nat)
  dfsAux select root cb step (cap + 1) entropy pos

/-- Iterative-deepening loop helper for `iddfsSteps`: runs `n` rounds extending capacity by `4`,
calling `dfs`, and tripling `entropy`. -/
@[expose] def iddfsStepsLoop {m : Type → Type} [Monad m] [MonadLiftT CanonicalM m]
    (select : MVar → CanonicalM Next) (root : MVar) (cb step : m Unit) (start : Nat) :
    Nat → ℚ → m Unit
  | 0, _ => pure ()
  | n + 1, entropy => do
    (extend 4 : CanonicalM Unit)
    dfs select root cb step entropy start
    iddfsStepsLoop select root cb step start n (entropy * 3)

/-- Bounded `steps` iterations of iterative deepening depth-first search (`main.tex:403-410`):
starting at `entropy := 1000`, each iteration extends capacity by `4`, runs `dfs`, and triples
`entropy`. -/
@[expose] def iddfsSteps {m : Type → Type} [Monad m] [MonadLiftT CanonicalM m]
    (select : MVar → CanonicalM Next) (root : MVar) (cb step : m Unit)
    (steps : Nat) : m Unit := do
  let start ← (capacity : CanonicalM Nat)
  iddfsStepsLoop select root cb step start steps 1000

/-- Candidate-branching loop helper for `collectDfsAux`. -/
@[expose] def collectDfsLoop
    (go : ℚ → Nat → Array Env → CanonicalM (Array Env))
    (entropy : ℚ) (pos domSize : Nat) (mvar : MVar) :
    List (Assignment × Array Constraint) → Array Env → CanonicalM (Array Env)
  | [], acc => return acc
  | (assn, cs) :: rest, acc => do
    mvar.assign (some assn)
    process (·.push ·) cs
    let acc' ← go (entropy / (domSize : ℚ)) (pos + assn.args.size) acc
    process (fun arr _ ↦ arr.pop) cs
    collectDfsLoop go entropy pos domSize mvar rest acc'

/-- Pure solution-collecting specialization of `dfsAux` (instantiating `cb` to snapshot
`state.assignments` into an accumulator array). -/
@[expose] def collectDfsAux (select : MVar → CanonicalM Next) (root : MVar) :
    Nat → ℚ → Nat → Array Env → CanonicalM (Array Env)
  | 0, _, _, sols => return sols
  | depth + 1, entropy, pos, sols => do
    match ← select root with
    | (none, _) =>
      let s ← get
      return sols.push s.assignments
    | (some (mvar, _), predicted) =>
      if entropy < predicted then
        return sols
      else
        let dom ← mvar.domain pos
        let sols' ← collectDfsLoop (collectDfsAux select root depth)
          entropy pos dom.size mvar dom.toList sols
        mvar.assign none
        return sols'

/-- Pure solution-collecting specialization of `dfs`. -/
@[expose] def collectDfs (select : MVar → CanonicalM Next) (root : MVar)
    (entropy : ℚ) (pos : Nat) : CanonicalM (Array Env) := do
  let cap ← capacity
  collectDfsAux select root (cap + 1) entropy pos #[]

/-- Iterative-deepening loop helper for `collectIddfs`. -/
@[expose] def collectIddfsLoop (select : MVar → CanonicalM Next) (root : MVar) (start : Nat) :
    Nat → ℚ → Array Env → CanonicalM (Array Env)
  | 0, _, acc => return acc
  | n + 1, entropy, acc => do
    extend 4
    let cap ← capacity
    let acc' ← collectDfsAux select root (cap + 1) entropy start acc
    collectIddfsLoop select root start n (entropy * 3) acc'

/-- Pure solution-collecting specialization of `iddfsSteps`. -/
@[expose] def collectIddfs (select : MVar → CanonicalM Next) (root : MVar)
    (steps : Nat) : CanonicalM (Array Env) := do
  let start ← capacity
  collectIddfsLoop select root start steps 1000 #[]

/-- Unfolding lemma for `collectIddfs`. -/
theorem collectIddfs_run (select : MVar → CanonicalM Next) (root : MVar)
    (steps : Nat) (s : CanonicalState) :
    (collectIddfs select root steps).run s =
      (collectIddfsLoop select root s.assignments.size steps 1000 #[]).run s := by
  simp only [collectIddfs, capacity, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure]

/-! ### Candidate Assignment Reachability and Monotonicity Invariants -/

theorem mkChildMVars_mem {m : MVar} {pos : Nat} {ht : TypeMVar} {c : MVar}
    (hc : c ∈ mkChildMVars m pos ht) :
    ∃ k < ht.inputs.size, ∃ input, ht.inputs[k]? = some input ∧
      c = MVar.mk (pos + k) (input :: m.lctx) input.preferredNames := by
  rw [Array.mem_iff_getElem?] at hc
  rcases hc with ⟨k, hk⟩
  rw [mkChildMVars_getElem?] at hk
  cases hget : ht.inputs[k]? with
  | none => rw [hget] at hk; cases hk
  | some input =>
    rw [hget] at hk
    simp only [Option.map_some, Option.some.injEq] at hk
    have hlt : k < ht.inputs.size := by
      by_contra hge
      have hnone := Array.getElem?_eq_none (Nat.le_of_not_lt hge)
      rw [hnone] at hget; cases hget
    exact ⟨k, hlt, input, hget, hk.symm⟩

/-- Assigning an unassigned reachable metavariable `mvar` to a candidate from `domainCandidates`
only adds `assn.args` (all unassigned) to the reachable set of `root`. -/
theorem reachable_assign_candidate {ρ : Env} {pos : Nat} {root mvar : MVar} {assn : Assignment}
    (hmono : Env.StrictlyMonotoneIds ρ pos root)
    (hpos : pos ≤ ρ.size)
    (hfresh : ∀ j ≥ pos, Env.lookupId ρ j = none)
    (hreach : MVar.Reachable ρ root mvar)
    (hCand : assn ∈ domainCandidates mvar pos ρ.size) :
    ∀ x, MVar.Reachable (ρ.setIfInBounds mvar.id (some assn)) root x →
      MVar.Reachable ρ root x ∨
        (x ∈ assn.args ∧ Env.lookup (ρ.setIfInBounds mvar.id (some assn)) x = none) := by
  rcases (mem_domainCandidates_iff mvar pos ρ.size assn).mp hCand with
    ⟨_, ht, _, _, _, hargsEq⟩
  have hmvarLt : mvar.id < pos := hmono.1 mvar hreach
  have hmvarLtSz : mvar.id < ρ.size := Nat.lt_of_lt_of_le hmvarLt hpos
  intro x hx
  induction hx with
  | refl => exact Or.inl .refl
  | @child y c a hy ha hc ih =>
    rcases ih with hyReach | ⟨_, hyNone⟩
    · by_cases hid : y.id = mvar.id
      · have hlook : Env.lookup (ρ.setIfInBounds mvar.id (some assn)) y = some assn := by
          rw [Env.lookup_eq_lookupId, hid]
          exact Env.lookupId_setIfInBounds_self hmvarLtSz (some assn)
        rw [hlook] at ha
        injection ha with haEq
        subst haEq
        have hcIn : c ∈ mkChildMVars mvar pos ht := hargsEq ▸ hc
        rcases mkChildMVars_mem hcIn with ⟨k, _, input, _, rfl⟩
        have hne : pos + k ≠ mvar.id := by omega
        have hNoneC : Env.lookup (ρ.setIfInBounds mvar.id (some assn))
            (MVar.mk (pos + k) (input :: mvar.lctx) input.preferredNames) = none := by
          rw [Env.lookup_eq_lookupId]
          change Env.lookupId (ρ.setIfInBounds mvar.id (some assn)) (pos + k) = none
          rw [Env.lookupId_setIfInBounds_ne hne (some assn)]
          exact hfresh (pos + k) (by omega)
        exact Or.inr ⟨hc, hNoneC⟩
      · have hlook : Env.lookup ρ y = some a := by
          have hne := Env.lookupId_setIfInBounds_ne hid (ρ := ρ) (some assn)
          rw [Env.lookup_eq_lookupId] at ha ⊢
          rw [← hne, ha]
        exact Or.inl (.child hyReach hlook hc)
    · rw [hyNone] at ha; cases ha

/-- Candidate assignment preserves strict parent-to-child ID monotonicity below
`pos + assn.args.size` and freshness of all slots at or above `pos + assn.args.size`. -/
theorem strictlyMonotoneIds_assign_candidate {ρ : Env} {pos : Nat} {root mvar : MVar}
    {assn : Assignment}
    (hmono : Env.StrictlyMonotoneIds ρ pos root)
    (hpos : pos ≤ ρ.size)
    (hfresh : ∀ j ≥ pos, Env.lookupId ρ j = none)
    (hreach : MVar.Reachable ρ root mvar)
    (hCand : assn ∈ domainCandidates mvar pos ρ.size) :
    let ρ' := ρ.setIfInBounds mvar.id (some assn)
    let pos' := pos + assn.args.size
    pos' ≤ ρ'.size ∧
    (∀ j ≥ pos', Env.lookupId ρ' j = none) ∧
    Env.StrictlyMonotoneIds ρ' pos' root := by
  rcases (mem_domainCandidates_iff mvar pos ρ.size assn).mp hCand with
    ⟨_, ht, _, _, hcap, hargsEq⟩
  have hszArgs : assn.args.size = ht.inputs.size := by rw [hargsEq, mkChildMVars_size]
  have hmvarLt : mvar.id < pos := hmono.1 mvar hreach
  have hmvarLtSz : mvar.id < ρ.size := Nat.lt_of_lt_of_le hmvarLt hpos
  have hReachChar := reachable_assign_candidate hmono hpos hfresh hreach hCand
  refine ⟨by rw [Array.size_setIfInBounds, hszArgs]; exact hcap, ?_, ?_, ?_⟩
  · intro j hj
    have hne : j ≠ mvar.id := by omega
    rw [Env.lookupId_setIfInBounds_ne hne (some assn)]
    exact hfresh j (by omega)
  · intro x hx
    rcases hReachChar x hx with hxOld | ⟨hxMem, _⟩
    · have := hmono.1 x hxOld; omega
    · rcases mkChildMVars_mem (hargsEq ▸ hxMem) with ⟨k, hk, _, _, rfl⟩
      change pos + k < pos + assn.args.size
      omega
  · intro y a c hy ha hc
    rcases hReachChar y hy with hyOld | ⟨_, hyNone⟩
    · by_cases hid : y.id = mvar.id
      · have hlook : Env.lookup (ρ.setIfInBounds mvar.id (some assn)) y = some assn := by
          rw [Env.lookup_eq_lookupId, hid]
          exact Env.lookupId_setIfInBounds_self hmvarLtSz (some assn)
        rw [hlook] at ha
        injection ha with haEq
        subst haEq
        rcases mkChildMVars_mem (hargsEq ▸ hc) with ⟨k, _, _, _, rfl⟩
        have hyLt : y.id < pos := hmono.1 y hyOld
        change y.id < pos + k
        omega
      · have hlook : Env.lookup ρ y = some a := by
          have hne := Env.lookupId_setIfInBounds_ne hid (ρ := ρ) (some assn)
          rw [Env.lookup_eq_lookupId] at ha ⊢
          rw [← hne, ha]
        exact hmono.2 y a c hyOld hlook hc
    · rw [hyNone] at ha; cases ha

/-! ### Exact State Restoration Invariant of `collectDfsAux` -/

private theorem assign_restore_of_none {s s1 : CanonicalState} {m : MVar}
    (hnone : Env.lookup s.assignments m = none)
    (hcons : s1.constraints = s.constraints)
    (hsize : s1.assignments.size = s.assignments.size)
    (hne : ∀ j, j ≠ m.id → Env.lookupId s1.assignments j = Env.lookupId s.assignments j) :
    { s1 with assignments := s1.assignments.setIfInBounds m.id none } = s := by
  cases s with
  | mk as cs =>
    cases s1 with
    | mk as1 cs1 =>
      simp only at hcons hsize hne ⊢
      subst hcons
      congr 1
      apply Array.ext'
      apply List.ext_getElem?
      intro j
      simp only [Array.getElem?_toList]
      by_cases hlt : j < as.size
      · have hlt1 : j < as1.size := hsize ▸ hlt
        by_cases hjm : j = m.id
        · subst hjm
          have hL : (as1.setIfInBounds m.id none)[m.id]? = some none := by
            simp [hlt1]
          have hR : as[m.id]? = some none := by
            cases hget : as[m.id]? with
            | none => exact absurd hlt (Nat.not_lt.mpr (Array.getElem?_eq_none_iff.mp hget))
            | some opt =>
              cases opt with
              | none => rfl
              | some a =>
                have : Env.lookup as m = some a := Env.lookup_eq_some_iff.mpr hget
                rw [hnone] at this; cases this
          rw [hL, hR]
        · have h1 := Env.lookupId_setIfInBounds_ne hjm (ρ := as1) none
          have h2 := hne j hjm
          have hEqId : Env.lookupId (as1.setIfInBounds m.id none) j = Env.lookupId as j :=
            h1.trans h2
          cases hg1 : (as1.setIfInBounds m.id none)[j]? with
          | none =>
            have : j ≥ (as1.setIfInBounds m.id none).size := Array.getElem?_eq_none_iff.mp hg1
            rw [Array.size_setIfInBounds, hsize] at this
            omega
          | some o1 =>
            cases hg2 : as[j]? with
            | none =>
              have : j ≥ as.size := Array.getElem?_eq_none_iff.mp hg2
              omega
            | some o2 =>
              rw [Env.lookupId_of_getElem? hg1, Env.lookupId_of_getElem? hg2] at hEqId
              rw [hEqId]
      · have h1 : (as1.setIfInBounds m.id none)[j]? = none := by
          apply Array.getElem?_eq_none
          rw [Array.size_setIfInBounds, hsize]; omega
        have h2 : as[j]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hlt)
        rw [h1, h2]

private theorem setIfInBounds_eq_of_agree_ne {a1 a2 : Env} {i : Nat} {v : Option Assignment}
    (hsz : a1.size = a2.size)
    (hne : ∀ j, j ≠ i → Env.lookupId a1 j = Env.lookupId a2 j) :
    a1.setIfInBounds i v = a2.setIfInBounds i v := by
  apply Array.ext'
  apply List.ext_getElem?
  intro j
  simp only [Array.getElem?_toList]
  by_cases hjlt : j < a2.size
  · have hjlt1 : j < a1.size := hsz ▸ hjlt
    by_cases hji : j = i
    · subst hji
      simp [hjlt, hjlt1]
    · have h1 := Env.lookupId_setIfInBounds_ne hji (ρ := a1) v
      have h2 := Env.lookupId_setIfInBounds_ne hji (ρ := a2) v
      have hEqId : Env.lookupId (a1.setIfInBounds i v) j = Env.lookupId (a2.setIfInBounds i v) j :=
        h1.trans ((hne j hji).trans h2.symm)
      cases hg1 : (a1.setIfInBounds i v)[j]? with
      | none =>
        have := Array.getElem?_eq_none_iff.mp hg1
        rw [Array.size_setIfInBounds, hsz] at this; omega
      | some o1 =>
        cases hg2 : (a2.setIfInBounds i v)[j]? with
        | none =>
          have := Array.getElem?_eq_none_iff.mp hg2
          rw [Array.size_setIfInBounds] at this; omega
        | some o2 =>
          rw [Env.lookupId_of_getElem? hg1, Env.lookupId_of_getElem? hg2] at hEqId
          rw [hEqId]
  · have h1 : (a1.setIfInBounds i v)[j]? = none := by
      apply Array.getElem?_eq_none
      rw [Array.size_setIfInBounds, hsz]; omega
    have h2 : (a2.setIfInBounds i v)[j]? = none := by
      apply Array.getElem?_eq_none
      rw [Array.size_setIfInBounds]; omega
    rw [h1, h2]

/-- Step equation for `collectDfsLoop` on a cons list. -/
theorem collectDfsLoop_cons_run
    (go : ℚ → Nat → Array Env → CanonicalM (Array Env))
    (entropy : ℚ) (pos domSize : Nat) (mvar : MVar)
    (assn : Assignment) (cs : Array Constraint)
    (rest : List (Assignment × Array Constraint)) (acc : Array Env) (st : CanonicalState) :
    (collectDfsLoop go entropy pos domSize mvar ((assn, cs) :: rest) acc).run st =
      let stPush : CanonicalState :=
        { assignments := st.assignments.setIfInBounds mvar.id (some assn)
          constraints := processList (·.push ·) cs.toList st.constraints }
      match (go (entropy / (domSize : ℚ)) (pos + assn.args.size) acc).run stPush with
      | (acc', sRec) =>
        (collectDfsLoop go entropy pos domSize mvar rest acc').run
          { sRec with constraints :=
              processList (fun arr _ ↦ arr.pop) cs.toList sRec.constraints } := by
  simp only [collectDfsLoop, StateT.run, bind, StateT.bind, MVar.assign, process, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure]
  cases go (entropy / (domSize : ℚ)) (pos + assn.args.size) acc
    { assignments := st.assignments.setIfInBounds mvar.id (some assn)
      constraints := processList (·.push ·) cs.toList st.constraints }
  rfl

/-- Step equation for `collectDfsAux` when `select root` returns `none`. -/
theorem collectDfsAux_succ_none_run (select : MVar → CanonicalM Next) (root : MVar)
    (depth : Nat) (entropy : ℚ) (pos : Nat) (sols : Array Env) (s s1 : CanonicalState)
    (pred : ℚ) (hsel : (select root).run s = ((none, pred), s1)) :
    (collectDfsAux select root (depth + 1) entropy pos sols).run s =
      (sols.push s1.assignments, s1) := by
  simp only [collectDfsAux, StateT.run, bind, StateT.bind] at hsel ⊢
  rw [hsel]
  rfl

/-- Step equation for `collectDfsAux` when `select root` returns `some` and `entropy < pred`. -/
theorem collectDfsAux_succ_prune_run (select : MVar → CanonicalM Next) (root : MVar)
    (depth : Nat) (entropy : ℚ) (pos : Nat) (sols : Array Env) (s s1 : CanonicalState)
    (mvar : MVar) (isR : Bool) (pred : ℚ)
    (hsel : (select root).run s = ((some (mvar, isR), pred), s1))
    (hlt : entropy < pred) :
    (collectDfsAux select root (depth + 1) entropy pos sols).run s = (sols, s1) := by
  simp only [collectDfsAux, StateT.run, bind, StateT.bind] at hsel ⊢
  rw [hsel]
  simp only [hlt, ↓reduceIte]
  rfl

/-- Step equation for `collectDfsAux` when `select root` returns `some` and `¬(entropy < pred)`. -/
theorem collectDfsAux_succ_branch_run (select : MVar → CanonicalM Next) (root : MVar)
    (depth : Nat) (entropy : ℚ) (pos : Nat) (sols : Array Env) (s s1 sDom : CanonicalState)
    (mvar : MVar) (isR : Bool) (pred : ℚ) (dom : Array (Assignment × Array Constraint))
    (hsel : (select root).run s = ((some (mvar, isR), pred), s1))
    (hge : ¬(entropy < pred))
    (hdom : (mvar.domain pos).run s1 = (dom, sDom)) :
    (collectDfsAux select root (depth + 1) entropy pos sols).run s =
      match (collectDfsLoop (collectDfsAux select root depth)
          entropy pos dom.size mvar dom.toList sols).run sDom with
      | (sols', st') =>
        (sols', { st' with assignments := st'.assignments.setIfInBounds mvar.id none }) := by
  simp only [collectDfsAux, StateT.run, bind, StateT.bind] at hsel hdom ⊢
  rw [hsel]
  simp only [hge, ↓reduceIte]
  change (match mvar.domain pos s1 with
    | (dom', sDom') =>
      match collectDfsLoop (collectDfsAux select root depth)
          entropy pos dom'.size mvar dom'.toList sols sDom' with
      | (sols', st') =>
        (sols', { st' with assignments := st'.assignments.setIfInBounds mvar.id none })) = _
  rw [hdom]
  rfl

/-- Step equation for `collectIddfsLoop` on a successor step count. -/
theorem collectIddfsLoop_succ_run (select : MVar → CanonicalM Next) (root : MVar)
    (start n : Nat) (entropy : ℚ) (acc : Array Env) (s : CanonicalState) :
    (collectIddfsLoop select root start (n + 1) entropy acc).run s =
      let sExt : CanonicalState :=
        { assignments := s.assignments ++ Array.replicate 4 none
          constraints := s.constraints ++ Array.replicate 4 #[] }
      match (collectDfsAux select root (sExt.assignments.size + 1) entropy start acc).run sExt with
      | (acc', s1) =>
        (collectIddfsLoop select root start n (entropy * 3) acc').run s1 := by
  simp only [collectIddfsLoop, StateT.run, bind, StateT.bind, extend, capacity, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure]
  cases collectDfsAux select root ((s.assignments ++ Array.replicate 4 none).size + 1) entropy start
    acc { assignments := s.assignments ++ Array.replicate 4 none
          constraints := s.constraints ++ Array.replicate 4 #[] }
  rfl

/-- `collectDfsAux` leaves `CanonicalState` completely unchanged upon return and only appends
solutions (`main.tex:417-428`). -/
theorem collectDfsAux_preserves_state {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) (root : MVar) :
    ∀ (depth : Nat) (entropy : ℚ) (pos : Nat) (sols : Array Env) (s : CanonicalState),
      pos ≤ s.assignments.size →
      (∀ j ≥ pos, Env.lookupId s.assignments j = none) →
      Env.StrictlyMonotoneIds s.assignments pos root →
      let (sols', s') := (collectDfsAux select root depth entropy pos sols).run s
      s' = s ∧ ∃ extra, sols' = sols ++ extra
  | 0, _, _, sols, s, _, _, _ => ⟨rfl, #[], by simp⟩
  | depth + 1, entropy, pos, sols, s, hpos, hfresh, hmono => by
    have hmonoSz : Env.StrictlyMonotoneIds s.assignments s.assignments.size root :=
      hmono.mono hpos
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
        exact ⟨rfl, #[s.assignments], Array.push_eq_append⟩
      | some p =>
        rcases p with ⟨mvar, isR⟩
        have ⟨hreach, hnone⟩ := hSel.some_spec root s mvar isR hmonoSz (by rw [hselRun])
        by_cases hlt : entropy < predicted
        · rw [collectDfsAux_succ_prune_run select root depth entropy pos sols s s mvar isR
            predicted hselRun hlt]
          exact ⟨rfl, #[], by simp⟩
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
                (∀ j, j ≠ mvar.id → Env.lookupId st.assignments j = Env.lookupId s.assignments j) →
                let (acc', st') :=
                  (collectDfsLoop (collectDfsAux select root depth)
                    entropy pos dom.size mvar l acc).run st
                st'.constraints = s.constraints ∧
                st'.assignments.size = s.assignments.size ∧
                (∀ j, j ≠ mvar.id → Env.lookupId st'.assignments j = Env.lookupId s.assignments j) ∧
                ∃ extra, acc' = acc ++ extra := by
              intro l
              induction l with
              | nil =>
                intro acc st _ hc hsz hne
                exact ⟨hc, hsz, hne, #[], by simp⟩
              | cons pair rest ih =>
                rcases pair with ⟨assn, cs⟩
                intro acc st hlMem hstCons hstSz hstNe
                let stPush : CanonicalState :=
                  { assignments := st.assignments.setIfInBounds mvar.id (some assn)
                    constraints := processList (·.push ·) cs.toList st.constraints }
                have hAssignEq :
                    stPush.assignments = s.assignments.setIfInBounds mvar.id (some assn) :=
                  setIfInBounds_eq_of_agree_ne hstSz hstNe
                have hCand : assn ∈ domainCandidates mvar pos s.assignments.size :=
                  ((hDomMem assn cs).mp (hlMem (assn, cs) List.mem_cons_self)).1
                have hStepInv :=
                  strictlyMonotoneIds_assign_candidate hmono hpos hfresh hreach hCand
                dsimp only at hStepInv
                rw [← hAssignEq] at hStepInv
                have hRec := collectDfsAux_preserves_state hSel root depth
                  (entropy / (dom.size : ℚ)) (pos + assn.args.size) acc stPush
                  hStepInv.1 hStepInv.2.1 hStepInv.2.2
                cases hRecRun : (collectDfsAux select root depth (entropy / (dom.size : ℚ))
                    (pos + assn.args.size) acc).run stPush with
                | mk acc1 st1 =>
                  rw [hRecRun] at hRec
                  dsimp only at hRec
                  rcases hRec with ⟨hst1Eq, extra1, hacc1Eq⟩
                  rcases hst1Eq with rfl
                  let stPop : CanonicalState :=
                    { stPush with
                      constraints :=
                        processList (fun arr _ ↦ arr.pop) cs.toList stPush.constraints }
                  have hPopCons : stPop.constraints = s.constraints := by
                    simp only [stPop, stPush, processList_push_pop]
                    exact hstCons
                  have hPopSz : stPop.assignments.size = s.assignments.size := by
                    simp only [stPop, stPush, Array.size_setIfInBounds]
                    exact hstSz
                  have hPopNe : ∀ j, j ≠ mvar.id →
                      Env.lookupId stPop.assignments j = Env.lookupId s.assignments j := by
                    intro j hj
                    simp only [stPop, stPush]
                    exact (Env.lookupId_setIfInBounds_ne hj (some assn)).trans (hstNe j hj)
                  rw [collectDfsLoop_cons_run]
                  dsimp only
                  rw [show { assignments := st.assignments.setIfInBounds mvar.id (some assn)
                             constraints := processList (·.push ·) cs.toList st.constraints } =
                      stPush from rfl, hRecRun]
                  have hTail := ih acc1 stPop
                    (fun x hx ↦ hlMem x (List.mem_cons_of_mem _ hx)) hPopCons hPopSz hPopNe
                  change let (acc', st') :=
                      (collectDfsLoop (collectDfsAux select root depth)
                        entropy pos dom.size mvar rest acc1).run stPop
                    st'.constraints = s.constraints ∧
                    st'.assignments.size = s.assignments.size ∧
                    (∀ j, j ≠ mvar.id →
                      Env.lookupId st'.assignments j = Env.lookupId s.assignments j) ∧
                    ∃ extra, acc' = acc ++ extra
                  cases hTailRun : (collectDfsLoop (collectDfsAux select root depth)
                      entropy pos dom.size mvar rest acc1).run stPop with
                  | mk acc2 st2 =>
                    rw [hTailRun] at hTail
                    dsimp only at hTail
                    rcases hTail with ⟨hc2, hsz2, hne2, extra2, hacc2Eq⟩
                    refine ⟨hc2, hsz2, hne2, extra1 ++ extra2, ?_⟩
                    rw [hacc2Eq, hacc1Eq, Array.append_assoc]
            have hLoopRes := hLoop dom.toList sols sDom
              (fun x hx ↦ Array.mem_toList_iff.mp hx) hDomCons hDomSz hDomNe
            rw [collectDfsAux_succ_branch_run select root depth entropy pos sols s s sDom mvar
              isR predicted dom hselRun hlt hdomRun]
            cases hLR : (collectDfsLoop (collectDfsAux select root depth)
                entropy pos dom.size mvar dom.toList sols).run sDom with
            | mk sols' st' =>
              rw [hLR] at hLoopRes
              dsimp only at hLoopRes ⊢
              rcases hLoopRes with ⟨hc', hsz', hne', extra, hsols'⟩
              exact ⟨assign_restore_of_none hnone hc' hsz' hne', extra, hsols'⟩

end Papers.arxiv_2603_01463

end
