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

public import Mathlib.Control.Monad.Cont
public import Papers.arxiv_2603_01463.Syntax

/-!
# Canonical-min Monadic Framework and Constraint Suspension

Formalizes the monadic constraint-suspension framework from Section 4 (`\label{Monads}`,
`main.tex:324-397`) of Chase Norman and Jeremy Avigad, *Implementing Dependent Type Theory
Inhabitation and Unification* (`arXiv:2603.01463`), reusing Mathlib's `ContT`
(`Mathlib.Control.Monad.Cont`).

## Main definitions

- `Papers.arxiv_2603_01463.ConstraintM`: read-only assignment-array monad with `Option` failure
  (`main.tex:332`).
- `Papers.arxiv_2603_01463.Constraint`: suspended continuation, stuck metavariable, and rigidity
  predicate (`main.tex:339-345`).
- `Papers.arxiv_2603_01463.JudgmentM`, `Papers.arxiv_2603_01463.Judgment`: stateful fresh-ID
  counter and constraint accumulator over `ConstraintM` (`main.tex:348-349`).
- `Papers.arxiv_2603_01463.SearchM`: continuation monad transformer `ContT Unit JudgmentM`
  (`main.tex:368`).
- `Papers.arxiv_2603_01463.fresh`, `Papers.arxiv_2603_01463.constraint`,
  `Papers.arxiv_2603_01463.judgment`, `Papers.arxiv_2603_01463.MVar.assignment`: core monadic
  operations (`main.tex:353-395`).
- `Papers.arxiv_2603_01463.Constraint.Satisfied`,
  `Papers.arxiv_2603_01463.Constraint.ValidUnder`,
  `Papers.arxiv_2603_01463.Constraint.Localized`: inductive specifications of constraint
  discharge, monotonic resumability, and stuck-metavariable locality.

## Main results

- `Papers.arxiv_2603_01463.fresh_run`: exact state transition of `fresh`.
- `Papers.arxiv_2603_01463.judgment_seq_independent`: loop-iteration independence (`main.tex:396`)
  showing sequential judgments accumulate constraints independently even when earlier iterations
  suspend.
- `Papers.arxiv_2603_01463.mvar_assignment_some` / `mvar_assignment_none`: exact continuation
  dispatch vs. constraint sequestration behavior of `MVar.assignment`.
-/

public section

namespace Papers.arxiv_2603_01463

/-- Computation reading the assignment array and returning a value or failing (`main.tex:332`). -/
public abbrev ConstraintM := ReaderT Env Option

/-- A postponed typing or unification constraint stuck on an unassigned metavariable
(`main.tex:339-345`). Uses the unrolled `Env → Option (Array Constraint)` type noted in
footnote 3 (`main.tex:345`) for strict positivity. -/
structure Constraint where
  /-- Continuation resuming the suspended check once `stuck` is assigned. -/
  continuation : Env → Option (Array Constraint)
  /-- Unassigned metavariable that caused the check to suspend. -/
  stuck : MVar
  /-- Rigidity heuristic predicate (`ConstraintM Bool`) for metavariable selection. -/
  rigid : ConstraintM Bool

/-- Judgment monad tracking the next fresh variable block identifier and accumulated constraints
(`main.tex:348`). -/
public abbrev JudgmentM := StateT (Nat × Array Constraint) ConstraintM

/-- A judgment computation returning `Unit` (`main.tex:349`). -/
public abbrev Judgment := JudgmentM Unit

/-- Continuation monad over `JudgmentM` with fixed answer type `Unit` (`main.tex:368`), reusing
Mathlib's `ContT`. -/
public abbrev SearchM := ContT Unit JudgmentM

/-- Lift a `JudgmentM` action into `SearchM`. -/
@[expose] def liftJudgment {α : Type} (act : JudgmentM α) : SearchM α :=
  ContT.mk fun k ↦ act >>= k

/-- Failure in `JudgmentM`. -/
@[expose] def failJudgment {α : Type} : JudgmentM α :=
  fun _ _ ↦ none

theorem failJudgment_run {α : Type} (st : Nat × Array Constraint) (ρ : Env) :
    (failJudgment (α := α)) st ρ = none := rfl

/-- Failure in `SearchM`. -/
@[expose] def failSearch {α : Type} : SearchM α :=
  ContT.mk fun _ _ _ ↦ none

/-- Allocate a fresh block of variables with optional input types extracted from `ty`
(`main.tex:353-355`). -/
@[expose] def fresh (ty : Option Typ := none) : JudgmentM Block :=
  modifyGet fun (n, l) ↦
    (.vars n (ty >>= (·.inputs (.vars n none))), n.succ, l)

/-- Convert a `SearchM` computation into a `ConstraintM` computation returning the accumulated
constraints starting from fresh counter `start` (`main.tex:388-390`). -/
@[expose] def constraint {α : Type} (t : SearchM α) (start : Nat) :
    ConstraintM (Array Constraint) := fun ρ ↦
  (t.run (fun _ s _ ↦ some ((), s)) (start, #[]) ρ).map (·.2.2)

/-- Convert a `SearchM Unit` computation into a `Judgment` using the trivial continuation `pure`
(`main.tex:394`). -/
@[expose] def judgment (j : SearchM Unit) : Judgment :=
  j.run fun _ s _ ↦ some ((), s)

/-- Access the assignment of metavariable `m` in `SearchM`: invoke the continuation immediately if
assigned, or sequester the continuation as a `Constraint` stuck on `m` (`main.tex:376-382`). -/
@[expose] def MVar.assignment (m : MVar) (rigid : ConstraintM Bool) : SearchM Assignment :=
  ContT.mk fun k (n, l) ρ ↦
    match Env.lookup ρ m with
    | some assn => k assn (n, l) ρ
    | none =>
      let c : Constraint := {
        continuation := fun ρ' ↦
          match Env.lookup ρ' m with
          | some assn => (k assn (n, #[]) ρ').map (·.2.2)
          | none => none
        stuck := m
        rigid := rigid
      }
      some ((), n, l.push c)

/-! ### Exact Operational Laws of Monadic Primitives -/

theorem fresh_run (ty : Option Typ) (n : Nat) (l : Array Constraint) (ρ : Env) :
    (fresh ty).run (n, l) ρ =
      some (.vars n (ty >>= (·.inputs (.vars n none))), n.succ, l) := rfl

theorem liftJudgment_run {α : Type} (act : JudgmentM α) (k : α → Judgment)
    (s : Nat × Array Constraint) (ρ : Env) :
    (liftJudgment act).run k s ρ = (act s ρ >>= fun (a, s') ↦ k a s' ρ) := rfl

theorem failSearch_run {α : Type} (k : α → Judgment) (s : Nat × Array Constraint) (ρ : Env) :
    (failSearch : SearchM α).run k s ρ = none := rfl

theorem judgment_run (j : SearchM Unit) (s : Nat × Array Constraint) (ρ : Env) :
    (judgment j) s ρ = j.run (fun _ s' _ ↦ some ((), s')) s ρ := rfl

theorem constraint_run {α : Type} (t : SearchM α) (start : Nat) (ρ : Env) :
    (constraint t start).run ρ =
      (t.run (fun _ s _ ↦ some ((), s)) (start, #[]) ρ).map (·.2.2) := rfl

theorem mvar_assignment_some {m : MVar} {rigid : ConstraintM Bool} {k : Assignment → Judgment}
    {n : Nat} {l : Array Constraint} {ρ : Env} {assn : Assignment}
    (h : Env.lookup ρ m = some assn) :
    (MVar.assignment m rigid).run k (n, l) ρ = k assn (n, l) ρ := by
  simp only [MVar.assignment, ContT.run_mk, h]

theorem mvar_assignment_none {m : MVar} {rigid : ConstraintM Bool} {k : Assignment → Judgment}
    {n : Nat} {l : Array Constraint} {ρ : Env} (h : Env.lookup ρ m = none) :
    (MVar.assignment m rigid).run k (n, l) ρ =
      some ((), n, l.push {
        continuation := fun ρ' ↦
          match Env.lookup ρ' m with
          | some assn => (k assn (n, #[]) ρ').map (·.2.2)
          | none => none
        stuck := m
        rigid := rigid
      }) := by
  simp only [MVar.assignment, ContT.run_mk, h]

/-- Loop-iteration independence (`main.tex:396`): sequencing two `Judgment`s executes the second
iteration even when the first suspends on an unassigned metavariable, accumulating constraints from
both iterations (and failing whenever either iteration fails). -/
theorem judgment_seq_independent {j₁ j₂ : Judgment} {n n₁ n₂ : Nat}
    {l cs₁ cs₂ : Array Constraint} {ρ : Env}
    (h1 : j₁ (n, l) ρ = some ((), n₁, l ++ cs₁))
    (h2 : j₂ (n₁, l ++ cs₁) ρ = some ((), n₂, (l ++ cs₁) ++ cs₂)) :
    (j₁ *> j₂) (n, l) ρ = some ((), n₂, l ++ (cs₁ ++ cs₂)) := by
  change (j₁ (n, l) ρ >>= fun (_, s) ↦ j₂ s ρ) = _
  rw [h1]
  change j₂ (n₁, l ++ cs₁) ρ = _
  rw [h2, Array.append_assoc]

/-- Failure propagation across independent sequential judgments (`main.tex:396`): even if the first
judgment suspends with constraints, a failure in the second judgment immediately causes the
combined judgment to fail. -/
theorem judgment_seq_fail_right {j₁ j₂ : Judgment} {n n₁ : Nat}
    {l l₁ : Array Constraint} {ρ : Env}
    (h1 : j₁ (n, l) ρ = some ((), n₁, l₁))
    (h2 : j₂ (n₁, l₁) ρ = none) :
    (j₁ *> j₂) (n, l) ρ = none := by
  change (j₁ (n, l) ρ >>= fun (_, s) ↦ j₂ s ρ) = none
  rw [h1]
  exact h2

/-! ### Inductive Semantics of Constraint Discharge, Monotonicity, and Locality -/

/-- A constraint `c` is discharged under environment `ρ` if running `c.continuation ρ` succeeds
with sub-constraints `cs` and every sub-constraint in `cs` is inductively discharged under `ρ`
(`main.tex:610`). -/
inductive Constraint.Satisfied (ρ : Env) : Constraint → Prop
  | step {c : Constraint} {ρ₁ : Env} {cs : Array Constraint}
      (hext : Env.Extends ρ₁ ρ)
      (hrun : c.continuation ρ₁ = some cs)
      (hsub : ∀ c' ∈ cs, Constraint.Satisfied ρ c') :
      Constraint.Satisfied ρ c

/-- A constraint `c` is *monotonically valid* under target extension `ρ_ext` if, under every
intermediate partial environment `ρ` extending to `ρ_ext` in which `c.stuck` has been assigned,
`c.continuation ρ` succeeds and yields constraints that are stuck on currently unassigned
metavariables and are themselves monotonically valid under `ρ_ext`. -/
inductive Constraint.ValidUnder (ρ_ext : Env) : Constraint → Prop
  | mk {c : Constraint}
      (hrun : ∀ ρ : Env, Env.Extends ρ ρ_ext → (Env.lookup ρ c.stuck).isSome →
        ∃ cs, c.continuation ρ = some cs ∧ ∀ c' ∈ cs, Env.lookup ρ c'.stuck = none)
      (hsub : ∀ (ρ : Env) (cs : Array Constraint),
        Env.Extends ρ ρ_ext → (Env.lookup ρ c.stuck).isSome →
        c.continuation ρ = some cs →
        ∀ c' ∈ cs, Constraint.ValidUnder ρ_ext c') :
      Constraint.ValidUnder ρ_ext c

/-- A constraint `c` is *localized* to `root` above base environment `ρ₀` if, whenever resumed
under any extension `ρ` of `ρ₀` in which `c.stuck` is assigned, every emitted sub-constraint `c'`
is stuck on an unassigned metavariable reachable from `root` in `ρ` and is itself localized above
`ρ`. -/
inductive Constraint.Localized (root : MVar) : Env → Constraint → Prop
  | mk {ρ₀ : Env} {c : Constraint}
      (hstuck : ∀ (ρ : Env) (cs : Array Constraint),
        Env.Extends ρ₀ ρ →
        (Env.lookup ρ c.stuck).isSome →
        c.continuation ρ = some cs →
        ∀ c' ∈ cs, Env.lookup ρ c'.stuck = none ∧ MVar.Reachable ρ root c'.stuck)
      (hsub : ∀ (ρ : Env) (cs : Array Constraint),
        Env.Extends ρ₀ ρ →
        (Env.lookup ρ c.stuck).isSome →
        c.continuation ρ = some cs →
        ∀ c' ∈ cs, Constraint.Localized root ρ c') :
      Constraint.Localized root ρ₀ c

theorem Constraint.ValidUnder.run_of_extends {ρ ρ_ext : Env} {c : Constraint}
    (hv : Constraint.ValidUnder ρ_ext c) (hext : Env.Extends ρ ρ_ext)
    (hsome : (Env.lookup ρ c.stuck).isSome) :
    ∃ cs, c.continuation ρ = some cs ∧
      ∀ c' ∈ cs, Env.lookup ρ c'.stuck = none ∧ Constraint.ValidUnder ρ_ext c' := by
  cases hv with
  | mk hrun hsub =>
    rcases hrun ρ hext hsome with ⟨cs, hcs, hnone⟩
    exact ⟨cs, hcs, fun c' hc' ↦ ⟨hnone c' hc', hsub ρ cs hext hsome hcs c' hc'⟩⟩

theorem Constraint.Localized.mono {root : MVar} {ρ₀ ρ₁ : Env} {c : Constraint}
    (hext : Env.Extends ρ₀ ρ₁) (hloc : Constraint.Localized root ρ₀ c) :
    Constraint.Localized root ρ₁ c := by
  cases hloc with
  | mk hstuck hsub =>
    exact .mk
      (fun ρ cs h1ρ hsome hrun c' hc' ↦ hstuck ρ cs (hext.trans h1ρ) hsome hrun c' hc')
      (fun ρ cs h1ρ hsome hrun c' hc' ↦ hsub ρ cs (hext.trans h1ρ) hsome hrun c' hc')

theorem Constraint.Localized.step {root : MVar} {ρ₀ ρ : Env} {c : Constraint}
    {cs : Array Constraint} (hloc : Constraint.Localized root ρ₀ c)
    (hext : Env.Extends ρ₀ ρ) (hsome : (Env.lookup ρ c.stuck).isSome)
    (hrun : c.continuation ρ = some cs) :
    ∀ c' ∈ cs, Env.lookup ρ c'.stuck = none ∧ MVar.Reachable ρ root c'.stuck ∧
      Constraint.Localized root ρ c' := by
  cases hloc with
  | mk hstuck hsub =>
    intro c' hc'
    have ⟨h1, h2⟩ := hstuck ρ cs hext hsome hrun c' hc'
    exact ⟨h1, h2, hsub ρ cs hext hsome hrun c' hc'⟩

theorem Constraint.ValidUnder.satisfied_of_complete {ρ₀ ρ_ext : Env} {root : MVar} {c : Constraint}
    (hv : Constraint.ValidUnder ρ_ext c) (hloc : Constraint.Localized root ρ₀ c)
    (hext : Env.Extends ρ₀ ρ_ext)
    (hall : MVar.AllAssigned ρ_ext root) (hreach : MVar.Reachable ρ_ext root c.stuck) :
    Constraint.Satisfied ρ_ext c := by
  have hsome : (Env.lookup ρ_ext c.stuck).isSome :=
    (MVar.AllAssigned.of_reachable hall hreach).isSome
  rcases hv.run_of_extends (Env.Extends.refl ρ_ext) hsome with ⟨cs, hrun, _⟩
  refine .step (Env.Extends.refl ρ_ext) hrun fun c' hc' ↦ ?_
  have ⟨hnone', hreach', _⟩ := hloc.step hext hsome hrun c' hc'
  have hsome' := (MVar.AllAssigned.of_reachable hall hreach').isSome
  rw [hnone'] at hsome'
  cases hsome'

/-! ### Batch Execution of Stuck Constraints (`flatMapM continuation`, `main.tex:490`) -/

/-- Execute a list of stuck constraints sequentially under `ρ`, accumulating emitted constraints
and failing if any constraint returns `none`. -/
@[expose] def runConstraintsList (l : List Constraint) (acc : Array Constraint) :
    ConstraintM (Array Constraint) := fun ρ ↦
  match l with
  | [] => some acc
  | c :: cs =>
    match c.continuation ρ with
    | none => none
    | some out => runConstraintsList cs (acc ++ out) ρ

/-- Execute an array of stuck constraints sequentially under `ρ` (`main.tex:490`). -/
@[expose] def runConstraints (cs : Array Constraint) : ConstraintM (Array Constraint) :=
  runConstraintsList cs.toList #[]

private theorem runConstraintsList_mem_acc {ρ : Env} :
    ∀ {l : List Constraint} {acc res : Array Constraint},
      runConstraintsList l acc ρ = some res →
      ∀ c' ∈ acc, c' ∈ res
  | [], _, _, h, c', hc' => by
    simp only [runConstraintsList, Option.some.injEq] at h
    exact h ▸ hc'
  | c :: cs, acc, res, h, c', hc' => by
    simp only [runConstraintsList] at h
    cases hc : c.continuation ρ with
    | none => simp [hc] at h
    | some out =>
      simp only [hc] at h
      exact runConstraintsList_mem_acc h c' (Array.mem_append.mpr (Or.inl hc'))

private theorem runConstraintsList_sound {ρ : Env} :
    ∀ {l : List Constraint} {acc res : Array Constraint},
      runConstraintsList l acc ρ = some res →
      (∀ c ∈ l, ∃ out, c.continuation ρ = some out ∧ ∀ c' ∈ out, c' ∈ res) ∧
      (∀ c' ∈ res, c' ∈ acc ∨ ∃ c ∈ l, ∃ out, c.continuation ρ = some out ∧ c' ∈ out)
  | [], acc, res, h => by
    simp only [runConstraintsList, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hc ↦ (by cases hc), fun c' hc' ↦ Or.inl hc'⟩
  | c :: cs, acc, res, h => by
    simp only [runConstraintsList] at h
    cases hc : c.continuation ρ with
    | none => simp [hc] at h
    | some out =>
      simp only [hc] at h
      have ⟨h1, h2⟩ := runConstraintsList_sound h
      constructor
      · intro c₀ hc₀
        rcases List.mem_cons.mp hc₀ with rfl | hmem
        · exact ⟨out, hc, fun c' hc' ↦
            runConstraintsList_mem_acc h c' (Array.mem_append.mpr (Or.inr hc'))⟩
        · exact h1 c₀ hmem
      · intro c' hc'
        rcases h2 c' hc' with hacc | ⟨c₀, hc₀, out₀, hrun₀, hmem₀⟩
        · rcases Array.mem_append.mp hacc with hleft | hright
          · exact Or.inl hleft
          · exact Or.inr ⟨c, List.mem_cons_self, out, hc, hright⟩
        · exact Or.inr ⟨c₀, List.mem_cons_of_mem c hc₀, out₀, hrun₀, hmem₀⟩

private theorem runConstraintsList_complete {ρ : Env} :
    ∀ (l : List Constraint) (acc : Array Constraint),
      (∀ c ∈ l, ∃ out, c.continuation ρ = some out) →
      ∃ res, runConstraintsList l acc ρ = some res
  | [], acc, _ => ⟨acc, rfl⟩
  | c :: cs, acc, hall => by
    rcases hall c List.mem_cons_self with ⟨out, hout⟩
    rcases runConstraintsList_complete cs (acc ++ out)
      (fun c' hc' ↦ hall c' (List.mem_cons_of_mem c hc')) with ⟨res, hres⟩
    refine ⟨res, ?_⟩
    simp only [runConstraintsList, hout]
    exact hres

theorem runConstraints_sound {cs res : Array Constraint} {ρ : Env}
    (h : runConstraints cs ρ = some res) :
    (∀ c ∈ cs, ∃ out, c.continuation ρ = some out ∧ ∀ c' ∈ out, c' ∈ res) ∧
    (∀ c' ∈ res, ∃ c ∈ cs, ∃ out, c.continuation ρ = some out ∧ c' ∈ out) := by
  have ⟨h1, h2⟩ := runConstraintsList_sound h
  refine ⟨fun c hc ↦ h1 c (Array.mem_toList_iff.mpr hc), fun c' hc' ↦ ?_⟩
  rcases h2 c' hc' with hemp | ⟨c, hc, out, hrun, hmem⟩
  · have : False := by simp at hemp
    exact this.elim
  · exact ⟨c, Array.mem_toList_iff.mp hc, out, hrun, hmem⟩

theorem runConstraints_complete {cs : Array Constraint} {ρ : Env}
    (hall : ∀ c ∈ cs, ∃ out, c.continuation ρ = some out) :
    ∃ res, runConstraints cs ρ = some res :=
  runConstraintsList_complete cs.toList #[]
    (fun c hc ↦ hall c (Array.mem_toList_iff.mp hc))

end Papers.arxiv_2603_01463

end
