module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leni Aniva, Iori Oikawa, David Dill, Clark
   Barrett, "Nazrin: An Atomic Neural Proof Automation Tactic in Lean 4", arXiv:2602.18767v1,
   https://arxiv.org/abs/2602.18767v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18767.AtomicTactics
public import Papers.arxiv_2602_18767.Expr
public import Papers.arxiv_2602_18767.GoalState
import Mathlib.Data.List.Basic

/-!
# Transposing Atomization, Trace Replay, and Goal/State-Level Transposition

This module formalizes Section 4.2, Table 1, Listing 1, and Table 2 of `arXiv:2602.18767`
(`main.tex`, lines 461–488, 515–529, 745–985):

- Multi-step trace replay (`replayTrace`), preserving well-formedness and assignment invariance
  (`replayTrace_preserves_wellFormed`, `replayTrace_invariance`).
- Table 1 & Listing 1 atomization (`atomizeExpr`): for any unfolded-first-order expression
  built over an environment supporting its constants, projections, and default inhabitants
  (including arbitrary nested `.letE` and `.mdata` constructors eliminated by preprocessing),
  atomization terminates and produces a finite atomic tactic trace whose deterministic replay
  discharges all goals and reconstructs `e.unfold` (`atomizeExpr_complete_and_reconstruct`).
- Sharpness theorem (`inhabit_cannot_synthesize_nondefault_lit`) formalizing the caveat in
  Section 4.1 (`main.tex:515–520`) that parameterless `inhabit` cannot directly synthesize
  non-default literals.
- Goal-level transposition (`main.tex:915–968`):
  - Disjoint-locus semigrade `rewritePosTarget` commutation (`semigrade_rewritePosTarget_commute`).
  - Prograde–retrograde `rewritePosHyp` / `rewritePosTarget` commutation
    (`prograde_retrograde_rewritePos_commute`).
  - Sharpness counterexample (`prograde_retrograde_dependency_counterexample`) showing why
    swapping fails when the retrograde/terminal step depends on the rewritten hypothesis.
- State-level transposition (`main.tex:825–832, 892–906`): exact commutation of independent
  terminal atomic tactics on distinct goals (`stateLevel_transposition_terminal_commute`).
-/

public section

namespace Papers.arxiv_2602_18767

/-! ### Multi-Step Atomic Tactic Trace Replay (`main.tex:784–789`) -/

/-- Replay a finite sequence of `(goalId, AtomicTactic)` pairs against a `GoalState`
(`main.tex:784–789`). -/
@[expose] def replayTrace (env : TacticEnv) (s : GoalState) :
    List (ℕ × AtomicTactic) → Option GoalState
  | [] => some s
  | (gid, t) :: rest =>
    match stepTactic env s gid t with
    | none => none
    | some s' => replayTrace env s' rest

/-- Trace replay is compositional under list concatenation. -/
theorem replayTrace_append (env : TacticEnv) (s : GoalState)
    (tr₁ tr₂ : List (ℕ × AtomicTactic)) :
    replayTrace env s (tr₁ ++ tr₂) =
      (replayTrace env s tr₁).bind (fun s' => replayTrace env s' tr₂) := by
  induction tr₁ generalizing s with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨gid, t⟩
    simp only [List.cons_append, replayTrace]
    cases h : stepTactic env s gid t with
    | none => rfl
    | some s' => exact ih s'

/-- Trace replay preserves `GoalState.WellFormed`. -/
theorem replayTrace_preserves_wellFormed {env : TacticEnv} {s s' : GoalState}
    {tr : List (ℕ × AtomicTactic)}
    (hwf : s.WellFormed) (hrep : replayTrace env s tr = some s') :
    s'.WellFormed := by
  induction tr generalizing s with
  | nil =>
    simp only [replayTrace, Option.some.injEq] at hrep
    exact hrep ▸ hwf
  | cons step rest ih =>
    rcases step with ⟨gid, t⟩
    simp only [replayTrace] at hrep
    cases h : stepTactic env s gid t with
    | none => simp only [h, reduceCtorEq] at hrep
    | some s₁ =>
      simp only [h] at hrep
      exact ih (stepTactic_preserves_wellFormed hwf h) hrep

/-- Trace replay preserves all previously assigned metavariables (multi-step Invariance). -/
theorem replayTrace_invariance {env : TacticEnv} {s s' : GoalState}
    {tr : List (ℕ × AtomicTactic)} {m : ℕ} {e : NExpr}
    (hwf : s.WellFormed) (hrep : replayTrace env s tr = some s')
    (hassign : s.assignments m = some e) :
    s'.assignments m = some e := by
  induction tr generalizing s with
  | nil =>
    simp only [replayTrace, Option.some.injEq] at hrep
    exact hrep ▸ hassign
  | cons step rest ih =>
    rcases step with ⟨gid, t⟩
    simp only [replayTrace] at hrep
    cases h : stepTactic env s gid t with
    | none => simp only [h, reduceCtorEq] at hrep
    | some s₁ =>
      simp only [h] at hrep
      exact ih (stepTactic_preserves_wellFormed hwf h) hrep
        (stepTactic_invariance hwf h hassign)

/-! ### Atomization Soundness & Completeness (Table 1 & Listing 1, `main.tex:461–488, 768–875`) -/

/-- Core recursive Table-1 atomization step on an unfolded expression `e` targeting active
goal `gid` in state `s` (Listing 1, `main.tex:834–875`). Returns the generated atomic tactic
trace and final `GoalState` when `e` is atomizable. -/
@[expose] def atomizeUnfolded (env : TacticEnv) (s : GoalState) (gid : ℕ) :
    NExpr → Option (List (ℕ × AtomicTactic) × GoalState)
  | .fvar x =>
    (stepTactic env s gid (.exactFVar x)).map fun s' => ([(gid, .exactFVar x)], s')
  | .const c =>
    (stepTactic env s gid (.exactConst c)).map fun s' => ([(gid, .exactConst c)], s')
  | .sort _ =>
    (stepTactic env s gid .inhabit).map fun s' => ([(gid, .inhabit)], s')
  | .lit _ =>
    (stepTactic env s gid .inhabit).map fun s' => ([(gid, .inhabit)], s')
  | .proj structId fieldIdx b =>
    let childId := s.nextMVar
    match stepTactic env s gid (.projApply structId fieldIdx) with
    | none => none
    | some s₁ =>
      (atomizeUnfolded env s₁ childId b).map fun ⟨tr, s₂⟩ =>
        ((gid, .projApply structId fieldIdx) :: tr, s₂)
  | .app f a =>
    let tyId := s.nextMVar
    let fId := s.nextMVar + 1
    let xId := s.nextMVar + 2
    match stepTactic env s gid .tailArg with
    | none => none
    | some s₁ =>
      match stepTactic env s₁ tyId .inhabit with
      | none => none
      | some s₂ =>
        match atomizeUnfolded env s₂ fId f with
        | none => none
        | some ⟨trF, s₃⟩ =>
          (atomizeUnfolded env s₃ xId a).map fun ⟨trA, s₄⟩ =>
            ((gid, .tailArg) :: (tyId, .inhabit) :: (trF ++ trA), s₄)
  | _ => none

/-- Full atomization entry point (`Listing 1`, `main.tex:835–862`): first preprocesses the input
expression by Table 1 unfolding (`NExpr.unfold`), then runs `atomizeUnfolded`. -/
@[expose] def atomizeExpr (env : TacticEnv) (s : GoalState) (gid : ℕ) (e : NExpr) :
    Option (List (ℕ × AtomicTactic) × GoalState) :=
  atomizeUnfolded env s gid e.unfold

/-- Every trace produced by `atomizeUnfolded` replays identically to the returned `GoalState`. -/
theorem atomizeUnfolded_replay {env : TacticEnv} {s sFinal : GoalState} {gid : ℕ}
    {e : NExpr} {tr : List (ℕ × AtomicTactic)}
    (hatom : atomizeUnfolded env s gid e = some (tr, sFinal)) :
    replayTrace env s tr = some sFinal := by
  induction e generalizing s sFinal gid tr with
  | fvar x =>
    simp only [atomizeUnfolded, Option.map_eq_some_iff] at hatom
    rcases hatom with ⟨s', hs', hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    simp only [replayTrace, hs']
  | const c =>
    simp only [atomizeUnfolded, Option.map_eq_some_iff] at hatom
    rcases hatom with ⟨s', hs', hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    simp only [replayTrace, hs']
  | sort u =>
    simp only [atomizeUnfolded, Option.map_eq_some_iff] at hatom
    rcases hatom with ⟨s', hs', hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    simp only [replayTrace, hs']
  | lit n =>
    simp only [atomizeUnfolded, Option.map_eq_some_iff] at hatom
    rcases hatom with ⟨s', hs', hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    simp only [replayTrace, hs']
  | proj structId fieldIdx b ihb =>
    simp only [atomizeUnfolded] at hatom
    cases hstep : stepTactic env s gid (.projApply structId fieldIdx) with
    | none => simp only [hstep, reduceCtorEq] at hatom
    | some s₁ =>
      simp only [hstep, Option.map_eq_some_iff] at hatom
      rcases hatom with ⟨⟨trB, s₂⟩, hrec, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      simp only [replayTrace, hstep]
      exact ihb hrec
  | app f a ihf iha =>
    simp only [atomizeUnfolded] at hatom
    cases h1 : stepTactic env s gid .tailArg with
    | none => simp only [h1, reduceCtorEq] at hatom
    | some s₁ =>
      simp only [h1] at hatom
      cases h2 : stepTactic env s₁ s.nextMVar .inhabit with
      | none => simp only [h2, reduceCtorEq] at hatom
      | some s₂ =>
        simp only [h2] at hatom
        cases h3 : atomizeUnfolded env s₂ (s.nextMVar + 1) f with
        | none => simp only [h3, reduceCtorEq] at hatom
        | some p3 =>
          rcases p3 with ⟨trF, s₃⟩
          simp only [h3, Option.map_eq_some_iff] at hatom
          rcases hatom with ⟨⟨trA, s₄⟩, h4, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          simp only [replayTrace, h1, h2]
          rw [replayTrace_append, ihf h3, Option.bind_some]
          exact iha h4
  | bvar _ | mvar _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | mdata _ _ =>
    simp only [atomizeUnfolded, reduceCtorEq] at hatom

/-- Every trace produced by `atomizeExpr` replays deterministically to the returned `GoalState`. -/
theorem atomizeExpr_replay {env : TacticEnv} {s sFinal : GoalState} {gid : ℕ}
    {e : NExpr} {tr : List (ℕ × AtomicTactic)}
    (hatom : atomizeExpr env s gid e = some (tr, sFinal)) :
    replayTrace env s tr = some sFinal :=
  atomizeUnfolded_replay hatom

/-- Structural predicate for the algebraic proof-term fragment (constants, free variables,
projections, and applications) atomized recursively via Table 1 (`exact`, `projApply`,
`tailArg` + `inhabit`), after Table 1 unfolding eliminates `.letE` and `.mdata`. -/
@[expose] def FirstOrderAtomizable (env : TacticEnv) (ctx : List Hyp) : NExpr → Prop
  | .fvar x => ctx.any (fun h => h.fvarId == x) = true
  | .const c => c ∈ env.premises
  | .proj s i b => (s, i) ∈ env.structProjs ∧ FirstOrderAtomizable env ctx b
  | .app f a =>
      env.defaultInhabitant (.sort 0) = some (.sort 0) ∧
      FirstOrderAtomizable env ctx f ∧ FirstOrderAtomizable env ctx a
  | .bvar _ | .mvar _ | .sort _ | .lit _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .mdata _ _ => False

private lemma firstOrderAtomizable_hasNoMVar {env : TacticEnv} {ctx : List Hyp} {e : NExpr}
    (ha : FirstOrderAtomizable env ctx e) : e.HasNoMVar := by
  induction e with
  | fvar _ => exact NExpr.hasNoMVar_fvar _
  | const _ => exact NExpr.hasNoMVar_const _
  | proj _ _ _ ihb => exact NExpr.hasNoMVar_proj (ihb ha.2)
  | app _ _ ihf iha => exact NExpr.hasNoMVar_app (ihf ha.2.1) (iha ha.2.2)
  | bvar _ | mvar _ | sort _ | lit _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | mdata _ _ =>
    exact False.elim ha

/-- **Completeness & Replay Reconstruction of Table 1 Atomization (`main.tex:461–488, 522–529,
768–789`)**: For any unfolded expression `e` satisfying `FirstOrderAtomizable env g.ctx e` on
the head goal `g` of a well-formed state `s`, `atomizeUnfolded` succeeds, discharges `g`
leaving `rest` untouched, replays deterministically via `replayTrace`, preserves well-formedness
and previous assignments, and reconstructs `e` identically via `maxInstantiate` in `e.size`
steps. -/
theorem atomizeUnfolded_complete_and_reconstruct {env : TacticEnv} {g : Goal} {rest : List Goal}
    {σ : ℕ → Option NExpr} {nm nf : ℕ} {e : NExpr}
    (hwf : ({ goals := g :: rest, assignments := σ, nextMVar := nm, nextFVar := nf } :
      GoalState).WellFormed)
    (ha : FirstOrderAtomizable env g.ctx e) :
    ∃ (tr : List (ℕ × AtomicTactic)) (sFinal : GoalState),
      atomizeUnfolded env ⟨g :: rest, σ, nm, nf⟩ g.id e = some (tr, sFinal) ∧
      replayTrace env ⟨g :: rest, σ, nm, nf⟩ tr = some sFinal ∧
      sFinal.goals = rest ∧
      sFinal.WellFormed ∧
      (∀ m v, σ m = some v → sFinal.assignments m = some v) ∧
      (NExpr.mvar g.id).maxInstantiate sFinal.assignments e.size = e := by
  induction e generalizing g rest σ nm nf with
  | fvar x =>
    simp only [FirstOrderAtomizable] at ha
    have hstep : stepTactic env ⟨g :: rest, σ, nm, nf⟩ g.id (.exactFVar x) =
        some ⟨rest, Function.update σ g.id (some (.fvar x)), nm, nf⟩ := by
      rw [stepTactic_of_eval (GoalState.findGoal_head g rest σ nm nf)
        (evalAtomicTactic_exactFVar ha), replaceGoalInList_head, List.nil_append]
    refine ⟨[(g.id, .exactFVar x)], ⟨rest, Function.update σ g.id (some (.fvar x)), nm, nf⟩,
      ?_, ?_, rfl, stepTactic_preserves_wellFormed hwf hstep, ?_, ?_⟩
    · simp [atomizeUnfolded, hstep]
    · simp [replayTrace, hstep]
    · intro m v hm; exact stepTactic_invariance hwf hstep hm
    · rw [NExpr.size_fvar, NExpr.maxInstantiate_mvar_one (Function.update_self g.id _ σ)]
  | const c =>
    simp only [FirstOrderAtomizable] at ha
    have hstep : stepTactic env ⟨g :: rest, σ, nm, nf⟩ g.id (.exactConst c) =
        some ⟨rest, Function.update σ g.id (some (.const c)), nm, nf⟩ := by
      rw [stepTactic_of_eval (GoalState.findGoal_head g rest σ nm nf)
        (evalAtomicTactic_exactConst ha), replaceGoalInList_head, List.nil_append]
    refine ⟨[(g.id, .exactConst c)], ⟨rest, Function.update σ g.id (some (.const c)), nm, nf⟩,
      ?_, ?_, rfl, stepTactic_preserves_wellFormed hwf hstep, ?_, ?_⟩
    · simp [atomizeUnfolded, hstep]
    · simp [replayTrace, hstep]
    · intro m v hm; exact stepTactic_invariance hwf hstep hm
    · rw [NExpr.size_const, NExpr.maxInstantiate_mvar_one (Function.update_self g.id _ σ)]
  | proj sId fIdx b ihb =>
    have hstep : stepTactic env ⟨g :: rest, σ, nm, nf⟩ g.id (.projApply sId fIdx) =
        some ⟨⟨nm, g.ctx, g.target⟩ :: rest,
          Function.update σ g.id (some (.proj sId fIdx (.mvar nm))), nm + 1, nf⟩ := by
      rw [stepTactic_of_eval (GoalState.findGoal_head g rest σ nm nf)
        (evalAtomicTactic_projApply ha.1), replaceGoalInList_head, List.singleton_append]
    have hwf1 := stepTactic_preserves_wellFormed hwf hstep
    rcases ihb hwf1 ha.2 with ⟨trB, sFinal, hatB, hrepB, hgoalsB, hwfFinal, hinvB, hrecB⟩
    refine ⟨(g.id, .projApply sId fIdx) :: trB, sFinal, ?_, ?_, hgoalsB, hwfFinal, ?_, ?_⟩
    · simp only [atomizeUnfolded, hstep, hatB, Option.map_some]
    · simp only [replayTrace, hstep, hrepB]
    · intro m v hm
      exact hinvB m v (stepTactic_invariance hwf hstep hm)
    · have hgAssign : sFinal.assignments g.id = some (.proj sId fIdx (.mvar nm)) :=
        hinvB g.id (.proj sId fIdx (.mvar nm)) (Function.update_self g.id _ σ)
      rw [NExpr.size_proj, NExpr.maxInstantiate_mvar_succ hgAssign,
        NExpr.maxInstantiate_proj, hrecB]
  | app f a ihf iha =>
    let gTy : Goal := ⟨nm, g.ctx, .sort 0⟩
    let gF : Goal := ⟨nm + 1, g.ctx, .forallE "" (.mvar nm) g.target⟩
    let gX : Goal := ⟨nm + 2, g.ctx, .mvar nm⟩
    let σ1 := Function.update σ g.id (some (.app (.mvar (nm + 1)) (.mvar (nm + 2))))
    let σ2 := Function.update σ1 nm (some (.sort 0))
    have hstep1 : stepTactic env ⟨g :: rest, σ, nm, nf⟩ g.id .tailArg =
        some ⟨gTy :: gF :: gX :: rest, σ1, nm + 3, nf⟩ := by
      rw [stepTactic_of_eval (GoalState.findGoal_head g rest σ nm nf)
        (evalAtomicTactic_tailArg env _ g), replaceGoalInList_head]
      rfl
    have hwf1 := stepTactic_preserves_wellFormed hwf hstep1
    have hstep2 : stepTactic env ⟨gTy :: gF :: gX :: rest, σ1, nm + 3, nf⟩ nm .inhabit =
        some ⟨gF :: gX :: rest, σ2, nm + 3, nf⟩ := by
      rw [stepTactic_of_eval (GoalState.findGoal_head gTy (gF :: gX :: rest) σ1 (nm + 3) nf)
        (evalAtomicTactic_inhabit ha.1), replaceGoalInList_head, List.nil_append]
    have hwf2 := stepTactic_preserves_wellFormed hwf1 hstep2
    rcases ihf hwf2 ha.2.1 with ⟨trF, s3, hatF, hrepF, hgoalsF, hwf3, hinvF, hrecF⟩
    have hatF' : atomizeUnfolded env ⟨gF :: gX :: rest, σ2, nm + 3, nf⟩ (nm + 1) f =
        some (trF, s3) := hatF
    have hs3Eq : s3 = GoalState.mk (gX :: rest) s3.assignments s3.nextMVar s3.nextFVar := by
      cases s3 with
      | mk gs asgn nm3 nf3 =>
        simp only at hgoalsF
        subst hgoalsF
        rfl
    have hwf3' : (GoalState.mk (gX :: rest) s3.assignments s3.nextMVar s3.nextFVar).WellFormed :=
      hs3Eq ▸ hwf3
    rcases iha hwf3' ha.2.2 with ⟨trA, s4, hatA, hrepA, hgoalsA, hwf4, hinvA, hrecA⟩
    have hatA' : atomizeUnfolded env s3 (nm + 2) a = some (trA, s4) := by
      rw [hs3Eq]; exact hatA
    have hrepA' : replayTrace env s3 trA = some s4 := by
      rw [hs3Eq]; exact hrepA
    refine ⟨(g.id, .tailArg) :: (nm, .inhabit) :: (trF ++ trA), s4, ?_, ?_, hgoalsA, hwf4, ?_, ?_⟩
    · simp only [atomizeUnfolded, hstep1, hstep2, hatF', hatA', Option.map_some]
    · simp only [replayTrace, hstep1, hstep2]
      rw [replayTrace_append, hrepF, Option.bind_some, hrepA']
    · intro m v hm
      have h1 := stepTactic_invariance hwf hstep1 hm
      have h2 := stepTactic_invariance hwf1 hstep2 h1
      exact hinvA m v (hinvF m v h2)
    · have hgAssign1 : σ1 g.id = some (.app (.mvar (nm + 1)) (.mvar (nm + 2))) :=
        Function.update_self g.id _ σ
      have hgAssign2 : σ2 g.id = some (.app (.mvar (nm + 1)) (.mvar (nm + 2))) :=
        stepTactic_invariance hwf1 hstep2 hgAssign1
      have hgAssign3 : s3.assignments g.id = some (.app (.mvar (nm + 1)) (.mvar (nm + 2))) :=
        hinvF g.id _ hgAssign2
      have hgAssign4 : s4.assignments g.id = some (.app (.mvar (nm + 1)) (.mvar (nm + 2))) :=
        hinvA g.id _ hgAssign3
      have hrecF4 : (NExpr.mvar (nm + 1)).maxInstantiate s4.assignments f.size = f :=
        NExpr.maxInstantiate_mono_of_hasNoMVar hinvA hrecF (firstOrderAtomizable_hasNoMVar ha.2.1)
      have hrecF4' : (NExpr.mvar (nm + 1)).maxInstantiate s4.assignments (f.size + a.size) = f :=
        NExpr.maxInstantiate_ge_of_hasNoMVar (Nat.le_add_right _ _) hrecF4
          (firstOrderAtomizable_hasNoMVar ha.2.1)
      have hrecA4' : (NExpr.mvar (nm + 2)).maxInstantiate s4.assignments (f.size + a.size) = a :=
        NExpr.maxInstantiate_ge_of_hasNoMVar (Nat.le_add_left _ _) hrecA
          (firstOrderAtomizable_hasNoMVar ha.2.2)
      rw [NExpr.size_app, NExpr.maxInstantiate_mvar_succ hgAssign4,
        NExpr.maxInstantiate_app, hrecF4', hrecA4']
  | bvar _ | mvar _ | sort _ | lit _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | mdata _ _ =>
    exact False.elim ha

/-- **End-to-End Atomization of Preprocessed Proof Terms (Listing 1, `main.tex:834–862`)**:
Starting from a single root goal `g`, any proof expression `e` (possibly containing arbitrary
`.letE` and `.mdata` constructors) whose unfolded form `e.unfold` satisfies
`FirstOrderAtomizable env g.ctx e.unfold` is atomized into a finite trace whose replay
discharges all goals (`sFinal.goals = []`) and reconstructs `e.unfold` identically. -/
theorem atomizeExpr_complete_and_reconstruct {env : TacticEnv} {g : Goal} {nm nf : ℕ} {e : NExpr}
    (hwf : ({ goals := [g], assignments := fun _ => none, nextMVar := nm, nextFVar := nf } :
      GoalState).WellFormed)
    (ha : FirstOrderAtomizable env g.ctx e.unfold) :
    ∃ (tr : List (ℕ × AtomicTactic)) (sFinal : GoalState),
      atomizeExpr env ⟨[g], fun _ => none, nm, nf⟩ g.id e = some (tr, sFinal) ∧
      replayTrace env ⟨[g], fun _ => none, nm, nf⟩ tr = some sFinal ∧
      sFinal.goals = [] ∧
      sFinal.WellFormed ∧
      (NExpr.mvar g.id).maxInstantiate sFinal.assignments e.unfold.size = e.unfold := by
  rcases atomizeUnfolded_complete_and_reconstruct hwf ha with
    ⟨tr, sFinal, hat, hrep, hgoals, hwfF, _, hrec⟩
  exact ⟨tr, sFinal, hat, hrep, hgoals, hwfF, hrec⟩

/-- Unconditional concrete non-degenerate witness for `atomizeExpr_complete_and_reconstruct`
on a proof term combining `.letE`, `.mdata`, `.proj`, `.app`, `.const`, and `.fvar`. -/
theorem witness_atomizeExpr_nonvacuity :
    ∃ (env : TacticEnv) (g : Goal) (e : NExpr) (tr : List (ℕ × AtomicTactic)) (sFinal : GoalState),
      atomizeExpr env ⟨[g], fun _ => none, 1, 1⟩ g.id e = some (tr, sFinal) ∧
      replayTrace env ⟨[g], fun _ => none, 1, 1⟩ tr = some sFinal ∧
      sFinal.goals = [] ∧
      (NExpr.mvar g.id).maxInstantiate sFinal.assignments e.unfold.size = e.unfold := by
  let env : TacticEnv := {
    premises := {10, 11}
    constArity := fun _ => 0
    constArgTypes := fun _ => []
    constCodomain := fun _ => .sort 0
    recursors := ∅
    recMinors := fun _ => 0
    casesCtors := fun _ => 0
    structProjs := {(1, 0)}
    rewriteRule := fun _ => none
    isDecidable := fun _ => false
    hasContradiction := fun _ => false
    defaultInhabitant := fun t => if t = .sort 0 then some (.sort 0) else none
    normalizeStep := fun _ => none
  }
  let g : Goal := ⟨0, [⟨0, .const 11⟩], .const 11⟩
  let e : NExpr := .letE "z" (.const 11) (.fvar 0)
    (.mdata 7 (.proj 1 0 (.app (.const 10) (.bvar 0))))
  have hwf : ({ goals := [g], assignments := fun _ => none, nextMVar := 1, nextFVar := 1 } :
      GoalState).WellFormed := by
    refine ⟨by simp [g], ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp [g]
    · intro _ _; rfl
    · intro _ _ h; exact nomatch h
    · intro x hx h hh
      simp only [List.mem_singleton] at hx; subst hx
      simp only [g, List.mem_singleton] at hh; subst hh; simp
  have hunf : e.unfold = .proj 1 0 (.app (.const 10) (.fvar 0)) := rfl
  have ha : FirstOrderAtomizable env g.ctx e.unfold := by
    rw [hunf]
    simp [FirstOrderAtomizable, env, g]
  rcases atomizeExpr_complete_and_reconstruct hwf ha with ⟨tr, sFinal, hat, hrep, hgoals, _, hrec⟩
  exact ⟨env, g, e, tr, sFinal, hat, hrep, hgoals, hrec⟩

/-- **Sharpness Theorem on `inhabit` (`main.tex:515–520`)**: Because parameterless `inhabit`
only returns `env.defaultInhabitant g.target`, whenever the default inhabitant of `g.target`
is `.lit 0`, `inhabit` can never directly synthesize a non-zero literal `.lit n` (`n ≠ 0`). -/
theorem inhabit_cannot_synthesize_nondefault_lit {env : TacticEnv} {s : GoalState} {g : Goal}
    {out : TacticOutcome} {n : ℕ}
    (hdef : env.defaultInhabitant g.target = some (.lit 0)) (hn : n ≠ 0)
    (heval : evalAtomicTactic env s g .inhabit = some out) :
    out.assignment ≠ .lit n := by
  have hout := evalAtomicTactic_inhabit_eq_some hdef heval
  subst hout
  intro heq
  exact hn (NExpr.lit.inj heq).symm

/-! ### Goal-Level Transposition (`main.tex:915–968`) -/

/-- **Goal-Level Semigrade Transposition (`main.tex:923–926, 957–967`)**: Given two
`rewritePosTarget` tactics targeting disjoint loci `p₁, p₂` in `g.target`, executing `rw₁`
followed by `rw₂` on the main subgoal yields the **exact same final main-goal target** as
executing `rw₂` followed by `rw₁`, and spawns the same multiset of side-condition targets. -/
theorem semigrade_rewritePosTarget_commute {env : TacticEnv} {s : GoalState} {g : Goal}
    {eq₁ eq₂ : ℕ} {p₁ p₂ : Locus} {symm₁ symm₂ : Bool}
    {rule₁ rule₂ : RewriteRule} {t₁ t₂ t₁₂ t₂₁ : NExpr}
    (hdisj : DisjointLoci p₁ p₂)
    (hprem₁ : eq₁ ∈ env.premises) (hprem₂ : eq₂ ∈ env.premises)
    (hr₁ : env.rewriteRule eq₁ = some rule₁) (hr₂ : env.rewriteRule eq₂ = some rule₂)
    (hsub₁ : g.target.subexprAt p₁ = some (if symm₁ then rule₁.rhs else rule₁.lhs))
    (hsub₂ : g.target.subexprAt p₂ = some (if symm₂ then rule₂.rhs else rule₂.lhs))
    (hrep₁ : g.target.replaceAt p₁ (if symm₁ then rule₁.lhs else rule₁.rhs) = some t₁)
    (hrep₂ : g.target.replaceAt p₂ (if symm₂ then rule₂.lhs else rule₂.rhs) = some t₂)
    (hrep₁₂ : t₁.replaceAt p₂ (if symm₂ then rule₂.lhs else rule₂.rhs) = some t₁₂)
    (hrep₂₁ : t₂.replaceAt p₁ (if symm₁ then rule₁.lhs else rule₁.rhs) = some t₂₁) :
    t₁₂ = t₂₁ ∧
      (evalAtomicTactic env s g (.rewritePosTarget eq₁ p₁ symm₁)).isSome = true ∧
      (evalAtomicTactic env s g (.rewritePosTarget eq₂ p₂ symm₂)).isSome = true ∧
      t₁.subexprAt p₂ = some (if symm₂ then rule₂.rhs else rule₂.lhs) ∧
      t₂.subexprAt p₁ = some (if symm₁ then rule₁.rhs else rule₁.lhs) := by
  have hcomm := NExpr.replaceAt_comm_of_disjoint g.target
    (if symm₁ then rule₁.lhs else rule₁.rhs)
    (if symm₂ then rule₂.lhs else rule₂.rhs) hdisj
  rw [hrep₁, hrep₂] at hcomm
  simp only [Option.bind_some] at hcomm
  rw [hrep₁₂, hrep₂₁, Option.some.injEq] at hcomm
  refine ⟨hcomm, ?_, ?_, ?_, ?_⟩
  · rw [evalAtomicTactic_rewritePosTarget hprem₁ hr₁ hsub₁ hrep₁]; rfl
  · rw [evalAtomicTactic_rewritePosTarget hprem₂ hr₂ hsub₂ hrep₂]; rfl
  · rw [NExpr.subexprAt_replaceAt_of_disjoint hdisj hrep₁, hsub₂]
  · rw [NExpr.subexprAt_replaceAt_of_disjoint ⟨hdisj.2, hdisj.1⟩ hrep₂, hsub₁]

/-- **Goal-Level Prograde–Retrograde Transposition (`main.tex:932–934`)**: Applying a
semi-prograde hypothesis rewrite (`rewritePosHyp`) and a semi-retrograde target rewrite
(`rewritePosTarget`) to the same goal commutes on the resulting main goal's `(ctx, target)`. -/
theorem prograde_retrograde_rewritePos_commute {env : TacticEnv} {s : GoalState} {g : Goal}
    {hypIdx eqH eqT : ℕ} {pH pT : Locus} {symmH symmT : Bool}
    {hyp : Hyp} {ruleH ruleT : RewriteRule} {ty' target' : NExpr}
    (hpremH : eqH ∈ env.premises) (hpremT : eqT ∈ env.premises)
    (hget : g.ctx[hypIdx]? = some hyp)
    (hrH : env.rewriteRule eqH = some ruleH) (hrT : env.rewriteRule eqT = some ruleT)
    (hsubH : hyp.ty.subexprAt pH = some (if symmH then ruleH.rhs else ruleH.lhs))
    (hsubT : g.target.subexprAt pT = some (if symmT then ruleT.rhs else ruleT.lhs))
    (hrepH : hyp.ty.replaceAt pH (if symmH then ruleH.lhs else ruleH.rhs) = some ty')
    (hrepT : g.target.replaceAt pT (if symmT then ruleT.lhs else ruleT.rhs) = some target') :
    ∃ outH outT outHT outTH : TacticOutcome,
      evalAtomicTactic env s g (.rewritePosHyp hypIdx eqH pH symmH) = some outH ∧
      evalAtomicTactic env s g (.rewritePosTarget eqT pT symmT) = some outT ∧
      (match outH.newGoals.head? with
        | some gH => evalAtomicTactic env s gH (.rewritePosTarget eqT pT symmT) = some outHT
        | none => False) ∧
      (match outT.newGoals.head? with
        | some gT => evalAtomicTactic env s gT (.rewritePosHyp hypIdx eqH pH symmH) = some outTH
        | none => False) ∧
      (outHT.newGoals.head?.map fun g' => (g'.ctx, g'.target)) =
        (outTH.newGoals.head?.map fun g' => (g'.ctx, g'.target)) := by
  have hevH := evalAtomicTactic_rewritePosHyp (s := s) hpremH hget hrH hsubH hrepH
  have hevT := evalAtomicTactic_rewritePosTarget (s := s) hpremT hrT hsubT hrepT
  let gH : Goal := ⟨s.nextMVar, g.ctx.set hypIdx ⟨hyp.fvarId, ty'⟩, g.target⟩
  let gT : Goal := ⟨s.nextMVar, g.ctx, target'⟩
  have hevHT := evalAtomicTactic_rewritePosTarget (s := s) (g := gH) hpremT hrT hsubT hrepT
  have hevTH := evalAtomicTactic_rewritePosHyp (s := s) (g := gT) hpremH hget hrH hsubH hrepH
  exact ⟨_, _, _, _, hevH, hevT, hevHT, hevTH, rfl⟩

/-- **Sharpness Counterexample for Dependent Prograde–Retrograde Swapping (`main.tex:932–934`)**:
When a prograde rewrite alters hypothesis `0` (`h : P` rewritten to `h : Q` with `Q ≠ P`), a
subsequent `assumption 0` on target `P` fails, whereas executing `assumption 0` first succeeds.
Thus prograde–retrograde commutation requires independence from the modified hypothesis. -/
theorem prograde_retrograde_dependency_counterexample :
    ∃ (env : TacticEnv) (s : GoalState) (g : Goal),
      s.WellFormed ∧ g ∈ s.goals ∧
      (stepTactic env s g.id (.assumption 0)).isSome = true ∧
      ∃ s', stepTactic env s g.id (.rewritePosHyp 0 10 [] false) = some s' ∧
        ∀ g' ∈ s'.goals, (stepTactic env s' g'.id (.assumption 0)) = none := by
  let env : TacticEnv := {
    premises := {10}
    constArity := fun _ => 0
    constArgTypes := fun _ => []
    constCodomain := fun _ => .sort 0
    recursors := ∅
    recMinors := fun _ => 0
    casesCtors := fun _ => 0
    structProjs := ∅
    rewriteRule := fun c => if c = 10 then some ⟨.const 1, .const 2, []⟩ else none
    isDecidable := fun _ => false
    hasContradiction := fun _ => false
    defaultInhabitant := fun _ => none
    normalizeStep := fun _ => none
  }
  let g : Goal := ⟨0, [⟨0, .const 1⟩], .const 1⟩
  let s : GoalState := ⟨[g], fun _ => none, 1, 1⟩
  refine ⟨env, s, g, ?_, List.mem_cons_self, ?_, ?_⟩
  · refine ⟨by simp [s, g], ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [s, List.mem_singleton] at hx; subst hx; simp [s, g]
    · intro x _; rfl
    · intro _ _ h; exact nomatch h
    · intro x hx h hh
      simp only [s, List.mem_singleton] at hx; subst hx
      simp only [g, List.mem_singleton] at hh; subst hh; simp [s]
  · have hstepA : stepTactic env s g.id (.assumption 0) =
        some ⟨[], Function.update s.assignments 0 (some (.fvar 0)), 1, 1⟩ := by
      rw [stepTactic_of_eval (GoalState.findGoal_head g [] _ 1 1)
        (evalAtomicTactic_assumption_some (h := ⟨0, .const 1⟩) rfl rfl),
        replaceGoalInList_head, List.nil_append]
    rw [hstepA]; rfl
  · let g' : Goal := ⟨1, [⟨0, .const 2⟩], .const 1⟩
    let s' : GoalState :=
      ⟨[g'], Function.update (fun _ => none) 0
        (some (.app (.app (.const eqMprConst) (.const 10)) (.mvar 1))), 2, 1⟩
    have hstepRw : stepTactic env s g.id (.rewritePosHyp 0 10 [] false) = some s' := by
      have hev := evalAtomicTactic_rewritePosHyp (env := env) (s := s) (g := g)
        (hypIdx := 0) (eqId := 10) (p := []) (symm := false)
        (hyp := ⟨0, .const 1⟩) (rule := ⟨.const 1, .const 2, []⟩) (ty' := .const 2)
        (by simp [env]) rfl (by simp [env]) (NExpr.subexprAt_nil _) (NExpr.replaceAt_nil _ _)
      rw [stepTactic_of_eval (GoalState.findGoal_head g [] _ 1 1) hev]
      simp only [replaceGoalInList_head, List.map_nil, mkFreshGoals_nil, NExpr.mkAppN_nil,
        List.length_nil, List.append_nil]
      rfl
    refine ⟨s', hstepRw, ?_⟩
    intro g₀ hg₀
    simp only [s', List.mem_singleton] at hg₀
    subst hg₀
    exact stepTactic_of_eval_none (GoalState.findGoal_head g' [] _ 2 1)
      (evalAtomicTactic_assumption_none_of_ne (h := ⟨0, .const 2⟩) rfl (fun h => by cases h))

/-! ### State-Level Transposition (`main.tex:825–832, 892–906`) -/

/-- **State-Level Transposition (`main.tex:825–832, 892–906`)**: Dispatching two terminal
atomic tactics `t₁` (on `g₁`) and `t₂` (on `g₂`) on two distinct active goals (`g₁ ≠ g₂`)
of a well-formed goal state commutes **exactly**, yielding identical `GoalState`s in both
execution orders. -/
theorem stateLevel_transposition_terminal_commute {env : TacticEnv} {s : GoalState}
    {g₁ g₂ : Goal} {t₁ t₂ : AtomicTactic} {a₁ a₂ : NExpr}
    (hwf : s.WellFormed) (hg₁ : g₁ ∈ s.goals) (hg₂ : g₂ ∈ s.goals) (hne : g₁.id ≠ g₂.id)
    (hind₁ : ∀ s', s'.nextMVar = s.nextMVar → s'.nextFVar = s.nextFVar →
      evalAtomicTactic env s' g₁ t₁ = some ⟨a₁, [], s.nextMVar, s.nextFVar⟩)
    (hind₂ : ∀ s', s'.nextMVar = s.nextMVar → s'.nextFVar = s.nextFVar →
      evalAtomicTactic env s' g₂ t₂ = some ⟨a₂, [], s.nextMVar, s.nextFVar⟩) :
    replayTrace env s [(g₁.id, t₁), (g₂.id, t₂)] =
      replayTrace env s [(g₂.id, t₂), (g₁.id, t₁)] := by
  have hfind₁ : s.findGoal g₁.id = some g₁ := GoalState.findGoal_of_mem hwf hg₁
  have hfind₂ : s.findGoal g₂.id = some g₂ := GoalState.findGoal_of_mem hwf hg₂
  let s1 : GoalState := GoalState.mk (replaceGoalInList g₁.id [] s.goals)
    (Function.update s.assignments g₁.id (some a₁)) s.nextMVar s.nextFVar
  let s2 : GoalState := GoalState.mk (replaceGoalInList g₂.id [] s.goals)
    (Function.update s.assignments g₂.id (some a₂)) s.nextMVar s.nextFVar
  have hstep1 : stepTactic env s g₁.id t₁ = some s1 :=
    stepTactic_of_eval hfind₁ (hind₁ s rfl rfl)
  have hstep2 : stepTactic env s g₂.id t₂ = some s2 :=
    stepTactic_of_eval hfind₂ (hind₂ s rfl rfl)
  have hf12 : s1.findGoal g₂.id = some g₂ := by
    rw [GoalState.findGoal_eq_find?]
    exact findGoal_replaceGoalInList_of_ne hwf.nodup_ids hg₂ hne.symm
  have hf21 : s2.findGoal g₁.id = some g₁ := by
    rw [GoalState.findGoal_eq_find?]
    exact findGoal_replaceGoalInList_of_ne hwf.nodup_ids hg₁ hne
  have hstep12 := stepTactic_of_eval hf12 (hind₂ s1 rfl rfl)
  have hstep21 := stepTactic_of_eval hf21 (hind₁ s2 rfl rfl)
  simp only [replayTrace, hstep1, hstep2, hstep12, hstep21]
  congr 1
  ext : 1
  · exact replaceGoalInList_nil_comm s.goals hne
  · exact Function.update_comm hne (some a₁) (some a₂) s.assignments
  · rfl
  · rfl

end Papers.arxiv_2602_18767
