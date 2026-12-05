module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Guo, Ajay Bansal, "CaVE: A
   Constraint Storage Approach to Handling Integrity Constraints", arXiv:2607.21207,
   https://arxiv.org/abs/2607.21207, DOI: https://doi.org/10.4204/EPTCS.450.32. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21207.CaVE
import Mathlib.Data.List.Perm.Basic

/-!
# CaVE Dynamic Constraint Store and Continuation Semantics

Formalization of Definition 4.6 (`theorem:CaVE`, `main.tex:361–369, 437–451`) and Section 5.1
(*Continuation is All You Need*, `main.tex:473–509`) of Xiangyu Guo and Ajay Bansal, *"CaVE: A
Constraint Storage Approach to Handling Integrity Constraints"* (`arXiv:2607.21207`,
`main.tex`).

## Main definitions

- `EmissionEvent`: a ground atom together with its emitted boolean truth value during resolution.
- `PartialEnv`, `PartialEnv.empty`, `PartialEnv.wrap`, `PartialEnv.matchAtom`,
  `PartialEnv.evalVerifier`, and `PartialEnv.evalVerifiers`: continuation-wrapping partial
  environments modeling Section 5.1 (`constraint-constructor`, `main.tex:497–508`).
- `matchGoals` and `ConstraintHandler.runContinuations`: executable multi-continuation CaVE
  constraint store evaluating constraint handlers on resolution emission traces.
- `TraceConsistent`, `TraceCompleteOn`, `ConstraintHandler.relevantAtoms`, and
  `ConstraintHandler.StoreTriggered`: resolution-trace consistency and completeness predicates.
- `evalSequentialTwo`: single-slot positional continuation model for analyzing verifier symmetry
  (`main.tex:445, 789`).

## Main results

- `PartialEnv.matchAtom_spec`: exact soundness and completeness of emitter pattern matching.
- `ConstraintHandler.runContinuations_eq_true_iff`: exact equivalence between the executable
  continuation store `runContinuations` and `StoreTriggered` for safe constraint handlers.
- `cave_early_pruning` (`main.tex:307–309, 325`): once a trace prefix triggers a violation,
  every extension triggers a violation and every consistent model violates the constraint.
- `cave_order_independent` (`main.tex:445`): permuting the emission trace leaves
  `runContinuations` invariant for arbitrary boolean verifiers (generalizing the paper's
  equality/equivalence-relation condition).
- `cave_sound` and `cave_equiv_grounded` (Definition 4.6, `theorem:CaVE`, `main.tex:361–369,
  437–451`): soundness and complete-trace equivalence of Predicate CaVE with Grounded CaVE.
- `evalSequentialTwo_comm_of_symm` and `evalSequentialTwo_not_comm_knight`: exact comparison
  between single-slot sequential binding (which requires verifier symmetry and fails on the
  Knight's Tour constraint `main.tex:650–660`) and multi-continuation `runContinuations`.
- `nqueens_row_cave_witness`: concrete Section 5.1 $4 \times 4$ n-queens continuation witness
  (`main.tex:479–508`).
-/

public section

namespace Papers.arxiv_2607_21207

universe u v w

/-! ### Emission events and Section 5.1 continuation environments -/

/-- A literal emission event emitted by resolution to the CaVE constraint store: a ground atom
together with its resolved truth value (`true` for proved positive, `false` for `not`). -/
@[ext]
structure EmissionEvent (Pred : Type u) (arity : Pred → ℕ) (Dom : Type v) : Type (max u v) where
  /-- The emitted ground atom. -/
  atom : GroundAtom Pred arity Dom
  /-- The truth value emitted (`true` if proved, `false` if negated). -/
  truth : Bool

instance instDecidableEqEmissionEvent {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v}
    [DecidableEq Pred] [DecidableEq Dom] :
    DecidableEq (EmissionEvent Pred arity Dom) := fun a b ↦
  if h1 : a.atom = b.atom then
    if h2 : a.truth = b.truth then
      isTrue (by cases a; cases b; cases h1; cases h2; rfl)
    else isFalse (fun heq ↦ h2 (congrArg EmissionEvent.truth heq))
  else isFalse (fun heq ↦ h1 (congrArg EmissionEvent.atom heq))

/-- A partial variable environment representing the accumulated lambda bindings of a CaVE
continuation (Section 5.1, `main.tex:473–509`). -/
abbrev PartialEnv (Var : Type w) (Dom : Type v) : Type (max v w) := Var → Option Dom

/-- The empty partial environment (all variables unbound). -/
def PartialEnv.empty {Var : Type w} {Dom : Type v} : PartialEnv Var Dom := fun _ ↦ none

/-- Wrap a continuation environment with parameter bindings `(params ...) (values ...)`
(modeling the `constraint-constructor` macro of Section 5.1, `main.tex:497–500`). -/
def PartialEnv.wrap {Var : Type w} {Dom : Type v} [DecidableEq Var] :
    List (Var × Dom) → PartialEnv Var Dom → PartialEnv Var Dom
  | [], env => env
  | (x, d) :: rest, env =>
    PartialEnv.wrap rest (fun y ↦ if y = x then some d else env y)

/-- A total assignment `σ : Var → Dom` extends a partial environment `env` if every variable bound
in `env` takes the same value in `σ`. -/
def PartialEnv.Extends {Var : Type w} {Dom : Type v}
    (env : PartialEnv Var Dom) (σ : Var → Dom) : Prop :=
  ∀ x d, env x = some d → σ x = d

/-- Bind a single variable `x` to `d` in `env`, succeeding iff `x` is either unbound or already
bound to `d`. -/
def PartialEnv.bindVar {Var : Type w} {Dom : Type v} [DecidableEq Dom] [DecidableEq Var]
    (x : Var) (d : Dom) (env : PartialEnv Var Dom) : Option (PartialEnv Var Dom) :=
  match env x with
  | none => some (fun y ↦ if y = x then some d else env y)
  | some d' => if d' = d then some env else none

/-- Match an emitter pattern `pat` against a ground atom `a`, extending `env` with the emitted
symbols (returning `none` on predicate, constant, or binding conflict). -/
def PartialEnv.matchAtom {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v} {Var : Type w}
    [DecidableEq Pred] [DecidableEq Dom] [DecidableEq Var]
    (pat : PredAtom Pred arity Dom Var) (a : GroundAtom Pred arity Dom)
    (env : PartialEnv Var Dom) : Option (PartialEnv Var Dom) :=
  if hp : pat.pred = a.pred then
    (List.finRange (arity pat.pred)).foldlM
      (fun cur i ↦
        let val : Dom := a.args (Fin.cast (congrArg arity hp) i)
        match pat.args i with
        | .const c => if c = val then some cur else none
        | .var x => PartialEnv.bindVar x val cur)
      env
  else
    none

/-- Evaluate a single verifier in a partial environment, returning `none` if any required variable
is still unbound (`main.tex:485–486, 508`). -/
def PartialEnv.evalVerifier {Dom : Type v} {Var : Type w}
    (v : Verifier Dom Var) (env : PartialEnv Var Dom) : Option Bool :=
  if h : ∀ i : Fin v.vars.length, (env (v.vars.get i)).isSome then
    some (v.check fun i ↦ (env (v.vars.get i)).get (h i))
  else
    none

/-- Evaluate a list of positive verifiers in a partial environment. -/
def PartialEnv.evalPosList {Dom : Type v} {Var : Type w}
    (env : PartialEnv Var Dom) : List (Verifier Dom Var) → Option Bool
  | [] => some true
  | v :: vs =>
    match PartialEnv.evalVerifier v env, PartialEnv.evalPosList env vs with
    | some b, some rest => some (b && rest)
    | _, _ => none

/-- Evaluate a list of negated verifiers in a partial environment. -/
def PartialEnv.evalNegList {Dom : Type v} {Var : Type w}
    (env : PartialEnv Var Dom) : List (Verifier Dom Var) → Option Bool
  | [] => some true
  | v :: vs =>
    match PartialEnv.evalVerifier v env, PartialEnv.evalNegList env vs with
    | some b, some rest => some (!b && rest)
    | _, _ => none

/-- Evaluate all positive and negative verifiers in a partial environment, returning `some b` once
all verifier variables are bound. -/
def PartialEnv.evalVerifiers {Dom : Type v} {Var : Type w}
    (posV negV : List (Verifier Dom Var)) (env : PartialEnv Var Dom) : Option Bool :=
  match PartialEnv.evalPosList env posV, PartialEnv.evalNegList env negV with
  | some bp, some bn => some (bp && bn)
  | _, _ => none

private lemma bindVar_spec {Var : Type w} {Dom : Type v} [DecidableEq Dom] [DecidableEq Var]
    (x : Var) (d : Dom) (env : PartialEnv Var Dom) :
    (∀ env', PartialEnv.bindVar x d env = some env' →
      (env' x = some d) ∧
      (∀ y dy, env y = some dy → env' y = some dy) ∧
      (∀ σ, PartialEnv.Extends env' σ ↔ PartialEnv.Extends env σ ∧ σ x = d)) ∧
    (∀ σ, PartialEnv.Extends env σ → σ x = d →
      ∃ env', PartialEnv.bindVar x d env = some env' ∧ PartialEnv.Extends env' σ) := by
  unfold PartialEnv.bindVar
  cases hx : env x with
  | none =>
    refine ⟨?_, ?_⟩
    · intro env' heq
      injection heq with hfun
      subst hfun
      refine ⟨by simp, ?_, ?_⟩
      · intro y dy hy
        by_cases hyx : y = x
        · subst hyx; rw [hx] at hy; cases hy
        · simp [hyx, hy]
      · intro σ
        constructor
        · intro h
          refine ⟨fun y dy hy ↦ h y dy ?_, h x d (by simp)⟩
          by_cases hyx : y = x
          · subst hyx; rw [hx] at hy; cases hy
          · simp [hyx, hy]
        · rintro ⟨h, hσ⟩ y dy hy
          by_cases hyx : y = x
          · subst hyx
            simp only [↓reduceIte, Option.some.injEq] at hy
            rw [← hy, hσ]
          · simp only [hyx, ↓reduceIte] at hy
            exact h y dy hy
    · intro σ hσ hxd
      refine ⟨fun y ↦ if y = x then some d else env y, rfl, ?_⟩
      intro y dy hy
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, Option.some.injEq] at hy
        rw [← hy, hxd]
      · simp only [hyx, ↓reduceIte] at hy
        exact hσ y dy hy
  | some d' =>
    refine ⟨?_, ?_⟩
    · intro env' heq
      dsimp only at heq
      split_ifs at heq with hdd
      injection heq with hfun
      subst hfun
      subst hdd
      refine ⟨hx, fun _ _ hy ↦ hy, fun σ ↦ ?_⟩
      exact ⟨fun h ↦ ⟨h, h x d' hx⟩, And.left⟩
    · intro σ hσ hxd
      have hdd : d' = d := (hσ x d' hx).symm.trans hxd
      exact ⟨env, by simp [hdd], hσ⟩

private lemma matchAtom_foldl_spec {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Dom] [DecidableEq Var]
    (p : Pred) (args : Fin (arity p) → Term Dom Var) (vals : Fin (arity p) → Dom)
    (idxs : List (Fin (arity p))) :
    ∀ env : PartialEnv Var Dom,
    (∀ env',
      idxs.foldlM
        (fun cur i ↦
          match args i with
          | .const c => if c = vals i then some cur else none
          | .var x => PartialEnv.bindVar x (vals i) cur)
        env = some env' →
      (∀ y dy, env y = some dy → env' y = some dy) ∧
      (∀ i ∈ idxs, ∀ x ∈ (args i).vars, (env' x).isSome) ∧
      (∀ σ, PartialEnv.Extends env' σ ↔
        PartialEnv.Extends env σ ∧ ∀ i ∈ idxs, (args i).eval σ = vals i)) ∧
    (∀ σ, PartialEnv.Extends env σ → (∀ i ∈ idxs, (args i).eval σ = vals i) →
      ∃ env',
        idxs.foldlM
          (fun cur i ↦
            match args i with
            | .const c => if c = vals i then some cur else none
            | .var x => PartialEnv.bindVar x (vals i) cur)
          env = some env' ∧
        PartialEnv.Extends env' σ) := by
  induction idxs with
  | nil =>
    intro env
    refine ⟨fun env' heq ↦ ?_, fun σ hσ _ ↦ ⟨env, rfl, hσ⟩⟩
    injection heq with hfun
    subst hfun
    exact ⟨fun _ _ h ↦ h, fun _ hi ↦ absurd hi (List.not_mem_nil), fun _ ↦ by simp⟩
  | cons i rest ih =>
    intro env
    refine ⟨?_, ?_⟩
    · intro env' heq
      simp only [List.foldlM_cons] at heq
      cases harg : args i with
      | const c =>
        simp only [harg] at heq
        split_ifs at heq with hcv
        · change rest.foldlM _ env = some env' at heq
          rcases (ih env).1 env' heq with ⟨hmono, hbound, hext⟩
          refine ⟨hmono, ?_, ?_⟩
          · intro j hj y hy
            simp only [List.mem_cons] at hj
            rcases hj with rfl | hj'
            · rw [harg] at hy; simp at hy
            · exact hbound j hj' y hy
          · intro σ
            rw [hext σ]
            simp [harg, hcv]
        · cases heq
      | var x =>
        simp only [harg] at heq
        cases hb : PartialEnv.bindVar x (vals i) env with
        | none => rw [hb] at heq; cases heq
        | some mid =>
          rw [hb] at heq
          change rest.foldlM _ mid = some env' at heq
          rcases (bindVar_spec x (vals i) env).1 mid hb with ⟨hmidx, hmono1, hext1⟩
          rcases (ih mid).1 env' heq with ⟨hmono2, hbound, hext2⟩
          refine ⟨fun y dy hy ↦ hmono2 y dy (hmono1 y dy hy), ?_, ?_⟩
          · intro j hj y hy
            simp only [List.mem_cons] at hj
            rcases hj with rfl | hj'
            · rw [harg, Term.vars_var, List.mem_singleton] at hy
              rw [hy, hmono2 x (vals j) hmidx]
              rfl
            · exact hbound j hj' y hy
          · intro σ
            rw [hext2 σ, hext1 σ]
            simp [harg, and_assoc]
    · intro σ hσ hall
      have hi : (args i).eval σ = vals i := hall i (by simp)
      have hrest : ∀ j ∈ rest, (args j).eval σ = vals j := fun j hj ↦ hall j (by simp [hj])
      simp only [List.foldlM_cons]
      cases harg : args i with
      | const c =>
        rw [harg, Term.eval_const] at hi
        simp only [hi, ↓reduceIte]
        exact (ih env).2 σ hσ hrest
      | var x =>
        rw [harg, Term.eval_var] at hi
        rcases (bindVar_spec x (vals i) env).2 σ hσ hi with ⟨mid, hmid, hmidσ⟩
        dsimp only
        rw [hmid]
        exact (ih mid).2 σ hmidσ hrest

/-- Complete specification of `PartialEnv.matchAtom`. -/
theorem PartialEnv.matchAtom_spec {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Pred] [DecidableEq Dom] [DecidableEq Var]
    (pat : PredAtom Pred arity Dom Var) (a : GroundAtom Pred arity Dom)
    (env : PartialEnv Var Dom) :
    (∀ env', PartialEnv.matchAtom pat a env = some env' →
      (∀ y dy, env y = some dy → env' y = some dy) ∧
      (∀ x ∈ pat.vars, (env' x).isSome) ∧
      (∀ σ, PartialEnv.Extends env' σ ↔ PartialEnv.Extends env σ ∧ pat.ground σ = a)) ∧
    (∀ σ, PartialEnv.Extends env σ → pat.ground σ = a →
      ∃ env', PartialEnv.matchAtom pat a env = some env' ∧ PartialEnv.Extends env' σ) := by
  cases pat with
  | mk p args =>
    cases a with
    | mk q vals =>
      unfold PartialEnv.matchAtom
      by_cases hp : p = q
      · subst hp
        simp only [↓reduceDIte, Fin.cast_refl]
        have hspec := matchAtom_foldl_spec p args vals (List.finRange (arity p)) env
        refine ⟨?_, ?_⟩
        · intro env' heq
          rcases hspec.1 env' heq with ⟨hmono, hbound, hext⟩
          refine ⟨hmono, ?_, ?_⟩
          · intro x hx
            rcases (PredAtom.mem_vars_iff ⟨p, args⟩ x).mp hx with ⟨i, hxi⟩
            exact hbound i (List.mem_finRange i) x hxi
          · intro σ
            rw [hext σ]
            refine and_congr Iff.rfl ?_
            constructor
            · intro hall
              change GroundAtom.mk p _ = GroundAtom.mk p vals
              congr 1
              funext i
              exact hall i (List.mem_finRange i)
            · intro hgr i _
              have hargs : (fun j ↦ (args j).eval σ) = vals := by
                cases hgr
                rfl
              exact congrFun hargs i
        · intro σ hσ hgr
          apply hspec.2 σ hσ
          intro i _
          have hargs : (fun j ↦ (args j).eval σ) = vals := by
            cases hgr
            rfl
          exact congrFun hargs i
      · simp only [hp, ↓reduceDIte]
        refine ⟨fun _ h ↦ (by cases h), fun σ _ hgr ↦ ?_⟩
        exact absurd (congrArg GroundAtom.pred hgr) hp

private lemma evalVerifier_of_extends {Dom : Type v} {Var : Type w}
    (v : Verifier Dom Var) (env : PartialEnv Var Dom) (σ : Var → Dom)
    (hext : PartialEnv.Extends env σ) (hbound : ∀ x ∈ v.vars, (env x).isSome) :
    PartialEnv.evalVerifier v env = some (v.eval σ) := by
  unfold PartialEnv.evalVerifier
  rw [Verifier.eval_eq_check]
  have h1 : ∀ i : Fin v.vars.length, (env (v.vars.get i)).isSome :=
    fun i ↦ hbound (v.vars.get i) (List.get_mem v.vars i)
  split_ifs
  congr 1
  congr 1
  funext i
  exact (hext (v.vars.get i) ((env (v.vars.get i)).get (h1 i))
    (Option.some_get (h1 i)).symm).symm

private lemma evalVerifier_eq_some_of_extends {Dom : Type v} {Var : Type w}
    {v : Verifier Dom Var} {env : PartialEnv Var Dom} {b : Bool}
    (hb : PartialEnv.evalVerifier v env = some b) {σ : Var → Dom}
    (hext : PartialEnv.Extends env σ) :
    v.eval σ = b := by
  unfold PartialEnv.evalVerifier at hb
  split_ifs at hb with h1
  injection hb with hval
  rw [← hval, Verifier.eval_eq_check]
  congr 1
  funext i
  exact hext (v.vars.get i) ((env (v.vars.get i)).get (h1 i)) (Option.some_get (h1 i)).symm

private lemma evalPosList_spec {Dom : Type v} {Var : Type w}
    (vs : List (Verifier Dom Var)) (env : PartialEnv Var Dom) (σ : Var → Dom)
    (hext : PartialEnv.Extends env σ) :
    (∀ b, PartialEnv.evalPosList env vs = some b → b = vs.all fun v ↦ v.eval σ) ∧
    ((∀ v ∈ vs, ∀ x ∈ v.vars, (env x).isSome) →
      PartialEnv.evalPosList env vs = some (vs.all fun v ↦ v.eval σ)) := by
  induction vs with
  | nil => exact ⟨fun b h ↦ by injection h with h'; exact h'.symm, fun _ ↦ rfl⟩
  | cons v vs ih =>
    refine ⟨?_, ?_⟩
    · intro b h
      unfold PartialEnv.evalPosList at h
      cases hv : PartialEnv.evalVerifier v env with
      | none => simp [hv] at h
      | some bv =>
        cases hr : PartialEnv.evalPosList env vs with
        | none => simp [hv, hr] at h
        | some br =>
          simp only [hv, hr, Option.some.injEq] at h
          rw [← h, List.all_cons, evalVerifier_eq_some_of_extends hv hext, ih.1 br hr]
    · intro hbound
      unfold PartialEnv.evalPosList
      rw [evalVerifier_of_extends v env σ hext (hbound v (by simp)),
        ih.2 (fun u hu ↦ hbound u (by simp [hu])), List.all_cons]

private lemma evalNegList_spec {Dom : Type v} {Var : Type w}
    (vs : List (Verifier Dom Var)) (env : PartialEnv Var Dom) (σ : Var → Dom)
    (hext : PartialEnv.Extends env σ) :
    (∀ b, PartialEnv.evalNegList env vs = some b → b = vs.all fun v ↦ !(v.eval σ)) ∧
    ((∀ v ∈ vs, ∀ x ∈ v.vars, (env x).isSome) →
      PartialEnv.evalNegList env vs = some (vs.all fun v ↦ !(v.eval σ))) := by
  induction vs with
  | nil => exact ⟨fun b h ↦ by injection h with h'; exact h'.symm, fun _ ↦ rfl⟩
  | cons v vs ih =>
    refine ⟨?_, ?_⟩
    · intro b h
      unfold PartialEnv.evalNegList at h
      cases hv : PartialEnv.evalVerifier v env with
      | none => simp [hv] at h
      | some bv =>
        cases hr : PartialEnv.evalNegList env vs with
        | none => simp [hv, hr] at h
        | some br =>
          simp only [hv, hr, Option.some.injEq] at h
          rw [← h, List.all_cons, evalVerifier_eq_some_of_extends hv hext, ih.1 br hr]
    · intro hbound
      unfold PartialEnv.evalNegList
      rw [evalVerifier_of_extends v env σ hext (hbound v (by simp)),
        ih.2 (fun u hu ↦ hbound u (by simp [hu])), List.all_cons]

/-! ### Dynamic CaVE constraint store (Definition 4.6, `theorem:CaVE`, `main.tex:361–369`) -/

/-- The ordered list of signed emitter goals `(E, true)` / `(E, false)` of a constraint handler. -/
def ConstraintHandler.emitterGoals {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) :
    List (PredAtom Pred arity Dom Var × Bool) :=
  h.posEmitters.map (·, true) ++ h.negEmitters.map (·, false)

/-- Iteratively match a list of signed emitter goals against emitted resolution events `t`,
producing all complete continuation environments. -/
def matchGoals {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v} {Var : Type w}
    [DecidableEq Pred] [DecidableEq Dom] [DecidableEq Var]
    (t : List (EmissionEvent Pred arity Dom)) :
    List (PredAtom Pred arity Dom Var × Bool) → List (PartialEnv Var Dom) →
    List (PartialEnv Var Dom)
  | [], envs => envs
  | (pat, b) :: rest, envs =>
    let nextEnvs := envs.flatMap fun env ↦
      t.filterMap fun ev ↦
        if ev.truth = b then PartialEnv.matchAtom pat ev.atom env else none
    matchGoals t rest nextEnvs

/-- Run the CaVE continuation constraint store for handler `h` on a resolution emission trace `t`,
returning `true` iff some matched emitter combination causes all verifiers to evaluate to `true`
(Definition 4.6, `theorem:CaVE`, `main.tex:361–369, 437–451`). -/
def ConstraintHandler.runContinuations {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Pred] [DecidableEq Dom] [DecidableEq Var]
    (h : ConstraintHandler Pred arity Dom Var)
    (t : List (EmissionEvent Pred arity Dom)) : Bool :=
  (matchGoals t h.emitterGoals [PartialEnv.empty]).any fun env ↦
    PartialEnv.evalVerifiers h.posVerifiers h.negVerifiers env == some true

/-- Declarative trigger condition: trace `t` contains all emitted literals for some assignment `σ`
whose verifiers hold. -/
def ConstraintHandler.StoreTriggered {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (t : List (EmissionEvent Pred arity Dom)) : Prop :=
  ∃ σ : Var → Dom,
    (∀ e ∈ h.posEmitters, ⟨e.ground σ, true⟩ ∈ t) ∧
    (∀ e ∈ h.negEmitters, ⟨e.ground σ, false⟩ ∈ t) ∧
    h.verifiersHold σ = true

private lemma matchGoals_spec {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Pred] [DecidableEq Dom] [DecidableEq Var]
    (t : List (EmissionEvent Pred arity Dom))
    (goals : List (PredAtom Pred arity Dom Var × Bool)) :
    ∀ envs : List (PartialEnv Var Dom),
    (∀ env' ∈ matchGoals t goals envs,
      ∃ env ∈ envs,
        (∀ y dy, env y = some dy → env' y = some dy) ∧
        (∀ g ∈ goals, ∀ x ∈ g.1.vars, (env' x).isSome) ∧
        (∀ σ, PartialEnv.Extends env' σ →
          PartialEnv.Extends env σ ∧ ∀ g ∈ goals, ⟨g.1.ground σ, g.2⟩ ∈ t)) ∧
    (∀ σ, (∃ env ∈ envs, PartialEnv.Extends env σ) →
      (∀ g ∈ goals, ⟨g.1.ground σ, g.2⟩ ∈ t) →
      ∃ env' ∈ matchGoals t goals envs, PartialEnv.Extends env' σ) := by
  induction goals with
  | nil =>
    intro envs
    exact ⟨fun env' h ↦ ⟨env', h, fun _ _ hx ↦ hx,
      fun _ hg ↦ absurd hg List.not_mem_nil,
      fun _ hσ ↦ ⟨hσ, fun _ hg ↦ absurd hg List.not_mem_nil⟩⟩,
      fun _ h _ ↦ h⟩
  | cons g rest ih =>
    rcases g with ⟨pat, b⟩
    intro envs
    let nextEnvs := envs.flatMap fun env ↦
      t.filterMap fun ev ↦
        if ev.truth = b then PartialEnv.matchAtom pat ev.atom env else none
    refine ⟨?_, ?_⟩
    · intro env' henv'
      rcases (ih nextEnvs).1 env' henv' with ⟨mid, hmid, hmono2, hbound2, hext2⟩
      rcases List.mem_flatMap.mp hmid with ⟨env, henv, hfilt⟩
      rcases List.mem_filterMap.mp hfilt with ⟨ev, hev, hmatch⟩
      split_ifs at hmatch with htruth
      rcases (PartialEnv.matchAtom_spec pat ev.atom env).1 mid hmatch with
        ⟨hmono1, hbound1, hext1⟩
      refine ⟨env, henv, fun y dy hy ↦ hmono2 y dy (hmono1 y dy hy), ?_, ?_⟩
      · intro g' hg' x hx
        simp only [List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · have hxmid := hbound1 x hx
          rcases Option.isSome_iff_exists.mp hxmid with ⟨dx, hdx⟩
          rw [hmono2 x dx hdx]
          rfl
        · exact hbound2 g' hg' x hx
      · intro σ hσ
        rcases hext2 σ hσ with ⟨hmidσ, hrest⟩
        rcases (hext1 σ).mp hmidσ with ⟨henvσ, hgr⟩
        refine ⟨henvσ, ?_⟩
        intro g' hg'
        simp only [List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · rwa [hgr, ← htruth]
        · exact hrest g' hg'
    · intro σ ⟨env, henv, hσ⟩ hall
      have hg : ⟨pat.ground σ, b⟩ ∈ t := hall (pat, b) (by simp)
      have hrest : ∀ g' ∈ rest, ⟨g'.1.ground σ, g'.2⟩ ∈ t := fun g' hg' ↦ hall g' (by simp [hg'])
      rcases (PartialEnv.matchAtom_spec pat (pat.ground σ) env).2 σ hσ rfl with
        ⟨mid, hmid, hmidσ⟩
      apply (ih nextEnvs).2 σ _ hrest
      refine ⟨mid, ?_, hmidσ⟩
      refine List.mem_flatMap.mpr ⟨env, henv, List.mem_filterMap.mpr ⟨⟨pat.ground σ, b⟩, hg, ?_⟩⟩
      simp [hmid]

/-- Exact soundness and completeness of the executable CaVE continuation store `runContinuations`
relative to `StoreTriggered` for any safe constraint handler over a nonempty domain. -/
theorem ConstraintHandler.runContinuations_eq_true_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Pred] [DecidableEq Dom] [DecidableEq Var]
    [Nonempty Dom]
    {h : ConstraintHandler Pred arity Dom Var} (hsafe : h.IsSafe)
    (t : List (EmissionEvent Pred arity Dom)) :
    h.runContinuations t = true ↔ h.StoreTriggered t := by
  obtain ⟨d₀⟩ := ‹Nonempty Dom›
  unfold ConstraintHandler.runContinuations ConstraintHandler.StoreTriggered
  rw [List.any_eq_true]
  constructor
  · rintro ⟨env, henv, hchk⟩
    have hchk' : PartialEnv.evalVerifiers h.posVerifiers h.negVerifiers env = some true :=
      beq_iff_eq.mp hchk
    let σ : Var → Dom := fun x ↦ (env x).getD d₀
    have hext : PartialEnv.Extends env σ := fun x d hx ↦ by simp [σ, hx]
    rcases (matchGoals_spec t h.emitterGoals [PartialEnv.empty]).1 env henv with
      ⟨_, _, _, _, hgoals⟩
    have hall := (hgoals σ hext).2
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro e he
      exact hall (e, true) (by simp [ConstraintHandler.emitterGoals, he])
    · intro e he
      exact hall (e, false) (by simp [ConstraintHandler.emitterGoals, he])
    · unfold PartialEnv.evalVerifiers at hchk'
      cases hp : PartialEnv.evalPosList env h.posVerifiers with
      | none => simp [hp] at hchk'
      | some bp =>
        cases hn : PartialEnv.evalNegList env h.negVerifiers with
        | none => simp [hp, hn] at hchk'
        | some bn =>
          simp only [hp, hn, Option.some.injEq] at hchk'
          have hbp := (evalPosList_spec h.posVerifiers env σ hext).1 bp hp
          have hbn := (evalNegList_spec h.negVerifiers env σ hext).1 bn hn
          rw [hbp, hbn] at hchk'
          rw [ConstraintHandler.verifiersHold_eq_true_iff]
          rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hchk'
          exact ⟨hchk'.1, fun v hv ↦ by simpa using hchk'.2 v hv⟩
  · rintro ⟨σ, hpos, hneg, hv⟩
    have hall : ∀ g ∈ h.emitterGoals, ⟨g.1.ground σ, g.2⟩ ∈ t := by
      intro g hg
      simp only [ConstraintHandler.emitterGoals, List.mem_append, List.mem_map] at hg
      rcases hg with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact hpos e he
      · exact hneg e he
    have hinit : ∃ env ∈ [PartialEnv.empty], PartialEnv.Extends env σ :=
      ⟨PartialEnv.empty, by simp, fun _ _ hx ↦ by cases hx⟩
    rcases (matchGoals_spec t h.emitterGoals [PartialEnv.empty]).2 σ hinit hall with
      ⟨env, henv, hext⟩
    rcases (matchGoals_spec t h.emitterGoals [PartialEnv.empty]).1 env henv with
      ⟨_, _, _, hbound, _⟩
    have hboundEm : ∀ x ∈ h.emitterVars, (env x).isSome := by
      intro x hx
      rcases (h.mem_emitterVars_iff x).mp hx with ⟨e, he, hxe⟩
      simp only [List.mem_append] at he
      rcases he with he | he
      · exact hbound (e, true) (by simp [ConstraintHandler.emitterGoals, he]) x hxe
      · exact hbound (e, false) (by simp [ConstraintHandler.emitterGoals, he]) x hxe
    have hsafe' := (ConstraintHandler.isSafe_iff h).mp hsafe
    have hboundPos : ∀ v ∈ h.posVerifiers, ∀ x ∈ v.vars, (env x).isSome := fun v hv x hx ↦
      hboundEm x (hsafe' x (List.mem_flatMap.mpr ⟨v, List.mem_append_left _ hv, hx⟩))
    have hboundNeg : ∀ v ∈ h.negVerifiers, ∀ x ∈ v.vars, (env x).isSome := fun v hv x hx ↦
      hboundEm x (hsafe' x (List.mem_flatMap.mpr ⟨v, List.mem_append_right _ hv, hx⟩))
    refine ⟨env, henv, beq_iff_eq.mpr ?_⟩
    unfold PartialEnv.evalVerifiers
    rw [(evalPosList_spec h.posVerifiers env σ hext).2 hboundPos,
      (evalNegList_spec h.negVerifiers env σ hext).2 hboundNeg]
    have hv' := (ConstraintHandler.verifiersHold_eq_true_iff h σ).mp hv
    have hpall : (h.posVerifiers.all fun v ↦ v.eval σ) = true :=
      List.all_eq_true.mpr hv'.1
    have hnall : (h.negVerifiers.all fun v ↦ !(v.eval σ)) = true :=
      List.all_eq_true.mpr fun v hv2 ↦ by simp [hv'.2 v hv2]
    simp [hpall, hnall]

/-- A resolution emission trace is consistent with interpretation `M` if every emitted truth value
matches `M`. -/
def TraceConsistent {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v}
    (t : List (EmissionEvent Pred arity Dom)) (M : Set (GroundAtom Pred arity Dom)) : Prop :=
  ∀ ev ∈ t, (ev.truth = true ↔ ev.atom ∈ M)

/-- A resolution emission trace is complete on atom set `S` for `M` if it is consistent with `M`
and emits a truth decision for every atom in `S`. -/
def TraceCompleteOn {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v}
    (t : List (EmissionEvent Pred arity Dom))
    (S : Set (GroundAtom Pred arity Dom)) (M : Set (GroundAtom Pred arity Dom)) : Prop :=
  TraceConsistent t M ∧ ∀ a ∈ S, ∃ b : Bool, ⟨a, b⟩ ∈ t

/-- Set of all ground atoms reachable by instantiating emitters of `h` in per-variable domains
`dom`. -/
def ConstraintHandler.relevantAtoms {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) (dom : Var → Set Dom) :
    Set (GroundAtom Pred arity Dom) :=
  {a | ∃ e ∈ h.posEmitters ++ h.negEmitters, ∃ σ : Var → Dom,
    (∀ x ∈ h.allVars, σ x ∈ dom x) ∧ e.ground σ = a}

/-- Early pruning / branch-termination soundness (`main.tex:307–309, 325`): once `runContinuations`
flags a violation on a trace prefix `t₁`, every extension `t₁ ++ t₂` also flags a violation, and
no model consistent with `t₁` can satisfy `h`. -/
theorem cave_early_pruning {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Pred] [DecidableEq Dom] [DecidableEq Var]
    [Nonempty Dom]
    {h : ConstraintHandler Pred arity Dom Var} (hsafe : h.IsSafe)
    {t₁ t₂ : List (EmissionEvent Pred arity Dom)}
    (htrig : h.runContinuations t₁ = true) :
    h.runContinuations (t₁ ++ t₂) = true ∧
    ∀ M, TraceConsistent t₁ M → h.Violated M := by
  rw [h.runContinuations_eq_true_iff hsafe] at htrig
  rcases htrig with ⟨σ, hpos, hneg, hv⟩
  refine ⟨?_, ?_⟩
  · rw [h.runContinuations_eq_true_iff hsafe]
    exact ⟨σ, fun e he ↦ List.mem_append_left _ (hpos e he),
      fun e he ↦ List.mem_append_left _ (hneg e he), hv⟩
  · intro M hcons
    rw [ConstraintHandler.violated_iff]
    refine ⟨σ, (ConstraintHandler.violatedAt_iff h M σ).mpr ⟨?_, hv⟩⟩
    rw [ConstraintHandler.emittersMatch_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      exact (hcons _ (hpos e he)).mp rfl
    · intro e he hmem
      have hff := (hcons _ (hneg e he)).mpr hmem
      cases hff

/-- Unconditional order independence of CaVE (`main.tex:445`, strictly generalizing the paper's
equivalence-relation condition): permuting the emission trace leaves `runContinuations` invariant
for arbitrary boolean verifiers. -/
theorem cave_order_independent {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Pred] [DecidableEq Dom] [DecidableEq Var]
    [Nonempty Dom]
    {h : ConstraintHandler Pred arity Dom Var} (hsafe : h.IsSafe)
    {t₁ t₂ : List (EmissionEvent Pred arity Dom)} (hperm : t₁.Perm t₂) :
    h.runContinuations t₁ = h.runContinuations t₂ := by
  rw [Bool.eq_iff_iff, h.runContinuations_eq_true_iff hsafe, h.runContinuations_eq_true_iff hsafe]
  unfold ConstraintHandler.StoreTriggered
  refine exists_congr fun σ ↦ and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact forall₂_congr fun e _ ↦ hperm.mem_iff
  · exact forall₂_congr fun e _ ↦ hperm.mem_iff

/-- Predicate CaVE soundness (`theorem:CaVE`, `main.tex:361–369, 437–451`): any violation reported
on a truthful trace implies that `M` violates the integrity constraint `h`. -/
theorem cave_sound {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Pred] [DecidableEq Dom] [DecidableEq Var]
    [Nonempty Dom]
    {h : ConstraintHandler Pred arity Dom Var} (hsafe : h.IsSafe)
    {t : List (EmissionEvent Pred arity Dom)} {M : Set (GroundAtom Pred arity Dom)}
    (hcons : TraceConsistent t M) (htrig : h.runContinuations t = true) :
    h.Violated M :=
  (cave_early_pruning hsafe htrig (t₂ := [])).2 M hcons

/-- Predicate CaVE equivalence to Grounded CaVE under complete resolution (`theorem:CaVE`,
`main.tex:361–369, 437–451`): when a finite-domain resolution trace `t` is complete for `M` over
`h`'s relevant ground atoms, `runContinuations h t = false` iff `M` satisfies `h` iff `M` satisfies
every propositional integrity constraint in Grounded CaVE (`h.groundAll`). -/
theorem cave_equiv_grounded {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    [DecidableEq Pred] [DecidableEq Dom] [DecidableEq Var] [Fintype Dom] [Nonempty Dom]
    {h : ConstraintHandler Pred arity Dom Var} (hsafe : h.IsSafe)
    (d₀ : Dom) {t : List (EmissionEvent Pred arity Dom)}
    {M : Set (GroundAtom Pred arity Dom)}
    (hcomp : TraceCompleteOn t (h.relevantAtoms (fun _ ↦ Set.univ)) M) :
    h.runContinuations t = false ↔
      (h.Satisfied M ∧ ∀ c ∈ h.groundAll (fun _ ↦ Finset.univ) d₀, c.Satisfied M) := by
  have htrig_iff : h.runContinuations t = true ↔ h.Violated M := by
    rw [h.runContinuations_eq_true_iff hsafe]
    constructor
    · intro hst
      exact cave_sound hsafe hcomp.1 ((h.runContinuations_eq_true_iff hsafe t).mpr hst)
    · intro hviol
      rcases (ConstraintHandler.violated_iff h M).mp hviol with ⟨σ, hvat⟩
      rcases (ConstraintHandler.violatedAt_iff h M σ).mp hvat with ⟨hmatch, hv⟩
      rcases (ConstraintHandler.emittersMatch_iff h M σ).mp hmatch with ⟨hpos, hneg⟩
      refine ⟨σ, ?_, ?_, hv⟩
      · intro e he
        have hrel : e.ground σ ∈ h.relevantAtoms (fun _ ↦ Set.univ) :=
          ⟨e, List.mem_append_left _ he, σ, fun _ _ ↦ trivial, rfl⟩
        rcases hcomp.2 _ hrel with ⟨b, hb⟩
        have hbtrue : b = true := (hcomp.1 _ hb).mpr (hpos e he)
        rwa [hbtrue] at hb
      · intro e he
        have hrel : e.ground σ ∈ h.relevantAtoms (fun _ ↦ Set.univ) :=
          ⟨e, List.mem_append_right _ he, σ, fun _ _ ↦ trivial, rfl⟩
        rcases hcomp.2 _ hrel with ⟨b, hb⟩
        cases b with
        | false => exact hb
        | true => exact absurd ((hcomp.1 _ hb).mp rfl) (hneg e he)
  have hground := grounded_cave_satisfied_univ_iff h d₀ M
  rw [Bool.eq_false_iff, ne_eq, htrig_iff, ← ConstraintHandler.satisfied_iff_not_violated]
  exact ⟨fun hsat ↦ ⟨hsat, hground.mp hsat⟩, fun ⟨hsat, _⟩ ↦ hsat⟩

/-! ### Single-slot sequential binding vs. verifier symmetry (`main.tex:445, 789`) -/

/-- Single-slot sequential evaluation of a 2-tuple verifier `ver : τ → τ → Bool` on an ordered pair
of emitted tuples `(a, b)` (modeling binding emission 1 strictly to slot 1 and emission 2 strictly
to slot 2, without spawning the reverse continuation). -/
def evalSequentialTwo {τ : Type*} (ver : τ → τ → Bool) (a b : τ) : Bool :=
  ver a b

/-- Under single-slot sequential binding, emission order does not affect the result whenever the
verifier predicate is symmetric (including equality and equivalence relations, `main.tex:445`). -/
theorem evalSequentialTwo_comm_of_symm {τ : Type*} {ver : τ → τ → Bool}
    (hsym : ∀ a b, ver a b = ver b a) (a b : τ) :
    evalSequentialTwo ver a b = evalSequentialTwo ver b a :=
  hsym a b

/-- Counterexample showing that single-slot sequential binding IS order-dependent on the paper's
own Knight's Tour constraint `s₂ = s₁ + 1 ∧ ¬directions(x₁, x₂, y₁, y₂)` (`main.tex:650–660`),
whereas the multi-continuation CaVE store `runContinuations` is unconditionally order-independent
(`cave_order_independent`). -/
theorem evalSequentialTwo_not_comm_knight :
    let ver : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → Bool := fun p₁ p₂ ↦
      decide (p₂.1 = p₁.1 + 1) &&
      !decide (((p₂.2.1 - p₁.2.1).natAbs = 2 ∧ (p₂.2.2 - p₁.2.2).natAbs = 1) ∨
               ((p₂.2.1 - p₁.2.1).natAbs = 1 ∧ (p₂.2.2 - p₁.2.2).natAbs = 2))
    evalSequentialTwo ver (1, 1, 1) (2, 2, 2) = true ∧
    evalSequentialTwo ver (2, 2, 2) (1, 1, 1) = false := by
  decide

/-! ### Concrete Section 5.1 & 4-Queens non-vacuity witness (`main.tex:258, 479–508`) -/

/-- Predicate symbol for the Section 5.1 n-queens row-attack example (`main.tex:479`). -/
inductive QueenPred : Type where
  | queen
  deriving DecidableEq

/-- Arity of `QueenPred`: binary predicate `queen(x, y)`. -/
@[expose]
def queenArity : QueenPred → ℕ
  | .queen => 2

/-- Variables `{x, y, u, v}` of the row-attack constraint (`main.tex:479`). -/
inductive QueenVar : Type where
  | x | y | u | v
  deriving DecidableEq

/-- Helper constructing a 2-element tuple `Fin 2 → α`. -/
def pairArgs {α : Type*} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- The n-queens row-attack constraint handler
`(constrainto [(queen x y) (queen u v)] [(= x u) (not (= y v))])` (`main.tex:479`). -/
def nqueensRowHandler : ConstraintHandler QueenPred queenArity (Fin 4) QueenVar where
  posEmitters :=
    [⟨.queen, pairArgs (.var .x) (.var .y)⟩, ⟨.queen, pairArgs (.var .u) (.var .v)⟩]
  negEmitters := []
  posVerifiers := [Verifier.eq .x .u]
  negVerifiers := [Verifier.eq .y .v]

private lemma queenAtom_ground_eq_iff (v₁ v₂ : QueenVar) (a b : Fin 4) (σ : QueenVar → Fin 4) :
    (PredAtom.mk (arity := queenArity) .queen (pairArgs (Term.var v₁) (Term.var v₂))).ground σ =
      ⟨.queen, pairArgs a b⟩ ↔ σ v₁ = a ∧ σ v₂ = b := by
  constructor
  · intro h
    have hargs : (fun i ↦ (pairArgs (Term.var (Dom := Fin 4) v₁) (Term.var v₂) i).eval σ) =
        pairArgs a b := by
      injection h
    exact ⟨by simpa [pairArgs] using congrFun hargs ⟨0, by decide⟩,
      by simpa [pairArgs] using congrFun hargs ⟨1, by decide⟩⟩
  · rintro ⟨h1, h2⟩
    change GroundAtom.mk QueenPred.queen _ = GroundAtom.mk QueenPred.queen _
    congr 1
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ => simp [pairArgs, h1]
    | 1, _ => simp [pairArgs, h2]

/-- Concrete witness for Section 5.1 (`main.tex:479–508`): `nqueensRowHandler` is safe;
on `(1, 3)` and `(2, 4)` (represented 0-indexed as `(0, 2)` and `(1, 3)` in `Fin 4`) the
continuation store evaluates to `false` (no conflict), while on `(1, 3)` and `(1, 4)` (`(0, 2)`
and `(0, 3)`) it detects the row conflict in either emission order. -/
theorem nqueens_row_cave_witness :
    nqueensRowHandler.IsSafe ∧
    nqueensRowHandler.runContinuations
      [⟨⟨.queen, pairArgs 0 2⟩, true⟩, ⟨⟨.queen, pairArgs 1 3⟩, true⟩] = false ∧
    nqueensRowHandler.runContinuations
      [⟨⟨.queen, pairArgs 0 2⟩, true⟩, ⟨⟨.queen, pairArgs 0 3⟩, true⟩] = true ∧
    nqueensRowHandler.runContinuations
      [⟨⟨.queen, pairArgs 0 3⟩, true⟩, ⟨⟨.queen, pairArgs 0 2⟩, true⟩] = true := by
  have hsafe : nqueensRowHandler.IsSafe := by
    rw [ConstraintHandler.isSafe_iff]
    intro q hq
    rw [ConstraintHandler.mem_emitterVars_iff]
    simp only [nqueensRowHandler, List.cons_append, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, Verifier.eq_vars, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨⟨.queen, pairArgs (Term.var .x) (Term.var .y)⟩, Or.inl rfl,
        (PredAtom.mem_vars_iff _ _).mpr ⟨⟨0, by decide⟩, by simp [pairArgs]⟩⟩
    · exact ⟨⟨.queen, pairArgs (Term.var .u) (Term.var .v)⟩, Or.inr rfl,
        (PredAtom.mem_vars_iff _ _).mpr ⟨⟨0, by decide⟩, by simp [pairArgs]⟩⟩
    · exact ⟨⟨.queen, pairArgs (Term.var .x) (Term.var .y)⟩, Or.inl rfl,
        (PredAtom.mem_vars_iff _ _).mpr ⟨⟨1, by decide⟩, by simp [pairArgs]⟩⟩
    · exact ⟨⟨.queen, pairArgs (Term.var .u) (Term.var .v)⟩, Or.inr rfl,
        (PredAtom.mem_vars_iff _ _).mpr ⟨⟨1, by decide⟩, by simp [pairArgs]⟩⟩
  have hno : nqueensRowHandler.runContinuations
      [⟨⟨.queen, pairArgs 0 2⟩, true⟩, ⟨⟨.queen, pairArgs 1 3⟩, true⟩] = false := by
    rw [Bool.eq_false_iff, ne_eq, nqueensRowHandler.runContinuations_eq_true_iff hsafe]
    rintro ⟨σ, hpos, _, hv⟩
    rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
    have hxu : σ .x = σ .u :=
      (Verifier.eval_eq_iff .x .u σ).mp (hv.1 (Verifier.eq .x .u) (by simp [nqueensRowHandler]))
    have hyv : σ .y ≠ σ .v := by
      intro heq
      have htr := (Verifier.eval_eq_iff .y .v σ).mpr heq
      have hfl := hv.2 (Verifier.eq .y .v) (by simp [nqueensRowHandler])
      rw [htr] at hfl
      cases hfl
    have h1 := hpos ⟨.queen, pairArgs (Term.var .x) (Term.var .y)⟩ (by simp [nqueensRowHandler])
    have h2 := hpos ⟨.queen, pairArgs (Term.var .u) (Term.var .v)⟩ (by simp [nqueensRowHandler])
    simp only [List.mem_cons, List.not_mem_nil, or_false, EmissionEvent.mk.injEq,
      and_true] at h1 h2
    rw [queenAtom_ground_eq_iff, queenAtom_ground_eq_iff] at h1 h2
    rcases h1 with ⟨hx0, hy2⟩ | ⟨hx1, hy3⟩ <;> rcases h2 with ⟨hu0, hv2⟩ | ⟨hu1, hv3⟩
    · exact hyv (hy2.trans hv2.symm)
    · exact absurd (hx0.symm.trans (hxu.trans hu1)) (by decide)
    · exact absurd (hx1.symm.trans (hxu.trans hu0)) (by decide)
    · exact hyv (hy3.trans hv3.symm)
  have hconflict : nqueensRowHandler.runContinuations
      [⟨⟨.queen, pairArgs 0 2⟩, true⟩, ⟨⟨.queen, pairArgs 0 3⟩, true⟩] = true := by
    rw [nqueensRowHandler.runContinuations_eq_true_iff hsafe]
    let σ : QueenVar → Fin 4
      | .x => 0
      | .y => 2
      | .u => 0
      | .v => 3
    refine ⟨σ, ?_, by simp [nqueensRowHandler], ?_⟩
    · intro e he
      simp only [nqueensRowHandler, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [List.mem_cons, EmissionEvent.mk.injEq, and_true]
        left
        exact (queenAtom_ground_eq_iff .x .y 0 2 σ).mpr ⟨rfl, rfl⟩
      · simp only [List.mem_cons, EmissionEvent.mk.injEq, and_true]
        right
        left
        exact (queenAtom_ground_eq_iff .u .v 0 3 σ).mpr ⟨rfl, rfl⟩
    · rw [ConstraintHandler.verifiersHold_eq_true_iff]
      refine ⟨?_, ?_⟩
      · intro v hv
        simp only [nqueensRowHandler, List.mem_singleton] at hv
        subst hv
        exact (Verifier.eval_eq_iff .x .u σ).mpr rfl
      · intro v hv
        simp only [nqueensRowHandler, List.mem_singleton] at hv
        subst hv
        rw [Bool.eq_false_iff, ne_eq, Verifier.eval_eq_iff]
        decide
  exact ⟨hsafe, hno, hconflict,
    (cave_order_independent hsafe (List.Perm.swap _ _ [])).symm.trans hconflict⟩

/-- Section 5.1 `constraint-constructor` continuation-wrapping witness (`main.tex:485–508`):
before all emitter variables are wrapped, `evalVerifiers` returns `none` (unbound variables);
wrapping `(x, y) ↦ (0, 2)` and `(u, v) ↦ (1, 3)` evaluates the row-attack verifiers to
`some false`, whereas wrapping `(0, 2)` and `(0, 3)` evaluates to `some true`. -/
theorem wrap_nqueens_example :
    PartialEnv.evalVerifiers nqueensRowHandler.posVerifiers nqueensRowHandler.negVerifiers
      (PartialEnv.wrap [(.x, (0 : Fin 4)), (.y, 2)] PartialEnv.empty) = none ∧
    PartialEnv.evalVerifiers nqueensRowHandler.posVerifiers nqueensRowHandler.negVerifiers
      (PartialEnv.wrap [(.u, (1 : Fin 4)), (.v, 3)]
        (PartialEnv.wrap [(.x, 0), (.y, 2)] PartialEnv.empty)) = some false ∧
    PartialEnv.evalVerifiers nqueensRowHandler.posVerifiers nqueensRowHandler.negVerifiers
      (PartialEnv.wrap [(.u, (0 : Fin 4)), (.v, 3)]
        (PartialEnv.wrap [(.x, 0), (.y, 2)] PartialEnv.empty)) = some true := by
  refine ⟨?_, ?_, ?_⟩
  · let env : PartialEnv QueenVar (Fin 4) :=
      PartialEnv.wrap [(.x, 0), (.y, 2)] PartialEnv.empty
    have hnone : PartialEnv.evalVerifier (Verifier.eq (Dom := Fin 4) QueenVar.x QueenVar.u) env =
        none := by
      unfold PartialEnv.evalVerifier
      split_ifs with hall
      · have h1 := hall ⟨1, by simp⟩
        simp [env, PartialEnv.wrap, PartialEnv.empty] at h1
      · rfl
    simp [nqueensRowHandler, PartialEnv.evalVerifiers, PartialEnv.evalPosList, env, hnone]
  · let env : PartialEnv QueenVar (Fin 4) := PartialEnv.wrap [(.u, 1), (.v, 3)]
      (PartialEnv.wrap [(.x, 0), (.y, 2)] PartialEnv.empty)
    let σ : QueenVar → Fin 4
      | .x => 0 | .y => 2 | .u => 1 | .v => 3
    have hext : PartialEnv.Extends env σ := by
      intro q d hq
      cases q <;> injection hq
    have hbound : ∀ q, (env q).isSome := by
      intro q
      cases q <;> rfl
    unfold PartialEnv.evalVerifiers
    rw [(evalPosList_spec _ env σ hext).2 (fun _ _ q _ ↦ hbound q),
      (evalNegList_spec _ env σ hext).2 (fun _ _ q _ ↦ hbound q)]
    have hxu : (Verifier.eq (Dom := Fin 4) QueenVar.x QueenVar.u).eval σ = false := by
      rw [Bool.eq_false_iff, ne_eq, Verifier.eval_eq_iff]; decide
    simp [nqueensRowHandler, hxu]
  · let env : PartialEnv QueenVar (Fin 4) := PartialEnv.wrap [(.u, 0), (.v, 3)]
      (PartialEnv.wrap [(.x, 0), (.y, 2)] PartialEnv.empty)
    let σ : QueenVar → Fin 4
      | .x => 0 | .y => 2 | .u => 0 | .v => 3
    have hext : PartialEnv.Extends env σ := by
      intro q d hq
      cases q <;> injection hq
    have hbound : ∀ q, (env q).isSome := by
      intro q
      cases q <;> rfl
    unfold PartialEnv.evalVerifiers
    rw [(evalPosList_spec _ env σ hext).2 (fun _ _ q _ ↦ hbound q),
      (evalNegList_spec _ env σ hext).2 (fun _ _ q _ ↦ hbound q)]
    have hxu : (Verifier.eq (Dom := Fin 4) QueenVar.x QueenVar.u).eval σ = true :=
      (Verifier.eval_eq_iff .x .u σ).mpr rfl
    have hyv : (Verifier.eq (Dom := Fin 4) QueenVar.y QueenVar.v).eval σ = false := by
      rw [Bool.eq_false_iff, ne_eq, Verifier.eval_eq_iff]; decide
    simp [nqueensRowHandler, hxu, hyv]

end Papers.arxiv_2607_21207

end
