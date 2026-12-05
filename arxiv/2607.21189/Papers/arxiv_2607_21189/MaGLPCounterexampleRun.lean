module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Shapiro, "GLP: A Grassroots,
   Multiagent, Concurrent, Logic Programming Language for AI", arXiv:2607.21189,
   https://arxiv.org/abs/2607.21189, DOI: https://doi.org/10.4204/EPTCS.450.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21189.MaGLPDeduction

import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Eager Composition Counterexample: Program and maGLP Trace (Formalization Note)

This module defines the 6-clause SRSW GLP program `ceProgram` and joint-SO initial 2-agent
configuration `ceInitConfig` (with combined flat initial goal `ceFlatInitGoal`), and constructs
the proper 9-step `MaGLPRun` witnessing `ce_maglp_reaches_p2`.

The companion module `MaGLPCounterexample` proves that no proper literal `CGLPRun` (using eager
composition `σ' = σ ∘ σ̂?` and `first_clause`) from `ceFlatInitGoal` can ever reach `p2`,
establishing `maglp_eager_comp_blocks_literal_cglp_simulation`.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

section CounterexampleRun

/-- Application function symbols for the 6-clause eager-composition counterexample. -/
inductive CEAppFn : ℕ → Type
  | a : CEAppFn 0
  | f : CEAppFn 1
  | h1 : CEAppFn 1
  | h : CEAppFn 1
  deriving DecidableEq

/-- Application predicate symbols for the 6-clause eager-composition counterexample. -/
inductive CEAppRel : ℕ → Type
  | k1 : CEAppRel 2
  | k2 : CEAppRel 3
  | fail : CEAppRel 3
  | g0 : CEAppRel 1
  | g : CEAppRel 1
  | p1 : CEAppRel 0
  | p2 : CEAppRel 1
  deriving DecidableEq

/-- Two-agent `MaGLPLang` instance for the eager-composition witness. -/
abbrev CELang := MaGLPLang (Fin 2) CEAppFn CEAppRel
/-- Agent-variable type for the eager-composition witness. -/
abbrev CEVar := AgentVar (Fin 2) ℕ

/-- Constant term `a` in `CELang`. -/
@[expose] def ceA {α : Type*} : CELang.Term α := Term.func (.app CEAppFn.a) Fin.elim0
/-- Unary term `f(t)` in `CELang`. -/
@[expose] def ceF {α : Type*} (t : CELang.Term α) : CELang.Term α :=
  Term.func (.app CEAppFn.f) ![t]
/-- Unary term `h1(t)` in `CELang`. -/
@[expose] def ceH1 {α : Type*} (t : CELang.Term α) : CELang.Term α :=
  Term.func (.app CEAppFn.h1) ![t]
/-- Unary term `h(t)` in `CELang`. -/
@[expose] def ceH {α : Type*} (t : CELang.Term α) : CELang.Term α :=
  Term.func (.app CEAppFn.h) ![t]

/-- Binary atom `k1(t₁, t₂)` in `CELang`. -/
@[expose, simps] def ceK1 {α : Type*} (t₁ t₂ : CELang.Term α) : Atom CELang α :=
  ⟨2, .app CEAppRel.k1, ![t₁, t₂]⟩
/-- Ternary atom `k2(t₁, t₂, t₃)` in `CELang`. -/
@[expose, simps] def ceK2 {α : Type*} (t₁ t₂ t₃ : CELang.Term α) : Atom CELang α :=
  ⟨3, .app CEAppRel.k2, ![t₁, t₂, t₃]⟩
/-- Ternary atom `fail(t₁, t₂, t₃)` in `CELang`. -/
@[expose, simps] def ceFail {α : Type*} (t₁ t₂ t₃ : CELang.Term α) : Atom CELang α :=
  ⟨3, .app CEAppRel.fail, ![t₁, t₂, t₃]⟩
/-- Unary atom `g0(t)` in `CELang`. -/
@[expose, simps] def ceG0 {α : Type*} (t : CELang.Term α) : Atom CELang α :=
  ⟨1, .app CEAppRel.g0, ![t]⟩
/-- Unary atom `g(t)` in `CELang`. -/
@[expose, simps] def ceG {α : Type*} (t : CELang.Term α) : Atom CELang α :=
  ⟨1, .app CEAppRel.g, ![t]⟩
/-- Nullary atom `p1` in `CELang`. -/
@[expose, simps] def ceP1 {α : Type*} : Atom CELang α :=
  ⟨0, .app CEAppRel.p1, Fin.elim0⟩
/-- Unary atom `p2(t)` in `CELang`. -/
@[expose, simps] def ceP2 {α : Type*} (t : CELang.Term α) : Atom CELang α :=
  ⟨1, .app CEAppRel.p2, ![t]⟩

/-- Template variable 0 for `ceProgram` clauses. -/
abbrev ceV0 : CEVar := .fresh 0 0
/-- Template variable 1 for `ceProgram` clauses. -/
abbrev ceV1 : CEVar := .fresh 0 1
/-- Template variable 2 for `ceProgram` clauses. -/
abbrev ceV2 : CEVar := .fresh 0 2

/-- Clause 0 of `ceProgram`: `k1(X, h1(X?))`. -/
abbrev ceCl0 : Clause CELang (GLPVar CEVar) :=
  ⟨ceK1 (Term.var (.writer ceV0)) (ceH1 (Term.var (.reader ceV0))), []⟩
/-- Clause 1 of `ceProgram`: `k2(X?, h1(f(Y)), Z?) :- fail(X, Y?, Z)`. -/
abbrev ceCl1 : Clause CELang (GLPVar CEVar) :=
  ⟨ceK2 (Term.var (.reader ceV0)) (ceH1 (ceF (Term.var (.writer ceV1)))) (Term.var (.reader ceV2)),
   [ceFail (Term.var (.writer ceV0)) (Term.var (.reader ceV1)) (Term.var (.writer ceV2))]⟩
/-- Clause 2 of `ceProgram`: `k2(a, h1(X), h(X?))`. -/
abbrev ceCl2 : Clause CELang (GLPVar CEVar) :=
  ⟨ceK2 ceA (ceH1 (Term.var (.writer ceV0))) (ceH (Term.var (.reader ceV0))), []⟩
/-- Clause 3 of `ceProgram`: `g0(h(X)) :- g(X?)`. -/
abbrev ceCl3 : Clause CELang (GLPVar CEVar) :=
  ⟨ceG0 (ceH (Term.var (.writer ceV0))), [ceG (Term.var (.reader ceV0))]⟩
/-- Clause 4 of `ceProgram`: `g(f(a)) :- p1`. -/
abbrev ceCl4 : Clause CELang (GLPVar CEVar) :=
  ⟨ceG (ceF ceA), [ceP1]⟩
/-- Clause 5 of `ceProgram`: `g(f(X)) :- p2(X?)`. -/
abbrev ceCl5 : Clause CELang (GLPVar CEVar) :=
  ⟨ceG (ceF (Term.var (.writer ceV0))), [ceP2 (Term.var (.reader ceV0))]⟩

theorem ce_vars_a {α : Type*} : termVars (ceA : CELang.Term α) = [] := rfl

theorem ce_vars_f {α : Type*} (t : CELang.Term α) : termVars (ceF t) = termVars t := by
  change termVars t ++ [] = termVars t; simp

theorem ce_vars_h1 {α : Type*} (t : CELang.Term α) : termVars (ceH1 t) = termVars t := by
  change termVars t ++ [] = termVars t; simp

theorem ce_vars_h {α : Type*} (t : CELang.Term α) : termVars (ceH t) = termVars t := by
  change termVars t ++ [] = termVars t; simp

theorem ce_vars_k1 {α : Type*} (t₁ t₂ : CELang.Term α) :
    (ceK1 t₁ t₂).vars = termVars t₁ ++ termVars t₂ := by
  change (List.finRange 2).flatMap (fun i => termVars (![t₁, t₂] i)) = _
  simp [List.finRange_succ, List.finRange_zero]

theorem ce_vars_k2 {α : Type*} (t₁ t₂ t₃ : CELang.Term α) :
    (ceK2 t₁ t₂ t₃).vars = termVars t₁ ++ termVars t₂ ++ termVars t₃ := by
  change (List.finRange 3).flatMap (fun i => termVars (![t₁, t₂, t₃] i)) = _
  simp [List.finRange_succ, List.finRange_zero, List.append_assoc]

theorem ce_vars_fail {α : Type*} (t₁ t₂ t₃ : CELang.Term α) :
    (ceFail t₁ t₂ t₃).vars = termVars t₁ ++ termVars t₂ ++ termVars t₃ := by
  change (List.finRange 3).flatMap (fun i => termVars (![t₁, t₂, t₃] i)) = _
  simp [List.finRange_succ, List.finRange_zero, List.append_assoc]

theorem ce_vars_g0 {α : Type*} (t : CELang.Term α) : (ceG0 t).vars = termVars t := by
  change (List.finRange 1).flatMap (fun i => termVars (![t] i)) = _
  simp [List.finRange_succ, List.finRange_zero]

theorem ce_vars_g {α : Type*} (t : CELang.Term α) : (ceG t).vars = termVars t := by
  change (List.finRange 1).flatMap (fun i => termVars (![t] i)) = _
  simp [List.finRange_succ, List.finRange_zero]

theorem ce_vars_p1 {α : Type*} : (ceP1 : Atom CELang α).vars = [] := rfl

theorem ce_vars_p2 {α : Type*} (t : CELang.Term α) : (ceP2 t).vars = termVars t := by
  change (List.finRange 1).flatMap (fun i => termVars (![t] i)) = _
  simp [List.finRange_succ, List.finRange_zero]

theorem ce_atom_args_eq {k : ℕ} {r : CELang.Relations k}
    {as bs : Fin k → CELang.Term (GLPVar CEVar)}
    (h : (⟨k, r, as⟩ : Atom CELang (GLPVar CEVar)) = ⟨k, r, bs⟩) (i : Fin k) :
    as i = bs i := by
  simp only [Atom.mk.injEq, heq_eq_eq, true_and] at h
  exact congrFun h i

/-- The 6-clause SRSW GLP program witnessing the eager-composition gap between maGLP and
literal `CGLPRun`. -/
@[expose, simps] def ceProgram : GLPProgram CELang CEVar where
  clauses := [ceCl0, ceCl1, ceCl2, ceCl3, ceCl4, ceCl5]
  srsw := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [Clause.satisfiesSRSW_iff]
      refine ⟨?_, ?_⟩
      · rw [Clause.satisfiesSO_iff]
        simp [ce_vars_k1, ce_vars_k2, ce_vars_fail, ce_vars_g0,
          ce_vars_g, ce_vars_p1, ce_vars_p2, ce_vars_a, ce_vars_f, ce_vars_h1, ce_vars_h]
      · intro v
        cases v <;>
          simp only [Clause.vars_mk, goalVars_cons, goalVars_nil, ce_vars_k1, ce_vars_k2,
            ce_vars_fail, ce_vars_g0, ce_vars_g, ce_vars_p1, ce_vars_p2, ce_vars_a, ce_vars_f,
            ce_vars_h1, ce_vars_h, termVars_var, GLPVar.pair_writer, GLPVar.pair_reader,
            List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
            GLPVar.writer.injEq, GLPVar.reader.injEq, reduceCtorEq, or_false, false_or]
        all_goals tauto

/-- Shared variable `v` owned by Agent 1 in `ceInitConfig`. -/
abbrev ceXV : CEVar := .fresh 1 10
/-- Shared variable `u1` owned by Agent 0 in `ceInitConfig`. -/
abbrev ceXU1 : CEVar := .fresh 0 11
/-- Shared variable `u` owned by Agent 0 in `ceInitConfig`. -/
abbrev ceXU : CEVar := .fresh 0 12

/-- Initial 2-agent configuration with Agent 0 holding `[k1(f(v?), u1), g0(u?)]` and Agent 1
holding `[k2(v, u1?, u)]`. -/
@[expose] def ceInitConfig :
    Config (Finset.univ : Finset (Fin 2)) (MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ) :=
  fun p =>
    if p.1 = 0 then
      { res := ⟨[⟨0, ceK1 (ceF (Term.var (.reader ceXV))) (Term.var (.writer ceXU1))⟩,
                 ⟨1, ceG0 (Term.var (.reader ceXU))⟩], ReaderSubst.empty⟩
        netOutVar := .owned 0 .netOut
        netInVar := .owned 0 .netIn
        userInVar := .owned 0 .userIn
        materialized := true
        lastAction := none }
    else
      { res := ⟨[⟨2, ceK2 (Term.var (.writer ceXV)) (Term.var (.reader ceXU1))
                   (Term.var (.writer ceXU))⟩], ReaderSubst.empty⟩
        netOutVar := .owned 1 .netOut
        netInVar := .owned 1 .netIn
        userInVar := .owned 1 .userIn
        materialized := true
        lastAction := none }

/-- Combined flat initial goal `[k1(f(v?), u1), g0(u?), k2(v, u1?, u)]`. -/
@[expose] def ceFlatInitGoal : IdGoal CELang CEVar ℕ :=
  [⟨0, ceK1 (ceF (Term.var (.reader ceXV))) (Term.var (.writer ceXU1))⟩,
   ⟨1, ceG0 (Term.var (.reader ceXU))⟩,
   ⟨2, ceK2 (Term.var (.writer ceXV)) (Term.var (.reader ceXU1)) (Term.var (.writer ceXU))⟩]

theorem ceFlatInitGoal_eq_list :
    ceFlatInitGoal =
      [⟨0, ceK1 (ceF (Term.var (.reader ceXV))) (Term.var (.writer ceXU1))⟩,
       ⟨1, ceG0 (Term.var (.reader ceXU))⟩,
       ⟨2, ceK2 (Term.var (.writer ceXV)) (Term.var (.reader ceXU1)) (Term.var (.writer ceXU))⟩] :=
  rfl

theorem ceFlatInitGoal_so : GoalSatisfiesSO (idGoalToGoal ceFlatInitGoal) := by
  rw [goalSatisfiesSO_iff]
  simp [ceFlatInitGoal, ce_vars_k1, ce_vars_k2, ce_vars_g0, ce_vars_f]

/-! ### Helper lemmas for MGU construction and term analysis -/

theorem ce_subst_a {σ : GLPVar CEVar → CELang.Term (GLPVar CEVar)} :
    (ceA : CELang.Term (GLPVar CEVar)).subst σ = ceA := by
  simp only [ceA, Term.subst]; congr 1; funext i; exact Fin.elim0 i

theorem ce_subst_f {σ : GLPVar CEVar → CELang.Term (GLPVar CEVar)}
    (t : CELang.Term (GLPVar CEVar)) : (ceF t).subst σ = ceF (t.subst σ) := by
  simp only [ceF, Term.subst]; congr 1; funext i; fin_cases i; rfl

theorem ce_subst_h1 {σ : GLPVar CEVar → CELang.Term (GLPVar CEVar)}
    (t : CELang.Term (GLPVar CEVar)) : (ceH1 t).subst σ = ceH1 (t.subst σ) := by
  simp only [ceH1, Term.subst]; congr 1; funext i; fin_cases i; rfl

theorem ce_subst_h {σ : GLPVar CEVar → CELang.Term (GLPVar CEVar)}
    (t : CELang.Term (GLPVar CEVar)) : (ceH t).subst σ = ceH (t.subst σ) := by
  simp only [ceH, Term.subst]; congr 1; funext i; fin_cases i; rfl

theorem ce_relabel_a {f : GLPVar CEVar → GLPVar CEVar} :
    (ceA : CELang.Term (GLPVar CEVar)).relabel f = ceA := by
  simp only [ceA, Term.relabel]; congr 1; funext i; exact Fin.elim0 i

theorem ce_relabel_f {f : GLPVar CEVar → GLPVar CEVar} (t : CELang.Term (GLPVar CEVar)) :
    (ceF t).relabel f = ceF (t.relabel f) := by
  simp only [ceF, Term.relabel]; congr 1; funext i; fin_cases i; rfl

theorem ce_relabel_h1 {f : GLPVar CEVar → GLPVar CEVar} (t : CELang.Term (GLPVar CEVar)) :
    (ceH1 t).relabel f = ceH1 (t.relabel f) := by
  simp only [ceH1, Term.relabel]; congr 1; funext i; fin_cases i; rfl

theorem ce_relabel_h {f : GLPVar CEVar → GLPVar CEVar} (t : CELang.Term (GLPVar CEVar)) :
    (ceH t).relabel f = ceH (t.relabel f) := by
  simp only [ceH, Term.relabel]; congr 1; funext i; fin_cases i; rfl

theorem ce_subst_k1 {σ : GLPVar CEVar → CELang.Term (GLPVar CEVar)} (t₁ t₂) :
    (ceK1 t₁ t₂).subst σ = ceK1 (t₁.subst σ) (t₂.subst σ) := by
  change Atom.mk (L := CELang) 2 (MaGLPRel.app CEAppRel.k1) _ =
    Atom.mk (L := CELang) 2 (MaGLPRel.app CEAppRel.k1) _
  congr 1; funext i; fin_cases i <;> rfl

theorem ce_subst_k2 {σ : GLPVar CEVar → CELang.Term (GLPVar CEVar)} (t₁ t₂ t₃) :
    (ceK2 t₁ t₂ t₃).subst σ = ceK2 (t₁.subst σ) (t₂.subst σ) (t₃.subst σ) := by
  change Atom.mk (L := CELang) 3 (MaGLPRel.app CEAppRel.k2) _ =
    Atom.mk (L := CELang) 3 (MaGLPRel.app CEAppRel.k2) _
  congr 1; funext i; fin_cases i <;> rfl

theorem ce_subst_fail {σ : GLPVar CEVar → CELang.Term (GLPVar CEVar)} (t₁ t₂ t₃) :
    (ceFail t₁ t₂ t₃).subst σ = ceFail (t₁.subst σ) (t₂.subst σ) (t₃.subst σ) := by
  change Atom.mk (L := CELang) 3 (MaGLPRel.app CEAppRel.fail) _ =
    Atom.mk (L := CELang) 3 (MaGLPRel.app CEAppRel.fail) _
  congr 1; funext i; fin_cases i <;> rfl

theorem ce_subst_g0 {σ : GLPVar CEVar → CELang.Term (GLPVar CEVar)} (t) :
    (ceG0 t).subst σ = ceG0 (t.subst σ) := by
  change Atom.mk (L := CELang) 1 (MaGLPRel.app CEAppRel.g0) _ =
    Atom.mk (L := CELang) 1 (MaGLPRel.app CEAppRel.g0) _
  congr 1; funext i; fin_cases i; rfl

theorem ce_subst_g {σ : GLPVar CEVar → CELang.Term (GLPVar CEVar)} (t) :
    (ceG t).subst σ = ceG (t.subst σ) := by
  change Atom.mk (L := CELang) 1 (MaGLPRel.app CEAppRel.g) _ =
    Atom.mk (L := CELang) 1 (MaGLPRel.app CEAppRel.g) _
  congr 1; funext i; fin_cases i; rfl

theorem ce_subst_p1 {σ : GLPVar CEVar → CELang.Term (GLPVar CEVar)} :
    (ceP1 : Atom CELang (GLPVar CEVar)).subst σ = ceP1 := by
  change Atom.mk (L := CELang) 0 (MaGLPRel.app CEAppRel.p1) _ =
    Atom.mk (L := CELang) 0 (MaGLPRel.app CEAppRel.p1) _
  congr 1; funext i; exact Fin.elim0 i

theorem ce_subst_p2 {σ : GLPVar CEVar → CELang.Term (GLPVar CEVar)} (t) :
    (ceP2 t).subst σ = ceP2 (t.subst σ) := by
  change Atom.mk (L := CELang) 1 (MaGLPRel.app CEAppRel.p2) _ =
    Atom.mk (L := CELang) 1 (MaGLPRel.app CEAppRel.p2) _
  congr 1; funext i; fin_cases i; rfl

theorem ce_relabel_k1 {f : GLPVar CEVar → GLPVar CEVar} (t₁ t₂) :
    (ceK1 t₁ t₂).relabel f = ceK1 (t₁.relabel f) (t₂.relabel f) := by
  change Atom.mk (L := CELang) 2 (MaGLPRel.app CEAppRel.k1) _ =
    Atom.mk (L := CELang) 2 (MaGLPRel.app CEAppRel.k1) _
  congr 1; funext i; fin_cases i <;> rfl

theorem ce_relabel_k2 {f : GLPVar CEVar → GLPVar CEVar} (t₁ t₂ t₃) :
    (ceK2 t₁ t₂ t₃).relabel f = ceK2 (t₁.relabel f) (t₂.relabel f) (t₃.relabel f) := by
  change Atom.mk (L := CELang) 3 (MaGLPRel.app CEAppRel.k2) _ =
    Atom.mk (L := CELang) 3 (MaGLPRel.app CEAppRel.k2) _
  congr 1; funext i; fin_cases i <;> rfl

theorem ce_relabel_fail {f : GLPVar CEVar → GLPVar CEVar} (t₁ t₂ t₃) :
    (ceFail t₁ t₂ t₃).relabel f = ceFail (t₁.relabel f) (t₂.relabel f) (t₃.relabel f) := by
  change Atom.mk (L := CELang) 3 (MaGLPRel.app CEAppRel.fail) _ =
    Atom.mk (L := CELang) 3 (MaGLPRel.app CEAppRel.fail) _
  congr 1; funext i; fin_cases i <;> rfl

theorem ce_relabel_g0 {f : GLPVar CEVar → GLPVar CEVar} (t) :
    (ceG0 t).relabel f = ceG0 (t.relabel f) := by
  change Atom.mk (L := CELang) 1 (MaGLPRel.app CEAppRel.g0) _ =
    Atom.mk (L := CELang) 1 (MaGLPRel.app CEAppRel.g0) _
  congr 1; funext i; fin_cases i; rfl

theorem ce_relabel_g {f : GLPVar CEVar → GLPVar CEVar} (t) :
    (ceG t).relabel f = ceG (t.relabel f) := by
  change Atom.mk (L := CELang) 1 (MaGLPRel.app CEAppRel.g) _ =
    Atom.mk (L := CELang) 1 (MaGLPRel.app CEAppRel.g) _
  congr 1; funext i; fin_cases i; rfl

theorem ce_relabel_p1 {f : GLPVar CEVar → GLPVar CEVar} :
    (ceP1 : Atom CELang (GLPVar CEVar)).relabel f = ceP1 := by
  change Atom.mk (L := CELang) 0 (MaGLPRel.app CEAppRel.p1) _ =
    Atom.mk (L := CELang) 0 (MaGLPRel.app CEAppRel.p1) _
  congr 1; funext i; exact Fin.elim0 i

theorem ce_relabel_p2 {f : GLPVar CEVar → GLPVar CEVar} (t) :
    (ceP2 t).relabel f = ceP2 (t.relabel f) := by
  change Atom.mk (L := CELang) 1 (MaGLPRel.app CEAppRel.p2) _ =
    Atom.mk (L := CELang) 1 (MaGLPRel.app CEAppRel.p2) _
  congr 1; funext i; fin_cases i; rfl

theorem ce_atom_arg_eq {a h : Atom CELang (GLPVar CEVar)}
    {σ : WriterSubst CELang CEVar}
    (heq : a.subst σ.toFun = h.subst σ.toFun)
    {k : ℕ} {r : CELang.Relations k} {as bs : Fin k → CELang.Term (GLPVar CEVar)}
    (ha : a = ⟨k, r, as⟩) (hh : h = ⟨k, r, bs⟩) (i : Fin k) :
    (as i).subst σ.toFun = (bs i).subst σ.toFun := by
  subst ha; subst hh
  simp only [Atom.subst_mk, Atom.mk.injEq, heq_eq_eq, true_and] at heq
  exact congrFun heq i

theorem ce_func1_arg_eq {f : CELang.Functions 1} {t₁ t₂ : CELang.Term (GLPVar CEVar)}
    (heq : Term.func f ![t₁] = Term.func f ![t₂]) : t₁ = t₂ := by
  have hfn : (![t₁] : Fin 1 → CELang.Term (GLPVar CEVar)) = ![t₂] := by injection heq
  exact congrFun hfn 0

@[simp] theorem ce_isWriter_a : isWriterTerm (ceA (α := GLPVar CEVar)) = false := rfl
@[simp] theorem ce_isWriter_f (t : CELang.Term (GLPVar CEVar)) : isWriterTerm (ceF t) = false := rfl
@[simp] theorem ce_isWriter_h1 (t : CELang.Term (GLPVar CEVar)) :
    isWriterTerm (ceH1 t) = false := rfl
@[simp] theorem ce_isWriter_h (t : CELang.Term (GLPVar CEVar)) : isWriterTerm (ceH t) = false := rfl

theorem ceF_inj {α : Type*} {t₁ t₂ : CELang.Term α} (h : ceF t₁ = ceF t₂) : t₁ = t₂ := by
  have hfn : (![t₁] : Fin 1 → CELang.Term α) = ![t₂] := by injection h
  exact congrFun hfn 0

theorem ceH1_inj {α : Type*} {t₁ t₂ : CELang.Term α} (h : ceH1 t₁ = ceH1 t₂) : t₁ = t₂ := by
  have hfn : (![t₁] : Fin 1 → CELang.Term α) = ![t₂] := by injection h
  exact congrFun hfn 0

theorem ceH_inj {α : Type*} {t₁ t₂ : CELang.Term α} (h : ceH t₁ = ceH t₂) : t₁ = t₂ := by
  have hfn : (![t₁] : Fin 1 → CELang.Term α) = ![t₂] := by injection h
  exact congrFun hfn 0

theorem ceK1_inj {α : Type*} {a₁ b₁ a₂ b₂ : CELang.Term α}
    (h : ceK1 a₁ b₁ = ceK1 a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hfn : (![a₁, b₁] : Fin 2 → CELang.Term α) = ![a₂, b₂] :=
    eq_of_heq ((Atom.mk.injEq ..).mp h).2.2
  exact ⟨congrFun hfn 0, congrFun hfn 1⟩

theorem ceK2_inj {α : Type*} {a₁ b₁ c₁ a₂ b₂ c₂ : CELang.Term α}
    (h : ceK2 a₁ b₁ c₁ = ceK2 a₂ b₂ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hfn : (![a₁, b₁, c₁] : Fin 3 → CELang.Term α) = ![a₂, b₂, c₂] :=
    eq_of_heq ((Atom.mk.injEq ..).mp h).2.2
  exact ⟨congrFun hfn 0, congrFun hfn 1, congrFun hfn 2⟩

theorem ceG0_inj {α : Type*} {a₁ a₂ : CELang.Term α} (h : ceG0 a₁ = ceG0 a₂) : a₁ = a₂ := by
  have hfn : (![a₁] : Fin 1 → CELang.Term α) = ![a₂] :=
    eq_of_heq ((Atom.mk.injEq ..).mp h).2.2
  exact congrFun hfn 0

theorem ceG_inj {α : Type*} {a₁ a₂ : CELang.Term α} (h : ceG a₁ = ceG a₂) : a₁ = a₂ := by
  have hfn : (![a₁] : Fin 1 → CELang.Term α) = ![a₂] :=
    eq_of_heq ((Atom.mk.injEq ..).mp h).2.2
  exact congrFun hfn 0

theorem ceP2_inj {α : Type*} {a₁ a₂ : CELang.Term α} (h : ceP2 a₁ = ceP2 a₂) : a₁ = a₂ := by
  have hfn : (![a₁] : Fin 1 → CELang.Term α) = ![a₂] :=
    eq_of_heq ((Atom.mk.injEq ..).mp h).2.2
  exact congrFun hfn 0

theorem ce_term_ne_var {α : Type*} (v : α) :
    (ceA ≠ Term.var v) ∧ (∀ t, ceF t ≠ Term.var v) ∧
    (∀ t, ceH1 t ≠ Term.var v) ∧ (∀ t, ceH t ≠ Term.var v) :=
  ⟨fun h => (by cases h), fun _ h => (by cases h),
   fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem ceA_ne_ceF {α : Type*} (t : CELang.Term α) : ceA ≠ ceF t := fun h => by cases h
theorem ceA_ne_ceH1 {α : Type*} (t : CELang.Term α) : ceA ≠ ceH1 t := fun h => by cases h
theorem ceA_ne_ceH {α : Type*} (t : CELang.Term α) : ceA ≠ ceH t := fun h => by cases h
theorem ceF_ne_ceH1 {α : Type*} (t₁ t₂ : CELang.Term α) : ceF t₁ ≠ ceH1 t₂ := fun h => by cases h
theorem ceF_ne_ceH {α : Type*} (t₁ t₂ : CELang.Term α) : ceF t₁ ≠ ceH t₂ := fun h => by cases h
theorem ceH1_ne_ceH {α : Type*} (t₁ t₂ : CELang.Term α) : ceH1 t₁ ≠ ceH t₂ := fun h => by cases h

theorem ce_writer_mgu_of_list {a h : Atom CELang (GLPVar CEVar)}
    {σ : WriterSubst CELang CEVar}
    (hunif : a.subst σ.toFun = h.subst σ.toFun)
    (hdom : ∀ x ∈ σ.dom, ∀ (τ : WriterSubst CELang CEVar),
      a.subst τ.toFun = h.subst τ.toFun →
      (σ.toFun (.writer x)).subst τ.toFun = τ.toFun (.writer x)) :
    IsWriterMGU a h σ := by
  rw [isWriterMGU_iff]
  refine ⟨hunif, fun τ hτ => ?_⟩
  rw [moreGeneralWriterSubst_iff]
  refine ⟨τ, fun v => ?_⟩
  cases v with
  | reader y => rfl
  | writer y =>
    by_cases hy : y ∈ σ.dom
    · exact hdom y hy τ hτ
    · rw [WriterSubst.toFun_writer_of_not_mem hy]; rfl

theorem ce_not_canReduceWith_of_ne_rel {a : Atom CELang (GLPVar CEVar)}
    {c : Clause CELang (GLPVar CEVar)}
    (hne : ¬ (a.arity = c.head.arity ∧ HEq a.rel c.head.rel)) :
    ¬ CanReduceWith a c := by
  intro hcr
  rw [canReduceWith_iff] at hcr
  rcases hcr with ⟨b, σ, hred⟩
  rw [glpReduction_iff] at hred
  rcases hred with ⟨ρ, _, _, hmgu⟩
  have hu := hmgu.unifies
  cases a; cases c with | mk hd bd =>
  cases hd
  simp only [Clause.relabel_head, Atom.relabel_mk, Atom.subst_mk, Atom.mk.injEq] at hu
  exact hne ⟨hu.1, hu.2.1⟩

theorem ce_canReduceWith_k2_cl1 :
    CanReduceWith (ceK2 (Term.var (.writer ceXV)) (ceH1 (ceF (Term.var (.reader ceXV))))
      (Term.var (.writer ceXU))) ceCl1 := by
  rw [canReduceWith_iff]
  let w0 : CEVar := .fresh 0 200
  let w1 : CEVar := .fresh 0 201
  let w2 : CEVar := .fresh 0 202
  let e1 : Equiv.Perm CEVar := Equiv.swap ceV0 w0
  let e2 : Equiv.Perm CEVar := Equiv.swap (e1 ceV1) w1
  let e3 : Equiv.Perm CEVar := Equiv.swap (e2 (e1 ceV2)) w2
  let ρ : GLPRenaming CEVar := ⟨e3 ∘ e2 ∘ e1, e3.injective.comp (e2.injective.comp e1.injective)⟩
  have he1_0 : e1 ceV0 = w0 := Equiv.swap_apply_left _ _
  have he1_1 : e1 ceV1 = ceV1 := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [w0])
  have he1_2 : e1 ceV2 = ceV2 := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [w0])
  have he2_w0 : e2 w0 = w0 := by
    simp only [e2, he1_1]; exact Equiv.swap_apply_of_ne_of_ne (by simp [w0]) (by simp [w0, w1])
  have he2_1 : e2 ceV1 = w1 := by simp only [e2, he1_1]; exact Equiv.swap_apply_left _ _
  have he2_2 : e2 ceV2 = ceV2 := by
    simp only [e2, he1_1]; exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [w1])
  have hρ0 : ρ.onBase ceV0 = w0 := by
    change e3 (e2 (e1 ceV0)) = w0
    rw [he1_0, he2_w0]
    simp only [e3, he1_2, he2_2]
    exact Equiv.swap_apply_of_ne_of_ne (by simp [w0]) (by simp [w0, w2])
  have hρ1 : ρ.onBase ceV1 = w1 := by
    change e3 (e2 (e1 ceV1)) = w1
    rw [he1_1, he2_1]
    simp only [e3, he1_2, he2_2]
    exact Equiv.swap_apply_of_ne_of_ne (by simp [w1]) (by simp [w1, w2])
  have hρ2 : ρ.onBase ceV2 = w2 := by
    change e3 (e2 (e1 ceV2)) = w2
    exact Equiv.swap_apply_left _ _
  let σ : WriterSubst CELang CEVar :=
    ⟨[(ceXV, Term.var (.reader w0)), (w1, Term.var (.reader ceXV)), (ceXU, Term.var (.reader w2))],
     by simp, by simp [w0, w1, w2]⟩
  refine ⟨(ceCl1.relabel ρ.apply).body, σ, ?_⟩
  rw [glpReduction_iff]
  refine ⟨ρ, ?_, rfl, ?_⟩
  · rw [varsApart_iff]
    intro v₁ hv₁ v₂ hv₂
    rw [Clause.vars_relabel, List.mem_map] at hv₁
    rcases hv₁ with ⟨u, hu, rfl⟩
    simp only [Clause.vars_mk, goalVars_cons, goalVars_nil, ce_vars_k2, ce_vars_fail, ce_vars_h1,
      ce_vars_f, termVars_var, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    simp only [ce_vars_k2, ce_vars_h1, ce_vars_f, termVars_var, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hv₂
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [ρ.apply_writer, ρ.apply_reader, hρ0, hρ1, hρ2, GLPVar.base_writer,
        GLPVar.base_reader]
      rcases hv₂ with rfl | rfl | rfl <;> simp [w0, w1, w2]
  · apply ce_writer_mgu_of_list
    · simp only [Clause.relabel_head, ce_relabel_k2, ce_relabel_h1, ce_relabel_f, Term.relabel,
        ρ.apply_writer, ρ.apply_reader, hρ0, hρ1, hρ2, ce_subst_k2, ce_subst_h1, ce_subst_f,
        Term.subst, WriterSubst.toFun_reader]
      have h1 : σ.toFun (.writer ceXV) = Term.var (.reader w0) :=
        WriterSubst.toFun_writer_of_mem (by simp [σ])
      have h2 : σ.toFun (.writer w1) = Term.var (.reader ceXV) :=
        WriterSubst.toFun_writer_of_mem (by simp [σ])
      have h3 : σ.toFun (.writer ceXU) = Term.var (.reader w2) :=
        WriterSubst.toFun_writer_of_mem (by simp [σ])
      rw [h1, h2, h3]
    · intro x hx τ hτ
      simp only [Clause.relabel_head, ce_relabel_k2, ce_relabel_h1, ce_relabel_f, Term.relabel,
        ρ.apply_writer, ρ.apply_reader, hρ0, hρ1, hρ2] at hτ
      have ha0 := ce_atom_arg_eq hτ rfl rfl (0 : Fin 3)
      have ha1 := ce_atom_arg_eq hτ rfl rfl (1 : Fin 3)
      have ha2 := ce_atom_arg_eq hτ rfl rfl (2 : Fin 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ce_subst_h1, ce_subst_f, Term.subst,
        WriterSubst.toFun_reader] at ha0 ha1 ha2
      have h1 := ce_func1_arg_eq (ce_func1_arg_eq ha1)
      have hσ1 : σ.toFun (.writer ceXV) = Term.var (.reader w0) :=
        WriterSubst.toFun_writer_of_mem (by simp [σ])
      have hσ2 : σ.toFun (.writer w1) = Term.var (.reader ceXV) :=
        WriterSubst.toFun_writer_of_mem (by simp [σ])
      have hσ3 : σ.toFun (.writer ceXU) = Term.var (.reader w2) :=
        WriterSubst.toFun_writer_of_mem (by simp [σ])
      simp only [σ, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hσ1]; simpa [Term.subst] using ha0.symm
      · rw [hσ2]; simpa [Term.subst] using h1
      · rw [hσ3]; simpa [Term.subst] using ha2.symm

theorem ce_canReduceWith_g_cl4 :
    CanReduceWith (ceG (ceF ceA)) ceCl4 := by
  rw [canReduceWith_iff]
  refine ⟨(ceCl4.relabel GLPRenaming.id.apply).body, WriterSubst.empty, ?_⟩
  rw [glpReduction_iff]
  refine ⟨GLPRenaming.id, by
    rw [varsApart_iff]
    simp [ceCl4, ce_vars_g, ce_vars_f, ce_vars_a], rfl, ?_⟩
  apply ce_writer_mgu_of_list
  · simp [ce_relabel_g, ce_relabel_f, ce_relabel_a]
  · intro x hx; simp at hx

private theorem ce_varsApart_swap {cl : Clause CELang (GLPVar CEVar)} {w : CEVar}
    {vs : List (GLPVar CEVar)}
    (hcl : ∀ v ∈ cl.vars, v.base = ceV0)
    (hw : ∀ u ∈ vs, w ≠ u.base) :
    VarsApart (cl.relabel (GLPRenaming.mk (Equiv.swap ceV0 w)
      (Equiv.swap ceV0 w).injective).apply).vars vs := by
  rw [varsApart_iff]
  intro v₁ hv₁ v₂ hv₂
  rw [Clause.vars_relabel, List.mem_map] at hv₁
  rcases hv₁ with ⟨u, hu, rfl⟩
  have hub := hcl u hu
  cases u with
  | writer x =>
    simp only [GLPVar.base_writer] at hub; subst hub
    simp only [GLPRenaming.apply_writer, Equiv.swap_apply_left, GLPVar.base_writer]
    exact hw v₂ hv₂
  | reader x =>
    simp only [GLPVar.base_reader] at hub; subst hub
    simp only [GLPRenaming.apply_reader, Equiv.swap_apply_left, GLPVar.base_reader]
    exact hw v₂ hv₂

private theorem ce_rename_owned_swap {cl : Clause CELang (GLPVar CEVar)} {p : Fin 2} {n : ℕ}
    (hcl : ∀ v ∈ cl.vars, v.base = ceV0) :
    ∀ v ∈ cl.vars,
      ((GLPRenaming.mk (Equiv.swap ceV0 (.fresh p n))
        (Equiv.swap ceV0 (.fresh p n)).injective).onBase v.base).owner = some p := by
  intro v hv
  rw [hcl v hv]
  simp [Equiv.swap_apply_left]

private theorem ce_relabeled_base_swap {cl : Clause CELang (GLPVar CEVar)} {w : CEVar}
    (hcl : ∀ v ∈ cl.vars, v.base = ceV0) :
    ∀ u ∈ (cl.relabel (GLPRenaming.mk (Equiv.swap ceV0 w)
      (Equiv.swap ceV0 w).injective).apply).vars, u.base = w := by
  intro u hu
  rw [Clause.vars_relabel, List.mem_map] at hu
  rcases hu with ⟨v, hv, rfl⟩
  have hv0 := hcl v hv
  cases v with
  | writer x =>
    simp only [GLPVar.base_writer] at hv0; subst hv0
    simp [Equiv.swap_apply_left]
  | reader x =>
    simp only [GLPVar.base_reader] at hv0; subst hv0
    simp [Equiv.swap_apply_left]

/-! ### Part 1: Proper 9-step `MaGLPRun` of `ceProgram` reaching `p2` -/

theorem ce_maglp_reaches_p2 :
    ∃ (c : Config (Finset.univ : Finset (Fin 2)) (MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ))
      (run : MaGLPRun ceProgram Finset.univ ceInitConfig c),
      run.IsProper ∧
      ∃ g ∈ (c ⟨0, Finset.mem_univ _⟩).res.goals, ∃ t, g.atom = ceP2 t := by
  let p0 : (Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ _⟩
  let p1 : (Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ _⟩
  have hp01 : p0 ≠ p1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let xW : CEVar := .fresh 0 20
  let xY : CEVar := .fresh 1 21
  let xZ0 : CEVar := .fresh 0 22
  let xZ1 : CEVar := .fresh 0 23
  have hcl0_v0 : ∀ v ∈ ceCl0.vars, v.base = ceV0 := by
    intro v hv
    simp only [Clause.vars_mk, goalVars_nil, ce_vars_k1, ce_vars_h1, termVars_var,
      List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl <;> rfl
  have hcl2_v0 : ∀ v ∈ ceCl2.vars, v.base = ceV0 := by
    intro v hv
    simp only [Clause.vars_mk, goalVars_nil, ce_vars_k2, ce_vars_a, ce_vars_h1, ce_vars_h,
      termVars_var, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rfl
  have hcl3_v0 : ∀ v ∈ ceCl3.vars, v.base = ceV0 := by
    intro v hv
    simp only [Clause.vars_mk, goalVars_cons, goalVars_nil, ce_vars_g0, ce_vars_h, ce_vars_g,
      termVars_var, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rfl
  have hcl5_v0 : ∀ v ∈ ceCl5.vars, v.base = ceV0 := by
    intro v hv
    simp only [Clause.vars_mk, goalVars_cons, goalVars_nil, ce_vars_g, ce_vars_f, ce_vars_p2,
      termVars_var, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rfl
  -- Step 1: Agent 0 reduces `k1(f(ceXV?), ceXU1)` with `ceCl0` (`ceV0 ↦ xW`).
  let ρ1 : GLPRenaming CEVar := ⟨Equiv.swap ceV0 xW, (Equiv.swap ceV0 xW).injective⟩
  have hρ1_v0 : ρ1.onBase ceV0 = xW := Equiv.swap_apply_left ceV0 xW
  let mgu1 : WriterSubst CELang CEVar :=
    ⟨[(xW, ceF (Term.var (.reader ceXV))), (ceXU1, ceH1 (Term.var (.reader xW)))],
     by simp, by simp [ce_vars_f, ce_vars_h1, xW]⟩
  have hmgu1_w : mgu1.toFun (.writer xW) = ceF (Term.var (.reader ceXV)) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu1])
  have hmgu1_u1 : mgu1.toFun (.writer ceXU1) = ceH1 (Term.var (.reader xW)) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu1])
  have hmgu1 : IsWriterMGU (ceK1 (ceF (Term.var (.reader ceXV))) (Term.var (.writer ceXU1)))
      (ceCl0.relabel ρ1.apply).head mgu1 := by
    apply ce_writer_mgu_of_list
    · simp only [Clause.relabel_head, ce_relabel_k1, ce_relabel_h1, Term.relabel,
        ρ1.apply_writer, ρ1.apply_reader, hρ1_v0, ce_subst_k1, ce_subst_f, ce_subst_h1,
        Term.subst, WriterSubst.toFun_reader, hmgu1_w, hmgu1_u1]
    · intro x hx τ hτ
      simp only [Clause.relabel_head, ce_relabel_k1, ce_relabel_h1, Term.relabel,
        ρ1.apply_writer, ρ1.apply_reader, hρ1_v0] at hτ
      have ha0 := ce_atom_arg_eq hτ rfl rfl (0 : Fin 2)
      have ha1 := ce_atom_arg_eq hτ rfl rfl (1 : Fin 2)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        ce_subst_f, ce_subst_h1, Term.subst, WriterSubst.toFun_reader] at ha0 ha1
      simp only [mgu1, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [hmgu1_w]; simpa [ce_subst_f, Term.subst] using ha0
      · rw [hmgu1_u1]; simpa [ce_subst_h1, Term.subst] using ha1.symm
  let s0_1 : MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ :=
    { res := ⟨[⟨1, ceG0 (Term.var (.reader ceXU))⟩],
              ReaderSubst.empty.comp (ReaderSubst.ofWriterSubst mgu1)⟩
      netOutVar := .owned 0 .netOut
      netInVar := .owned 0 .netIn
      userInVar := .owned 0 .userIn
      materialized := true
      lastAction := some (.reduce 0 0 0) }
  let d1 : MaGLPReduceStep ceProgram p0.1 (ceInitConfig p0) s0_1 :=
    { step :=
        { goalIdx := 0
          goal := ⟨0, ceK1 (ceF (Term.var (.reader ceXV))) (Term.var (.writer ceXU1))⟩
          goal_mem := rfl
          clauseIdx := 0
          clause := ceCl0
          clause_mem := rfl
          first_clause := fun j hj => by omega
          rename := ρ1
          apart_goal := ce_varsApart_swap hcl0_v0 (by
            intro u hu
            simp only [ce_vars_k1, ce_vars_f, termVars_var, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl <;> simp [xW])
          mgu := mgu1
          is_mgu := hmgu1
          bodyIds := []
          bodyIds_len := rfl
          bodyIds_nodup := List.nodup_nil
          bodyIds_fresh := List.disjoint_nil_left _
          goals_eq := by
            simp [s0_1, ceInitConfig, p0, ce_subst_g0, Term.subst]
          subst_eq := rfl }
      rename_owned := ce_rename_owned_swap hcl0_v0
      netIn_not_bound := by simp [ceInitConfig, p0, mgu1, xW]
      res_ne := fun h => by
        have := congrArg (fun r => r.goals.length) h
        simp [s0_1, ceInitConfig, p0] at this
      netOut_eq := rfl
      netIn_eq := rfl
      userIn_eq := rfl
      mat_eq := rfl
      action_eq := rfl }
  let c1 := Function.update ceInitConfig p0 s0_1
  let run1 : MaGLPRun ceProgram Finset.univ ceInitConfig c1 := .snoc .nil (.reduce p0 s0_1 d1 rfl)
  have hinit_p0 : ∀ u ∈ (MaGLPRun.nil (M := ceProgram) (P := Finset.univ)
      (init := ceInitConfig)).agentUsedVars p0,
      u.base ≠ xW ∧ u.base ≠ xZ0 ∧ u.base ≠ xZ1 := by
    intro u hu
    simp only [MaGLPRun.agentUsedVars_nil, ceInitConfig, p0, ↓reduceIte, materializeLocal_mk_true,
      idGoalVars_cons, idGoalVars_nil, ce_vars_k1, ce_vars_g0, ce_vars_f, termVars_var,
      List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [xW, xZ0, xZ1]
  have hinit_p1 : ∀ u ∈ (MaGLPRun.nil (M := ceProgram) (P := Finset.univ)
      (init := ceInitConfig)).agentUsedVars p1, u.base ≠ xY := by
    intro u hu
    simp only [MaGLPRun.agentUsedVars_nil, ceInitConfig, p1, h10, ↓reduceIte,
      materializeLocal_mk_true, idGoalVars_cons, idGoalVars_nil, ce_vars_k2, termVars_var,
      List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [xY]
  have hprop1 : run1.IsProper :=
    (MaGLPRun.isProper_snoc_reduce_iff ..).mpr
      ⟨MaGLPRun.isProper_nil, ce_varsApart_swap hcl0_v0 (fun u hu => (hinit_p0 u hu).1.symm)⟩
  -- Step 2: Communicate `0 → 1`: `ceXU1? := h1(xW?)` into `k2(ceXV, ceXU1?, ceXU)`.
  have hmem_u1 : (materializeLocal p0.1 (c1 p0)).res.subst.map ceXU1 =
      some (ceH1 (Term.var (.reader xW))) := by
    simp only [c1, Function.update_self, s0_1, materializeLocal_mk_true]
    rw [ReaderSubst.comp_map_of_none rfl, ReaderSubst.ofWriterSubst_map]
    exact (mgu1.lookup_eq_some_iff ceXU1 _).mpr (by simp [mgu1])
  let s0_2 : MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ :=
    { s0_1 with
      res := ⟨s0_1.res.goals, s0_1.res.subst.erase ceXU1⟩
      lastAction := some (.comm 0 1 ceXU1 2) }
  let s1_2 : MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ :=
    { res := ⟨[⟨2, ceK2 (Term.var (.writer ceXV)) (ceH1 (Term.var (.reader xW)))
                 (Term.var (.writer ceXU))⟩], ReaderSubst.empty⟩
      netOutVar := .owned 1 .netOut
      netInVar := .owned 1 .netIn
      userInVar := .owned 1 .userIn
      materialized := true
      lastAction := some (.comm 0 1 ceXU1 2) }
  let d2 : MaGLPCommStep p0.1 p1.1 (c1 p0) (c1 p1) s0_2 s1_2 :=
    { goalIdx := 0
      goal := ⟨2, ceK2 (Term.var (.writer ceXV)) (Term.var (.reader ceXU1))
        (Term.var (.writer ceXU))⟩
      goal_mem := by simp [c1, Function.update_of_ne hp01.symm, ceInitConfig, p1]
      var := ceXU1
      term := ceH1 (Term.var (.reader xW))
      mem_subst := hmem_u1
      mem_goal := by simp [ce_vars_k2]
      goals_p_eq := by simp [s0_2, s0_1, c1, p0, p1]
      subst_p_eq := by simp [s0_2, s0_1, c1, p0]
      goals_q_eq := by
        simp [s1_2, c1, Function.update_of_ne hp01.symm, ceInitConfig, p1,
          ce_subst_k2, Term.subst, ReaderSubst.toFun_single_reader_self]
      subst_q_eq := by
        simp [s1_2, c1, ceInitConfig, p0, p1]
      goals_q_ne := by
        intro h
        have h' := congrArg (fun l => l.head?.map fun g => g.atom) h
        simp only [s1_2, c1, Function.update_of_ne hp01.symm, ceInitConfig, p1, h10, ↓reduceIte,
          materializeLocal_mk_true, List.head?_cons, Option.map_some, Option.some.injEq, ceK2] at h'
        have harg := ce_atom_args_eq h' (1 : Fin 3)
        simp [ceH1] at harg
      netOut_p_eq := by simp [s0_2, s0_1, c1, p0]
      netIn_p_eq := by simp [s0_2, s0_1, c1, p0]
      userIn_p_eq := by simp [s0_2, s0_1, c1, p0]
      mat_p_eq := rfl
      action_p_eq := rfl
      netOut_q_eq := by
        simp [s1_2, c1, Function.update_of_ne hp01.symm, ceInitConfig, p1]
      netIn_q_eq := by
        simp [s1_2, c1, Function.update_of_ne hp01.symm, ceInitConfig, p1]
      userIn_q_eq := by
        simp [s1_2, c1, Function.update_of_ne hp01.symm, ceInitConfig, p1]
      mat_q_eq := rfl
      action_q_eq := rfl }
  let c2 := if p0 = p1 then Function.update c1 p0 s0_2
    else Function.update (Function.update c1 p0 s0_2) p1 s1_2
  let run2 : MaGLPRun ceProgram Finset.univ ceInitConfig c2 :=
    .snoc run1 (.comm p0 p1 s0_2 s1_2 d2 (fun h => False.elim (hp01 h)) rfl)
  have hprop2 : run2.IsProper := (MaGLPRun.isProper_snoc_comm_iff ..).mpr hprop1
  -- Step 3: Agent 1 reduces `k2(ceXV, h1(xW?), ceXU)` with `ceCl2` (`ceV0 ↦ xY`).
  let ρ3 : GLPRenaming CEVar := ⟨Equiv.swap ceV0 xY, (Equiv.swap ceV0 xY).injective⟩
  have hρ3_v0 : ρ3.onBase ceV0 = xY := Equiv.swap_apply_left ceV0 xY
  let mgu3 : WriterSubst CELang CEVar :=
    ⟨[(ceXV, ceA), (xY, Term.var (.reader xW)), (ceXU, ceH (Term.var (.reader xY)))],
     by simp,
     by simp [ce_vars_a, ce_vars_h, xW, xY]⟩
  have hmgu3_v : mgu3.toFun (.writer ceXV) = ceA :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu3])
  have hmgu3_y : mgu3.toFun (.writer xY) = Term.var (.reader xW) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu3])
  have hmgu3_u : mgu3.toFun (.writer ceXU) = ceH (Term.var (.reader xY)) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu3])
  have hmgu3 : IsWriterMGU
      (ceK2 (Term.var (.writer ceXV)) (ceH1 (Term.var (.reader xW))) (Term.var (.writer ceXU)))
      (ceCl2.relabel ρ3.apply).head mgu3 := by
    apply ce_writer_mgu_of_list
    · simp only [Clause.relabel_head, ce_relabel_k2, ce_relabel_a, ce_relabel_h1, ce_relabel_h,
        Term.relabel, ρ3.apply_writer, ρ3.apply_reader, hρ3_v0, ce_subst_k2, ce_subst_a,
        ce_subst_h1, ce_subst_h, Term.subst, WriterSubst.toFun_reader,
        hmgu3_v, hmgu3_y, hmgu3_u]
    · intro x hx τ hτ
      simp only [Clause.relabel_head, ce_relabel_k2, ce_relabel_a, ce_relabel_h1, ce_relabel_h,
        Term.relabel, ρ3.apply_writer, ρ3.apply_reader, hρ3_v0] at hτ
      have ha0 := ce_atom_arg_eq hτ rfl rfl (0 : Fin 3)
      have ha1 := ce_atom_arg_eq hτ rfl rfl (1 : Fin 3)
      have ha2 := ce_atom_arg_eq hτ rfl rfl (2 : Fin 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ce_subst_a, ce_subst_h1, ce_subst_h, Term.subst,
        WriterSubst.toFun_reader] at ha0 ha1 ha2
      have h1 := ce_func1_arg_eq ha1
      simp only [mgu3, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hmgu3_v]; simpa [ce_subst_a] using ha0.symm
      · rw [hmgu3_y]; simpa [Term.subst] using h1
      · rw [hmgu3_u]; simpa [ce_subst_h, Term.subst] using ha2.symm
  let s1_3 : MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ :=
    { res := ⟨[], ReaderSubst.empty.comp (ReaderSubst.ofWriterSubst mgu3)⟩
      netOutVar := .owned 1 .netOut
      netInVar := .owned 1 .netIn
      userInVar := .owned 1 .userIn
      materialized := true
      lastAction := some (.reduce 1 2 2) }
  have hc2_p1 : c2 p1 = s1_2 := by simp [c2, hp01]
  have hc2_p0 : c2 p0 = s0_2 := by simp [c2, hp01]
  let d3 : MaGLPReduceStep ceProgram p1.1 (c2 p1) s1_3 :=
    { step :=
        { goalIdx := 0
          goal := ⟨2, ceK2 (Term.var (.writer ceXV)) (ceH1 (Term.var (.reader xW)))
            (Term.var (.writer ceXU))⟩
          goal_mem := by simp [hc2_p1, s1_2]
          clauseIdx := 2
          clause := ceCl2
          clause_mem := rfl
          first_clause := fun j hj c' hc' => by
            interval_cases j
            · simp only [ceProgram, List.getElem?_cons_zero, Option.some.injEq] at hc'; subst hc'
              exact ce_not_canReduceWith_of_ne_rel (by intro h; cases h.1)
            · simp only [ceProgram, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.some.injEq] at hc'
              subst hc'
              intro hcr
              rw [canReduceWith_iff] at hcr
              rcases hcr with ⟨b, σ, hred⟩
              rw [glpReduction_iff] at hred
              rcases hred with ⟨ρ, _, _, hmgu⟩
              have hu := hmgu.unifies
              rw [ceCl1, Clause.relabel_head, ce_relabel_k2, ce_relabel_h1, ce_relabel_f] at hu
              have ha1 := ce_atom_arg_eq hu rfl rfl (1 : Fin 3)
              simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Term.relabel,
                ce_subst_h1, ce_subst_f, Term.subst, WriterSubst.toFun_reader] at ha1
              have hbad := ce_func1_arg_eq ha1
              simp [ceF] at hbad
          rename := ρ3
          apart_goal := ce_varsApart_swap hcl2_v0 (by
            intro u hu
            simp only [ce_vars_k2, ce_vars_h1, termVars_var, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl <;> simp [xW, xY])
          mgu := mgu3
          is_mgu := hmgu3
          bodyIds := []
          bodyIds_len := rfl
          bodyIds_nodup := List.nodup_nil
          bodyIds_fresh := List.disjoint_nil_left _
          goals_eq := by simp [s1_3, hc2_p1, s1_2]
          subst_eq := by simp [s1_3, hc2_p1, s1_2] }
      rename_owned := ce_rename_owned_swap hcl2_v0
      netIn_not_bound := by simp [hc2_p1, s1_2, mgu3, xY]
      res_ne := fun h => by
        have := congrArg (fun r => r.goals.length) h
        simp [s1_3, hc2_p1, s1_2] at this
      netOut_eq := by simp [s1_3, hc2_p1, s1_2]
      netIn_eq := by simp [s1_3, hc2_p1, s1_2]
      userIn_eq := by simp [s1_3, hc2_p1, s1_2]
      mat_eq := rfl
      action_eq := rfl }
  let c3 := Function.update c2 p1 s1_3
  let run3 : MaGLPRun ceProgram Finset.univ ceInitConfig c3 := .snoc run2 (.reduce p1 s1_3 d3 rfl)
  have hprop3 : run3.IsProper := by
    rw [MaGLPRun.isProper_snoc_reduce_iff]
    refine ⟨hprop2, ce_varsApart_swap hcl2_v0 ?_⟩
    intro u hu
    simp only [run2, run1, MaGLPRun.agentUsedVars_snoc_comm, MaGLPRun.agentUsedVars_snoc_reduce,
      hp01.symm, ↓reduceIte] at hu
    exact (hinit_p1 u hu).symm
  -- Step 4: Communicate `1 → 0`: `ceXU? := h(xY?)` into `g0(ceXU?)`.
  have hc3_p1 : c3 p1 = s1_3 := by simp [c3]
  have hc3_p0 : c3 p0 = s0_2 := by simp [c3, Function.update_of_ne hp01, hc2_p0]
  have hmem_u : (materializeLocal p1.1 (c3 p1)).res.subst.map ceXU =
      some (ceH (Term.var (.reader xY))) := by
    simp only [hc3_p1, s1_3, materializeLocal_mk_true]
    rw [ReaderSubst.comp_map_of_none rfl, ReaderSubst.ofWriterSubst_map]
    exact (mgu3.lookup_eq_some_iff ceXU _).mpr (by simp [mgu3])
  let s1_4 : MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ :=
    { s1_3 with
      res := ⟨[], s1_3.res.subst.erase ceXU⟩
      lastAction := some (.comm 1 0 ceXU 1) }
  let s0_4 : MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ :=
    { s0_2 with
      res := ⟨[⟨1, ceG0 (ceH (Term.var (.reader xY)))⟩], s0_2.res.subst⟩
      lastAction := some (.comm 1 0 ceXU 1) }
  let d4 : MaGLPCommStep p1.1 p0.1 (c3 p1) (c3 p0) s1_4 s0_4 :=
    { goalIdx := 0
      goal := ⟨1, ceG0 (Term.var (.reader ceXU))⟩
      goal_mem := by simp [hc3_p0, s0_2, s0_1]
      var := ceXU
      term := ceH (Term.var (.reader xY))
      mem_subst := hmem_u
      mem_goal := by simp [ce_vars_g0]
      goals_p_eq := by simp [s1_4, hc3_p1, s1_3, p0, p1]
      subst_p_eq := by simp [s1_4, hc3_p1, s1_3]
      goals_q_eq := by
        simp [s0_4, hc3_p0, s0_2, s0_1, ce_subst_g0, Term.subst,
          ReaderSubst.toFun_single_reader_self]
      subst_q_eq := by simp [s0_4, hc3_p0, s0_2, s0_1, p0, p1]
      goals_q_ne := by
        intro h
        have h' := congrArg (fun l => l.head?.map fun g => g.atom) h
        simp only [s0_4, hc3_p0, s0_2, s0_1, materializeLocal_mk_true, List.head?_cons,
          Option.map_some, Option.some.injEq, ceG0] at h'
        have harg := ce_atom_args_eq h' (0 : Fin 1)
        simp [ceH] at harg
      netOut_p_eq := by simp [s1_4, hc3_p1, s1_3]
      netIn_p_eq := by simp [s1_4, hc3_p1, s1_3]
      userIn_p_eq := by simp [s1_4, hc3_p1, s1_3]
      mat_p_eq := rfl
      action_p_eq := rfl
      netOut_q_eq := by simp [s0_4, hc3_p0, s0_2, s0_1]
      netIn_q_eq := by simp [s0_4, hc3_p0, s0_2, s0_1]
      userIn_q_eq := by simp [s0_4, hc3_p0, s0_2, s0_1]
      mat_q_eq := rfl
      action_q_eq := rfl }
  let c4 := if p1 = p0 then Function.update c3 p1 s1_4
    else Function.update (Function.update c3 p1 s1_4) p0 s0_4
  let run4 : MaGLPRun ceProgram Finset.univ ceInitConfig c4 :=
    .snoc run3 (.comm p1 p0 s1_4 s0_4 d4 (fun h => False.elim (hp01 h.symm)) rfl)
  have hprop4 : run4.IsProper := (MaGLPRun.isProper_snoc_comm_iff ..).mpr hprop3
  -- Step 5: Agent 0 reduces `g0(h(xY?))` with `ceCl3` (`ceV0 ↦ xZ0`).
  have hc4_p0 : c4 p0 = s0_4 := by simp [c4, hp01.symm]
  have hc4_p1 : c4 p1 = s1_4 := by simp [c4, hp01.symm]
  let ρ5 : GLPRenaming CEVar := ⟨Equiv.swap ceV0 xZ0, (Equiv.swap ceV0 xZ0).injective⟩
  have hρ5_v0 : ρ5.onBase ceV0 = xZ0 := Equiv.swap_apply_left ceV0 xZ0
  let mgu5 : WriterSubst CELang CEVar :=
    ⟨[(xZ0, Term.var (.reader xY))], by simp, by simp [xZ0, xY]⟩
  have hmgu5_z0 : mgu5.toFun (.writer xZ0) = Term.var (.reader xY) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu5])
  have hmgu5 : IsWriterMGU (ceG0 (ceH (Term.var (.reader xY))))
      (ceCl3.relabel ρ5.apply).head mgu5 := by
    apply ce_writer_mgu_of_list
    · simp only [Clause.relabel_head, ce_relabel_g0, ce_relabel_h, Term.relabel, ρ5.apply_writer,
        hρ5_v0, ce_subst_g0, ce_subst_h, Term.subst, WriterSubst.toFun_reader, hmgu5_z0]
    · intro x hx τ hτ
      simp only [Clause.relabel_head, ce_relabel_g0, ce_relabel_h, Term.relabel, ρ5.apply_writer,
        hρ5_v0] at hτ
      have ha0 := ce_atom_arg_eq hτ rfl rfl (0 : Fin 1)
      simp only [Matrix.cons_val_zero, ce_subst_h, Term.subst, WriterSubst.toFun_reader] at ha0
      have h1 := ce_func1_arg_eq ha0
      simp only [mgu5, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_singleton] at hx
      subst hx
      rw [hmgu5_z0]; simpa [Term.subst] using h1
  let s0_5 : MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ :=
    { s0_4 with
      res := ⟨[⟨3, ceG (Term.var (.reader xZ0))⟩],
              s0_4.res.subst.comp (ReaderSubst.ofWriterSubst mgu5)⟩
      lastAction := some (.reduce 0 1 3) }
  let d5 : MaGLPReduceStep ceProgram p0.1 (c4 p0) s0_5 :=
    { step :=
        { goalIdx := 0
          goal := ⟨1, ceG0 (ceH (Term.var (.reader xY)))⟩
          goal_mem := by simp [hc4_p0, s0_4, s0_2, s0_1]
          clauseIdx := 3
          clause := ceCl3
          clause_mem := rfl
          first_clause := fun j hj c' hc' => by
            interval_cases j <;>
            · simp only [ceProgram, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.some.injEq] at hc'
              subst hc'
              exact ce_not_canReduceWith_of_ne_rel (by intro h; cases h.1)
          rename := ρ5
          apart_goal := ce_varsApart_swap hcl3_v0 (by
            intro u hu
            simp only [ce_vars_g0, ce_vars_h, termVars_var, List.mem_singleton] at hu
            subst hu; simp [xZ0, xY])
          mgu := mgu5
          is_mgu := hmgu5
          bodyIds := [3]
          bodyIds_len := rfl
          bodyIds_nodup := List.nodup_singleton _
          bodyIds_fresh := by simp [hc4_p0, s0_4, s0_2, s0_1]
          goals_eq := by
            simp [s0_5, hc4_p0, s0_4, s0_2, s0_1, ce_relabel_g, Term.relabel, ρ5.apply_reader,
              hρ5_v0, ce_subst_g, Term.subst]
          subst_eq := by simp [s0_5, hc4_p0, s0_4, s0_2, s0_1] }
      rename_owned := ce_rename_owned_swap hcl3_v0
      netIn_not_bound := by
        simp [hc4_p0, s0_4, s0_2, s0_1, mgu5, xZ0]
      res_ne := fun h => by
        have h' := congrArg (fun r => r.goals.head?.map fun g => g.id) h
        simp [s0_5, hc4_p0, s0_4, s0_2, s0_1] at h'
      netOut_eq := by simp [s0_5, hc4_p0, s0_4, s0_2, s0_1]
      netIn_eq := by simp [s0_5, hc4_p0, s0_4, s0_2, s0_1]
      userIn_eq := by simp [s0_5, hc4_p0, s0_4, s0_2, s0_1]
      mat_eq := rfl
      action_eq := rfl }
  let c5 := Function.update c4 p0 s0_5
  let run5 : MaGLPRun ceProgram Finset.univ ceInitConfig c5 := .snoc run4 (.reduce p0 s0_5 d5 rfl)
  have hprop5 : run5.IsProper := by
    rw [MaGLPRun.isProper_snoc_reduce_iff]
    refine ⟨hprop4, ce_varsApart_swap hcl3_v0 ?_⟩
    intro u hu
    have hused4 : run4.agentUsedVars p0 =
        (MaGLPRun.nil (M := ceProgram) (P := Finset.univ) (init := ceInitConfig)).agentUsedVars p0
          ++ (ceCl0.relabel ρ1.apply).vars := by
      simp only [run4, run3, run2, run1, MaGLPRun.agentUsedVars_snoc_comm,
        MaGLPRun.agentUsedVars_snoc_reduce, hp01, ↓reduceIte]; rfl
    rw [hused4, List.mem_append] at hu
    rcases hu with h0 | h1
    · exact (hinit_p0 u h0).2.1.symm
    · rw [ce_relabeled_base_swap hcl0_v0 u h1]; simp [xZ0, xW]
  -- Step 6: Self-communicate `0 → 0`: `xZ0? := xY?` into `g(xZ0?)`.
  have hc5_p0 : c5 p0 = s0_5 := by simp [c5]
  have hc5_p1 : c5 p1 = s1_4 := by simp [c5, Function.update_of_ne hp01.symm, hc4_p1]
  have hmem_z0 : (materializeLocal p0.1 (c5 p0)).res.subst.map xZ0 =
      some (Term.var (.reader xY)) := by
    simp only [hc5_p0, s0_5, s0_4, s0_2, s0_1, materializeLocal_mk_true]
    have hnone : ((ReaderSubst.empty.comp (ReaderSubst.ofWriterSubst mgu1)).erase ceXU1).map xZ0 =
        none := by
      rw [ReaderSubst.erase_map_of_ne _ (by simp [xZ0]), ReaderSubst.comp_map_of_none rfl,
        ReaderSubst.ofWriterSubst_map]
      exact (mgu1.lookup_eq_none_iff xZ0).mpr (by simp [mgu1, xZ0, xW])
    rw [ReaderSubst.comp_map_of_none hnone, ReaderSubst.ofWriterSubst_map]
    exact (mgu5.lookup_eq_some_iff xZ0 _).mpr (by simp [mgu5])
  let s0_6 : MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ :=
    { s0_5 with
      res := ⟨[⟨3, ceG (Term.var (.reader xY))⟩], s0_5.res.subst.erase xZ0⟩
      lastAction := some (.comm 0 0 xZ0 3) }
  let d6 : MaGLPCommStep p0.1 p0.1 (c5 p0) (c5 p0) s0_6 s0_6 :=
    { goalIdx := 0
      goal := ⟨3, ceG (Term.var (.reader xZ0))⟩
      goal_mem := by simp [hc5_p0, s0_5, s0_4, s0_2, s0_1]
      var := xZ0
      term := Term.var (.reader xY)
      mem_subst := hmem_z0
      mem_goal := by simp [ce_vars_g]
      goals_p_eq := by
        simp [s0_6, hc5_p0, s0_5, s0_4, s0_2, s0_1, ce_subst_g, Term.subst,
          ReaderSubst.toFun_single_reader_self]
      subst_p_eq := by simp [s0_6, hc5_p0, s0_5, s0_4, s0_2, s0_1]
      goals_q_eq := by
        simp [s0_6, hc5_p0, s0_5, s0_4, s0_2, s0_1, ce_subst_g, Term.subst,
          ReaderSubst.toFun_single_reader_self]
      subst_q_eq := by simp [s0_6, hc5_p0, s0_5, s0_4, s0_2, s0_1]
      goals_q_ne := by
        intro h
        have h' := congrArg (fun l => l.head?.map fun g => g.atom) h
        simp only [s0_6, hc5_p0, s0_5, s0_4, s0_2, s0_1, materializeLocal_mk_true,
          List.head?_cons, Option.map_some, Option.some.injEq, ceG] at h'
        have harg := ce_atom_args_eq h' (0 : Fin 1)
        simp [xY, xZ0] at harg
      netOut_p_eq := by simp [s0_6, hc5_p0, s0_5, s0_4, s0_2, s0_1]
      netIn_p_eq := by simp [s0_6, hc5_p0, s0_5, s0_4, s0_2, s0_1]
      userIn_p_eq := by simp [s0_6, hc5_p0, s0_5, s0_4, s0_2, s0_1]
      mat_p_eq := rfl
      action_p_eq := rfl
      netOut_q_eq := by simp [s0_6, hc5_p0, s0_5, s0_4, s0_2, s0_1]
      netIn_q_eq := by simp [s0_6, hc5_p0, s0_5, s0_4, s0_2, s0_1]
      userIn_q_eq := by simp [s0_6, hc5_p0, s0_5, s0_4, s0_2, s0_1]
      mat_q_eq := rfl
      action_q_eq := rfl }
  let c6 := if p0 = p0 then Function.update c5 p0 s0_6
    else Function.update (Function.update c5 p0 s0_6) p0 s0_6
  let run6 : MaGLPRun ceProgram Finset.univ ceInitConfig c6 :=
    .snoc run5 (.comm p0 p0 s0_6 s0_6 d6 (fun _ => rfl) rfl)
  have hprop6 : run6.IsProper := (MaGLPRun.isProper_snoc_comm_iff ..).mpr hprop5
  -- Step 7: Communicate `1 → 0`: `xY? := xW?` into `g(xY?)`.
  have hc6_p0 : c6 p0 = s0_6 := by simp [c6]
  have hc6_p1 : c6 p1 = s1_4 := by simp [c6, Function.update_of_ne hp01.symm, hc5_p1]
  have hmem_y : (materializeLocal p1.1 (c6 p1)).res.subst.map xY =
      some (Term.var (.reader xW)) := by
    simp only [hc6_p1, s1_4, s1_3, materializeLocal_mk_true]
    rw [ReaderSubst.erase_map_of_ne _ (by simp [xY]), ReaderSubst.comp_map_of_none rfl,
      ReaderSubst.ofWriterSubst_map]
    exact (mgu3.lookup_eq_some_iff xY _).mpr (by simp [mgu3])
  let s1_7 : MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ :=
    { s1_4 with
      res := ⟨[], s1_4.res.subst.erase xY⟩
      lastAction := some (.comm 1 0 xY 3) }
  let s0_7 : MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ :=
    { s0_6 with
      res := ⟨[⟨3, ceG (Term.var (.reader xW))⟩], s0_6.res.subst⟩
      lastAction := some (.comm 1 0 xY 3) }
  let d7 : MaGLPCommStep p1.1 p0.1 (c6 p1) (c6 p0) s1_7 s0_7 :=
    { goalIdx := 0
      goal := ⟨3, ceG (Term.var (.reader xY))⟩
      goal_mem := by simp [hc6_p0, s0_6, s0_5, s0_4, s0_2, s0_1]
      var := xY
      term := Term.var (.reader xW)
      mem_subst := hmem_y
      mem_goal := by simp [ce_vars_g]
      goals_p_eq := by simp [s1_7, hc6_p1, s1_4, s1_3, p0, p1]
      subst_p_eq := by simp [s1_7, hc6_p1, s1_4, s1_3]
      goals_q_eq := by
        simp [s0_7, hc6_p0, s0_6, s0_5, s0_4, s0_2, s0_1,
          ce_subst_g, Term.subst, ReaderSubst.toFun_single_reader_self]
      subst_q_eq := by simp [s0_7, hc6_p0, s0_6, s0_5, s0_4, s0_2, s0_1, p0, p1]
      goals_q_ne := by
        intro h
        have h' := congrArg (fun l => l.head?.map fun g => g.atom) h
        simp only [s0_7, hc6_p0, s0_6, s0_5, s0_4, s0_2, s0_1, materializeLocal_mk_true,
          List.head?_cons, Option.map_some, Option.some.injEq, ceG] at h'
        have harg := ce_atom_args_eq h' (0 : Fin 1)
        simp [xW, xY] at harg
      netOut_p_eq := by simp [s1_7, hc6_p1, s1_4, s1_3]
      netIn_p_eq := by simp [s1_7, hc6_p1, s1_4, s1_3]
      userIn_p_eq := by simp [s1_7, hc6_p1, s1_4, s1_3]
      mat_p_eq := rfl
      action_p_eq := rfl
      netOut_q_eq := by simp [s0_7, hc6_p0, s0_6, s0_5, s0_4, s0_2, s0_1]
      netIn_q_eq := by simp [s0_7, hc6_p0, s0_6, s0_5, s0_4, s0_2, s0_1]
      userIn_q_eq := by simp [s0_7, hc6_p0, s0_6, s0_5, s0_4, s0_2, s0_1]
      mat_q_eq := rfl
      action_q_eq := rfl }
  let c7 := if p1 = p0 then Function.update c6 p1 s1_7
    else Function.update (Function.update c6 p1 s1_7) p0 s0_7
  let run7 : MaGLPRun ceProgram Finset.univ ceInitConfig c7 :=
    .snoc run6 (.comm p1 p0 s1_7 s0_7 d7 (fun h => False.elim (hp01 h.symm)) rfl)
  have hprop7 : run7.IsProper := (MaGLPRun.isProper_snoc_comm_iff ..).mpr hprop6
  -- Step 8: Self-communicate `0 → 0`: `xW? := f(ceXV?)` (still unrewritten!) into `g(xW?)`.
  have hc7_p0 : c7 p0 = s0_7 := by simp [c7, hp01.symm]
  have hmem_w : (materializeLocal p0.1 (c7 p0)).res.subst.map xW =
      some (ceF (Term.var (.reader ceXV))) := by
    simp only [hc7_p0, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1, materializeLocal_mk_true]
    rw [ReaderSubst.erase_map_of_ne _ (by simp [xW, xZ0])]
    have h1 : ((ReaderSubst.empty.comp (ReaderSubst.ofWriterSubst mgu1)).erase ceXU1).map xW =
        some (ceF (Term.var (.reader ceXV))) := by
      rw [ReaderSubst.erase_map_of_ne _ (by simp [xW]), ReaderSubst.comp_map_of_none rfl,
        ReaderSubst.ofWriterSubst_map]
      exact (mgu1.lookup_eq_some_iff xW _).mpr (by simp [mgu1])
    rw [ReaderSubst.comp_map_of_some h1]
    have hxv_none : (ReaderSubst.ofWriterSubst mgu5).map ceXV = none := by
      rw [ReaderSubst.ofWriterSubst_map]
      exact (mgu5.lookup_eq_none_iff ceXV).mpr (by simp [mgu5, xZ0])
    rw [ce_subst_f, Term.subst, ReaderSubst.toFun_reader_of_none hxv_none]
  let s0_8 : MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ :=
    { s0_7 with
      res := ⟨[⟨3, ceG (ceF (Term.var (.reader ceXV)))⟩], s0_7.res.subst.erase xW⟩
      lastAction := some (.comm 0 0 xW 3) }
  let d8 : MaGLPCommStep p0.1 p0.1 (c7 p0) (c7 p0) s0_8 s0_8 :=
    { goalIdx := 0
      goal := ⟨3, ceG (Term.var (.reader xW))⟩
      goal_mem := by simp [hc7_p0, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
      var := xW
      term := ceF (Term.var (.reader ceXV))
      mem_subst := hmem_w
      mem_goal := by simp [ce_vars_g]
      goals_p_eq := by
        simp [s0_8, hc7_p0, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1,
          ce_subst_g, Term.subst, ReaderSubst.toFun_single_reader_self]
      subst_p_eq := by simp [s0_8, hc7_p0, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
      goals_q_eq := by
        simp [s0_8, hc7_p0, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1,
          ce_subst_g, Term.subst, ReaderSubst.toFun_single_reader_self]
      subst_q_eq := by simp [s0_8, hc7_p0, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
      goals_q_ne := by
        intro h
        have h' := congrArg (fun l => l.head?.map fun g => g.atom) h
        simp only [s0_8, hc7_p0, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1, materializeLocal_mk_true,
          List.head?_cons, Option.map_some, Option.some.injEq, ceG] at h'
        have harg := ce_atom_args_eq h' (0 : Fin 1)
        simp [ceF] at harg
      netOut_p_eq := by simp [s0_8, hc7_p0, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
      netIn_p_eq := by simp [s0_8, hc7_p0, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
      userIn_p_eq := by simp [s0_8, hc7_p0, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
      mat_p_eq := rfl
      action_p_eq := rfl
      netOut_q_eq := by simp [s0_8, hc7_p0, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
      netIn_q_eq := by simp [s0_8, hc7_p0, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
      userIn_q_eq := by simp [s0_8, hc7_p0, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
      mat_q_eq := rfl
      action_q_eq := rfl }
  let c8 := if p0 = p0 then Function.update c7 p0 s0_8
    else Function.update (Function.update c7 p0 s0_8) p0 s0_8
  let run8 : MaGLPRun ceProgram Finset.univ ceInitConfig c8 :=
    .snoc run7 (.comm p0 p0 s0_8 s0_8 d8 (fun _ => rfl) rfl)
  have hprop8 : run8.IsProper := (MaGLPRun.isProper_snoc_comm_iff ..).mpr hprop7
  -- Step 9: Agent 0 reduces `g(f(ceXV?))` with `ceCl5` (`ceV0 ↦ xZ1`), producing `p2(xZ1?)`!
  have hc8_p0 : c8 p0 = s0_8 := by simp [c8]
  let ρ9 : GLPRenaming CEVar := ⟨Equiv.swap ceV0 xZ1, (Equiv.swap ceV0 xZ1).injective⟩
  have hρ9_v0 : ρ9.onBase ceV0 = xZ1 := Equiv.swap_apply_left ceV0 xZ1
  let mgu9 : WriterSubst CELang CEVar :=
    ⟨[(xZ1, Term.var (.reader ceXV))], by simp, by simp [xZ1]⟩
  have hmgu9_z1 : mgu9.toFun (.writer xZ1) = Term.var (.reader ceXV) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu9])
  have hmgu9 : IsWriterMGU (ceG (ceF (Term.var (.reader ceXV))))
      (ceCl5.relabel ρ9.apply).head mgu9 := by
    apply ce_writer_mgu_of_list
    · simp only [Clause.relabel_head, ce_relabel_g, ce_relabel_f, Term.relabel, ρ9.apply_writer,
        hρ9_v0, ce_subst_g, ce_subst_f, Term.subst, WriterSubst.toFun_reader, hmgu9_z1]
    · intro x hx τ hτ
      simp only [Clause.relabel_head, ce_relabel_g, ce_relabel_f, Term.relabel, ρ9.apply_writer,
        hρ9_v0] at hτ
      have ha0 := ce_atom_arg_eq hτ rfl rfl (0 : Fin 1)
      simp only [Matrix.cons_val_zero, ce_subst_f, Term.subst, WriterSubst.toFun_reader] at ha0
      have h1 := ce_func1_arg_eq ha0
      simp only [mgu9, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_singleton] at hx
      subst hx
      rw [hmgu9_z1]; simpa [Term.subst] using h1
  let s0_9 : MaGLPLocalState (Fin 2) CEAppFn CEAppRel ℕ ℕ :=
    { s0_8 with
      res := ⟨[⟨4, ceP2 (Term.var (.reader xZ1))⟩],
              s0_8.res.subst.comp (ReaderSubst.ofWriterSubst mgu9)⟩
      lastAction := some (.reduce 0 3 5) }
  let d9 : MaGLPReduceStep ceProgram p0.1 (c8 p0) s0_9 :=
    { step :=
        { goalIdx := 0
          goal := ⟨3, ceG (ceF (Term.var (.reader ceXV)))⟩
          goal_mem := by simp [hc8_p0, s0_8, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
          clauseIdx := 5
          clause := ceCl5
          clause_mem := rfl
          first_clause := fun j hj c' hc' => by
            interval_cases j
            · simp only [ceProgram, List.getElem?_cons_zero, Option.some.injEq] at hc'; subst hc'
              exact ce_not_canReduceWith_of_ne_rel (by intro h; cases h.1)
            · simp only [ceProgram, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.some.injEq] at hc'
              subst hc'
              exact ce_not_canReduceWith_of_ne_rel (by intro h; cases h.1)
            · simp only [ceProgram, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.some.injEq] at hc'
              subst hc'
              exact ce_not_canReduceWith_of_ne_rel (by intro h; cases h.1)
            · simp only [ceProgram, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.some.injEq] at hc'
              subst hc'
              exact ce_not_canReduceWith_of_ne_rel (by
                intro h; have := eq_of_heq h.2; cases this)
            · simp only [ceProgram, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.some.injEq] at hc'
              subst hc'
              intro hcr
              rw [canReduceWith_iff] at hcr
              rcases hcr with ⟨b, σ, hred⟩
              rw [glpReduction_iff] at hred
              rcases hred with ⟨ρ, _, _, hmgu⟩
              have hu := hmgu.unifies
              rw [ceCl4, Clause.relabel_head, ce_relabel_g, ce_relabel_f, ce_relabel_a] at hu
              have ha0 := ce_atom_arg_eq hu rfl rfl (0 : Fin 1)
              simp only [Matrix.cons_val_zero, ce_subst_f, ce_subst_a, Term.subst,
                WriterSubst.toFun_reader] at ha0
              have hbad := ce_func1_arg_eq ha0
              simp [ceA] at hbad
          rename := ρ9
          apart_goal := ce_varsApart_swap hcl5_v0 (by
            intro u hu
            simp only [ce_vars_g, ce_vars_f, termVars_var, List.mem_singleton] at hu
            subst hu; simp [xZ1])
          mgu := mgu9
          is_mgu := hmgu9
          bodyIds := [4]
          bodyIds_len := rfl
          bodyIds_nodup := List.nodup_singleton _
          bodyIds_fresh := by
            simp [hc8_p0, s0_8, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
          goals_eq := by
            simp [s0_9, hc8_p0, s0_8, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1,
              ce_relabel_p2, Term.relabel, ρ9.apply_reader, hρ9_v0, ce_subst_p2, Term.subst]
          subst_eq := by
            simp [s0_9, hc8_p0, s0_8, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1] }
      rename_owned := ce_rename_owned_swap hcl5_v0
      netIn_not_bound := by
        simp [hc8_p0, s0_8, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1, mgu9, xZ1]
      res_ne := fun h => by
        have h' := congrArg (fun r => r.goals.head?.map fun g => g.id) h
        simp [s0_9, hc8_p0, s0_8, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1] at h'
      netOut_eq := by
        simp [s0_9, hc8_p0, s0_8, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
      netIn_eq := by
        simp [s0_9, hc8_p0, s0_8, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
      userIn_eq := by
        simp [s0_9, hc8_p0, s0_8, s0_7, s0_6, s0_5, s0_4, s0_2, s0_1]
      mat_eq := rfl
      action_eq := rfl }
  let c9 := Function.update c8 p0 s0_9
  let run9 : MaGLPRun ceProgram Finset.univ ceInitConfig c9 := .snoc run8 (.reduce p0 s0_9 d9 rfl)
  have hprop9 : run9.IsProper := by
    rw [MaGLPRun.isProper_snoc_reduce_iff]
    refine ⟨hprop8, ce_varsApart_swap hcl5_v0 ?_⟩
    intro u hu
    have hused8 : run8.agentUsedVars p0 =
        ((MaGLPRun.nil (M := ceProgram) (P := Finset.univ) (init := ceInitConfig)).agentUsedVars p0
          ++ (ceCl0.relabel ρ1.apply).vars) ++ (ceCl3.relabel ρ5.apply).vars := by
      simp only [run8, run7, run6, run5, run4, run3, run2, run1, MaGLPRun.agentUsedVars_snoc_comm,
        MaGLPRun.agentUsedVars_snoc_reduce, hp01, ↓reduceIte]; rfl
    rw [hused8, List.mem_append, List.mem_append] at hu
    rcases hu with (h0 | h1) | h5
    · exact (hinit_p0 u h0).2.2.symm
    · rw [ce_relabeled_base_swap hcl0_v0 u h1]; simp [xZ1, xW]
    · rw [ce_relabeled_base_swap hcl3_v0 u h5]; simp [xZ1, xZ0]
  refine ⟨c9, run9, hprop9, ⟨4, ceP2 (Term.var (.reader xZ1))⟩, ?_, Term.var (.reader xZ1), rfl⟩
  simp [c9, p0, s0_9]

end CounterexampleRun

end Papers.arxiv_2607_21189
