module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melki Bino, "Probabilistic-bit Guided CDCL
   for SAT Solving using Ising Consensus Assumptions", arXiv:2605.04033,
   https://arxiv.org/abs/2605.04033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.CDCL.Watched
public import Papers.arxiv_2605_04033.SubcubeAndBCP

/-!
# Attempt-Retry-Fallback Hybrid CDCL Protocol and Clause-Reuse Soundness

Formalizes the three-stage assumption-guided CDCL attempt, retry, and unrestricted fallback
protocol, its accumulated conflict and propagation counters (`N_conf`, `N_prop`), learned-clause
reuse soundness, and end-to-end SAT/UNSAT soundness and completeness directly on top of the
verified watched-literal CDCL solver `Cslib.Algorithms.Lean.CDCL` from Sections 2 and 3.2 of
Melki Bino, *"Probabilistic-bit Guided CDCL for SAT Solving using Ising Consensus Assumptions"*
(`arXiv:2605.04033`, `main.tex:113-116`, `279-293`, `380-384`, `561-575`, `690-700`).

## Main definitions

* `AttemptOutcome`, `budgetedCDCL`: conflict-budget-limited CDCL call built directly from
  `Cslib.Algorithms.Lean.CDCL.loop` with conflict limit `B`.
* `HybridSolverOptions`, `HybridStage`, `HybridOutcome`: parameters (`B₁ = 1500`, `B₂ = 1000`,
  `main.tex:694`), execution stage, and accumulated conflict/propagation counters.
* `hybridCDCL`: attempt (`B₁`) → retry (`B₂`) → unrestricted CDCL fallback pipeline
  (`main.tex:561-568`).
* `EntailedBy`, `assumptionConflictClause`, `hybridCDCLWithReuse`: learned-clause entailment
  and fallback clause reuse (`main.tex:570-574`).
* `liftLiteral`, `liftCNF`, `pbitGuidedCDCL`: full end-to-end pipeline connecting `Fin n`
  p-bit consensus assumption extraction (`topKReplicas` + `consensusAssumptions`) to `hybridCDCL`.

## Main results

* `hybridCDCL_sat`, `hybridCDCL_unsat`, `isSat_hybridCDCL_iff`: unconditional SAT/UNSAT
  soundness and completeness of the hybrid attempt-retry-fallback protocol (`main.tex:566-568`).
* `hybridCDCL_fallback_of_unsat`: any unsatisfiable formula always reaches unrestricted fallback
  and yields a verified LRAT certificate.
* `hybridCDCL_counters_eq_sum`: exact accounting of accumulated `N_conf` and `N_prop` across
  executed stages (`main.tex:280-293`, `698-700`).
* `assumptionConflictClause_entailed`, `eval_append_entailed`, `isSat_hybridCDCLWithReuse_iff`:
  soundness and completeness when reusing clauses entailed by `F` (including negated failing
  assumption cores) during unrestricted fallback (`main.tex:570-574`).
* `isSat_pbitGuidedCDCL_iff`: end-to-end soundness and completeness of the complete p-bit-guided
  hybrid CDCL solver for arbitrary CNF formulas and replica ensembles.
-/

public section

namespace Papers.arxiv_2605_04033

open Cslib.Logic.PL
open Cslib.Algorithms.Lean

/-! ### Budgeted CDCL attempt on `Cslib.Algorithms.Lean.CDCL` -/

/-- Outcome of a single conflict-budget-limited CDCL invocation on `φ` with conflict budget `B`.
-/
inductive AttemptOutcome (φ : CNF ℕ) (budget : ℕ) : Type
  /-- The solver found a verified satisfying assignment within the budget. -/
  | sat (σ : ℕ → Bool) (h : φ.eval σ = true) (stats : CDCL.Stats)
  /-- The solver proved `φ` unsatisfiable with an LRAT-checked certificate within the budget. -/
  | unsat (cert : Array Std.Tactic.BVDecide.LRAT.IntAction) (h : φ.checkLRAT cert = true)
      (stats : CDCL.Stats)
  /-- The conflict budget `budget` was reached before deciding `φ`. -/
  | budgetExhausted (stats : CDCL.Stats) (hReached : budget ≤ stats.conflicts)

/-- Extract the solver-reported statistics from an `AttemptOutcome`. -/
@[expose] def AttemptOutcome.stats {φ : CNF ℕ} {budget : ℕ} :
    AttemptOutcome φ budget → CDCL.Stats
  | .sat _ _ st => st
  | .unsat _ _ st => st
  | .budgetExhausted st _ => st

/-- Run the verified watched-literal CDCL loop `Cslib.Algorithms.Lean.CDCL.loop` on `φ` with
a hard conflict budget `budget` (`main.tex:562-565`). -/
@[expose] def budgetedCDCL (o : CDCL.Options) (budget : ℕ) (φ : CNF ℕ) :
    AttemptOutcome φ budget :=
  let S := CDCL.WExec.init φ o
  have hS : S.Inv := CDCL.WExec.init_inv φ o
  have hm : S.measure < CDCL.restartBound φ := hS.measure_lt_restartBound
  have hD : CDCL.restartBound φ < 2 ^ ((CDCL.restartBound φ).log2 + 1) := Nat.lt_log2_self
  match CDCL.loop φ (some (S.stats.conflicts + budget)) S.stats.conflicts
      ((CDCL.restartBound φ).log2 + 1) S hS (by omega) with
  | .done (.sat σ hσ, st) => .sat σ hσ st
  | .done (.unsat cert hcert, st) => .unsat cert hcert st
  | .next _ _ hm' _ => absurd hm' (by omega)
  | .restart S' _ hr =>
      .budgetExhausted S'.stats (by
        obtain ⟨n, hn, hle, _⟩ := hr
        cases hn
        omega)

/-! ### Three-stage attempt-retry-fallback protocol (`main.tex:561-575`) -/

/-- Which stage of the hybrid CDCL protocol produced the final answer. -/
inductive HybridStage : Type
  /-- Solved during the initial assumption-guided attempt (budget `B₁`). -/
  | guided1
  /-- Solved during the retry assumption-guided attempt (budget `B₂`). -/
  | guided2
  /-- Solved by the unrestricted CDCL fallback without p-bit assumptions. -/
  | fallback
  deriving DecidableEq, Repr

/-- Configuration for the hybrid p-bit-guided CDCL protocol, defaulting to the paper's budgets
`B₁ = 1500` and `B₂ = 1000` (`main.tex:694`). -/
structure HybridSolverOptions where
  /-- Backend CDCL solver options. -/
  cdcl : CDCL.Options := {}
  /-- Conflict budget `B₁` for the initial guided attempt. -/
  budget1 : ℕ := 1500
  /-- Conflict budget `B₂` for the retry guided attempt. -/
  budget2 : ℕ := 1000
  deriving Repr

/-- Complete output of the hybrid CDCL protocol, including the verified SAT/UNSAT result,
terminating stage, per-stage statistics, and accumulated conflict/propagation counters
(`main.tex:280-293`, `698-700`). -/
structure HybridOutcome where
  /-- Final SAT model or LRAT UNSAT certificate. -/
  result : DPLL.Result
  /-- Stage at which the protocol terminated. -/
  stage : HybridStage
  /-- Counters from Stage 1 (initial guided attempt). -/
  stage1Stats : CDCL.Stats
  /-- Counters from Stage 2 (retry attempt), when invoked. -/
  stage2Stats : Option CDCL.Stats
  /-- Counters from Stage 3 (unrestricted fallback), when invoked. -/
  fallbackStats : Option CDCL.Stats
  /-- Total accumulated conflict count `N_conf`. -/
  totalConflicts : ℕ
  /-- Total accumulated propagation count `N_prop`. -/
  totalPropagations : ℕ

/-- Whether the hybrid call fell back to unrestricted CDCL (`main.tex:566-568`). -/
@[expose] def HybridOutcome.usedFallback (out : HybridOutcome) : Bool :=
  decide (out.stage = .fallback)

/-- `out.usedFallback = true` iff `out.stage = .fallback`. -/
theorem HybridOutcome.usedFallback_eq_true_iff (out : HybridOutcome) :
    out.usedFallback = true ↔ out.stage = .fallback := by
  simp [usedFallback]

/-- `out.usedFallback = false` iff `out.stage ≠ .fallback`. -/
theorem HybridOutcome.usedFallback_eq_false_iff (out : HybridOutcome) :
    out.usedFallback = false ↔ out.stage ≠ .fallback := by
  simp [usedFallback]

/-- Helper computing optional counter contribution (`0` when a stage is not executed). -/
@[expose] def optConflicts (o : Option CDCL.Stats) : ℕ :=
  match o with
  | none => 0
  | some st => st.conflicts

/-- Helper computing optional propagation counter contribution. -/
@[expose] def optPropagations (o : Option CDCL.Stats) : ℕ :=
  match o with
  | none => 0
  | some st => st.propagations

/-- The three-stage hybrid CDCL protocol (`main.tex:561-568`):
1. Run budgeted CDCL (`B₁`) under assumption set `A₁`.
2. If Stage 1 does not return SAT (either budget exhausted or restricted subproblem UNSAT),
   retry with budgeted CDCL (`B₂`) under assumption set `A₂`.
3. If both guided attempts fail to find a model, fall back to unrestricted complete CDCL
   `CDCL.solveWith opts.cdcl φ` without assumptions. -/
@[expose] def hybridCDCL (opts : HybridSolverOptions) (φ : CNF ℕ)
    (A₁ A₂ : List (Literal ℕ)) : HybridOutcome :=
  match budgetedCDCL opts.cdcl opts.budget1 (withAssumptions φ A₁) with
  | .sat σ _ st1 =>
      { result := .sat σ
        stage := .guided1
        stage1Stats := st1
        stage2Stats := none
        fallbackStats := none
        totalConflicts := st1.conflicts
        totalPropagations := st1.propagations }
  | o1 =>
      let st1 := o1.stats
      match budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) with
      | .sat σ _ st2 =>
          { result := .sat σ
            stage := .guided2
            stage1Stats := st1
            stage2Stats := some st2
            fallbackStats := none
            totalConflicts := st1.conflicts + st2.conflicts
            totalPropagations := st1.propagations + st2.propagations }
      | o2 =>
          let st2 := o2.stats
          let fb := CDCL.solveWith opts.cdcl φ
          { result := fb.1
            stage := .fallback
            stage1Stats := st1
            stage2Stats := some st2
            fallbackStats := some fb.2
            totalConflicts := st1.conflicts + st2.conflicts + fb.2.conflicts
            totalPropagations := st1.propagations + st2.propagations + fb.2.propagations }

/-- Soundness for SAT (`main.tex:114-116`, `316-318`): any model returned by `hybridCDCL`
satisfies the original unrestricted formula `φ`. -/
theorem hybridCDCL_sat {opts : HybridSolverOptions} {φ : CNF ℕ}
    {A₁ A₂ : List (Literal ℕ)} {σ : ℕ → Bool}
    (h : (hybridCDCL opts φ A₁ A₂).result = .sat σ) :
    φ.eval σ = true := by
  unfold hybridCDCL at h
  cases h1 : budgetedCDCL opts.cdcl opts.budget1 (withAssumptions φ A₁) with
  | sat σ₁ hσ₁ st1 =>
    rw [h1] at h
    cases h
    exact eval_of_eval_withAssumptions hσ₁
  | unsat _ _ _ =>
    rw [h1] at h
    cases h2 : budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) with
    | sat σ₂ hσ₂ st2 =>
      rw [h2] at h
      cases h
      exact eval_of_eval_withAssumptions hσ₂
    | unsat _ _ _ =>
      rw [h2] at h
      exact CDCL.solveWith_sat h
    | budgetExhausted _ _ =>
      rw [h2] at h
      exact CDCL.solveWith_sat h
  | budgetExhausted _ _ =>
    rw [h1] at h
    cases h2 : budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) with
    | sat σ₂ hσ₂ st2 =>
      rw [h2] at h
      cases h
      exact eval_of_eval_withAssumptions hσ₂
    | unsat _ _ _ =>
      rw [h2] at h
      exact CDCL.solveWith_sat h
    | budgetExhausted _ _ =>
      rw [h2] at h
      exact CDCL.solveWith_sat h

/-- Soundness for UNSAT (`main.tex:113-116`, `318-320`, `566-568`): any UNSAT certificate
returned by `hybridCDCL` is accepted by the LRAT checker on the original formula `φ` (never on
a restricted subproblem). -/
theorem hybridCDCL_unsat {opts : HybridSolverOptions} {φ : CNF ℕ}
    {A₁ A₂ : List (Literal ℕ)} {cert : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (h : (hybridCDCL opts φ A₁ A₂).result = .unsat cert) :
    φ.checkLRAT cert = true := by
  unfold hybridCDCL at h
  cases h1 : budgetedCDCL opts.cdcl opts.budget1 (withAssumptions φ A₁) with
  | sat _ _ _ =>
    rw [h1] at h
    cases h
  | unsat _ _ _ =>
    rw [h1] at h
    cases h2 : budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) with
    | sat _ _ _ =>
      rw [h2] at h
      cases h
    | unsat _ _ _ =>
      rw [h2] at h
      exact CDCL.solveWith_unsat h
    | budgetExhausted _ _ =>
      rw [h2] at h
      exact CDCL.solveWith_unsat h
  | budgetExhausted _ _ =>
    rw [h1] at h
    cases h2 : budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) with
    | sat _ _ _ =>
      rw [h2] at h
      cases h
    | unsat _ _ _ =>
      rw [h2] at h
      exact CDCL.solveWith_unsat h
    | budgetExhausted _ _ =>
      rw [h2] at h
      exact CDCL.solveWith_unsat h

/-- Completeness and soundness of the hybrid CDCL protocol (`main.tex:566-568`): regardless of
the assumptions `A₁, A₂` and conflict budgets `B₁, B₂`, `hybridCDCL` decides satisfiability of
`φ` exactly. -/
theorem isSat_hybridCDCL_iff (opts : HybridSolverOptions) (φ : CNF ℕ)
    (A₁ A₂ : List (Literal ℕ)) :
    (hybridCDCL opts φ A₁ A₂).result.isSat = true ↔ φ.Satisfiable :=
  DPLL.Result.isSat_iff (fun _ ↦ hybridCDCL_sat) (fun _ ↦ hybridCDCL_unsat)

/-- Whenever both guided assumption sets yield unsatisfiable restricted subproblems, `hybridCDCL`
falls back to unrestricted CDCL (`stage = .fallback`, `usedFallback = true`). -/
theorem hybridCDCL_fallback_of_unsat_assumptions {opts : HybridSolverOptions} {φ : CNF ℕ}
    {A₁ A₂ : List (Literal ℕ)}
    (h1u : ¬(withAssumptions φ A₁).Satisfiable)
    (h2u : ¬(withAssumptions φ A₂).Satisfiable) :
    (hybridCDCL opts φ A₁ A₂).stage = .fallback ∧
      (hybridCDCL opts φ A₁ A₂).usedFallback = true := by
  unfold hybridCDCL HybridOutcome.usedFallback
  cases h1 : budgetedCDCL opts.cdcl opts.budget1 (withAssumptions φ A₁) with
  | sat σ hσ _ => exact absurd ⟨σ, hσ⟩ h1u
  | unsat _ _ _ =>
    cases h2 : budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) with
    | sat σ hσ _ => exact absurd ⟨σ, hσ⟩ h2u
    | unsat _ _ _ => simp
    | budgetExhausted _ _ => simp
  | budgetExhausted _ _ =>
    cases h2 : budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) with
    | sat σ hσ _ => exact absurd ⟨σ, hσ⟩ h2u
    | unsat _ _ _ => simp
    | budgetExhausted _ _ => simp

/-- Every unsatisfiable formula routes through unrestricted fallback (`usedFallback = true`) and
produces an LRAT certificate for `φ`. -/
theorem hybridCDCL_fallback_of_unsat {opts : HybridSolverOptions} {φ : CNF ℕ}
    (A₁ A₂ : List (Literal ℕ)) (hunsat : ¬φ.Satisfiable) :
    (hybridCDCL opts φ A₁ A₂).stage = .fallback ∧
      (hybridCDCL opts φ A₁ A₂).usedFallback = true :=
  hybridCDCL_fallback_of_unsat_assumptions
    (fun h ↦ hunsat (satisfiable_of_satisfiable_withAssumptions h))
    (fun h ↦ hunsat (satisfiable_of_satisfiable_withAssumptions h))

/-- Exact counter accounting (`main.tex:280-293`, `698-700`): accumulated conflict and
propagation counters equal the sum across all executed stages (attempt, retry, and fallback). -/
theorem hybridCDCL_counters_eq_sum (opts : HybridSolverOptions) (φ : CNF ℕ)
    (A₁ A₂ : List (Literal ℕ)) :
    let out := hybridCDCL opts φ A₁ A₂
    out.totalConflicts =
      out.stage1Stats.conflicts + optConflicts out.stage2Stats + optConflicts out.fallbackStats ∧
    out.totalPropagations =
      out.stage1Stats.propagations + optPropagations out.stage2Stats +
        optPropagations out.fallbackStats := by
  dsimp only
  unfold hybridCDCL
  cases budgetedCDCL opts.cdcl opts.budget1 (withAssumptions φ A₁) with
  | sat _ _ _ => simp [optConflicts, optPropagations]
  | unsat _ _ _ =>
    cases budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) <;>
      simp [optConflicts, optPropagations]
  | budgetExhausted _ _ =>
    cases budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) <;>
      simp [optConflicts, optPropagations]

/-! ### Learned-clause reuse during unrestricted fallback (`main.tex:570-574`) -/

/-- Semantic entailment of a learned clause `c` by the original formula `φ`. -/
def EntailedBy {V : Type*} (φ : CNF V) (c : Clause V) : Prop :=
  ∀ σ : V → Bool, φ.eval σ = true → c.eval σ = true

/-- Conflict clause `⋁_{ℓ ∈ U} ¬ℓ` blocking an unsatisfiable subset `U` of assumptions. -/
@[expose] def assumptionConflictClause {V : Type*} (U : List (Literal V)) : Clause V :=
  U.map Std.Sat.Literal.negate

/-- If `F ∧ ⋀ U` is unsatisfiable, then the negated-assumption clause `⋁_{ℓ ∈ U} ¬ℓ` is
logically entailed by `F` alone and is therefore safe to retain across fallback
(`main.tex:570-574`). -/
theorem assumptionConflictClause_entailed {V : Type*} {φ : CNF V} {U : List (Literal V)}
    (hunsat : ¬(withAssumptions φ U).Satisfiable) :
    EntailedBy φ (assumptionConflictClause U) := by
  intro σ hσ
  have hnot : ¬∀ l ∈ U, σ l.1 = l.2 := fun hall ↦
    hunsat ⟨σ, (eval_withAssumptions_iff φ U σ).mpr ⟨hσ, hall⟩⟩
  push Not at hnot
  obtain ⟨l, hl, hne⟩ := hnot
  rw [Clause.eval_eq_true_iff]
  refine ⟨l.negate, List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
  obtain ⟨v, b⟩ := l
  cases b <;> cases hv : σ v <;> simp_all [Std.Sat.Literal.negate]

/-- Appending any list of `φ`-entailed learned clauses preserves the exact evaluation of `φ`
on every Boolean assignment. -/
theorem eval_append_entailed {V : Type*} {φ learned : CNF V}
    (h : ∀ c ∈ learned, EntailedBy φ c) (σ : V → Bool) :
    (φ ++ learned).eval σ = φ.eval σ := by
  rw [Bool.eq_iff_iff, CNF.eval_append, Bool.and_eq_true]
  exact ⟨fun h' ↦ h'.1, fun hφ ↦ ⟨hφ, (CNF.eval_eq_true_iff σ learned).mpr fun c hc ↦ h c hc σ hφ⟩⟩

/-- Appending any list of `φ`-entailed learned clauses preserves satisfiability. -/
theorem satisfiable_append_entailed_iff {V : Type*} {φ learned : CNF V}
    (h : ∀ c ∈ learned, EntailedBy φ c) :
    (φ ++ learned).Satisfiable ↔ φ.Satisfiable :=
  exists_congr fun σ ↦ by rw [eval_append_entailed h σ]

/-- Three-stage hybrid CDCL protocol with learned-clause reuse in the unrestricted fallback stage
(`main.tex:570-574`): Stage 3 runs complete CDCL on `φ ++ learned`. -/
@[expose] def hybridCDCLWithReuse (opts : HybridSolverOptions) (φ learned : CNF ℕ)
    (A₁ A₂ : List (Literal ℕ)) : HybridOutcome :=
  match budgetedCDCL opts.cdcl opts.budget1 (withAssumptions φ A₁) with
  | .sat σ _ st1 =>
      { result := .sat σ
        stage := .guided1
        stage1Stats := st1
        stage2Stats := none
        fallbackStats := none
        totalConflicts := st1.conflicts
        totalPropagations := st1.propagations }
  | o1 =>
      let st1 := o1.stats
      match budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) with
      | .sat σ _ st2 =>
          { result := .sat σ
            stage := .guided2
            stage1Stats := st1
            stage2Stats := some st2
            fallbackStats := none
            totalConflicts := st1.conflicts + st2.conflicts
            totalPropagations := st1.propagations + st2.propagations }
      | o2 =>
          let st2 := o2.stats
          let fb := CDCL.solveWith opts.cdcl (φ ++ learned)
          { result := fb.1
            stage := .fallback
            stage1Stats := st1
            stage2Stats := some st2
            fallbackStats := some fb.2
            totalConflicts := st1.conflicts + st2.conflicts + fb.2.conflicts
            totalPropagations := st1.propagations + st2.propagations + fb.2.propagations }

/-- Soundness for SAT under learned-clause reuse: any model returned by `hybridCDCLWithReuse`
satisfies `φ` (even without the entailment hypothesis). -/
theorem hybridCDCLWithReuse_sat {opts : HybridSolverOptions} {φ learned : CNF ℕ}
    {A₁ A₂ : List (Literal ℕ)} {σ : ℕ → Bool}
    (h : (hybridCDCLWithReuse opts φ learned A₁ A₂).result = .sat σ) :
    φ.eval σ = true := by
  unfold hybridCDCLWithReuse at h
  cases h1 : budgetedCDCL opts.cdcl opts.budget1 (withAssumptions φ A₁) with
  | sat σ₁ hσ₁ _ =>
    rw [h1] at h
    cases h
    exact eval_of_eval_withAssumptions hσ₁
  | unsat _ _ _ =>
    rw [h1] at h
    cases h2 : budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) with
    | sat σ₂ hσ₂ _ =>
      rw [h2] at h
      cases h
      exact eval_of_eval_withAssumptions hσ₂
    | unsat _ _ _ =>
      rw [h2] at h
      exact (Bool.and_eq_true _ _ |>.mp (by simpa using CDCL.solveWith_sat h)).1
    | budgetExhausted _ _ =>
      rw [h2] at h
      exact (Bool.and_eq_true _ _ |>.mp (by simpa using CDCL.solveWith_sat h)).1
  | budgetExhausted _ _ =>
    rw [h1] at h
    cases h2 : budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) with
    | sat σ₂ hσ₂ _ =>
      rw [h2] at h
      cases h
      exact eval_of_eval_withAssumptions hσ₂
    | unsat _ _ _ =>
      rw [h2] at h
      exact (Bool.and_eq_true _ _ |>.mp (by simpa using CDCL.solveWith_sat h)).1
    | budgetExhausted _ _ =>
      rw [h2] at h
      exact (Bool.and_eq_true _ _ |>.mp (by simpa using CDCL.solveWith_sat h)).1

/-- Soundness and completeness of hybrid CDCL with learned-clause reuse (`main.tex:570-574`):
whenever every reused clause is entailed by `φ`, `hybridCDCLWithReuse` decides `φ.Satisfiable`.
-/
theorem isSat_hybridCDCLWithReuse_iff (opts : HybridSolverOptions) {φ learned : CNF ℕ}
    (hlearned : ∀ c ∈ learned, EntailedBy φ c) (A₁ A₂ : List (Literal ℕ)) :
    (hybridCDCLWithReuse opts φ learned A₁ A₂).result.isSat = true ↔ φ.Satisfiable := by
  have hunsat : ∀ cert, (hybridCDCLWithReuse opts φ learned A₁ A₂).result = .unsat cert →
      ¬φ.Satisfiable := by
    intro cert h
    have hcert : (φ ++ learned).checkLRAT cert = true := by
      unfold hybridCDCLWithReuse at h
      cases h1 : budgetedCDCL opts.cdcl opts.budget1 (withAssumptions φ A₁) with
      | sat _ _ _ => rw [h1] at h; cases h
      | unsat _ _ _ =>
        rw [h1] at h
        cases h2 : budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) with
        | sat _ _ _ => rw [h2] at h; cases h
        | unsat _ _ _ => rw [h2] at h; exact CDCL.solveWith_unsat h
        | budgetExhausted _ _ => rw [h2] at h; exact CDCL.solveWith_unsat h
      | budgetExhausted _ _ =>
        rw [h1] at h
        cases h2 : budgetedCDCL opts.cdcl opts.budget2 (withAssumptions φ A₂) with
        | sat _ _ _ => rw [h2] at h; cases h
        | unsat _ _ _ => rw [h2] at h; exact CDCL.solveWith_unsat h
        | budgetExhausted _ _ => rw [h2] at h; exact CDCL.solveWith_unsat h
    rw [← satisfiable_append_entailed_iff hlearned]
    exact CNF.not_satisfiable_of_checkLRAT hcert
  cases hres : (hybridCDCLWithReuse opts φ learned A₁ A₂).result with
  | sat σ =>
    exact ⟨fun _ ↦ ⟨σ, hybridCDCLWithReuse_sat hres⟩, fun _ ↦ rfl⟩
  | unsat cert =>
    exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h (hunsat cert hres)⟩

/-! ### End-to-end p-bit-guided CDCL pipeline (`main.tex:95-116`, `422-435`, `533-568`) -/

/-- Lift a literal on `Fin n` to a literal on `ℕ` via `Fin.val`. -/
@[expose] def liftLiteral {n : ℕ} (l : Literal (Fin n)) : Literal ℕ :=
  (l.1.1, l.2)

/-- Lift a CNF formula on `Fin n` to `CNF ℕ` via `CNF.relabel Fin.val`. -/
@[expose] def liftCNF {n : ℕ} (φ : CNF (Fin n)) : CNF ℕ :=
  φ.relabel Fin.val

/-- Evaluating a lifted CNF at `σ : ℕ → Bool` equals evaluating `φ` at `σ ∘ Fin.val`. -/
@[simp] theorem eval_liftCNF {n : ℕ} (σ : ℕ → Bool) (φ : CNF (Fin n)) :
    (liftCNF φ).eval σ = φ.eval (σ ∘ Fin.val) :=
  CNF.eval_relabel Fin.val σ φ

/-- Lifting a `Fin n` CNF to `ℕ` preserves satisfiability exactly. -/
theorem liftCNF_satisfiable_iff {n : ℕ} (φ : CNF (Fin n)) :
    (liftCNF φ).Satisfiable ↔ φ.Satisfiable :=
  CNF.satisfiable_relabel Fin.val_injective φ

/-- Complete end-to-end p-bit-guided hybrid CDCL solver (`main.tex:95-116`, `422-435`):
ranks the `R` p-bit replicas by direct violation count `V(s)`, extracts the top-`H`
high-agreement consensus literals `ρ_pbit` from the top-`k` replicas, and invokes the
three-stage attempt-retry-fallback CDCL solver on `liftCNF φ`. -/
noncomputable def pbitGuidedCDCL (opts : HybridSolverOptions) {n R : ℕ}
    (φ : CNF (Fin n)) (samples : Fin R → (Fin n → Bool)) (k H : ℕ) : HybridOutcome :=
  let topK := topKReplicas φ samples k
  let ρ := (consensusAssumptions φ samples topK H).map liftLiteral
  hybridCDCL opts (liftCNF φ) ρ ρ

/-- End-to-end SAT/UNSAT soundness and completeness of the complete p-bit-guided hybrid CDCL
pipeline (`main.tex:113-116`, `380-384`, `566-568`). -/
theorem isSat_pbitGuidedCDCL_iff (opts : HybridSolverOptions) {n R : ℕ}
    (φ : CNF (Fin n)) (samples : Fin R → (Fin n → Bool)) (k H : ℕ) :
    (pbitGuidedCDCL opts φ samples k H).result.isSat = true ↔ φ.Satisfiable := by
  unfold pbitGuidedCDCL
  exact (isSat_hybridCDCL_iff opts (liftCNF φ) _ _).trans (liftCNF_satisfiable_iff φ)

end Papers.arxiv_2605_04033
