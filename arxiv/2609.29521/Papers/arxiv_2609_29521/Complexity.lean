/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi and Dominique Orban, "Envelopt: Constrained Convex Composite Optimization",
arXiv:2609.29521 (2026), https://arxiv.org/abs/2609.29521. Original paper Copyright (c) 2026
Alberto De Marchi and Dominique Orban, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/, provided without
warranties (see Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_29521.Infeasibility

/-!
# Envelopt Iteration Complexity Analysis

Outer-iteration complexity guarantees for `Problem.AlgEnvelopt` under geometric parameter-update
rules, both when the penalty sequence `μ_k` remains bounded away from zero and when `μ_k` may
decrease toward zero on possibly infeasible instances, for
*Envelopt: Constrained Convex Composite Optimization* (`arXiv:2609.29521`, §4.3).

## Main declarations

* `Papers.arxiv_2609_29521.Problem.AlgEnvelopt.ComplexityRule`: geometric contraction rules on
  `μ_k`, `η_k`, and `ε_k` (`asm:complexity`).
* `Papers.arxiv_2609_29521.Problem.AlgEnvelopt.ComplexityRule.omega`,
  `Papers.arxiv_2609_29521.Problem.AlgEnvelopt.ComplexityRule.antitone_μ`,
  `Papers.arxiv_2609_29521.Problem.AlgEnvelopt.ComplexityRule.μ_le_pow_omega`,
  `Papers.arxiv_2609_29521.Problem.AlgEnvelopt.ComplexityRule.omega_le_div_log`,
  `Papers.arxiv_2609_29521.Problem.AlgEnvelopt.ComplexityRule.omega_le_ceil_of_μ_lower_bound`:
  penalty-update counter `ω(k)` and logarithmic upper bounds (`envelopt.tex:744-745`).
* `Papers.arxiv_2609_29521.Problem.AlgEnvelopt.ComplexityRule.exists_isEpsKKT_le_of_mu_bounded`:
  repaired iteration complexity bound when `μ_k ≥ μbar > 0` (`thm:complexity-mu-bounded`), plus
  `exists_isEpsKKT_le_of_feas_le_eps` and `exists_isEpsKKT_le_of_mu_bounded_of_ηbar_le_eps` for the
  `ηbar ≤ ε` remark (`envelopt.tex:734-736`).
* `Problem.AlgEnvelopt.ComplexityRule.isProxyFeasibilityEpsKKT_prox_of_omega_ge` and
  `Problem.AlgEnvelopt.ComplexityRule.isProxyFeasibilityEpsKKT_u_of_omega_ge`:
  proxy-feasibility stationarity once `k ≥ N(ε^inf, ε)` and `ω(k) ≥ U(ε^inf)`
  (`lem:complexity-mu-zero-infeas`, proved both for `prox_{μ_k h}(F(x_k))` as in lines 808–904 and
  for `u_k` as in `\eqref{eq:proxy-infeasibility-kkt-1}`).
* `Problem.AlgEnvelopt.ComplexityRule.exists_isEpsKKT_or_isProxyInfeasible_le` and
  `exists_isEpsKKT_or_isProxyInfeasible_le_of_reset`: repaired general complexity bound
  returning either an `ε`-KKT point or an `(ε, ε^inf)`-proxy-infeasible point
  (`thm:complexity-mu-zero`).

## Source correspondence

* `envelopt.tex`: Assumption `\label{asm:complexity}`,
  Theorem `\label{thm:complexity-mu-bounded}`, `\eqref{eq:complexity-mu-bounded}`,
  Theorem `\label{thm:complexity-mu-zero}`, Lemma `\label{lem:complexity-mu-zero-infeas}`,
  `\eqref{eq:complexity-thresholds}` (lines 687–932).

## Formalization Notes

As documented in `README.md#formalization-notes` (with counterexamples in `Errata.lean`):
1. In Theorem `\label{thm:complexity-mu-bounded}`, the product bound `U * M` in
   `\eqref{eq:complexity-mu-bounded}` evaluates to `0` whenever `μbar = μ_0` (`U = 0`) even if
   `M ≥ 1` subproblem contractions are needed, and omits counting both the initial contraction
   block before the first penalty update and the `U` penalty-update steps themselves; the exact
   worst-case index bound across `≤ U` penalty updates is `U + (U + 1) * M`. In addition, because
   Assumption `\label{asm:complexity}` leaves `(η_{k+1}, ε_{k+1})` unconstrained on penalty steps,
   boundedness of `(η_0, ε_0)` and post-penalty resets `(η_{k+1} ≤ ηbar, ε_{k+1} ≤ ε_0)` (as in
   `alg:envelopt-bcl`) is required in place of `‖F(x_k) - u_k‖ ≤ ηbar` alone (which on non-penalty
   steps then holds automatically via `‖F(x_k) - u_k‖ ≤ η_k ≤ ηbar`).
2. In Theorem `\label{thm:complexity-mu-zero}` (and Lemma `\label{lem:complexity-mu-zero-infeas}`),
   strict positivity `0 < cf` and `0 < cF` is needed so `ε^inf / (4 * cf)` and
   `ε^inf / (4 * cF * ρ_0)` inside `U(ε^inf)` are positive; `η_k ≤ ηbar` for `k ≥ N(ε^inf, ε)` (or
   `η_{N} ≤ ηbar` with post-penalty resets `η_{k+1} ≤ ηbar`) is needed to bound `η_k` contractions;
   and the theorem's displayed `max(N, P(ε) * U(ε^inf))` (versus `N + P(ε) * U(ε^inf)` at line 930)
   becomes `N + (P(ε) + 1) * U(ε^inf)` when accounting for up to `P(ε)` non-penalty steps before
   each of the `U(ε^inf)` post-`N` penalty-update steps.
-/

open scoped NNReal RealInnerProductSpace

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_29521

section ComplexityRuleDef

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Geometric parameter-update rules for outer-iteration complexity of `AlgEnvelopt`. -/
@[ext]
structure Problem.AlgEnvelopt.ComplexityRule {P : Problem X Y Z} (A : P.AlgEnvelopt) where
  /-- Primal feasibility threshold sequence `η_k`. -/
  η : ℕ → ℝ
  /-- Strict positivity `0 < η_k` for all `k`. -/
  η_pos : ∀ k, 0 < η k
  /-- Penalty parameter contraction factor `κ_μ`. -/
  κμ : ℝ
  /-- Feasibility threshold contraction factor `κ_η`. -/
  κη : ℝ
  /-- Subproblem stationarity tolerance contraction factor `κ_ε`. -/
  κε : ℝ
  /-- Strict positivity `0 < κ_μ`. -/
  κμ_pos : 0 < κμ
  /-- Strict contraction `κ_μ < 1`. -/
  κμ_lt_one : κμ < 1
  /-- Strict positivity `0 < κ_η`. -/
  κη_pos : 0 < κη
  /-- Strict contraction `κ_η < 1`. -/
  κη_lt_one : κη < 1
  /-- Strict positivity `0 < κ_ε`. -/
  κε_pos : 0 < κε
  /-- Strict contraction `κ_ε < 1`. -/
  κε_lt_one : κε < 1
  /-- Penalty-update step: when `‖F(x_k) - u_k‖ > η_k`, `μ_{k+1} ≤ κ_μ * μ_k`. -/
  penalty_step : ∀ k, η k < ‖P.F (A.x k) - A.u k‖ → (A.μ (k + 1) : ℝ) ≤ κμ * (A.μ k : ℝ)
  /-- Subproblem-contraction step: when `‖F(x_k) - u_k‖ ≤ η_k`,
  `μ_{k+1} = μ_k`, `η_{k+1} ≤ κ_η * η_k`, and `ε_{k+1} ≤ κ_ε * ε_k`. -/
  subproblem_step : ∀ k, ‖P.F (A.x k) - A.u k‖ ≤ η k →
    A.μ (k + 1) = A.μ k ∧ η (k + 1) ≤ κη * η k ∧ A.eps (k + 1) ≤ κε * A.eps k

end ComplexityRuleDef

end Papers.arxiv_2609_29521

end

end

public section

noncomputable section

namespace Papers.arxiv_2609_29521

section ComplexityAnalysis

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Number of penalty-parameter updates performed prior to iteration `k`:
`ω(k) = |{i ∈ {0, ..., k - 1} | η_i < ‖F(x_i) - u_i‖}|`. -/
def Problem.AlgEnvelopt.ComplexityRule.omega {P : Problem X Y Z} {A : P.AlgEnvelopt}
    (R : A.ComplexityRule) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i ↦ R.η i < ‖P.F (A.x i) - A.u i‖)).card

/-- Definitional formula for `ComplexityRule.omega`. -/
theorem Problem.AlgEnvelopt.ComplexityRule.omega_def {P : Problem X Y Z} {A : P.AlgEnvelopt}
    (R : A.ComplexityRule) (k : ℕ) :
    R.omega k = ((Finset.range k).filter (fun i ↦ R.η i < ‖P.F (A.x i) - A.u i‖)).card :=
  (rfl)

/-- Zero penalty updates have occurred before iteration `0`. -/
@[simp]
theorem Problem.AlgEnvelopt.ComplexityRule.omega_zero {P : Problem X Y Z} {A : P.AlgEnvelopt}
    (R : A.ComplexityRule) :
    R.omega 0 = 0 := by
  simp [omega_def]

/-- `ω(k + 1) = ω(k) + 1` on a penalty-update step `η_k < ‖F(x_k) - u_k‖`. -/
theorem Problem.AlgEnvelopt.ComplexityRule.omega_succ_of_gt {P : Problem X Y Z}
    {A : P.AlgEnvelopt} (R : A.ComplexityRule) {k : ℕ}
    (hk : R.η k < ‖P.F (A.x k) - A.u k‖) :
    R.omega (k + 1) = R.omega k + 1 := by
  rw [omega_def, omega_def, Finset.range_add_one, Finset.filter_insert, ite_eq_left hk,
    Finset.card_insert_of_notMem]
  simp

/-- `ω(k + 1) = ω(k)` on a non-penalty step `‖F(x_k) - u_k‖ ≤ η_k`. -/
theorem Problem.AlgEnvelopt.ComplexityRule.omega_succ_of_le {P : Problem X Y Z}
    {A : P.AlgEnvelopt} (R : A.ComplexityRule) {k : ℕ}
    (hk : ‖P.F (A.x k) - A.u k‖ ≤ R.η k) :
    R.omega (k + 1) = R.omega k := by
  rw [omega_def, omega_def, Finset.range_add_one, Finset.filter_insert, ite_eq_right (not_lt.2 hk)]

/-- The penalty-update counter `R.omega` is monotone nondecreasing. -/
theorem Problem.AlgEnvelopt.ComplexityRule.monotone_omega {P : Problem X Y Z}
    {A : P.AlgEnvelopt} (R : A.ComplexityRule) :
    Monotone R.omega := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : R.η k < ‖P.F (A.x k) - A.u k‖
  · rw [R.omega_succ_of_gt hk]
    exact Nat.le_succ _
  · rw [R.omega_succ_of_le (le_of_not_gt hk)]

/-- Under `ComplexityRule`, the penalty parameter sequence `A.μ` is antitone (`μ_{k+1} ≤ μ_k`),
discharging the `Antitone A.μ` hypothesis of `AlgEnvelopt.isAsymptoticKKT_of_tendsto`. -/
theorem Problem.AlgEnvelopt.ComplexityRule.antitone_μ {P : Problem X Y Z}
    {A : P.AlgEnvelopt} (R : A.ComplexityRule) :
    Antitone A.μ := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hk : R.η k < ‖P.F (A.x k) - A.u k‖
  · rw [← NNReal.coe_le_coe]
    have hstep := R.penalty_step k hk
    have hle : R.κμ * (A.μ k : ℝ) ≤ 1 * (A.μ k : ℝ) :=
      mul_le_mul_of_nonneg_right R.κμ_lt_one.le (A.μ k).coe_nonneg
    linarith
  · exact (R.subproblem_step k (le_of_not_gt hk)).1.le

/-- Geometric decay of `μ_k` in terms of `ω(k)`: `μ_k ≤ κ_μ^{ω(k)} * μ_0`. -/
theorem Problem.AlgEnvelopt.ComplexityRule.μ_le_pow_omega {P : Problem X Y Z}
    {A : P.AlgEnvelopt} (R : A.ComplexityRule) (k : ℕ) :
    (A.μ k : ℝ) ≤ R.κμ ^ R.omega k * (A.μ 0 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : R.η k < ‖P.F (A.x k) - A.u k‖
    · rw [R.omega_succ_of_gt hk, pow_succ', mul_assoc]
      exact (R.penalty_step k hk).trans (mul_le_mul_of_nonneg_left ih R.κμ_pos.le)
    · have hle := le_of_not_gt hk
      rw [R.omega_succ_of_le hle, (R.subproblem_step k hle).1]
      exact ih

/-- Logarithmic upper bound on penalty updates: `ω(k) ≤ log(μ_k / μ_0) / log(κ_μ)`. -/
theorem Problem.AlgEnvelopt.ComplexityRule.omega_le_div_log {P : Problem X Y Z}
    {A : P.AlgEnvelopt} (R : A.ComplexityRule) (k : ℕ) :
    (R.omega k : ℝ) ≤ Real.log ((A.μ k : ℝ) / (A.μ 0 : ℝ)) / Real.log R.κμ := by
  have hμ0 : (0 : ℝ) < A.μ 0 := NNReal.coe_pos.2 (A.μ_pos 0)
  have hμk : (0 : ℝ) < A.μ k := NNReal.coe_pos.2 (A.μ_pos k)
  have hlogκ : Real.log R.κμ < 0 := Real.log_neg R.κμ_pos R.κμ_lt_one
  have hdiv_le : (A.μ k : ℝ) / (A.μ 0 : ℝ) ≤ R.κμ ^ R.omega k := by
    rw [div_le_iff₀ hμ0]
    exact R.μ_le_pow_omega k
  have hlog_le : Real.log ((A.μ k : ℝ) / (A.μ 0 : ℝ)) ≤ (R.omega k : ℝ) * Real.log R.κμ := by
    calc Real.log ((A.μ k : ℝ) / (A.μ 0 : ℝ))
        ≤ Real.log (R.κμ ^ R.omega k) := Real.log_le_log (div_pos hμk hμ0) hdiv_le
      _ = (R.omega k : ℝ) * Real.log R.κμ := Real.log_pow R.κμ (R.omega k)
  have hinv_neg : (Real.log R.κμ)⁻¹ < 0 := inv_lt_zero.2 hlogκ
  have hmul := mul_le_mul_of_nonpos_right hlog_le hinv_neg.le
  rwa [mul_inv_cancel_right₀ hlogκ.ne, ← div_eq_mul_inv] at hmul

/-- Uniform ceiling bound on `ω(k)` whenever `μ_k ≥ μbar > 0` for all `k`. -/
theorem Problem.AlgEnvelopt.ComplexityRule.omega_le_ceil_of_μ_lower_bound {P : Problem X Y Z}
    {A : P.AlgEnvelopt} (R : A.ComplexityRule) {μbar : ℝ≥0} (hμbar_pos : 0 < μbar)
    (hμbar : ∀ k, μbar ≤ A.μ k) (k : ℕ) :
    R.omega k ≤ Nat.ceil (Real.log ((μbar : ℝ) / (A.μ 0 : ℝ)) / Real.log R.κμ) := by
  have hμ0 : (0 : ℝ) < A.μ 0 := NNReal.coe_pos.2 (A.μ_pos 0)
  have hμbar' : (0 : ℝ) < μbar := NNReal.coe_pos.2 hμbar_pos
  have hlogκ : Real.log R.κμ < 0 := Real.log_neg R.κμ_pos R.κμ_lt_one
  have hdiv_le : (μbar : ℝ) / (A.μ 0 : ℝ) ≤ (A.μ k : ℝ) / (A.μ 0 : ℝ) :=
    div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 (hμbar k)) hμ0.le
  have hlog_le :
      Real.log ((μbar : ℝ) / (A.μ 0 : ℝ)) ≤ Real.log ((A.μ k : ℝ) / (A.μ 0 : ℝ)) :=
    Real.log_le_log (div_pos hμbar' hμ0) hdiv_le
  have hinv_neg : (Real.log R.κμ)⁻¹ < 0 := inv_lt_zero.2 hlogκ
  have hquot_le :
      Real.log ((A.μ k : ℝ) / (A.μ 0 : ℝ)) / Real.log R.κμ ≤
        Real.log ((μbar : ℝ) / (A.μ 0 : ℝ)) / Real.log R.κμ := by
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right hlog_le hinv_neg.le
  exact Nat.cast_le.1 ((R.omega_le_div_log k).trans (hquot_le.trans (Nat.le_ceil _)))

/-- Helper: if `0 < κ < 1`, `0 < init`, `0 < target`, and
`Real.log (target / init) / Real.log κ ≤ m`, then `κ ^ m * init ≤ target`. -/
private lemma pow_mul_le_of_log_div_le {κ init target : ℝ} {m : ℕ}
    (hκ_pos : 0 < κ) (hκ_lt : κ < 1) (hinit : 0 < init) (htarget : 0 < target)
    (hm : Real.log (target / init) / Real.log κ ≤ m) :
    κ ^ m * init ≤ target := by
  have hlogκ : Real.log κ < 0 := Real.log_neg hκ_pos hκ_lt
  have hmul : (m : ℝ) * Real.log κ ≤ Real.log (target / init) := by
    have h := mul_le_mul_of_nonpos_right hm hlogκ.le
    rwa [div_mul_cancel₀ _ hlogκ.ne] at h
  rw [← Real.log_pow] at hmul
  have hpow_le : κ ^ m ≤ target / init :=
    (Real.log_le_log_iff (pow_pos hκ_pos m) (div_pos htarget hinit)).1 hmul
  have hres := mul_le_mul_of_nonneg_right hpow_le hinit.le
  rwa [div_mul_cancel₀ _ hinit.ne'] at hres

/-- Helper: contraction of `R.η` and `A.eps` across `m` consecutive non-penalty steps starting at
index `a`. -/
private lemma η_and_eps_le_pow_of_subproblem_run {P : Problem X Y Z} {A : P.AlgEnvelopt}
    (R : A.ComplexityRule) (a m : ℕ)
    (hrun : ∀ j < m, ‖P.F (A.x (a + j)) - A.u (a + j)‖ ≤ R.η (a + j)) :
    R.η (a + m) ≤ R.κη ^ m * R.η a ∧ A.eps (a + m) ≤ R.κε ^ m * A.eps a := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hη_m, heps_m⟩ := ih (fun j hj ↦ hrun j (Nat.lt_succ_of_lt hj))
    have hstep := R.subproblem_step (a + m) (hrun m (Nat.lt_succ_self m))
    refine ⟨?_, ?_⟩
    · calc R.η (a + (m + 1))
          = R.η (a + m + 1) := by rw [Nat.add_assoc]
        _ ≤ R.κη * R.η (a + m) := hstep.2.1
        _ ≤ R.κη * (R.κη ^ m * R.η a) := mul_le_mul_of_nonneg_left hη_m R.κη_pos.le
        _ = R.κη ^ (m + 1) * R.η a := by rw [pow_succ', mul_assoc]
    · calc A.eps (a + (m + 1))
          = A.eps (a + m + 1) := by rw [Nat.add_assoc]
        _ ≤ R.κε * A.eps (a + m) := hstep.2.2
        _ ≤ R.κε * (R.κε ^ m * A.eps a) := mul_le_mul_of_nonneg_left heps_m R.κε_pos.le
        _ = R.κε ^ (m + 1) * A.eps a := by rw [pow_succ', mul_assoc]

/-- Helper: if each of `n` consecutive disjoint windows `[a + m * W, a + (m + 1) * W)` contains at
least one penalty-update step, then `ω(a) + n ≤ ω(a + n * W)`. -/
private lemma omega_add_le_of_window_penalty {P : Problem X Y Z} {A : P.AlgEnvelopt}
    (R : A.ComplexityRule) (a W n : ℕ)
    (hwin : ∀ m < n, ∃ j < W,
      R.η (a + m * W + j) < ‖P.F (A.x (a + m * W + j)) - A.u (a + m * W + j)‖) :
    R.omega a + n ≤ R.omega (a + n * W) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun m hm ↦ hwin m (Nat.lt_succ_of_lt hm))
    obtain ⟨j, hjW, hgt⟩ := hwin n (Nat.lt_succ_self n)
    set i := a + n * W + j
    have hai : a + n * W ≤ i := Nat.le_add_right _ _
    have hib : i + 1 ≤ a + (n + 1) * W := by
      have h1 : n * W + j + 1 ≤ (n + 1) * W := by
        rw [Nat.succ_mul]
        omega
      omega
    calc R.omega a + (n + 1)
        = (R.omega a + n) + 1 := by omega
      _ ≤ R.omega (a + n * W) + 1 := Nat.add_le_add_right hprev 1
      _ ≤ R.omega i + 1 := Nat.add_le_add_right (R.monotone_omega hai) 1
      _ = R.omega (i + 1) := (R.omega_succ_of_gt hgt).symm
      _ ≤ R.omega (a + (n + 1) * W) := R.monotone_omega hib

/-- Post-penalty reset bounds on `R.η` transmit inductively to all indices `k ≥ n` because
non-penalty steps contract `R.η` by `κ_η < 1`. -/
theorem Problem.AlgEnvelopt.ComplexityRule.η_le_of_reset_from {P : Problem X Y Z}
    {A : P.AlgEnvelopt} (R : A.ComplexityRule) {n : ℕ} {ηbar : ℝ}
    (hη_init : R.η n ≤ ηbar)
    (hη_reset : ∀ k, n ≤ k → R.η k < ‖P.F (A.x k) - A.u k‖ → R.η (k + 1) ≤ ηbar) :
    ∀ k, n ≤ k → R.η k ≤ ηbar := by
  intro k hnk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  clear hnk
  induction d with
  | zero => simpa using hη_init
  | succ d ih =>
    by_cases hk : R.η (n + d) < ‖P.F (A.x (n + d)) - A.u (n + d)‖
    · simpa [Nat.add_assoc] using hη_reset (n + d) (Nat.le_add_right n d) hk
    · have hstep := (R.subproblem_step (n + d) (le_of_not_gt hk)).2.1
      have hle : R.κη * R.η (n + d) ≤ 1 * R.η (n + d) :=
        mul_le_mul_of_nonneg_right R.κη_lt_one.le (R.η_pos (n + d)).le
      rw [← Nat.add_assoc]
      linarith

/-- Post-penalty reset bounds on `(R.η, A.eps)` from `k = 0` imply uniform upper bounds
`R.η k ≤ ηbar` and `A.eps k ≤ ε0` for every `k` (and hence `‖F(x_k) - u_k‖ ≤ ηbar` automatically
on every non-penalty step). -/
theorem Problem.AlgEnvelopt.ComplexityRule.η_and_eps_le_of_reset {P : Problem X Y Z}
    {A : P.AlgEnvelopt} (R : A.ComplexityRule) {ηbar ε0 : ℝ}
    (hη0 : R.η 0 ≤ ηbar) (heps0 : A.eps 0 ≤ ε0)
    (hreset : ∀ k, R.η k < ‖P.F (A.x k) - A.u k‖ → R.η (k + 1) ≤ ηbar ∧ A.eps (k + 1) ≤ ε0)
    (k : ℕ) :
    R.η k ≤ ηbar ∧ A.eps k ≤ ε0 := by
  induction k with
  | zero => exact ⟨hη0, heps0⟩
  | succ k ih =>
    by_cases hk : R.η k < ‖P.F (A.x k) - A.u k‖
    · exact hreset k hk
    · obtain ⟨-, hη_step, heps_step⟩ := R.subproblem_step k (le_of_not_gt hk)
      have hη_le : R.κη * R.η k ≤ 1 * R.η k :=
        mul_le_mul_of_nonneg_right R.κη_lt_one.le (R.η_pos k).le
      have heps_le : R.κε * A.eps k ≤ 1 * A.eps k :=
        mul_le_mul_of_nonneg_right R.κε_lt_one.le (A.eps_pos k).le
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- **Iteration complexity when `μ_k` is bounded away from zero.**
Suppose `R : A.ComplexityRule`, `0 < ε`, `A.eps 0 ≤ ε0`, `R.η 0 ≤ ηbar`, post-penalty resets
satisfy `R.η (k + 1) ≤ ηbar` and `A.eps (k + 1) ≤ ε0`, and `0 < μbar ≤ A.μ k` for all `k`.
Then at least one iterate `k ≤ U + (U + 1) * M` satisfies `P.IsEpsKKT ε (A.x k)`. -/
theorem Problem.AlgEnvelopt.ComplexityRule.exists_isEpsKKT_le_of_mu_bounded {P : Problem X Y Z}
    {A : P.AlgEnvelopt} (R : A.ComplexityRule) {ε ε0 ηbar : ℝ} (hε : 0 < ε)
    (heps0 : A.eps 0 ≤ ε0) (hη0 : R.η 0 ≤ ηbar)
    (hreset : ∀ k, R.η k < ‖P.F (A.x k) - A.u k‖ → R.η (k + 1) ≤ ηbar ∧ A.eps (k + 1) ≤ ε0)
    {μbar : ℝ≥0} (hμbar_pos : 0 < μbar) (hμbar : ∀ k, μbar ≤ A.μ k) :
    let U := Nat.ceil (Real.log ((μbar : ℝ) / (A.μ 0 : ℝ)) / Real.log R.κμ)
    let M := max (Nat.ceil (Real.log (ε / ε0) / Real.log R.κε))
      (Nat.ceil (Real.log (ε / ηbar) / Real.log R.κη))
    ∃ k ≤ U + (U + 1) * M, P.IsEpsKKT ε (A.x k) := by
  intro U M
  have hε0_pos : 0 < ε0 := (A.eps_pos 0).trans_le heps0
  have hηbar_pos : 0 < ηbar := (R.η_pos 0).trans_le hη0
  have hκε_M : R.κε ^ M * ε0 ≤ ε := by
    refine pow_mul_le_of_log_div_le R.κε_pos R.κε_lt_one hε0_pos hε ?_
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_left _ _))
  have hκη_M : R.κη ^ M * ηbar ≤ ε := by
    refine pow_mul_le_of_log_div_le R.κη_pos R.κη_lt_one hηbar_pos hε ?_
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  by_contra! hno
  have hwin : ∀ m < U + 1, ∃ j < M + 1,
      R.η (0 + m * (M + 1) + j) <
        ‖P.F (A.x (0 + m * (M + 1) + j)) - A.u (0 + m * (M + 1) + j)‖ := by
    intro m hm
    by_contra! hall
    set b := m * (M + 1)
    have hbM_le : b + M ≤ U + (U + 1) * M := by
      have hm_le : m ≤ U := Nat.lt_succ_iff.1 hm
      calc m * (M + 1) + M
          ≤ U * (M + 1) + M := Nat.add_le_add_right (Nat.mul_le_mul_right (M + 1) hm_le) M
        _ = U + (U + 1) * M := by ring
    obtain ⟨hη_bM, heps_bM⟩ := η_and_eps_le_pow_of_subproblem_run R b M fun j hj ↦ by
      simpa [b] using hall j (Nat.lt_succ_of_lt hj)
    obtain ⟨hη_b, heps_b⟩ := R.η_and_eps_le_of_reset hη0 heps0 hreset b
    have hη_eps : R.η (b + M) ≤ ε :=
      (hη_bM.trans (mul_le_mul_of_nonneg_left hη_b (pow_nonneg R.κη_pos.le M))).trans hκη_M
    have heps_eps : A.eps (b + M) ≤ ε :=
      (heps_bM.trans (mul_le_mul_of_nonneg_left heps_b (pow_nonneg R.κε_pos.le M))).trans hκε_M
    have hfeas_bM : ‖P.F (A.x (b + M)) - A.u (b + M)‖ ≤ R.η (b + M) := by
      simpa [b] using hall M (Nat.lt_succ_self M)
    exact hno (b + M) hbM_le (A.isEpsKKT_of_le heps_eps (hfeas_bM.trans hη_eps))
  have hω_lb : U + 1 ≤ R.omega ((U + 1) * (M + 1)) := by
    simpa using omega_add_le_of_window_penalty R 0 (M + 1) (U + 1) hwin
  have hω_ub : R.omega ((U + 1) * (M + 1)) ≤ U :=
    R.omega_le_ceil_of_μ_lower_bound hμbar_pos hμbar ((U + 1) * (M + 1))
  omega

/-- Specialization of `exists_isEpsKKT_le_of_mu_bounded` when `ηbar ≤ ε`:
the second term `⌈log(ε / ηbar) / log(κ_η)⌉` in `max` equals `0` and drops out. -/
theorem Problem.AlgEnvelopt.ComplexityRule.exists_isEpsKKT_le_of_mu_bounded_of_ηbar_le_eps
    {P : Problem X Y Z} {A : P.AlgEnvelopt} (R : A.ComplexityRule) {ε ε0 ηbar : ℝ}
    (heps0 : A.eps 0 ≤ ε0) (hη0 : R.η 0 ≤ ηbar) (hηbar_le : ηbar ≤ ε)
    (hreset : ∀ k, R.η k < ‖P.F (A.x k) - A.u k‖ → R.η (k + 1) ≤ ηbar ∧ A.eps (k + 1) ≤ ε0)
    {μbar : ℝ≥0} (hμbar_pos : 0 < μbar) (hμbar : ∀ k, μbar ≤ A.μ k) :
    let U := Nat.ceil (Real.log ((μbar : ℝ) / (A.μ 0 : ℝ)) / Real.log R.κμ)
    let Meps := Nat.ceil (Real.log (ε / ε0) / Real.log R.κε)
    ∃ k ≤ U + (U + 1) * Meps, P.IsEpsKKT ε (A.x k) := by
  intro U Meps
  have hηbar_pos : 0 < ηbar := (R.η_pos 0).trans_le hη0
  have hε : 0 < ε := hηbar_pos.trans_le hηbar_le
  have hceil_zero : Nat.ceil (Real.log (ε / ηbar) / Real.log R.κη) = 0 := by
    rw [Nat.ceil_eq_zero]
    have hlog_nonneg : 0 ≤ Real.log (ε / ηbar) :=
      Real.log_nonneg ((one_le_div hηbar_pos).2 hηbar_le)
    have hlogκ : Real.log R.κη < 0 := Real.log_neg R.κη_pos R.κη_lt_one
    exact div_nonpos_of_nonneg_of_nonpos hlog_nonneg hlogκ.le
  obtain ⟨k, hk, hkkt⟩ :=
    R.exists_isEpsKKT_le_of_mu_bounded hε heps0 hη0 hreset hμbar_pos hμbar
  refine ⟨k, hk.trans ?_, hkkt⟩
  simp [U, Meps, hceil_zero]

/-- When approximate primal feasibility `‖F(x_k) - u_k‖ ≤ ε` holds throughout and no penalty update
is triggered prior to `N_ε = ⌈log(ε / ε_0) / log(κ_ε)⌉`, an `ε`-KKT point is reached in at most
`N_ε` iterations. -/
theorem Problem.AlgEnvelopt.ComplexityRule.exists_isEpsKKT_le_of_feas_le_eps {P : Problem X Y Z}
    {A : P.AlgEnvelopt} (R : A.ComplexityRule) {ε ε0 : ℝ} (hε : 0 < ε) (heps0 : A.eps 0 ≤ ε0)
    (hfeas : ∀ k, ‖P.F (A.x k) - A.u k‖ ≤ ε)
    (hsub : ∀ k < Nat.ceil (Real.log (ε / ε0) / Real.log R.κε),
      ‖P.F (A.x k) - A.u k‖ ≤ R.η k) :
    ∃ k ≤ Nat.ceil (Real.log (ε / ε0) / Real.log R.κε), P.IsEpsKKT ε (A.x k) := by
  set Neps := Nat.ceil (Real.log (ε / ε0) / Real.log R.κε)
  have hε0_pos : 0 < ε0 := (A.eps_pos 0).trans_le heps0
  have hκε_N : R.κε ^ Neps * ε0 ≤ ε :=
    pow_mul_le_of_log_div_le R.κε_pos R.κε_lt_one hε0_pos hε (Nat.le_ceil _)
  obtain ⟨-, heps_N⟩ := η_and_eps_le_pow_of_subproblem_run R 0 Neps fun j hj ↦ by
    simpa using hsub j hj
  have heps_le : A.eps Neps ≤ ε := by
    simpa using (heps_N.trans (mul_le_mul_of_nonneg_left heps0 (pow_nonneg R.κε_pos.le Neps))).trans
      hκε_N
  exact ⟨Neps, le_rfl, A.isEpsKKT_of_le heps_le (hfeas Neps)⟩

/-- Helper: threshold inequalities when `ω(k) ≥ U(ε^inf)`: both `ρ_0 * κ_ρ^{ω(k)} ≤ ε^inf / (4 c_F)`
and `μ_k ≤ min 1 (ε^inf / (4 c_f))` hold. -/
private lemma thresholds_of_omega_ge {P : Problem X Y Z}
    {A : P.AlgEnvelopt} (R : A.ComplexityRule) {εinf cf cF ρ0 κρ : ℝ} {k : ℕ}
    (hεinf : 0 < εinf) (hcf_pos : 0 < cf) (hcF_pos : 0 < cF)
    (hρ0_pos : 0 < ρ0) (hκρ_pos : 0 < κρ) (hκρ_lt_one : κρ < 1)
    (hω : Nat.ceil (max 1 (max (Real.log (εinf / (4 * cF * ρ0)) / Real.log κρ)
      (Real.log (min 1 (εinf / (4 * cf)) / (A.μ 0 : ℝ)) / Real.log R.κμ))) ≤ R.omega k) :
    ρ0 * κρ ^ R.omega k ≤ εinf / (4 * cF) ∧ (A.μ k : ℝ) ≤ min 1 (εinf / (4 * cf)) := by
  have hmax_le : max 1 (max (Real.log (εinf / (4 * cF * ρ0)) / Real.log κρ)
      (Real.log (min 1 (εinf / (4 * cf)) / (A.μ 0 : ℝ)) / Real.log R.κμ)) ≤ (R.omega k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 hω)
  have hlog_ρ : Real.log ((εinf / (4 * cF)) / ρ0) / Real.log κρ ≤ (R.omega k : ℝ) := by
    rw [div_div]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hmax_le
  have hρ_bound : ρ0 * κρ ^ R.omega k ≤ εinf / (4 * cF) := by
    rw [mul_comm]
    exact pow_mul_le_of_log_div_le hκρ_pos hκρ_lt_one hρ0_pos (by positivity) hlog_ρ
  have hlog_μ :
      Real.log (min 1 (εinf / (4 * cf)) / (A.μ 0 : ℝ)) / Real.log R.κμ ≤ (R.omega k : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hmax_le
  have hμ0_pos : (0 : ℝ) < A.μ 0 := NNReal.coe_pos.2 (A.μ_pos 0)
  have hmin_pos : 0 < min 1 (εinf / (4 * cf)) := lt_min one_pos (by positivity)
  have hμ_pow : R.κμ ^ R.omega k * (A.μ 0 : ℝ) ≤ min 1 (εinf / (4 * cf)) :=
    pow_mul_le_of_log_div_le R.κμ_pos R.κμ_lt_one hμ0_pos hmin_pos hlog_μ
  exact ⟨hρ_bound, (R.μ_le_pow_omega k).trans hμ_pow⟩

/-- Helper: shared bound on the shifted proxy gradient residual
`‖∇P̂_k(x_k) + ∇c(x_k) z‖ ≤ ε^inf / 2` and hard-constraint residual `‖c(x_k) - w‖ ≤ ε^inf`. -/
private lemma exists_shifted_proxy_residual_le_half {P : Problem X Y Z} {A : P.AlgEnvelopt}
    (R : A.ComplexityRule) {ε εinf cf cF ρ0 κρ : ℝ} {Neps k : ℕ}
    (hεinf : 0 < εinf) (hcf_pos : 0 < cf) (hcF_pos : 0 < cF)
    (hgradF : ‖P.gradF (A.x k)‖ ≤ cf)
    (heps : ∀ j, Neps ≤ j → A.eps j ≤ min ε (εinf / 4))
    (hρ0_pos : 0 < ρ0) (hκρ_pos : 0 < κρ) (hκρ_lt_one : κρ < 1)
    (hk : Neps ≤ k)
    (hω : Nat.ceil (max 1 (max (Real.log (εinf / (4 * cF * ρ0)) / Real.log κρ)
      (Real.log (min 1 (εinf / (4 * cf)) / (A.μ 0 : ℝ)) / Real.log R.κμ))) ≤ R.omega k) :
    ρ0 * κρ ^ R.omega k ≤ εinf / (4 * cF) ∧
      ∃ (w z : Z), w ∈ P.C ∧ z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
        ‖P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) +
            P.adjC (A.x k) z‖ ≤ εinf / 2 ∧
        ‖P.c (A.x k) - w‖ ≤ εinf := by
  obtain ⟨hρ_bd, hμ_bd⟩ :=
    thresholds_of_omega_ge R hεinf hcf_pos hcF_pos hρ0_pos hκρ_pos hκρ_lt_one hω
  have hμ_le_one : (A.μ k : ℝ) ≤ 1 := hμ_bd.trans (min_le_left _ _)
  have hμ_le_cf : (A.μ k : ℝ) ≤ εinf / (4 * cf) := hμ_bd.trans (min_le_right _ _)
  have heps_k : A.eps k ≤ εinf / 4 := (heps k hk).trans (min_le_right _ _)
  obtain ⟨w, z, hw, hz, hres, hc⟩ := A.proxyFeasibility_residual_bound k
  refine ⟨hρ_bd, w, z, hw, hz, ?_, by linarith⟩
  have hsplit :
      P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) + P.adjC (A.x k) z =
        ((A.μ k : ℝ) • P.gradF (A.x k) +
          P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) +
          P.adjC (A.x k) z) -
        (A.μ k : ℝ) • P.gradF (A.x k) := by
    abel
  have htri :
      ‖P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) + P.adjC (A.x k) z‖ ≤
        (A.μ k : ℝ) * A.eps k + (A.μ k : ℝ) * cf := by
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add hres ?_)
    rw [norm_smul, Real.norm_of_nonneg (A.μ k).coe_nonneg]
    exact mul_le_mul_of_nonneg_left hgradF (A.μ k).coe_nonneg
  have hterm1 : (A.μ k : ℝ) * A.eps k ≤ εinf / 4 := by
    calc (A.μ k : ℝ) * A.eps k
        ≤ (A.μ k : ℝ) * (εinf / 4) := mul_le_mul_of_nonneg_left heps_k (A.μ k).coe_nonneg
      _ ≤ 1 * (εinf / 4) := mul_le_mul_of_nonneg_right hμ_le_one (by positivity)
      _ = εinf / 4 := one_mul _
  have hterm2 : (A.μ k : ℝ) * cf ≤ εinf / 4 := by
    calc (A.μ k : ℝ) * cf
        ≤ (εinf / (4 * cf)) * cf := mul_le_mul_of_nonneg_right hμ_le_cf hcf_pos.le
      _ = εinf / 4 := by field_simp
  linarith

/-- **Proxy-feasibility `ε^inf`-stationarity at `prox_{μ_k h}(F(x_k))`.**
Once `Neps ≤ k` and `ω(k) ≥ U(ε^inf)`, `x_k` satisfies approximate proxy-feasibility KKT with
exact proximal point `prox_{μ_k h}(F(x_k))`
(`∇P_k(x_k) = ∇F(x_k)(F(x_k) - prox_{μ_k h}(F(x_k)))`). -/
theorem Problem.AlgEnvelopt.ComplexityRule.isProxyFeasibilityEpsKKT_prox_of_omega_ge
    {P : Problem X Y Z} {A : P.AlgEnvelopt} (R : A.ComplexityRule)
    {ε εinf cf cF ρ0 κρ : ℝ} {Neps k : ℕ}
    (hεinf : 0 < εinf) (hcf_pos : 0 < cf) (hcF_pos : 0 < cF)
    (hgradF : ‖P.gradF (A.x k)‖ ≤ cf) (hadjF : ‖P.adjF (A.x k)‖ ≤ cF)
    (heps : ∀ j, Neps ≤ j → A.eps j ≤ min ε (εinf / 4))
    (hρ0_pos : 0 < ρ0) (hκρ_pos : 0 < κρ) (hκρ_lt_one : κρ < 1)
    (hμyhat : ∀ j, (A.μ j : ℝ) * ‖A.yhat j‖ ≤ ρ0 * κρ ^ R.omega j)
    (hk : Neps ≤ k)
    (hω : Nat.ceil (max 1 (max (Real.log (εinf / (4 * cF * ρ0)) / Real.log κρ)
      (Real.log (min 1 (εinf / (4 * cf)) / (A.μ 0 : ℝ)) / Real.log R.κμ))) ≤ R.omega k) :
    P.IsProxyFeasibilityEpsKKT εinf (TauCeti.proximalMap P.h (A.μ k) (P.F (A.x k))) (A.x k) := by
  obtain ⟨hρ_bd, w, z, hw, hz, hPhat, hc⟩ :=
    exists_shifted_proxy_residual_le_half R hεinf hcf_pos hcF_pos hgradF heps hρ0_pos hκρ_pos
      hκρ_lt_one hk hω
  set pk := TauCeti.proximalMap P.h (A.μ k) (P.F (A.x k))
  have hprox_diff : ‖pk - A.u k‖ ≤ (A.μ k : ℝ) * ‖A.yhat k‖ := by
    have hlip := P.norm_proximalMap_sub_le (A.μ_pos k) (P.F (A.x k))
      (P.F (A.x k) + (A.μ k : ℝ) • A.yhat k)
    rw [← Problem.proxSlack_def, ← Problem.AlgEnvelopt.u_def] at hlip
    have hsub : P.F (A.x k) - (P.F (A.x k) + (A.μ k : ℝ) • A.yhat k) =
        -((A.μ k : ℝ) • A.yhat k) := by abel
    rwa [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (A.μ k).coe_nonneg] at hlip
  have hvec_diff :
      ‖P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) -
          P.adjF (A.x k) (P.F (A.x k) - pk)‖ ≤ εinf / 2 := by
    have harg :
        ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) - (P.F (A.x k) - pk) =
          (A.μ k : ℝ) • A.yhat k + (pk - A.u k) := by abel
    rw [← map_sub, harg]
    have harg_norm :
        ‖(A.μ k : ℝ) • A.yhat k + (pk - A.u k)‖ ≤ 2 * ((A.μ k : ℝ) * ‖A.yhat k‖) := by
      have hn1 : ‖(A.μ k : ℝ) • A.yhat k‖ = (A.μ k : ℝ) * ‖A.yhat k‖ := by
        rw [norm_smul, Real.norm_of_nonneg (A.μ k).coe_nonneg]
      linarith [norm_add_le ((A.μ k : ℝ) • A.yhat k) (pk - A.u k)]
    calc ‖P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (pk - A.u k))‖
        ≤ ‖P.adjF (A.x k)‖ * ‖(A.μ k : ℝ) • A.yhat k + (pk - A.u k)‖ :=
          (P.adjF (A.x k)).le_opNorm _
      _ ≤ cF * (2 * ((A.μ k : ℝ) * ‖A.yhat k‖)) :=
          mul_le_mul hadjF harg_norm (norm_nonneg _) hcF_pos.le
      _ ≤ cF * (2 * (ρ0 * κρ ^ R.omega k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hμyhat k) zero_le_two) hcF_pos.le
      _ ≤ cF * (2 * (εinf / (4 * cF))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ_bd zero_le_two) hcF_pos.le
      _ = εinf / 2 := by field_simp; ring
  refine P.isProxyFeasibilityEpsKKT_iff.2 ⟨w, z, hw, hz, ?_, hc⟩
  have hcomb :
      P.adjF (A.x k) (P.F (A.x k) - pk) + P.adjC (A.x k) z =
        (P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) + P.adjC (A.x k) z) -
        (P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) -
          P.adjF (A.x k) (P.F (A.x k) - pk)) := by abel
  rw [hcomb]
  linarith [norm_sub_le
    (P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) + P.adjC (A.x k) z)
    (P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) -
      P.adjF (A.x k) (P.F (A.x k) - pk))]

/-- **Proxy-feasibility `ε^inf`-stationarity at the shifted proximal slack `A.u k`.**
Under the exact same hypotheses as `isProxyFeasibilityEpsKKT_prox_of_omega_ge`, `(A.x k, A.u k)`
satisfies `P.IsProxyFeasibilityEpsKKT εinf (A.u k) (A.x k)`. -/
theorem Problem.AlgEnvelopt.ComplexityRule.isProxyFeasibilityEpsKKT_u_of_omega_ge
    {P : Problem X Y Z} {A : P.AlgEnvelopt} (R : A.ComplexityRule)
    {ε εinf cf cF ρ0 κρ : ℝ} {Neps k : ℕ}
    (hεinf : 0 < εinf) (hcf_pos : 0 < cf) (hcF_pos : 0 < cF)
    (hgradF : ‖P.gradF (A.x k)‖ ≤ cf) (hadjF : ‖P.adjF (A.x k)‖ ≤ cF)
    (heps : ∀ j, Neps ≤ j → A.eps j ≤ min ε (εinf / 4))
    (hρ0_pos : 0 < ρ0) (hκρ_pos : 0 < κρ) (hκρ_lt_one : κρ < 1)
    (hμyhat : ∀ j, (A.μ j : ℝ) * ‖A.yhat j‖ ≤ ρ0 * κρ ^ R.omega j)
    (hk : Neps ≤ k)
    (hω : Nat.ceil (max 1 (max (Real.log (εinf / (4 * cF * ρ0)) / Real.log κρ)
      (Real.log (min 1 (εinf / (4 * cf)) / (A.μ 0 : ℝ)) / Real.log R.κμ))) ≤ R.omega k) :
    P.IsProxyFeasibilityEpsKKT εinf (A.u k) (A.x k) := by
  obtain ⟨hρ_bd, w, z, hw, hz, hPhat, hc⟩ :=
    exists_shifted_proxy_residual_le_half R hεinf hcf_pos hcF_pos hgradF heps hρ0_pos hκρ_pos
      hκρ_lt_one hk hω
  have hshift_norm : ‖P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k)‖ ≤ εinf / 4 := by
    have hn1 : ‖(A.μ k : ℝ) • A.yhat k‖ = (A.μ k : ℝ) * ‖A.yhat k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (A.μ k).coe_nonneg]
    calc ‖P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k)‖
        ≤ ‖P.adjF (A.x k)‖ * ‖(A.μ k : ℝ) • A.yhat k‖ := (P.adjF (A.x k)).le_opNorm _
      _ ≤ cF * ((A.μ k : ℝ) * ‖A.yhat k‖) := by
          rw [hn1]
          exact mul_le_mul_of_nonneg_right hadjF (by positivity)
      _ ≤ cF * (ρ0 * κρ ^ R.omega k) := mul_le_mul_of_nonneg_left (hμyhat k) hcF_pos.le
      _ ≤ cF * (εinf / (4 * cF)) := mul_le_mul_of_nonneg_left hρ_bd hcF_pos.le
      _ = εinf / 4 := by field_simp
  refine P.isProxyFeasibilityEpsKKT_iff.2 ⟨w, z, hw, hz, ?_, hc⟩
  have hcomb :
      P.adjF (A.x k) (P.F (A.x k) - A.u k) + P.adjC (A.x k) z =
        (P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) + P.adjC (A.x k) z) -
        P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k) := by
    rw [map_add]
    abel
  rw [hcomb]
  linarith [norm_sub_le
    (P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) + P.adjC (A.x k) z)
    (P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k))]

/-- **General iteration complexity including infeasibility detection.**
Within `Neps + (P(ε) + 1) * U(ε^inf)` iterations, `AlgEnvelopt` produces either an `ε`-KKT point
of `P` or an `(ε, ε^inf)`-proxy-infeasible iterate `(A.x k, A.u k)`. -/
theorem Problem.AlgEnvelopt.ComplexityRule.exists_isEpsKKT_or_isProxyInfeasible_le
    {P : Problem X Y Z} {A : P.AlgEnvelopt} (R : A.ComplexityRule)
    {ε εinf ηbar cf cF ρ0 κρ : ℝ} {Neps : ℕ}
    (hε : 0 < ε) (hεinf : 0 < εinf)
    (hηbar : ∀ k, Neps ≤ k → R.η k ≤ ηbar)
    (hcf_pos : 0 < cf) (hcF_pos : 0 < cF)
    (hgradF : ∀ k, ‖P.gradF (A.x k)‖ ≤ cf) (hadjF : ∀ k, ‖P.adjF (A.x k)‖ ≤ cF)
    (heps : ∀ k, Neps ≤ k → A.eps k ≤ min ε (εinf / 4))
    (hρ0_pos : 0 < ρ0) (hκρ_pos : 0 < κρ) (hκρ_lt_one : κρ < 1)
    (hμyhat : ∀ k, (A.μ k : ℝ) * ‖A.yhat k‖ ≤ ρ0 * κρ ^ R.omega k) :
    let Peps := Nat.ceil (Real.log (ε / ηbar) / Real.log R.κη)
    let Uinf := Nat.ceil (max 1 (max (Real.log (εinf / (4 * cF * ρ0)) / Real.log κρ)
      (Real.log (min 1 (εinf / (4 * cf)) / (A.μ 0 : ℝ)) / Real.log R.κμ)))
    ∃ k ≤ Neps + (Peps + 1) * Uinf,
      P.IsEpsKKT ε (A.x k) ∨ P.IsProxyInfeasible ε εinf (A.u k) (A.x k) := by
  intro Peps Uinf
  set K := Neps + (Peps + 1) * Uinf
  by_cases hex : ∃ k ≤ K, P.IsEpsKKT ε (A.x k)
  · obtain ⟨k, hk, hkkt⟩ := hex
    exact ⟨k, hk, .inl hkkt⟩
  · push Not at hex
    have hηbar_pos : 0 < ηbar := (R.η_pos Neps).trans_le (hηbar Neps le_rfl)
    have hκη_P : R.κη ^ Peps * ηbar ≤ ε :=
      pow_mul_le_of_log_div_le R.κη_pos R.κη_lt_one hηbar_pos hε (Nat.le_ceil _)
    have hwin : ∀ m < Uinf, ∃ j < Peps + 1,
        R.η (Neps + m * (Peps + 1) + j) <
          ‖P.F (A.x (Neps + m * (Peps + 1) + j)) - A.u (Neps + m * (Peps + 1) + j)‖ := by
      intro m hm
      by_contra! hall
      set b := Neps + m * (Peps + 1)
      have hb_ge : Neps ≤ b := Nat.le_add_right _ _
      have hbP_le : b + Peps ≤ K := by
        have hm1 : (m + 1) * (Peps + 1) ≤ Uinf * (Peps + 1) :=
          Nat.mul_le_mul_right (Peps + 1) (Nat.succ_le_of_lt hm)
        have hmul_comm : Uinf * (Peps + 1) = (Peps + 1) * Uinf := Nat.mul_comm _ _
        have hstep : m * (Peps + 1) + Peps < (m + 1) * (Peps + 1) := by
          rw [Nat.succ_mul]
          omega
        omega
      obtain ⟨hη_bP, -⟩ := η_and_eps_le_pow_of_subproblem_run R b Peps fun j hj ↦
        hall j (Nat.lt_succ_of_lt hj)
      have hη_eps : R.η (b + Peps) ≤ ε :=
        (hη_bP.trans (mul_le_mul_of_nonneg_left (hηbar b hb_ge)
          (pow_nonneg R.κη_pos.le Peps))).trans hκη_P
      have heps_bP : A.eps (b + Peps) ≤ ε :=
        (heps (b + Peps) (hb_ge.trans (Nat.le_add_right b Peps))).trans (min_le_left _ _)
      have hfeas_bP : ‖P.F (A.x (b + Peps)) - A.u (b + Peps)‖ ≤ R.η (b + Peps) :=
        hall Peps (Nat.lt_succ_self Peps)
      exact hex (b + Peps) hbP_le (A.isEpsKKT_of_le heps_bP (hfeas_bP.trans hη_eps))
    have hω_K : Uinf ≤ R.omega K := by
      have hadd := omega_add_le_of_window_penalty R Neps (Peps + 1) Uinf hwin
      have hmul_eq : Neps + Uinf * (Peps + 1) = K := by
        dsimp only [K]
        rw [Nat.mul_comm]
      rw [hmul_eq] at hadd
      omega
    have hNeps_K : Neps ≤ K := Nat.le_add_right _ _
    have hkkt_inf : P.IsProxyFeasibilityEpsKKT εinf (A.u K) (A.x K) :=
      R.isProxyFeasibilityEpsKKT_u_of_omega_ge hεinf hcf_pos hcF_pos (hgradF K) (hadjF K) heps
        hρ0_pos hκρ_pos hκρ_lt_one hμyhat hNeps_K hω_K
    have hfeas_gt : ε < ‖P.F (A.x K) - A.u K‖ := by
      by_contra! hle
      have heps_K : A.eps K ≤ ε := (heps K hNeps_K).trans (min_le_left _ _)
      exact hex K le_rfl (A.isEpsKKT_of_le heps_K hle)
    exact ⟨K, le_rfl, .inr (P.isProxyInfeasible_iff.2 ⟨hkkt_inf, hfeas_gt⟩)⟩

/-- Post-penalty reset form of `exists_isEpsKKT_or_isProxyInfeasible_le`: replaces the uniform
post-`Neps` bound `∀ k ≥ Neps, R.η k ≤ ηbar` with `R.η Neps ≤ ηbar` and penalty-step reset
boundedness `R.η (k + 1) ≤ ηbar` for `k ≥ Neps`. -/
theorem Problem.AlgEnvelopt.ComplexityRule.exists_isEpsKKT_or_isProxyInfeasible_le_of_reset
    {P : Problem X Y Z} {A : P.AlgEnvelopt} (R : A.ComplexityRule)
    {ε εinf ηbar cf cF ρ0 κρ : ℝ} {Neps : ℕ}
    (hε : 0 < ε) (hεinf : 0 < εinf)
    (hη_init : R.η Neps ≤ ηbar)
    (hη_reset : ∀ k, Neps ≤ k → R.η k < ‖P.F (A.x k) - A.u k‖ → R.η (k + 1) ≤ ηbar)
    (hcf_pos : 0 < cf) (hcF_pos : 0 < cF)
    (hgradF : ∀ k, ‖P.gradF (A.x k)‖ ≤ cf) (hadjF : ∀ k, ‖P.adjF (A.x k)‖ ≤ cF)
    (heps : ∀ k, Neps ≤ k → A.eps k ≤ min ε (εinf / 4))
    (hρ0_pos : 0 < ρ0) (hκρ_pos : 0 < κρ) (hκρ_lt_one : κρ < 1)
    (hμyhat : ∀ k, (A.μ k : ℝ) * ‖A.yhat k‖ ≤ ρ0 * κρ ^ R.omega k) :
    let Peps := Nat.ceil (Real.log (ε / ηbar) / Real.log R.κη)
    let Uinf := Nat.ceil (max 1 (max (Real.log (εinf / (4 * cF * ρ0)) / Real.log κρ)
      (Real.log (min 1 (εinf / (4 * cf)) / (A.μ 0 : ℝ)) / Real.log R.κμ)))
    ∃ k ≤ Neps + (Peps + 1) * Uinf,
      P.IsEpsKKT ε (A.x k) ∨ P.IsProxyInfeasible ε εinf (A.u k) (A.x k) :=
  R.exists_isEpsKKT_or_isProxyInfeasible_le hε hεinf (R.η_le_of_reset_from hη_init hη_reset)
    hcf_pos hcF_pos hgradF hadjF heps hρ0_pos hκρ_pos hκρ_lt_one hμyhat

end ComplexityAnalysis

end Papers.arxiv_2609_29521

end

end
