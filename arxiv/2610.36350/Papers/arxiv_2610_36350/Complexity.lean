module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Nguyen Hoang Pham,
   Boris Mordukhovich, Son Hoang Truong, Ngoc Anh Tran, and Quyen Phuong Le, "Hidden Convexity in
   Multi-Retailer Cold-Chain Allocation: A Cholesky-Spectral Second-Order Cone Programming
   Approach", arXiv:2610.36350 (v2), https://arxiv.org/abs/2610.36350.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2610_36350.DinkelbachConvergence
public import Papers.arxiv_2610_36350.MultiplierIteration
public import Papers.arxiv_2610_36350.VariationalEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Arithmetic Complexity Bounds of HSDI and Coupled VE–HSDI

This module formalizes `\label{prop:complexity}` and `\label{cor:total-complexity}` of
`arXiv:2610.36350v2` (`research_v2.tex`), using standard Lean
axioms:

1. **Iteration complexity (`linear_contraction_iteration_bound`, `hsdiStepCount`,
   `hsdiStepCount_error_and_log_bound`)**: explicit `⌈log(e₀ / ε) / log(1 / κ)⌉` step counter and
   `O(log(1 / ε))` upper bound for `ε ∈ (0, exp(-1)]` on any linearly contracting sequence.
2. **Decoupled HSDI complexity (`hsdi_decoupled_complexity`,
   `hsdi_decoupled_exact_regime_complexity`, `hsdi_decoupled_inexact_complexity`)**: derives
   per-agent linear contraction internally from `dinkelbach_exact_linear_contraction` and
   `dinkelbach_inexact_linear_contraction`, composes with `CholeskySpectralDiag` existence under
   `AgentParams.IsRegular` (and exactness along the loop via `dinkelbach_exact_along_socp_exact`),
   and bounds total work across `n` agents by `C * (n * d^(7/2) * log²(1 / ε))` when each inner
   SOCP solve costs at most `C_socp * d^(7/2) * log(1 / ε)`.
3. **Coupled VE–HSDI end-to-end complexity (`hsdi_coupled_total_complexity`,
   `hsdi_bisection_total_complexity`)**: derives the outer `O(log(1 / ε))` convergence rate
   directly from `MultiAgentModel.ve_projected_iteration_rate` (projected pseudo-gradient iteration)
   and from `MultiAgentModel.aggregateRiskResidual_antitone` + `bisection_bracket_error_bound`
   (scalar multiplier bisection), obtaining total end-to-end complexity
   `C * (n * d^(7/2) * log³(1 / ε))`.

## Main declarations

- `Papers.«arxiv-2610.36350».linear_contraction_iteration_bound`,
  `Papers.«arxiv-2610.36350».hsdiStepCount`, `Papers.«arxiv-2610.36350».hsdiStepCount_def`,
  `Papers.«arxiv-2610.36350».hsdiStepCount_error_and_log_bound`.
- `Papers.«arxiv-2610.36350».hsdi_decoupled_complexity`,
  `Papers.«arxiv-2610.36350».hsdi_decoupled_exact_regime_complexity`,
  `Papers.«arxiv-2610.36350».hsdi_decoupled_inexact_complexity`.
- `Papers.«arxiv-2610.36350».hsdi_coupled_total_complexity`,
  `Papers.«arxiv-2610.36350».hsdi_bisection_total_complexity`.

## Source correspondence

- `\label{prop:complexity}`: `linear_contraction_iteration_bound`, `hsdiStepCount`,
  `hsdiStepCount_error_and_log_bound`, `hsdi_decoupled_complexity`,
  `hsdi_decoupled_exact_regime_complexity`, `hsdi_decoupled_inexact_complexity`.
- `\label{cor:total-complexity}`: `hsdi_coupled_total_complexity`,
  `hsdi_bisection_total_complexity`.
-/

public section

open Filter Set Topology
open scoped Matrix BigOperators NNReal

namespace Papers.arxiv_2610_36350

noncomputable section

section ComplexityBounds

/-- **Linear contraction iteration count (`\label{prop:complexity}`,
`\label{cor:total-complexity}`)**:
if an error sequence `e_k` contracts at rate `κ ∈ (0, 1)` (`e_k ≤ κ^k * e_0`) with `e_0 > 0`
and target tolerance `ε > 0`, then after `k ≥ Real.log (e_0 / ε) / Real.log (1 / κ)` steps we
have `e_k ≤ ε`. -/
theorem linear_contraction_iteration_bound {e : ℕ → ℝ} {κ e₀ ε : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (he₀ : 0 < e₀) (hε : 0 < ε)
    (hdecay : ∀ k, e k ≤ κ ^ k * e₀) {k : ℕ}
    (hk : Real.log (e₀ / ε) / Real.log (1 / κ) ≤ (k : ℝ)) :
    e k ≤ ε := by
  have hinv_gt : 1 < 1 / κ := (one_lt_div hκ0).mpr hκ1
  have hlog_pos : 0 < Real.log (1 / κ) := Real.log_pos hinv_gt
  have hmul : Real.log (e₀ / ε) ≤ (k : ℝ) * Real.log (1 / κ) :=
    (div_le_iff₀ hlog_pos).mp hk
  have hlog_eq : (k : ℝ) * Real.log (1 / κ) = -Real.log (κ ^ k) := by
    rw [Real.log_pow, one_div, Real.log_inv]
    ring
  have hexp_le : Real.log (e₀ / ε) + Real.log (κ ^ k) ≤ 0 := by linarith
  have hprod_le : κ ^ k * e₀ ≤ ε := by
    have hpos1 : 0 < e₀ / ε := div_pos he₀ hε
    have hpos2 : 0 < κ ^ k := pow_pos hκ0 k
    have hlog_prod : Real.log ((e₀ / ε) * κ ^ k) ≤ Real.log 1 := by
      rw [Real.log_mul hpos1.ne' hpos2.ne', Real.log_one]
      exact hexp_le
    have hle1 : (e₀ / ε) * κ ^ k ≤ 1 :=
      (Real.log_le_log_iff (mul_pos hpos1 hpos2) zero_lt_one).mp hlog_prod
    have hle2 : e₀ * κ ^ k ≤ ε := by
      have := mul_le_mul_of_nonneg_right hle1 hε.le
      rw [one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hε.ne'] at this
      exact this
    linarith
  exact (hdecay k).trans hprod_le

/-- Explicit integer iteration count `⌈log(e₀ / ε) / log(1 / κ)⌉` required by a linear contraction
with initial error `e₀` and rate `κ` to reach accuracy `ε` (`\label{prop:complexity}`). -/
def hsdiStepCount (e₀ κ ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (e₀ / ε) / Real.log (1 / κ))

/-- Definitional unfolding of `hsdiStepCount`. -/
lemma hsdiStepCount_def (e₀ κ ε : ℝ) :
    hsdiStepCount e₀ κ ε = Nat.ceil (Real.log (e₀ / ε) / Real.log (1 / κ)) := by rw [hsdiStepCount]

private lemma one_le_log_one_div_of_mem_Ioc {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (Real.exp (-1))) :
    1 ≤ Real.log (1 / ε) := by
  have hexp_le : Real.exp 1 ≤ 1 / ε := by
    have h1 := one_div_le_one_div_of_le hε.1 hε.2
    rwa [one_div, ← Real.exp_neg, neg_neg] at h1
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp_le
  rwa [Real.log_exp] at hlog

/-- **Error guarantee and `O(log(1/ε))` bound for `hsdiStepCount` (`\label{prop:complexity}`)**:
for `0 < κ < 1`, `0 < e₀`, and `e k ≤ κ^k * e₀`, there exists `C > 0` such that for every
`ε ∈ (0, exp(-1)]`, `e (hsdiStepCount e₀ κ ε) ≤ ε` and
`(hsdiStepCount e₀ κ ε : ℝ) ≤ C * log(1/ε)`. -/
theorem hsdiStepCount_error_and_log_bound {e : ℕ → ℝ} {κ e₀ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (he₀ : 0 < e₀)
    (hdecay : ∀ k, e k ≤ κ ^ k * e₀) :
    ∃ C > 0, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
      e (hsdiStepCount e₀ κ ε) ≤ ε ∧
        (hsdiStepCount e₀ κ ε : ℝ) ≤ C * Real.log (1 / ε) := by
  have hlogκ : 0 < Real.log (1 / κ) := Real.log_pos ((one_lt_div hκ0).mpr hκ1)
  set C : ℝ := (max 0 (Real.log e₀) + 1) / Real.log (1 / κ) + 1
  have hC_pos : 0 < C := by
    have hm : 0 ≤ max 0 (Real.log e₀) := le_max_left _ _
    positivity
  refine ⟨C, hC_pos, fun ε hε ↦ ⟨linear_contraction_iteration_bound hκ0 hκ1 he₀ hε.1 hdecay
    (Nat.le_ceil _), ?_⟩⟩
  have hlog_ge1 : 1 ≤ Real.log (1 / ε) := one_le_log_one_div_of_mem_Ioc hε
  set q : ℝ := Real.log (e₀ / ε) / Real.log (1 / κ)
  by_cases hq : q ≤ 0
  · have h0 : hsdiStepCount e₀ κ ε = 0 := Nat.ceil_eq_zero.mpr hq
    rw [h0, Nat.cast_zero]
    exact mul_nonneg hC_pos.le (zero_le_one.trans hlog_ge1)
  · push Not at hq
    have hceil : (hsdiStepCount e₀ κ ε : ℝ) ≤ q + 1 := (Nat.ceil_lt_add_one hq.le).le
    have hnum : Real.log (e₀ / ε) ≤ (max 0 (Real.log e₀) + 1) * Real.log (1 / ε) := by
      rw [div_eq_mul_one_div, Real.log_mul he₀.ne' (one_div_pos.mpr hε.1).ne']
      have hm0 : 0 ≤ max 0 (Real.log e₀) := le_max_left _ _
      have hm1 : Real.log e₀ ≤ max 0 (Real.log e₀) := le_max_right _ _
      nlinarith
    have hq_le : q ≤ ((max 0 (Real.log e₀) + 1) / Real.log (1 / κ)) * Real.log (1 / ε) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum hlogκ.le
    calc (hsdiStepCount e₀ κ ε : ℝ)
        ≤ q + 1 := hceil
      _ ≤ ((max 0 (Real.log e₀) + 1) / Real.log (1 / κ)) * Real.log (1 / ε) +
            1 * Real.log (1 / ε) := by linarith
      _ = C * Real.log (1 / ε) := by ring

private lemma sum_hsdiStepCount_mul_socpCost_le {n d : ℕ} [NeZero n] [NeZero d]
    {ρStar e₀ κ : Fin n → ℝ} {ρSeq : Fin n → ℕ → ℝ}
    {socpCost : Fin n → ℝ → ℝ} {C_socp : ℝ} (hCsocp : 0 < C_socp)
    (hκ0 : ∀ i, 0 < κ i) (hκ1 : ∀ i, κ i < 1) (he₀ : ∀ i, 0 < e₀ i)
    (hdecay : ∀ i k, |ρSeq i k - ρStar i| ≤ (κ i) ^ k * e₀ i)
    (hsocp : ∀ i, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
      0 ≤ socpCost i ε ∧
        socpCost i ε ≤ C_socp * (d : ℝ) ^ (7 / 2 : ℝ) * Real.log (1 / ε)) :
    ∃ C > 0, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
      (∀ i, |ρSeq i (hsdiStepCount (e₀ i) (κ i) ε) - ρStar i| ≤ ε) ∧
      (∑ i : Fin n, (hsdiStepCount (e₀ i) (κ i) ε : ℝ) * socpCost i ε) ≤
        C * ((n : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 2) := by
  have hex : ∀ i : Fin n, ∃ Ci > 0, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
      |ρSeq i (hsdiStepCount (e₀ i) (κ i) ε) - ρStar i| ≤ ε ∧
        (hsdiStepCount (e₀ i) (κ i) ε : ℝ) ≤ Ci * Real.log (1 / ε) :=
    fun i ↦ hsdiStepCount_error_and_log_bound (hκ0 i) (hκ1 i) (he₀ i) (hdecay i)
  choose Ci hCi_pos hCi using hex
  let C_dink : ℝ := Finset.univ.sup' Finset.univ_nonempty Ci
  have hCdink_pos : 0 < C_dink :=
    lt_of_lt_of_le (hCi_pos ⟨0, NeZero.pos n⟩)
      (Finset.le_sup' Ci (Finset.mem_univ ⟨0, NeZero.pos n⟩))
  have hd_pos : 0 < (d : ℝ) ^ (7 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos d)) _
  refine ⟨C_dink * C_socp, mul_pos hCdink_pos hCsocp, fun ε hε ↦ ⟨fun i ↦ (hCi i ε hε).1, ?_⟩⟩
  have hlog_nn : 0 ≤ Real.log (1 / ε) := zero_le_one.trans (one_le_log_one_div_of_mem_Ioc hε)
  have hterm : ∀ i : Fin n,
      (hsdiStepCount (e₀ i) (κ i) ε : ℝ) * socpCost i ε ≤
        (C_dink * C_socp) * ((d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 2) := fun i ↦ by
    have hstep_le : (hsdiStepCount (e₀ i) (κ i) ε : ℝ) ≤ C_dink * Real.log (1 / ε) :=
      ((hCi i ε hε).2).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' Ci (Finset.mem_univ i)) hlog_nn)
    calc (hsdiStepCount (e₀ i) (κ i) ε : ℝ) * socpCost i ε
        ≤ (hsdiStepCount (e₀ i) (κ i) ε : ℝ) *
            (C_socp * (d : ℝ) ^ (7 / 2 : ℝ) * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_left (hsocp i ε hε).2 (Nat.cast_nonneg _)
      _ ≤ (C_dink * Real.log (1 / ε)) *
            (C_socp * (d : ℝ) ^ (7 / 2 : ℝ) * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_right hstep_le (by positivity)
      _ = (C_dink * C_socp) * ((d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 2) := by ring
  calc (∑ i : Fin n, (hsdiStepCount (e₀ i) (κ i) ε : ℝ) * socpCost i ε)
      ≤ ∑ _ : Fin n, (C_dink * C_socp) * ((d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n : ℝ) * ((C_dink * C_socp) * ((d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (C_dink * C_socp) * ((n : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 2) := by ring

/-- **Decoupled HSDI multi-agent complexity (`\label{prop:complexity}`)**:
under `\label{ass:reg}` (`∀ i, (M.agents i).IsRegular`), compact nonempty feasible sets, and
strictly positive denominator lower bounds `0 < γMin i ≤ D_i(x)`, every agent `i` admits a
Cholesky–spectral diagonalisation `CholeskySpectralDiag d (M.agents i).sigma (M.agents i).costMat`.
For any exact Dinkelbach sequences `(ρ i, x i)` starting at `ρStar i ≤ ρ i 0` (whose convergence
and superlinear/linear contraction are derived internally via
`dinkelbach_exact_linear_contraction`), given an inner SOCP solve cost at most
`C_socp * d^(7/2) * log(1/ε)`, there exist `e₀, κ` and `C > 0` such that for every
`ε ∈ (0, exp(-1)]`, every agent reaches `ε`-accuracy in `hsdiStepCount (e₀ i) (κ i) ε` Dinkelbach
steps with total work across all `n` agents at most `C * (n * d^(7/2) * log²(1/ε))`. -/
theorem hsdi_decoupled_complexity {n d : ℕ} [NeZero n] [NeZero d]
    (M : MultiAgentModel n d) (hreg : ∀ i, (M.agents i).IsRegular)
    (hcomp : ∀ i, IsCompact (M.agents i).feasible)
    (hne : ∀ i, (M.agents i).feasible.Nonempty)
    {γMin : Fin n → ℝ} (hγ : ∀ i, 0 < γMin i)
    (hlo : ∀ i, ∀ x ∈ (M.agents i).feasible, γMin i ≤ (M.agents i).costDenominator x)
    {ρ : Fin n → ℕ → ℝ} {x : Fin n → ℕ → EuclideanSpace ℝ (Fin d)} {ρStar : Fin n → ℝ}
    (hroot : ∀ i, dinkelbachValue (M.agents i) (ρStar i) = 0)
    (hseq : ∀ i, IsExactDinkelbachSeq (M.agents i) (ρ i) (x i))
    (hinit : ∀ i, ρStar i ≤ ρ i 0)
    {socpCost : Fin n → ℝ → ℝ} {C_socp : ℝ} (hCsocp : 0 < C_socp)
    (hsocp : ∀ i, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
      0 ≤ socpCost i ε ∧
        socpCost i ε ≤ C_socp * (d : ℝ) ^ (7 / 2 : ℝ) * Real.log (1 / ε)) :
    (∀ i, Nonempty (CholeskySpectralDiag d (M.agents i).sigma (M.agents i).costMat)) ∧
    ∃ e₀ κ : Fin n → ℝ, (∀ i, 0 < e₀ i ∧ 0 < κ i ∧ κ i < 1) ∧
      ∃ C > 0, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
        (∀ i, |ρ i (hsdiStepCount (e₀ i) (κ i) ε) - ρStar i| ≤ ε) ∧
        (∑ i : Fin n, (hsdiStepCount (e₀ i) (κ i) ε : ℝ) * socpCost i ε) ≤
          C * ((n : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 2) := by
  have hex_decay : ∀ i : Fin n, ∃ e₀i > 0, ∀ k : ℕ, |ρ i k - ρStar i| ≤ (1 / 2 : ℝ) ^ k * e₀i :=
    fun i ↦ dinkelbach_exact_linear_contraction (M.agents i) (hcomp i) (hne i) (hγ i) (hlo i)
      (hroot i) (hseq i) (hinit i) (q := 1 / 2) (by norm_num) (by norm_num)
  choose e₀ he₀ hdecay using hex_decay
  let κ : Fin n → ℝ := fun _ ↦ 1 / 2
  obtain ⟨C, hC_pos, hC⟩ := sum_hsdiStepCount_mul_socpCost_le (ρSeq := ρ)
    (ρStar := ρStar) (e₀ := e₀) (κ := κ) hCsocp (fun _ ↦ by norm_num [κ])
    (fun _ ↦ by norm_num [κ]) he₀ hdecay hsocp
  exact ⟨fun i ↦ ⟨choleskySpectralDiag (hreg i).sigma_posSemidef (hreg i).costMat_posDef⟩,
    e₀, κ, fun i ↦ ⟨he₀ i, by norm_num [κ], by norm_num [κ]⟩, C, hC_pos, hC⟩

/-- **Exact-regime HSDI complexity (`\label{cor:exact-regime}` + `\label{prop:complexity}`)**:
when in addition `ρ i 0 ≤ (choleskySpectralDiag ...).eigenvalues j` for all `i, j`, every exact
Dinkelbach loop stays in the exact SOCP regime at every iteration
(`dinkelbach_exact_along_socp_exact`) and achieves the decoupled `O(n * d^(7/2) * log²(1/ε))`
complexity bound. -/
theorem hsdi_decoupled_exact_regime_complexity {n d : ℕ} [NeZero n] [NeZero d]
    (M : MultiAgentModel n d) (hreg : ∀ i, (M.agents i).IsRegular)
    (hcomp : ∀ i, IsCompact (M.agents i).feasible)
    (hne : ∀ i, (M.agents i).feasible.Nonempty)
    {γMin : Fin n → ℝ} (hγ : ∀ i, 0 < γMin i)
    (hlo : ∀ i, ∀ x ∈ (M.agents i).feasible, γMin i ≤ (M.agents i).costDenominator x)
    {ρ : Fin n → ℕ → ℝ} {x : Fin n → ℕ → EuclideanSpace ℝ (Fin d)} {ρStar : Fin n → ℝ}
    (hroot : ∀ i, dinkelbachValue (M.agents i) (ρStar i) = 0)
    (hseq : ∀ i, IsExactDinkelbachSeq (M.agents i) (ρ i) (x i))
    (hinit : ∀ i, ρStar i ≤ ρ i 0)
    (hD_init : ∀ (i : Fin n) (j : Fin d),
      ρ i 0 ≤ (choleskySpectralDiag (hreg i).sigma_posSemidef
        (hreg i).costMat_posDef).eigenvalues j)
    {socpCost : Fin n → ℝ → ℝ} {C_socp : ℝ} (hCsocp : 0 < C_socp)
    (hsocp : ∀ i, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
      0 ≤ socpCost i ε ∧
        socpCost i ε ≤ C_socp * (d : ℝ) ^ (7 / 2 : ℝ) * Real.log (1 / ε)) :
    (∀ (i : Fin n) (k : ℕ) (j : Fin d),
      ρ i k ≤ (choleskySpectralDiag (hreg i).sigma_posSemidef
        (hreg i).costMat_posDef).eigenvalues j) ∧
    (∀ (i : Fin n) (k : ℕ) (yzStar : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)),
      let D := choleskySpectralDiag (hreg i).sigma_posSemidef (hreg i).costMat_posDef
      yzStar ∈ socpFeasibleSet (M.agents i) D →
      IsMinOn (socpRelaxObjective (M.agents i) D (ρ i k)) (socpFeasibleSet (M.agents i) D) yzStar →
      D.toOrig yzStar.1 ∈ (M.agents i).feasible ∧
        IsMinOn ((M.agents i).dinkelbachObjective (ρ i k)) (M.agents i).feasible
          (D.toOrig yzStar.1) ∧
        socpRelaxObjective (M.agents i) D (ρ i k) yzStar =
          dinkelbachValue (M.agents i) (ρ i k)) ∧
    ∃ e₀ κ : Fin n → ℝ, (∀ i, 0 < e₀ i ∧ 0 < κ i ∧ κ i < 1) ∧
      ∃ C > 0, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
        (∀ i, |ρ i (hsdiStepCount (e₀ i) (κ i) ε) - ρStar i| ≤ ε) ∧
        (∑ i : Fin n, (hsdiStepCount (e₀ i) (κ i) ε : ℝ) * socpCost i ε) ≤
          C * ((n : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 2) := by
  have hexact : ∀ i,
      (∀ k j, ρ i k ≤ (choleskySpectralDiag (hreg i).sigma_posSemidef
        (hreg i).costMat_posDef).eigenvalues j) ∧
      (∀ k (yzStar : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)),
        let D := choleskySpectralDiag (hreg i).sigma_posSemidef (hreg i).costMat_posDef
        yzStar ∈ socpFeasibleSet (M.agents i) D →
        IsMinOn (socpRelaxObjective (M.agents i) D (ρ i k))
          (socpFeasibleSet (M.agents i) D) yzStar →
        D.toOrig yzStar.1 ∈ (M.agents i).feasible ∧
          IsMinOn ((M.agents i).dinkelbachObjective (ρ i k)) (M.agents i).feasible
            (D.toOrig yzStar.1) ∧
          socpRelaxObjective (M.agents i) D (ρ i k) yzStar =
            dinkelbachValue (M.agents i) (ρ i k)) := fun i ↦ by
    obtain ⟨_, _, _, hreg_i, hsocp_i⟩ := dinkelbach_exact_along_socp_exact (M.agents i) (hcomp i)
      (hne i) (hγ i) (hlo i) (hroot i) (hseq i) (hinit i)
      (choleskySpectralDiag (hreg i).sigma_posSemidef (hreg i).costMat_posDef) (hD_init i)
    exact ⟨hreg_i, fun k yzStar hf hm ↦
      ⟨(hsocp_i k yzStar hf hm).1, (hsocp_i k yzStar hf hm).2.1, (hsocp_i k yzStar hf hm).2.2.1⟩⟩
  obtain ⟨_, e₀, κ, hκ, C, hC_pos, hC⟩ :=
    hsdi_decoupled_complexity M hreg hcomp hne hγ hlo hroot hseq hinit hCsocp hsocp
  exact ⟨fun i ↦ (hexact i).1, fun i ↦ (hexact i).2, e₀, κ, hκ, C, hC_pos, hC⟩

/-- **Decoupled inexact-Newton HSDI complexity (`\label{thm:dink-rate}(c)` +
`\label{prop:complexity}`)**: when every agent has locally unique inner minimizers near `ρStar i`
and runs an inexact-Newton sequence satisfying `0 ≤ ψ_i(ρ_k) - ψ_i^R(ρ_k) ≤ κ₀_i |ψ_i(ρ_k)|`
(`0 ≤ κ₀_i < 1`) started sufficiently close to `ρStar i`, the Dinkelbach errors contract linearly at
rate `(κ₀_i + 1) / 2` and total multi-agent work is at most `C * (n * d^(7/2) * log²(1/ε))`. -/
theorem hsdi_decoupled_inexact_complexity {n d : ℕ} [NeZero n] [NeZero d]
    (M : MultiAgentModel n d) (hreg : ∀ i, (M.agents i).IsRegular)
    (hcomp : ∀ i, IsCompact (M.agents i).feasible)
    {γMin : Fin n → ℝ} (hγ : ∀ i, 0 < γMin i)
    (hlo : ∀ i, ∀ x ∈ (M.agents i).feasible, γMin i ≤ (M.agents i).costDenominator x)
    {ρStar : Fin n → ℝ} (hroot : ∀ i, dinkelbachValue (M.agents i) (ρStar i) = 0)
    (huniq_loc : ∀ i, ∃ δ₀ > 0, ∀ r ∈ Metric.ball (ρStar i) δ₀,
      ∃! y, y ∈ (M.agents i).feasible ∧
        IsMinOn ((M.agents i).dinkelbachObjective r) (M.agents i).feasible y)
    {ψR : Fin n → ℝ → ℝ} {κ₀ : Fin n → ℝ} (hκ0 : ∀ i, 0 ≤ κ₀ i) (hκ1 : ∀ i, κ₀ i < 1)
    {socpCost : Fin n → ℝ → ℝ} {C_socp : ℝ} (hCsocp : 0 < C_socp)
    (hsocp : ∀ i, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
      0 ≤ socpCost i ε ∧
        socpCost i ε ≤ C_socp * (d : ℝ) ^ (7 / 2 : ℝ) * Real.log (1 / ε)) :
    (∀ i, Nonempty (CholeskySpectralDiag d (M.agents i).sigma (M.agents i).costMat)) ∧
    ∃ δ : Fin n → ℝ, (∀ i, 0 < δ i) ∧
      ∀ (ρ : Fin n → ℕ → ℝ),
        (∀ i, IsInexactDinkelbachSeq (dinkelbachValue (M.agents i)) (ψR i)
          (deriv (dinkelbachValue (M.agents i))) (κ₀ i) (ρ i)) →
        (∀ i, |ρ i 0 - ρStar i| < δ i) →
        ∃ e₀ κ : Fin n → ℝ, (∀ i, 0 < e₀ i ∧ 0 < κ i ∧ κ i < 1) ∧
          ∃ C > 0, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
            (∀ i, |ρ i (hsdiStepCount (e₀ i) (κ i) ε) - ρStar i| ≤ ε) ∧
            (∑ i : Fin n, (hsdiStepCount (e₀ i) (κ i) ε : ℝ) * socpCost i ε) ≤
              C * ((n : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 2) := by
  have hloc : ∀ i : Fin n, ∃ δi > 0, ∀ ρi : ℕ → ℝ,
      IsInexactDinkelbachSeq (dinkelbachValue (M.agents i)) (ψR i)
        (deriv (dinkelbachValue (M.agents i))) (κ₀ i) ρi →
      |ρi 0 - ρStar i| < δi →
      (∀ k, |ρi k - ρStar i| ≤ ((κ₀ i + 1) / 2) ^ k * |ρi 0 - ρStar i|) ∧
      Tendsto ρi atTop (𝓝 (ρStar i)) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, |ρi (k + 1) - ρStar i| ≤ (κ₀ i + ε) * |ρi k - ρStar i|) ∧
      Filter.limsup (fun k ↦ |ρi (k + 1) - ρStar i| / |ρi k - ρStar i|) atTop ≤ κ₀ i :=
    fun i ↦ dinkelbach_inexact_linear_contraction (M.agents i) (hcomp i) (hγ i) (hlo i)
      (hroot i) (huniq_loc i) (hκ0 i) (hκ1 i)
  choose δ hδ_pos hδ using hloc
  refine ⟨fun i ↦ ⟨choleskySpectralDiag (hreg i).sigma_posSemidef (hreg i).costMat_posDef⟩,
    δ, hδ_pos, fun ρ hseq hinit ↦ ?_⟩
  let κ : Fin n → ℝ := fun i ↦ (κ₀ i + 1) / 2
  let e₀ : Fin n → ℝ := fun i ↦ max 1 |ρ i 0 - ρStar i|
  have hκ0' : ∀ i, 0 < κ i := fun i ↦ by dsimp [κ]; linarith [hκ0 i]
  have hκ1' : ∀ i, κ i < 1 := fun i ↦ by dsimp [κ]; linarith [hκ1 i]
  have he₀' : ∀ i, 0 < e₀ i := fun i ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdecay : ∀ i k, |ρ i k - ρStar i| ≤ (κ i) ^ k * e₀ i := fun i k ↦ by
    have h1 := (hδ i (ρ i) (hseq i) (hinit i)).1 k
    exact h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg (hκ0' i).le k))
  obtain ⟨C, hC_pos, hC⟩ := sum_hsdiStepCount_mul_socpCost_le (ρSeq := ρ)
    (ρStar := ρStar) (e₀ := e₀) (κ := κ) hCsocp hκ0' hκ1' he₀' hdecay hsocp
  exact ⟨e₀, κ, fun i ↦ ⟨he₀' i, hκ0' i, hκ1' i⟩, C, hC_pos, hC⟩

/-- **Coupled VE–HSDI end-to-end complexity (`\label{cor:total-complexity}`)**:
when `M.pseudoGradient` is `mF`-strongly monotone (`0 < mF`) and `LF`-Lipschitz on nonempty
complete convex `M.jointFeasibleSet` and the projected pseudo-gradient iteration uses step
`τ ∈ (0, 2 mF / LF²)`, outer linear convergence `‖xVE k - xStar‖ ≤ η^k ‖xVE 0 - xStar‖` to the
unique VE `xStar` is derived directly from `MultiAgentModel.ve_projected_iteration_rate`, while
each agent's inner Dinkelbach contraction is derived from `dinkelbach_exact_linear_contraction`.
Taking only the cited `O(d^(7/2) * log(1/ε))` interior-point SOCP solve cost as a parameter,
there exist explicit step counts and `C > 0` such that for every `ε ∈ (0, exp(-1)]`, both the
outer VE iterate and all `n` inner Dinkelbach loops reach `ε`-accuracy with total arithmetic work
bounded by `C * (n * d^(7/2) * log³(1/ε))`. -/
theorem hsdi_coupled_total_complexity {n d : ℕ} [NeZero n] [NeZero d]
    (M : MultiAgentModel n d) (hreg : ∀ i, (M.agents i).IsRegular)
    (hcomp : ∀ i, IsCompact (M.agents i).feasible)
    (hne : ∀ i, (M.agents i).feasible.Nonempty)
    {γMin : Fin n → ℝ} (hγ : ∀ i, 0 < γMin i)
    (hlo : ∀ i, ∀ x ∈ (M.agents i).feasible, γMin i ≤ (M.agents i).costDenominator x)
    {ρ : Fin n → ℕ → ℝ} {x : Fin n → ℕ → EuclideanSpace ℝ (Fin d)} {ρStar : Fin n → ℝ}
    (hroot : ∀ i, dinkelbachValue (M.agents i) (ρStar i) = 0)
    (hseq : ∀ i, IsExactDinkelbachSeq (M.agents i) (ρ i) (x i))
    (hinit : ∀ i, ρStar i ≤ ρ i 0)
    {socpCost : Fin n → ℝ → ℝ} {C_socp : ℝ} (hCsocp : 0 < C_socp)
    (hsocp : ∀ i, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
      0 ≤ socpCost i ε ∧
        socpCost i ε ≤ C_socp * (d : ℝ) ^ (7 / 2 : ℝ) * Real.log (1 / ε))
    (hne_joint : M.jointFeasibleSet.Nonempty) (hcomp_joint : IsComplete M.jointFeasibleSet)
    (hconv_joint : Convex ℝ M.jointFeasibleSet) {mF LF : ℝ} (hmF : 0 < mF)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn M.jointFeasibleSet mF M.pseudoGradient)
    (hlip : ∀ u ∈ M.jointFeasibleSet, ∀ v ∈ M.jointFeasibleSet,
      ‖M.pseudoGradient u - M.pseudoGradient v‖ ≤ LF * ‖u - v‖)
    {τ : ℝ} (hτ0 : 0 < τ) (hτhi : τ < 2 * mF / LF ^ 2)
    (xVE : ℕ → MultiAgentModel.JointSpace n d) (hxVE0 : xVE 0 ∈ M.jointFeasibleSet)
    (hxVE_step : ∀ k, xVE (k + 1) = GameTheory.hilbertProjection M.jointFeasibleSet hne_joint
      hcomp_joint hconv_joint (xVE k - τ • M.pseudoGradient (xVE k))) :
    (∀ i, Nonempty (CholeskySpectralDiag d (M.agents i).sigma (M.agents i).costMat)) ∧
    ∃ xStar, M.IsVariationalEquilibrium xStar ∧
      ∃ (e₀ κ : Fin n → ℝ) (eVE η' : ℝ),
        (∀ i, 0 < e₀ i ∧ 0 < κ i ∧ κ i < 1) ∧ 0 < eVE ∧ 0 < η' ∧ η' < 1 ∧
        ∃ C > 0, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
          ‖xVE (hsdiStepCount eVE η' ε) - xStar‖ ≤ ε ∧
          (∀ i, |ρ i (hsdiStepCount (e₀ i) (κ i) ε) - ρStar i| ≤ ε) ∧
          (hsdiStepCount eVE η' ε : ℝ) *
              (∑ i : Fin n, (hsdiStepCount (e₀ i) (κ i) ε : ℝ) * socpCost i ε) ≤
            C * ((n : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 3) := by
  obtain ⟨hdiag, e₀, κ, hκ, C_dec, hCdec_pos, hCdec⟩ :=
    hsdi_decoupled_complexity M hreg hcomp hne hγ hlo hroot hseq hinit hCsocp hsocp
  obtain ⟨hgen, _⟩ :=
    M.ve_projected_iteration_rate hne_joint hcomp_joint hconv_joint hmF hstrong hlip
  obtain ⟨hη0, hη1, xStar, ⟨hxStar_ve, hxVE_bound⟩, _⟩ := hgen τ hτ0 hτhi
  set η : ℝ := Real.sqrt (1 - 2 * τ * mF + τ ^ 2 * LF ^ 2)
  set η' : ℝ := max (1 / 2 : ℝ) η
  set eVE : ℝ := max 1 ‖xVE 0 - xStar‖
  have hη'0 : 0 < η' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hη'1 : η' < 1 := max_lt (by norm_num) hη1
  have heVE_pos : 0 < eVE := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hve_decay : ∀ k, ‖xVE k - xStar‖ ≤ η' ^ k * eVE := fun k ↦ by
    have h1 := hxVE_bound xVE hxVE0 hxVE_step k
    have hpow : η ^ k ≤ η' ^ k := pow_le_pow_left₀ hη0 (le_max_right _ _) k
    exact h1.trans (mul_le_mul hpow (le_max_right _ _) (norm_nonneg _) (pow_nonneg hη'0.le k))
  obtain ⟨C_ve, hCve_pos, hCve⟩ := hsdiStepCount_error_and_log_bound hη'0 hη'1 heVE_pos hve_decay
  have hd_pos : 0 < (d : ℝ) ^ (7 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos d)) _
  refine ⟨hdiag, xStar, hxStar_ve, e₀, κ, eVE, η', hκ, heVE_pos, hη'0, hη'1, C_ve * C_dec,
    mul_pos hCve_pos hCdec_pos, fun ε hε ↦ ⟨(hCve ε hε).1, (hCdec ε hε).1, ?_⟩⟩
  have hper_le := (hCdec ε hε).2
  have hve_le := (hCve ε hε).2
  calc (hsdiStepCount eVE η' ε : ℝ) *
          (∑ i : Fin n, (hsdiStepCount (e₀ i) (κ i) ε : ℝ) * socpCost i ε)
      ≤ (hsdiStepCount eVE η' ε : ℝ) *
          (C_dec * ((n : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hper_le (Nat.cast_nonneg _)
    _ ≤ (C_ve * Real.log (1 / ε)) *
          (C_dec * ((n : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 2)) :=
        mul_le_mul_of_nonneg_right hve_le (by positivity)
    _ = (C_ve * C_dec) * ((n : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 3) := by ring

/-- **Coupled bisection–HSDI end-to-end complexity (`\label{thm:ve-rate}(b)` +
`\label{cor:total-complexity}`)**:
when the outer scalar complementarity loop runs `bisectionIter` on `M.aggregateRiskResidual xResp`
from an initial bracket `a₀ < b₀` enclosing a unique root `μStar` (`r μStar = 0`), combining
`M.aggregateRiskResidual_antitone`, `bisection_bracket_error_bound`, and
`hsdi_decoupled_complexity` proves that both the outer multiplier error and all `n` inner
Dinkelbach loops reach `ε`-accuracy in `O(n * d^(7/2) * log³(1/ε))` total work. -/
theorem hsdi_bisection_total_complexity {n d : ℕ} [NeZero n] [NeZero d]
    (M : MultiAgentModel n d) (hreg : ∀ i, (M.agents i).IsRegular)
    (hcomp : ∀ i, IsCompact (M.agents i).feasible)
    (hne : ∀ i, (M.agents i).feasible.Nonempty)
    {γMin : Fin n → ℝ} (hγ : ∀ i, 0 < γMin i)
    (hlo : ∀ i, ∀ x ∈ (M.agents i).feasible, γMin i ≤ (M.agents i).costDenominator x)
    {ρ : Fin n → ℕ → ℝ} {x : Fin n → ℕ → EuclideanSpace ℝ (Fin d)} {ρStar : Fin n → ℝ}
    (hroot : ∀ i, dinkelbachValue (M.agents i) (ρStar i) = 0)
    (hseq : ∀ i, IsExactDinkelbachSeq (M.agents i) (ρ i) (x i))
    (hinit : ∀ i, ρStar i ≤ ρ i 0)
    {socpCost : Fin n → ℝ → ℝ} {C_socp : ℝ} (hCsocp : 0 < C_socp)
    (hsocp : ∀ i, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
      0 ≤ socpCost i ε ∧
        socpCost i ε ≤ C_socp * (d : ℝ) ^ (7 / 2 : ℝ) * Real.log (1 / ε))
    {xResp : ℝ → MultiAgentModel.JointSpace n d}
    (hbr : M.IsPenalizedBestResponse xResp)
    {a₀ b₀ μStar : ℝ} (hab : a₀ < b₀) (ha₀ : a₀ ≤ μStar) (hb₀ : μStar ≤ b₀)
    (hroot_r : M.aggregateRiskResidual xResp μStar = 0)
    (hstr_r : ∀ μ, M.aggregateRiskResidual xResp μ = 0 → μ = μStar) :
    (∀ i, Nonempty (CholeskySpectralDiag d (M.agents i).sigma (M.agents i).costMat)) ∧
    ∃ e₀ κ : Fin n → ℝ, (∀ i, 0 < e₀ i ∧ 0 < κ i ∧ κ i < 1) ∧
      ∃ C > 0, ∀ ε ∈ Set.Ioc 0 (Real.exp (-1)),
        |bisectionIter (M.aggregateRiskResidual xResp) a₀ b₀
          (hsdiStepCount (b₀ - a₀) (1 / 2) ε) - μStar| ≤ ε ∧
        (∀ i, |ρ i (hsdiStepCount (e₀ i) (κ i) ε) - ρStar i| ≤ ε) ∧
        (hsdiStepCount (b₀ - a₀) (1 / 2) ε : ℝ) *
            (∑ i : Fin n, (hsdiStepCount (e₀ i) (κ i) ε : ℝ) * socpCost i ε) ≤
          C * ((n : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 3) := by
  obtain ⟨hdiag, e₀, κ, hκ, C_dec, hCdec_pos, hCdec⟩ :=
    hsdi_decoupled_complexity M hreg hcomp hne hγ hlo hroot hseq hinit hCsocp hsocp
  have hanti : Antitone (M.aggregateRiskResidual xResp) :=
    (M.aggregateRiskResidual_antitone hbr).2
  have hbis_decay : ∀ k,
      |bisectionIter (M.aggregateRiskResidual xResp) a₀ b₀ k - μStar| ≤
        (1 / 2 : ℝ) ^ k * (b₀ - a₀) := fun k ↦
    (bisection_bracket_error_bound hanti ha₀ hb₀ hroot_r hstr_r k).2.2.2
  obtain ⟨C_bis, hCbis_pos, hCbis⟩ := hsdiStepCount_error_and_log_bound (by norm_num) (by norm_num)
    (sub_pos.mpr hab) hbis_decay
  have hd_pos : 0 < (d : ℝ) ^ (7 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos d)) _
  refine ⟨hdiag, e₀, κ, hκ, C_bis * C_dec, mul_pos hCbis_pos hCdec_pos,
    fun ε hε ↦ ⟨(hCbis ε hε).1, (hCdec ε hε).1, ?_⟩⟩
  have hper_le := (hCdec ε hε).2
  have hbis_le := (hCbis ε hε).2
  calc (hsdiStepCount (b₀ - a₀) (1 / 2) ε : ℝ) *
          (∑ i : Fin n, (hsdiStepCount (e₀ i) (κ i) ε : ℝ) * socpCost i ε)
      ≤ (hsdiStepCount (b₀ - a₀) (1 / 2) ε : ℝ) *
          (C_dec * ((n : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hper_le (Nat.cast_nonneg _)
    _ ≤ (C_bis * Real.log (1 / ε)) *
          (C_dec * ((n : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 2)) :=
        mul_le_mul_of_nonneg_right hbis_le (by positivity)
    _ = (C_bis * C_dec) * ((n : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) * (Real.log (1 / ε)) ^ 3) := by ring

end ComplexityBounds

end

end Papers.arxiv_2610_36350
