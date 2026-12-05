module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# VRAF Parameter Schedule, Wallis Lower Bound, SOS Identities, and Deterministic Tightness

This module formalizes the deterministic parameter schedule and core algebraic/analytic estimates
for the Variance-Reduced Anchored Forward-Backward (VRAF) algorithm of Lee and Kim
(`arXiv:2609.35631`, Section 4 and Appendix B), in Lean with standard axioms:

1. **VRAF schedule and algebraic ratios**: definitions and exact ratios for `vrafAlpha`, `vrafBeta`,
   `vrafGamma`, and `vrafScale`, including the step-size envelope bound and noise-coefficient bound.
2. **Stepsize decay rates and Wallis product lower bound**: two-sided polynomial decay bounds on
   `vrafAlpha` and exact asymptotic `Θ` rates, together with the exact algebraic relation to
   `Real.Wallis.W`, the asymptotic product limit `75 * π / 256`, finite-horizon product lower
   bounds, and the resulting linear lower bound on `vrafScale barL k ^ 2`.
3. **Hilbert-space quadratic form and SOS identities**: definition of `vrafQHat`, exact
   sum-of-squares factorizations for the one-step Lyapunov drift and initialization step on any real
   inner product space, and the specialized Young inequalities.
4. **Deterministic tightness**: the deterministic anchored forward iteration `anchoredForwardIter`,
   the `Ω(L^2 * D^2 / k)` lower bound for the 1D linear monotone Lipschitz operator `z ↦ L * z`,
   and its instantiation on the VRAF schedule.

## Main declarations

- Schedule & bounds: `vrafAlpha`, `vrafBeta`, `vrafGamma`, `vrafScale`,
  `vrafScale_pred_div_vrafScale`, `vrafScale_succ_div_vrafScale`,
  `one_sub_vrafGamma_mul_vrafScale_succ_div`, `sq_mul_vrafAlpha_sq_le`, `step_noise_coeff_le`
- Decay & Wallis estimates: `vrafAlpha_lower_bound`, `vrafAlpha_upper_bound`,
  `isTheta_vrafAlpha_add_one`, `isTheta_vrafAlpha`, `isTheta_vrafBeta`, `wallis_add_three_eq`,
  `tendsto_prod_one_sub_sq_wallis`, `wallis_tail_prod_ge`, `vrafScale_sq_ge_pi`,
  `vrafScale_sq_gt`, `vrafBeta_div_vrafAlpha_sq_le`, `vrafAlpha_one_sq_ge_pi`
- Quadratic forms & SOS: `vrafQHat`, `vrafQHat_sos_identity`, `vrafQHat_le`,
  `norm_add_sq_le_twentyNine_twenty`, `norm_add_sq_le_thirteen_ten`, `vraf_init_sos_identity`,
  `vraf_init_quadratic_bound`
- Deterministic tightness: `anchoredForwardIter`, `anchoredForwardIter_tightness_explicit`,
  `anchoredForwardIter_tightness_isBigO`, `vraf_deterministic_tightness_lemma`,
  `vraf_deterministic_tightness_explicit`, `vraf_deterministic_tightness_isBigO`

## Source correspondence

- `main.tex`: Theorem 4.1 (`\label{thm:inclusion}`), Remark 4.2
  (`\label{rem:vraf-stepsize-decay}`), and proof sketch bound at `k - 1`.
- `appendices/vraf_full_proof.tex`: Appendix B.1–B.4, including
  schedule ratios, `\label{vh:eq:alpha-envelope}`, `\label{vh:eq:qhat-bound}`,
  `\label{vh:eq:step-noise-final}`, `\label{vh:eq:init-factorization}`, `\label{vh:eq:scale-lower}`,
  and Lemma B.2 (`\label{lem:vraf-deterministic-tightness}`).
- `appendices/discussion_full.tex`:
  `\label{eq:vraf-pointwise-gamma-bounds}` and lower bound on `α_j^2` for `barL = 1`.

## Formalization notes

None.
-/

@[expose] public section

open Asymptotics Filter Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2609_35631

/-! ### 1. VRAF Parameter Schedule and Ratios -/

/-- Step-size sequence $\alpha_k$ for VRAF with parameter $\bar{L} > 0$, defined by
$\alpha_0 = 7 / (12 \bar{L})$ and $\alpha_{k+1} = \frac{2(k+3)}{2k+7} \alpha_k$. -/
noncomputable def vrafAlpha (barL : ℝ) : ℕ → ℝ
  | 0 => 7 / (12 * barL)
  | k + 1 => (2 * (k + 3 : ℝ) / (2 * (k : ℝ) + 7)) * vrafAlpha barL k

/-- Stepwise definitional equation for `vrafAlpha`. -/
theorem vrafAlpha_def (barL : ℝ) :
    ∀ k : ℕ,
      vrafAlpha barL k =
        match k with
        | 0 => 7 / (12 * barL)
        | m + 1 => (2 * (m + 3 : ℝ) / (2 * (m : ℝ) + 7)) * vrafAlpha barL m
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value $\alpha_0 = 7 / (12 \bar{L})$ of the VRAF step-size schedule. -/
@[simp, grind =]
theorem vrafAlpha_zero (barL : ℝ) : vrafAlpha barL 0 = 7 / (12 * barL) := rfl

/-- Recurrence equation for `vrafAlpha` at `k + 1`. -/
@[simp, grind =]
theorem vrafAlpha_succ (barL : ℝ) (k : ℕ) :
    vrafAlpha barL (k + 1) = (2 * (k + 3 : ℝ) / (2 * (k : ℝ) + 7)) * vrafAlpha barL k := rfl

/-- Exact value $\alpha_1 = 1 / (2 \bar{L})$ at index `1`. -/
theorem vrafAlpha_one (barL : ℝ) : vrafAlpha barL 1 = 1 / (2 * barL) := by
  simp only [vrafAlpha_succ, vrafAlpha_zero, Nat.cast_zero]; ring

/-- Positivity of `vrafAlpha barL k` whenever `0 < barL`. -/
theorem vrafAlpha_pos {barL : ℝ} (hbarL : 0 < barL) (k : ℕ) : 0 < vrafAlpha barL k := by
  induction k with
  | zero => rw [vrafAlpha_zero]; positivity
  | succ k hk => rw [vrafAlpha_succ]; positivity

/-- Nonvanishing of `vrafAlpha barL k` whenever `0 < barL`. -/
theorem vrafAlpha_ne_zero {barL : ℝ} (hbarL : 0 < barL) (k : ℕ) : vrafAlpha barL k ≠ 0 :=
  (vrafAlpha_pos hbarL k).ne'

/-- Anchoring sequence $\beta_k = 3 / (k + 3)$ for VRAF. -/
noncomputable def vrafBeta (k : ℕ) : ℝ := 3 / (k + 3 : ℝ)

/-- Definitional unfolding of `vrafBeta`. -/
theorem vrafBeta_def (k : ℕ) : vrafBeta k = 3 / (k + 3 : ℝ) := rfl

/-- Initial value $\beta_0 = 1$ of the VRAF anchoring sequence. -/
@[simp, grind =]
theorem vrafBeta_zero : vrafBeta 0 = 1 := by norm_num [vrafBeta]

/-- Value $\beta_1 = 3 / 4$ at index `1`. -/
theorem vrafBeta_one : vrafBeta 1 = 3 / 4 := by norm_num [vrafBeta]

/-- Positivity of `vrafBeta k` for all `k`. -/
theorem vrafBeta_pos (k : ℕ) : 0 < vrafBeta k := by rw [vrafBeta_def]; positivity

/-- Nonvanishing of `vrafBeta k` for all `k`. -/
theorem vrafBeta_ne_zero (k : ℕ) : vrafBeta k ≠ 0 := (vrafBeta_pos k).ne'

/-- Upper bound `vrafBeta k ≤ 1` for all `k`. -/
theorem vrafBeta_le_one (k : ℕ) : vrafBeta k ≤ 1 := by
  rw [vrafBeta_def, div_le_one (by positivity)]; linarith

/-- Nonnegativity of `1 - vrafBeta k` for all `k`. -/
theorem sub_vrafBeta_nonneg (k : ℕ) : 0 ≤ 1 - vrafBeta k := sub_nonneg.mpr (vrafBeta_le_one k)

/-- Momentum weight sequence $\gamma_m = (4m + 9) / (4(m + 2)(m + 3))$, so that at $m = k + 1$
one has $\gamma_{k+1} = (4k + 13) / (4(k + 3)(k + 4))$. -/
noncomputable def vrafGamma (m : ℕ) : ℝ :=
  (4 * (m : ℝ) + 9) / (4 * (m + 2 : ℝ) * (m + 3 : ℝ))

/-- Definitional unfolding of `vrafGamma`. -/
theorem vrafGamma_def (m : ℕ) :
    vrafGamma m = (4 * (m : ℝ) + 9) / (4 * (m + 2 : ℝ) * (m + 3 : ℝ)) := rfl

/-- Formula for `vrafGamma (k + 1)` matching $\gamma_{k+1} = (4k + 13) / (4(k + 3)(k + 4))$. -/
theorem vrafGamma_succ (k : ℕ) :
    vrafGamma (k + 1) = (4 * (k : ℝ) + 13) / (4 * (k + 3 : ℝ) * (k + 4 : ℝ)) := by
  rw [vrafGamma_def]; push_cast; ring

/-- Value $\gamma_1 = 13 / 48$ at index `1`. -/
theorem vrafGamma_one : vrafGamma 1 = 13 / 48 := by norm_num [vrafGamma]

/-- Positivity of `vrafGamma m` for all `m`. -/
theorem vrafGamma_pos (m : ℕ) : 0 < vrafGamma m := by rw [vrafGamma_def]; positivity

/-- Exact algebraic factorization of `1 - vrafGamma m`. -/
theorem one_sub_vrafGamma_eq (m : ℕ) :
    1 - vrafGamma m = (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 5) / (4 * (m + 2 : ℝ) * (m + 3 : ℝ)) := by
  rw [vrafGamma_def]
  have hden : 4 * ((m : ℝ) + 2) * ((m : ℝ) + 3) ≠ 0 := by positivity
  field_simp; ring

/-- Strict upper bound `vrafGamma m < 1` for all `m`. -/
theorem vrafGamma_lt_one (m : ℕ) : vrafGamma m < 1 := by
  rw [← sub_pos, one_sub_vrafGamma_eq]; positivity

/-- Lower bound `1 / (2 * (m + 3)) ≤ vrafGamma m` for all `m`. -/
theorem one_div_two_mul_le_vrafGamma (m : ℕ) :
    1 / (2 * (m + 3 : ℝ)) ≤ vrafGamma m := by
  rw [vrafGamma_def, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Lower bound `m / (m + 1) ≤ 1 - vrafGamma m` for all `m`. -/
theorem nat_div_succ_le_one_sub_vrafGamma (m : ℕ) :
    (m : ℝ) / (m + 1 : ℝ) ≤ 1 - vrafGamma m := by
  rw [one_sub_vrafGamma_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Rescaled step parameter $T_k = \alpha_k / \beta_k$. -/
noncomputable def vrafScale (barL : ℝ) (k : ℕ) : ℝ := vrafAlpha barL k / vrafBeta k

/-- Definitional unfolding of `vrafScale`. -/
theorem vrafScale_def (barL : ℝ) (k : ℕ) : vrafScale barL k = vrafAlpha barL k / vrafBeta k := rfl

/-- Initial value $T_0 = 7 / (12 \bar{L})$. -/
theorem vrafScale_zero (barL : ℝ) : vrafScale barL 0 = 7 / (12 * barL) := by simp [vrafScale_def]

/-- Value $T_1 = 2 / (3 \bar{L})$ at index `1`. -/
theorem vrafScale_one (barL : ℝ) : vrafScale barL 1 = 2 / (3 * barL) := by
  rw [vrafScale_def, vrafAlpha_one, vrafBeta_one]; ring

/-- Positivity of `vrafScale barL k` whenever `0 < barL`. -/
theorem vrafScale_pos {barL : ℝ} (hbarL : 0 < barL) (k : ℕ) : 0 < vrafScale barL k :=
  div_pos (vrafAlpha_pos hbarL k) (vrafBeta_pos k)

/-- Nonvanishing of `vrafScale barL k` whenever `0 < barL`. -/
theorem vrafScale_ne_zero {barL : ℝ} (hbarL : 0 < barL) (k : ℕ) : vrafScale barL k ≠ 0 :=
  (vrafScale_pos hbarL k).ne'

/-- Unconditional one-step recurrence for `vrafScale`. -/
theorem vrafScale_succ (barL : ℝ) (k : ℕ) :
    vrafScale barL (k + 1) = (2 * (k + 4 : ℝ) / (2 * (k : ℝ) + 7)) * vrafScale barL k := by
  rw [vrafScale_def, vrafScale_def, vrafAlpha_succ, vrafBeta_def, vrafBeta_def]
  push_cast
  field_simp [show (k : ℝ) + 3 ≠ 0 by positivity, show (k : ℝ) + 1 + 3 ≠ 0 by positivity,
    show 2 * (k : ℝ) + 7 ≠ 0 by positivity]
  ring

/-- Exact ratio `T_{k+1} / T_k = 2(k + 4) / (2k + 7)` for `0 < barL`. -/
theorem vrafScale_succ_div_vrafScale {barL : ℝ} (hbarL : 0 < barL) (k : ℕ) :
    vrafScale barL (k + 1) / vrafScale barL k = 2 * (k + 4 : ℝ) / (2 * (k : ℝ) + 7) := by
  rw [vrafScale_succ, mul_div_cancel_right₀ _ (vrafScale_ne_zero hbarL k)]

/-- Exact backward ratio `T_{k-1} / T_k = (2(k+3) - 1) / (2(k+3))` for `k ≥ 1` and `0 < barL`. -/
theorem vrafScale_pred_div_vrafScale {barL : ℝ} (hbarL : 0 < barL) {k : ℕ} (hk : 1 ≤ k) :
    vrafScale barL (k - 1) / vrafScale barL k =
      (2 * (k + 3 : ℝ) - 1) / (2 * (k + 3 : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]; rw [vrafScale_succ]
  push_cast
  field_simp [vrafScale_ne_zero hbarL m, show (m : ℝ) + 4 ≠ 0 by positivity,
    show 2 * (m : ℝ) + 7 ≠ 0 by positivity]
  ring

/-- Momentum identity `(1 - γ_{k+1}) * (T_{k+1} / T_k) = (2(k+3) - 1) / (2(k+3))`. -/
theorem one_sub_vrafGamma_mul_vrafScale_succ_div {barL : ℝ} (hbarL : 0 < barL) (k : ℕ) :
    (1 - vrafGamma (k + 1)) * (vrafScale barL (k + 1) / vrafScale barL k) =
      (2 * (k + 3 : ℝ) - 1) / (2 * (k + 3 : ℝ)) := by
  rw [vrafScale_succ_div_vrafScale hbarL, one_sub_vrafGamma_eq]; push_cast
  field_simp [show (k : ℝ) + 3 ≠ 0 by positivity, show (k : ℝ) + 4 ≠ 0 by positivity,
    show 2 * (k : ℝ) + 7 ≠ 0 by positivity]
  ring

/-- Unconditional momentum recurrence `(1 - γ_{k+1}) * T_{k+1} = q * T_k`. -/
theorem one_sub_vrafGamma_mul_vrafScale_succ (barL : ℝ) (k : ℕ) :
    (1 - vrafGamma (k + 1)) * vrafScale barL (k + 1) =
      ((2 * (k + 3 : ℝ) - 1) / (2 * (k + 3 : ℝ))) * vrafScale barL k := by
  rw [vrafScale_succ, ← mul_assoc, one_sub_vrafGamma_eq]; push_cast
  field_simp [show (k : ℝ) + 3 ≠ 0 by positivity, show (k : ℝ) + 4 ≠ 0 by positivity,
    show 2 * (k : ℝ) + 7 ≠ 0 by positivity]
  ring

/-- Step-size envelope bound $\bar{L}^2 \alpha_k^2 \le 1 / (k + 3)$ for all $k \ge 1$. -/
theorem sq_mul_vrafAlpha_sq_le {barL : ℝ} (hbarL : 0 < barL) {k : ℕ} (hk : 1 ≤ k) :
    barL ^ 2 * vrafAlpha barL k ^ 2 ≤ 1 / (k + 3 : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => rw [vrafAlpha_one]; field_simp [hbarL.ne']; norm_num
  | succ k hk ih =>
    rw [vrafAlpha_succ, mul_pow, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    rw [mul_one_div, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith

/-- Noise coefficient inequality for the one-step Lyapunov bound. -/
theorem step_noise_coeff_le {barL σ : ℝ} (hbarL : 0 < barL) {k : ℕ} (hk : 1 ≤ k) :
    (29 / 9 : ℝ) *
        (vrafScale barL (k + 1) -
          ((2 * (k + 3 : ℝ) - 1) / (2 * (k + 3 : ℝ))) * vrafScale barL k) ^ 2 * σ ^ 2 ≤
      (9 / 10 : ℝ) * (1 - (1 - 2 / (5 * (k + 3 : ℝ)))) * (σ ^ 2 / barL ^ 2) := by
  have hdiff : vrafScale barL (k + 1) -
      ((2 * (k + 3 : ℝ) - 1) / (2 * (k + 3 : ℝ))) * vrafScale barL k =
      vrafGamma (k + 1) * vrafScale barL (k + 1) := by
    rw [← one_sub_vrafGamma_mul_vrafScale_succ]; ring
  rw [hdiff, mul_pow]
  have hT : barL ^ 2 * vrafScale barL (k + 1) ^ 2 ≤ (k + 4 : ℝ) / 9 := by
    rw [vrafScale_def, div_pow, mul_div_assoc', vrafBeta_def, div_pow, div_div_eq_mul_div,
      div_le_iff₀ (by norm_num)]
    have hα := sq_mul_vrafAlpha_sq_le hbarL (by omega : 1 ≤ k + 1)
    have hmul := mul_le_mul_of_nonneg_right hα (by positivity : 0 ≤ ((k + 1 : ℕ) + 3 : ℝ) ^ 2)
    have hrhs : (1 / ((k + 1 : ℕ) + 3 : ℝ)) * ((k + 1 : ℕ) + 3 : ℝ) ^ 2 = (k + 4 : ℝ) := by
      field_simp [show ((k + 1 : ℕ) + 3 : ℝ) ≠ 0 by positivity]; push_cast; ring
    have heq : barL ^ 2 * vrafAlpha barL (k + 1) ^ 2 * ((k : ℝ) + 1 + 3) ^ 2 =
        barL ^ 2 * vrafAlpha barL (k + 1) ^ 2 * ((k + 1 : ℕ) + 3 : ℝ) ^ 2 := by push_cast; ring
    linarith [heq, hmul, hrhs]
  have h1 : (29 / 9 : ℝ) * (vrafGamma (k + 1) ^ 2 * vrafScale barL (k + 1) ^ 2) * σ ^ 2 =
      (29 / 9 : ℝ) * vrafGamma (k + 1) ^ 2 * (barL ^ 2 * vrafScale barL (k + 1) ^ 2) *
        (σ ^ 2 / barL ^ 2) := by field_simp [hbarL.ne']
  rw [h1]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hT (by positivity)).trans ?_)
    (by positivity)
  rw [vrafGamma_succ, sub_sub_cancel]
  have hlhs : (29 / 9 : ℝ) * ((4 * (k : ℝ) + 13) / (4 * (k + 3 : ℝ) * (k + 4 : ℝ))) ^ 2 *
      ((k + 4 : ℝ) / 9) = 29 * (4 * (k : ℝ) + 13) ^ 2 * (k + 4 : ℝ) /
        (81 * (4 * (k + 3 : ℝ) * (k + 4 : ℝ)) ^ 2) := by
    field_simp [show 4 * (k + 3 : ℝ) * (k + 4 : ℝ) ≠ 0 by positivity]; ring
  have hrhs : (9 / 10 : ℝ) * (2 / (5 * (k + 3 : ℝ))) = 18 / (50 * (k + 3 : ℝ)) := by
    field_simp [show 5 * (k + 3 : ℝ) ≠ 0 by positivity]; ring
  rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith [sq_nonneg (k : ℝ)]

/-! ### 2. Remark 4.2 Stepsize Decay and Wallis Product Lower Bound -/

private lemma prod_range_div_succ_odd (k : ℕ) :
    ∏ j ∈ Finset.range k, ((2 * (j : ℝ) + 5) / (2 * (j : ℝ) + 7)) = 5 / (2 * (k : ℝ) + 5) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]; push_cast
    field_simp [show 2 * (k : ℝ) + 5 ≠ 0 by positivity, show 2 * (k : ℝ) + 7 ≠ 0 by positivity]
    ring

private lemma prod_range_div_add_three (k : ℕ) :
    ∏ j ∈ Finset.range k, (((j : ℝ) + 3) / ((j : ℝ) + 4)) = 3 / (k + 3 : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]; push_cast
    field_simp [show (k : ℝ) + 3 ≠ 0 by positivity, show (k : ℝ) + 4 ≠ 0 by positivity]; ring

private lemma vrafAlpha_eq_prod (barL : ℝ) (k : ℕ) :
    vrafAlpha barL k =
      (7 / (12 * barL)) * ∏ j ∈ Finset.range k, (2 * (j + 3 : ℝ) / (2 * (j : ℝ) + 7)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [vrafAlpha_succ, ih, Finset.prod_range_succ]; ring

private lemma sqrt_prod_range (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (k : ℕ) :
    Real.sqrt (∏ j ∈ Finset.range k, f j) = ∏ j ∈ Finset.range k, Real.sqrt (f j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Real.sqrt_mul, ih]
    exact Finset.prod_nonneg fun j _ => hf j

/-- Lower bound $\frac{7}{12 \bar{L}} \sqrt{\frac{5}{2k + 5}} \le \alpha_k$. -/
theorem vrafAlpha_lower_bound {barL : ℝ} (hbarL : 0 < barL) (k : ℕ) :
    (7 / (12 * barL)) * Real.sqrt (5 / (2 * (k : ℝ) + 5)) ≤ vrafAlpha barL k := by
  rw [vrafAlpha_eq_prod, ← prod_range_div_succ_odd k]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sqrt_prod_range _ (fun j => by positivity)]
  refine Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) fun j _ => ?_
  rw [Real.sqrt_le_left (by positivity), div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Upper bound $\alpha_k \le \frac{7}{12 \bar{L}} \sqrt{\frac{3}{k + 3}}$. -/
theorem vrafAlpha_upper_bound {barL : ℝ} (hbarL : 0 < barL) (k : ℕ) :
    vrafAlpha barL k ≤ (7 / (12 * barL)) * Real.sqrt (3 / (k + 3 : ℝ)) := by
  rw [vrafAlpha_eq_prod, ← prod_range_div_add_three k]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sqrt_prod_range _ (fun j => by positivity)]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Asymptotic order $\alpha_k = \Theta(1 / (\bar{L} \sqrt{k + 1}))$. -/
theorem isTheta_vrafAlpha_add_one {barL : ℝ} (hbarL : 0 < barL) :
    vrafAlpha barL =Θ[atTop] fun k : ℕ ↦ 1 / (barL * Real.sqrt (k + 1 : ℝ)) := by
  refine ⟨IsBigO.of_bound (7 * Real.sqrt 3 / 12) ?_, IsBigO.of_bound (12 * Real.sqrt 5 / 7) ?_⟩
  · refine Eventually.of_forall fun k => ?_
    rw [Real.norm_of_nonneg (vrafAlpha_pos hbarL k).le, Real.norm_of_nonneg (by positivity)]
    refine (vrafAlpha_upper_bound hbarL k).trans ?_
    have hsqrt : Real.sqrt (3 / (k + 3 : ℝ)) ≤ Real.sqrt 3 / Real.sqrt (k + 1 : ℝ) := by
      rw [Real.sqrt_div (by norm_num)]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 3) (by positivity)
        (Real.sqrt_le_sqrt (by linarith))
    calc
      (7 / (12 * barL)) * Real.sqrt (3 / (k + 3 : ℝ))
          ≤ (7 / (12 * barL)) * (Real.sqrt 3 / Real.sqrt (k + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = 7 * Real.sqrt 3 / 12 * (1 / (barL * Real.sqrt (k + 1 : ℝ))) := by ring
  · refine Eventually.of_forall fun k => ?_
    rw [Real.norm_of_nonneg (vrafAlpha_pos hbarL k).le, Real.norm_of_nonneg (by positivity)]
    have hle : 1 / Real.sqrt (5 * (k + 1 : ℝ)) ≤ Real.sqrt (5 / (2 * (k : ℝ) + 5)) := by
      have heq : 1 / Real.sqrt (5 * (k + 1 : ℝ)) = Real.sqrt (1 / (5 * (k + 1 : ℝ))) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [heq, Real.sqrt_le_sqrt_iff (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    have hsqrt5 : Real.sqrt (5 * (k + 1 : ℝ)) = Real.sqrt 5 * Real.sqrt (k + 1 : ℝ) :=
      Real.sqrt_mul (by norm_num) _
    have h1 : 1 / (barL * Real.sqrt (k + 1 : ℝ)) ≤
        (12 * Real.sqrt 5 / 7) * ((7 / (12 * barL)) * Real.sqrt (5 / (2 * (k : ℝ) + 5))) := calc
      1 / (barL * Real.sqrt (k + 1 : ℝ)) =
          (12 * Real.sqrt 5 / 7) * ((7 / (12 * barL)) * (1 / Real.sqrt (5 * (k + 1 : ℝ)))) := by
        rw [hsqrt5]
        field_simp [hbarL.ne', show 0 < Real.sqrt 5 by positivity,
          show 0 < Real.sqrt (k + 1 : ℝ) by positivity]
      _ ≤ (12 * Real.sqrt 5 / 7) * ((7 / (12 * barL)) * Real.sqrt (5 / (2 * (k : ℝ) + 5))) := by
        gcongr
    exact h1.trans (mul_le_mul_of_nonneg_left (vrafAlpha_lower_bound hbarL k) (by positivity))

private theorem isTheta_sqrt_add_one_sqrt :
    (fun k : ℕ ↦ 1 / Real.sqrt (k + 1 : ℝ)) =Θ[atTop] fun k : ℕ ↦ 1 / Real.sqrt k := by
  refine isTheta_of_div_tendsto_nhds_ne_zero (c := 1) ?_ one_ne_zero
  have htend : Tendsto (fun k : ℕ ↦ Real.sqrt (1 + 1 / (k : ℝ))) atTop (𝓝 1) := by
    rw [← Real.sqrt_one]
    refine (Real.continuous_sqrt.tendsto 1).comp ?_
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : Real.sqrt (1 + 1 / (k : ℝ)) = Real.sqrt (k + 1 : ℝ) / Real.sqrt k := by
    rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp
  rw [h1]
  field_simp [show 0 < Real.sqrt k by positivity, show 0 < Real.sqrt (k + 1 : ℝ) by positivity]

/-- Asymptotic order $\alpha_k = \Theta(1 / (\bar{L} \sqrt{k}))$. -/
theorem isTheta_vrafAlpha {barL : ℝ} (hbarL : 0 < barL) :
    vrafAlpha barL =Θ[atTop] fun k : ℕ ↦ 1 / (barL * Real.sqrt k) := by
  refine (isTheta_vrafAlpha_add_one hbarL).trans ?_
  have h1 : (fun k : ℕ ↦ 1 / (barL * Real.sqrt (k + 1 : ℝ))) =
      fun k : ℕ ↦ barL⁻¹ * (1 / Real.sqrt (k + 1 : ℝ)) := by ext k; ring
  have h2 : (fun k : ℕ ↦ 1 / (barL * Real.sqrt k)) =
      fun k : ℕ ↦ barL⁻¹ * (1 / Real.sqrt k) := by ext k; ring
  rw [h1, h2, isTheta_const_mul_left (inv_ne_zero hbarL.ne'),
    isTheta_const_mul_right (inv_ne_zero hbarL.ne')]
  exact isTheta_sqrt_add_one_sqrt

/-- Asymptotic order $\bar{L} \alpha_k = \Theta(k^{-1/2})$ for the VRAF schedule. -/
theorem isTheta_mul_vrafAlpha_rpow {barL : ℝ} (hbarL : 0 < barL) :
    (fun k : ℕ ↦ barL * vrafAlpha barL k) =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h1 : (fun k : ℕ ↦ barL * vrafAlpha barL k) =Θ[atTop] fun k : ℕ ↦ 1 / Real.sqrt k := by
    have hmul := ((isTheta_vrafAlpha hbarL).const_mul_left hbarL.ne').const_mul_right hbarL.ne'
    have hdiv : (fun k : ℕ ↦ barL * (1 / (barL * Real.sqrt k))) =
        fun k : ℕ ↦ 1 / Real.sqrt k := by ext k; field_simp [hbarL.ne']
    simpa only [hdiv] using hmul
  refine h1.trans (IsTheta.of_norm_eventuallyEq_norm ?_)
  refine Eventually.of_forall fun k => ?_
  dsimp only; congr 1; rw [Real.rpow_neg (Nat.cast_nonneg k), ← Real.sqrt_eq_rpow, one_div]

/-- Asymptotic order $\beta_k = \Theta(1 / k)$. -/
theorem isTheta_vrafBeta : vrafBeta =Θ[atTop] fun k : ℕ ↦ 1 / (k : ℝ) := by
  refine isTheta_of_div_tendsto_nhds_ne_zero (c := 1 / 3) ?_ (by norm_num)
  have hlim : Tendsto (fun k : ℕ ↦ (1 + 3 / (k : ℝ)) / 3) atTop (𝓝 (1 / 3)) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (3 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).div_const 3
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [vrafBeta_def]; change (1 + 3 / (k : ℝ)) / 3 = (1 / (k : ℝ)) / (3 / ((k : ℝ) + 3)); field_simp

/-- Asymptotic order $\beta_k = \Theta(k^{-1})$. -/
theorem isTheta_vrafBeta_inv : vrafBeta =Θ[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹ := by
  simpa only [one_div] using isTheta_vrafBeta

/-- Exact algebraic relation between `Real.Wallis.W (k + 3)` and the VRAF tail product. -/
theorem wallis_add_three_eq (k : ℕ) :
    Real.Wallis.W (k + 3) =
      (128 / 75 : ℝ) * ((2 * (k : ℝ) + 6) / (2 * (k : ℝ) + 7)) *
        ∏ j ∈ Finset.range k, (1 - 1 / (2 * (j : ℝ) + 7) ^ 2) := by
  induction k with
  | zero =>
    simp only [Real.Wallis.W, Finset.prod_range_succ, Finset.prod_range_zero,
      Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, Nat.cast_ofNat]
    norm_num
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Real.Wallis.W_succ, ih, Finset.prod_range_succ]
    push_cast
    field_simp [show 2 * (k : ℝ) + 6 ≠ 0 by positivity, show 2 * (k : ℝ) + 7 ≠ 0 by positivity,
      show 2 * (k : ℝ) + 9 ≠ 0 by positivity]
    ring

/-- Convergence of the tail Wallis product $\prod_{j=0}^{k-1} (1 - 1 / (2j+7)^2)$ to
$75 \pi / 256$. -/
theorem tendsto_prod_one_sub_sq_wallis :
    Tendsto (fun k ↦ ∏ j ∈ Finset.range k, (1 - 1 / (2 * (j : ℝ) + 7) ^ 2))
      atTop (𝓝 (75 * π / 256)) := by
  have hW : Tendsto (fun k : ℕ ↦ Real.Wallis.W (k + 3)) atTop (𝓝 (π / 2)) :=
    Real.Wallis.tendsto_W_nhds_pi_div_two.comp (tendsto_add_atTop_nat 3)
  have hratio : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + 7) / (2 * (k : ℝ) + 6)) atTop (𝓝 1) := by
    have heq : ∀ k : ℕ,
        (2 * (k : ℝ) + 7) / (2 * (k : ℝ) + 6) = 1 + 1 / (2 * (k : ℝ) + 6) := fun k => by
      field_simp [show 2 * (k : ℝ) + 6 ≠ 0 by positivity]; ring
    simp_rw [heq]
    have h0 : Tendsto (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 6)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add h0
  have hprod : ∀ k : ℕ, ∏ j ∈ Finset.range k, (1 - 1 / (2 * (j : ℝ) + 7) ^ 2) =
      (75 / 128 : ℝ) * ((2 * (k : ℝ) + 7) / (2 * (k : ℝ) + 6)) *
        Real.Wallis.W (k + 3) := fun k => by
    rw [wallis_add_three_eq]
    field_simp [show 2 * (k : ℝ) + 6 ≠ 0 by positivity, show 2 * (k : ℝ) + 7 ≠ 0 by positivity]
  simp_rw [hprod]
  have hlim := ((tendsto_const_nhds (x := (75 / 128 : ℝ))).mul hratio).mul hW
  have htarget : (75 / 128 : ℝ) * 1 * (π / 2) = 75 * π / 256 := by ring
  rwa [htarget] at hlim

/-- Finite-horizon lower bound $75 \pi / 256 \le \prod_{j=0}^{k-1} (1 - 1 / (2j+7)^2)$. -/
theorem wallis_tail_prod_ge (k : ℕ) :
    75 * π / 256 ≤ ∏ j ∈ Finset.range k, (1 - 1 / (2 * (j : ℝ) + 7) ^ 2) := by
  have hle := Real.Wallis.le_W (k + 3)
  rw [wallis_add_three_eq] at hle
  have hr : (2 * (k : ℝ) + 6) / (2 * (k : ℝ) + 7) ≤ (2 * ((k + 3 : ℕ) : ℝ) + 1) /
      (2 * ((k + 3 : ℕ) : ℝ) + 2) := by
    push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h1 := (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ π / 2)).trans hle
  have h2 : (128 / 75 : ℝ) * ((2 * (k : ℝ) + 6) / (2 * (k : ℝ) + 7)) *
      ∏ j ∈ Finset.range k, (1 - 1 / (2 * (j : ℝ) + 7) ^ 2) =
        ((2 * (k : ℝ) + 6) / (2 * (k : ℝ) + 7)) *
          ((128 / 75 : ℝ) * ∏ j ∈ Finset.range k, (1 - 1 / (2 * (j : ℝ) + 7) ^ 2)) := by ring
  rw [h2] at h1
  linarith [le_of_mul_le_mul_left h1 (by positivity : 0 < (2 * (k : ℝ) + 6) / (2 * (k : ℝ) + 7))]

private lemma vrafScale_sq_div_add_three_eq {barL : ℝ} (hbarL : 0 < barL) (k : ℕ) :
    barL ^ 2 * vrafScale barL k ^ 2 / (k + 3 : ℝ) =
      (49 / 432 : ℝ) * ∏ j ∈ Finset.range k, (1 - 1 / (2 * (j : ℝ) + 7) ^ 2) := by
  induction k with
  | zero => rw [vrafScale_zero, Finset.prod_range_zero, mul_one]; field_simp [hbarL.ne']; norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, vrafScale_succ, mul_pow]; push_cast
    field_simp [show (k : ℝ) + 3 ≠ 0 by positivity, show (k : ℝ) + 4 ≠ 0 by positivity,
      show 2 * (k : ℝ) + 7 ≠ 0 by positivity]
    ring

/-- Wallis lower bound $T_k^2 \ge \frac{1225 \pi}{36864 \bar{L}^2} (k + 3)$. -/
theorem vrafScale_sq_ge_pi {barL : ℝ} (hbarL : 0 < barL) (k : ℕ) :
    1225 * π / (36864 * barL ^ 2) * (k + 3 : ℝ) ≤ vrafScale barL k ^ 2 := by
  have hmul : (49 / 432 : ℝ) * (75 * π / 256) ≤ barL ^ 2 * vrafScale barL k ^ 2 / (k + 3 : ℝ) := by
    rw [vrafScale_sq_div_add_three_eq hbarL k]
    exact mul_le_mul_of_nonneg_left (wallis_tail_prod_ge k) (by positivity)
  rw [le_div_iff₀ (by positivity)] at hmul
  rw [← mul_le_mul_iff_right₀ (show 0 < barL ^ 2 by positivity)]
  have hstep : 1225 * π / (36864 * barL ^ 2) * (k + 3 : ℝ) * barL ^ 2 =
      (49 / 432 : ℝ) * (75 * π / 256) * (k + 3 : ℝ) := by field_simp [hbarL.ne']; ring
  linarith

/-- Rational lower bound $T_k^2 > \frac{18}{175 \bar{L}^2} (k + 3)$. -/
theorem vrafScale_sq_gt {barL : ℝ} (hbarL : 0 < barL) (k : ℕ) :
    18 / (175 * barL ^ 2) * (k + 3 : ℝ) < vrafScale barL k ^ 2 := by
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hmul := mul_lt_mul_of_pos_right (show (18 : ℝ) / 175 < 1225 * π / 36864 by linarith)
    (show 0 < (k + 3 : ℝ) / barL ^ 2 by positivity)
  have hstrict : 18 / (175 * barL ^ 2) * (k + 3 : ℝ) <
      1225 * π / (36864 * barL ^ 2) * (k + 3 : ℝ) := by convert hmul using 1 <;> ring
  exact hstrict.trans_le (vrafScale_sq_ge_pi hbarL k)

/-- Inverse scale upper bound $(\beta_k / \alpha_k)^2 \le \frac{175 \bar{L}^2}{18(k + 3)}$. -/
theorem vrafBeta_div_vrafAlpha_sq_le {barL : ℝ} (hbarL : 0 < barL) (k : ℕ) :
    (vrafBeta k / vrafAlpha barL k) ^ 2 ≤ 175 * barL ^ 2 / (18 * (k + 3 : ℝ)) := by
  have hinv := (inv_lt_inv₀ (pow_pos (vrafScale_pos hbarL k) 2)
    (by positivity : 0 < 18 / (175 * barL ^ 2) * (k + 3 : ℝ))).mpr (vrafScale_sq_gt hbarL k)
  have hlhs : (vrafScale barL k ^ 2)⁻¹ = (vrafBeta k / vrafAlpha barL k) ^ 2 := by
    rw [vrafScale_def, div_pow, inv_div, ← div_pow]
  have hrhs : (18 / (175 * barL ^ 2) * (k + 3 : ℝ))⁻¹ = 175 * barL ^ 2 / (18 * (k + 3 : ℝ)) := by
    field_simp [hbarL.ne', show (k + 3 : ℝ) ≠ 0 by positivity]
  rw [hlhs, hrhs] at hinv; exact hinv.le

/-- Lower bound $\alpha_j^2 \ge \frac{225 \pi}{768 (j + 3)}$ at $\bar{L} = 1$. -/
theorem vrafAlpha_one_sq_ge_pi (j : ℕ) :
    225 * π / (768 * (j + 3 : ℝ)) ≤ vrafAlpha 1 j ^ 2 := by
  have hα : vrafAlpha 1 j ^ 2 = vrafBeta j ^ 2 * vrafScale 1 j ^ 2 := by
    rw [vrafScale_def, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 (vrafBeta_ne_zero j))]
  rw [hα, vrafBeta_def]
  have hmul := mul_le_mul_of_nonneg_left (vrafScale_sq_ge_pi zero_lt_one j)
    (by positivity : 0 ≤ (3 / ((j : ℝ) + 3)) ^ 2)
  refine le_trans ?_ hmul
  have hpi : 0 < π := Real.pi_pos
  rw [show 225 * π / (768 * ((j : ℝ) + 3)) = (1200 / 4096) * (π / ((j : ℝ) + 3)) by
      field_simp [show (j : ℝ) + 3 ≠ 0 by positivity]; ring,
    show (3 / ((j : ℝ) + 3)) ^ 2 * (1225 * π / (36864 * (1 : ℝ) ^ 2) * ((j : ℝ) + 3)) =
      (1225 / 4096) * (π / ((j : ℝ) + 3)) by
      field_simp [show (j : ℝ) + 3 ≠ 0 by positivity]; ring]
  gcongr; norm_num

/-! ### 3. Hilbert-Space Quadratic Form and SOS Identities -/

private lemma norm_linComb4_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c d : ℝ) (u s g x : H) :
    ‖a • u + b • s + c • g + d • x‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖s‖ ^ 2 + c ^ 2 * ‖g‖ ^ 2 + d ^ 2 * ‖x‖ ^ 2 +
        2 * a * b * ⟪u, s⟫_ℝ + 2 * a * c * ⟪u, g⟫_ℝ + 2 * a * d * ⟪u, x⟫_ℝ +
        2 * b * c * ⟪s, g⟫_ℝ + 2 * b * d * ⟪s, x⟫_ℝ + 2 * c * d * ⟪g, x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_self_eq_norm_sq]
  rw [real_inner_comm s u, real_inner_comm g u, real_inner_comm x u, real_inner_comm g s,
    real_inner_comm x s, real_inner_comm x g]; ring

/-- Quadratic form $\widehat{Q}_t(u, s, g, d)$ arising in the one-step Lyapunov analysis of VRAF. -/
noncomputable def vrafQHat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t : ℝ) (u s g d : H) : ℝ :=
  let q := (2 * t - 1) / (2 * t)
  let ρ := 1 - 2 / (5 * t)
  (1 / 2 : ℝ) * ‖(1 - 3 / t) • s + (q - 1) • u + g‖ ^ 2 +
    ((1 - 8 / (5 * t)) ^ 2 / (2 * ρ) - 1 + 8 / (5 * t) + 29 * q ^ 2 / (20 * t)) * ‖s‖ ^ 2 -
    (1 - 8 / (5 * t)) * ⟪g, s⟫_ℝ +
    (1 / (20 * t)) * ‖d - u + g + (7 * (t - 2) / (2 * t)) • s‖ ^ 2 -
    (29 / 20 : ℝ) * q ^ 2 * ‖g‖ ^ 2 + ((q ^ 2 - ρ) / 2) * ‖u‖ ^ 2

/-- Definitional unfolding of `vrafQHat`. -/
theorem vrafQHat_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t : ℝ) (u s g d : H) :
    vrafQHat t u s g d =
      let q := (2 * t - 1) / (2 * t)
      let ρ := 1 - 2 / (5 * t)
      (1 / 2 : ℝ) * ‖(1 - 3 / t) • s + (q - 1) • u + g‖ ^ 2 +
        ((1 - 8 / (5 * t)) ^ 2 / (2 * ρ) - 1 + 8 / (5 * t) + 29 * q ^ 2 / (20 * t)) * ‖s‖ ^ 2 -
        (1 - 8 / (5 * t)) * ⟪g, s⟫_ℝ +
        (1 / (20 * t)) * ‖d - u + g + (7 * (t - 2) / (2 * t)) • s‖ ^ 2 -
        (29 / 20 : ℝ) * q ^ 2 * ‖g‖ ^ 2 + ((q ^ 2 - ρ) / 2) * ‖u‖ ^ 2 := rfl

/-- Exact sum-of-squares factorization of
$\frac{2}{5} \cdot \frac{2}{5t} \|d\|^2 - \frac{3}{10t} \langle u, d \rangle - \widehat{Q}_t$. -/
theorem vrafQHat_sos_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t : ℝ} (ht : 4 ≤ t) (u s g d : H) :
    (2 / 5 : ℝ) * (2 / (5 * t)) * ‖d‖ ^ 2 - (3 / (10 * t)) * ⟪u, d⟫_ℝ - vrafQHat t u s g d =
      (11 / (100 * t)) *
          ‖d - (10 / 11 : ℝ) • u - (5 / 11 : ℝ) • g - (35 * (t - 2) / (22 * t)) • s‖ ^ 2 +
        ((7 * t - 11) / (44 * t ^ 2)) *
          ‖u + ((117 * t - 344) / (70 * t - 110)) • s + ((112 * t) / (70 * t - 110)) • g‖ ^ 2 +
        ((2660 * t ^ 3 - 9584 * t ^ 2 + 7715 * t - 1595) / (400 * t ^ 2 * (7 * t - 11))) *
          ‖g + (56 * (t ^ 2 + 53 * t - 40) /
            (2660 * t ^ 3 - 9584 * t ^ 2 + 7715 * t - 1595)) • s‖ ^ 2 +
        ((15580 * (t - 4) ^ 6 + 2129188 * (t - 4) ^ 5 + 26216605 * (t - 4) ^ 4 +
            125305406 * (t - 4) ^ 3 + 267420385 * (t - 4) ^ 2 +
            214441225 * (t - 4) + 2604726) /
          (80 * t ^ 3 * (5 * t - 2) *
            (2660 * t ^ 3 - 9584 * t ^ 2 + 7715 * t - 1595))) * ‖s‖ ^ 2 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m ≥ (0 : ℝ), t = m + 4 := ⟨t - 4, sub_nonneg.mpr ht, by ring⟩
  rw [vrafQHat_def]
  dsimp only
  have hρ : 1 - 2 / (5 * (m + 4)) = (5 * m + 18) / (5 * (m + 4)) := by
    have : (5 * (m + 4) : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [hρ]
  rw [show (1 - 3 / (m + 4)) • s + ((2 * (m + 4) - 1) / (2 * (m + 4)) - 1) • u + g =
      ((2 * (m + 4) - 1) / (2 * (m + 4)) - 1) • u + (1 - 3 / (m + 4)) • s +
        (1 : ℝ) • g + (0 : ℝ) • d by module,
    show d - u + g + (7 * (m + 4 - 2) / (2 * (m + 4))) • s =
      (-1 : ℝ) • u + (7 * (m + 4 - 2) / (2 * (m + 4))) • s + (1 : ℝ) • g + (1 : ℝ) • d by module,
    show d - (10 / 11 : ℝ) • u - (5 / 11 : ℝ) • g - (35 * (m + 4 - 2) / (22 * (m + 4))) • s =
      (-10 / 11 : ℝ) • u + (-(35 * (m + 4 - 2) / (22 * (m + 4)))) • s +
        (-5 / 11 : ℝ) • g + (1 : ℝ) • d by module,
    show u + ((117 * (m + 4) - 344) / (70 * (m + 4) - 110)) • s +
      ((112 * (m + 4)) / (70 * (m + 4) - 110)) • g =
      (1 : ℝ) • u + ((117 * (m + 4) - 344) / (70 * (m + 4) - 110)) • s +
        ((112 * (m + 4)) / (70 * (m + 4) - 110)) • g + (0 : ℝ) • d by module,
    show g + (56 * ((m + 4) ^ 2 + 53 * (m + 4) - 40) /
      (2660 * (m + 4) ^ 3 - 9584 * (m + 4) ^ 2 + 7715 * (m + 4) - 1595)) • s =
      (0 : ℝ) • u + (56 * ((m + 4) ^ 2 + 53 * (m + 4) - 40) /
        (2660 * (m + 4) ^ 3 - 9584 * (m + 4) ^ 2 + 7715 * (m + 4) - 1595)) • s +
        (1 : ℝ) • g + (0 : ℝ) • d by module]
  rw [norm_linComb4_sq, norm_linComb4_sq, norm_linComb4_sq, norm_linComb4_sq, norm_linComb4_sq,
    real_inner_comm g s]
  rw [show 7 * (m + 4) - 11 = 7 * m + 17 by ring,
    show 70 * (m + 4) - 110 = 70 * m + 170 by ring,
    show 5 * (m + 4) - 2 = 5 * m + 18 by ring,
    show 2660 * (m + 4) ^ 3 - 9584 * (m + 4) ^ 2 + 7715 * (m + 4) - 1595 =
      2660 * m ^ 3 + 22336 * m ^ 2 + 58723 * m + 46161 by ring,
    show (m + 4 - 4 : ℝ) = m by ring]
  simp only [div_pow]; field_simp; ring

/-- Quadratic-form upper bound $\widehat{Q}_t(u, s, g, d) \le \frac{2}{5}(1 - \rho)\|d\|^2 -
\frac{3}{10t}\langle u, d \rangle$ for $t \ge 4$. -/
theorem vrafQHat_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t : ℝ} (ht : 4 ≤ t) (u s g d : H) :
    vrafQHat t u s g d ≤ (2 / 5 : ℝ) * (2 / (5 * t)) * ‖d‖ ^ 2 - (3 / (10 * t)) * ⟪u, d⟫_ℝ := by
  have hm : 0 ≤ t - 4 := sub_nonneg.mpr ht
  have ht_pos : 0 < t := by linarith
  have h1 : 0 ≤ 7 * t - 11 := by linarith
  have h2 : 0 ≤ 5 * t - 2 := by linarith
  have hcubic : 0 < 2660 * t ^ 3 - 9584 * t ^ 2 + 7715 * t - 1595 := by
    rw [show 2660 * t ^ 3 - 9584 * t ^ 2 + 7715 * t - 1595 =
      2660 * (t - 4) ^ 3 + 22336 * (t - 4) ^ 2 + 58723 * (t - 4) + 46161 by ring]
    positivity
  have hnonneg : 0 ≤ (2 / 5 : ℝ) * (2 / (5 * t)) * ‖d‖ ^ 2 - (3 / (10 * t)) * ⟪u, d⟫_ℝ -
      vrafQHat t u s g d := by rw [vrafQHat_sos_identity ht u s g d]; positivity
  linarith

/-- Young inequality $\|a + b\|^2 \le \frac{29}{20}\|a\|^2 + \frac{29}{9}\|b\|^2$. -/
theorem norm_add_sq_le_twentyNine_twenty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    ‖a + b‖ ^ 2 ≤ (29 / 20 : ℝ) * ‖a‖ ^ 2 + (29 / 9 : ℝ) * ‖b‖ ^ 2 := by
  have hsq : 0 ≤ (1 / 180 : ℝ) * ‖(9 : ℝ) • a - (20 : ℝ) • b‖ ^ 2 := by positivity
  rw [show (9 : ℝ) • a - (20 : ℝ) • b = (9 : ℝ) • a + (-20 : ℝ) • b + (0 : ℝ) • a + (0 : ℝ) • a
    by module, norm_linComb4_sq] at hsq
  rw [show a + b = (1 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • a + (0 : ℝ) • a by module,
    norm_linComb4_sq]
  linarith

/-- Young inequality $\|a + b\|^2 \le \frac{13}{10}\|a\|^2 + \frac{13}{3}\|b\|^2$. -/
theorem norm_add_sq_le_thirteen_ten {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    ‖a + b‖ ^ 2 ≤ (13 / 10 : ℝ) * ‖a‖ ^ 2 + (13 / 3 : ℝ) * ‖b‖ ^ 2 := by
  have hsq : 0 ≤ (1 / 30 : ℝ) * ‖(3 : ℝ) • a - (10 : ℝ) • b‖ ^ 2 := by positivity
  rw [show (3 : ℝ) • a - (10 : ℝ) • b = (3 : ℝ) • a + (-10 : ℝ) • b + (0 : ℝ) • a + (0 : ℝ) • a
    by module, norm_linComb4_sq] at hsq
  rw [show a + b = (1 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • a + (0 : ℝ) • a by module,
    norm_linComb4_sq]
  linarith

/-- Exact sum-of-squares factorization for the initialization potential $V_1$. -/
theorem vraf_init_sos_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ℓ : ℝ) (g u d s : H) :
    (9 / 10 : ℝ) * ‖d‖ ^ 2 + (21 / 10 : ℝ) * ‖u‖ ^ 2 -
        (1 / 2 : ℝ) * ‖g - (1 / 6 : ℝ) • u‖ ^ 2 - (1 / 2 : ℝ) * ‖(5 / 6 : ℝ) • u - d‖ ^ 2 -
        (3185 / 10368 : ℝ) * (1 - ℓ) * ‖s‖ ^ 2 - (7 / 10 : ℝ) * ⟪s - u + g, d - s⟫_ℝ -
        ((49 * ℓ / 144) * ‖s‖ ^ 2 - ‖g‖ ^ 2) - (4 / 5 : ℝ) * ⟪u, d⟫_ℝ =
      (1 / 2 : ℝ) * ‖g + (1 / 6 : ℝ) • u - (7 / 10 : ℝ) • d + (7 / 10 : ℝ) • s‖ ^ 2 +
        (69 / 40 : ℝ) * ‖u + (17 / 69 : ℝ) • d - (49 / 207 : ℝ) • s‖ ^ 2 +
        (347 / 6900 : ℝ) * ‖d - (91 / 1041 : ℝ) • s‖ ^ 2 +
        (4417 / 249840 : ℝ) * ‖s‖ ^ 2 + (1 - ℓ) * (343 / 10368 : ℝ) * ‖s‖ ^ 2 := by
  rw [show g - (1 / 6 : ℝ) • u = (1 : ℝ) • g + (-1 / 6 : ℝ) • u + (0 : ℝ) • d + (0 : ℝ) • s
      by module,
    show (5 / 6 : ℝ) • u - d = (0 : ℝ) • g + (5 / 6 : ℝ) • u + (-1 : ℝ) • d + (0 : ℝ) • s
      by module,
    show g + (1 / 6 : ℝ) • u - (7 / 10 : ℝ) • d + (7 / 10 : ℝ) • s =
      (1 : ℝ) • g + (1 / 6 : ℝ) • u + (-7 / 10 : ℝ) • d + (7 / 10 : ℝ) • s by module,
    show u + (17 / 69 : ℝ) • d - (49 / 207 : ℝ) • s =
      (0 : ℝ) • g + (1 : ℝ) • u + (17 / 69 : ℝ) • d + (-49 / 207 : ℝ) • s by module,
    show d - (91 / 1041 : ℝ) • s = (0 : ℝ) • g + (0 : ℝ) • u + (1 : ℝ) • d + (-91 / 1041 : ℝ) • s
      by module,
    norm_linComb4_sq, norm_linComb4_sq, norm_linComb4_sq, norm_linComb4_sq, norm_linComb4_sq]
  simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm s g, real_inner_comm s u, real_inner_comm s d,
    real_inner_comm u g, real_inner_comm d g, real_inner_comm d u]
  ring

/-- Quadratic bound for the initialization step $V_1$ under monotonicity and Lipschitz bounds. -/
theorem vraf_init_quadratic_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℓ : ℝ} (hℓ : ℓ ≤ 1) {g u d s : H}
    (hmono : 0 ≤ ⟪s - u + g, d - s⟫_ℝ) (hlip : 0 ≤ (49 * ℓ / 144) * ‖s‖ ^ 2 - ‖g‖ ^ 2) :
    (1 / 2 : ℝ) * ‖g - (1 / 6 : ℝ) • u‖ ^ 2 + (1 / 2 : ℝ) * ‖(5 / 6 : ℝ) • u - d‖ ^ 2 +
        (3185 / 10368 : ℝ) * (1 - ℓ) * ‖s‖ ^ 2 ≤
      (9 / 10 : ℝ) * ‖d‖ ^ 2 + (21 / 10 : ℝ) * ‖u‖ ^ 2 - (4 / 5 : ℝ) * ⟪u, d⟫_ℝ := by
  have h1ℓ : 0 ≤ 1 - ℓ := sub_nonneg.mpr hℓ
  have hsos : 0 ≤ (9 / 10 : ℝ) * ‖d‖ ^ 2 + (21 / 10 : ℝ) * ‖u‖ ^ 2 -
      (1 / 2 : ℝ) * ‖g - (1 / 6 : ℝ) • u‖ ^ 2 - (1 / 2 : ℝ) * ‖(5 / 6 : ℝ) • u - d‖ ^ 2 -
      (3185 / 10368 : ℝ) * (1 - ℓ) * ‖s‖ ^ 2 - (7 / 10 : ℝ) * ⟪s - u + g, d - s⟫_ℝ -
      ((49 * ℓ / 144) * ‖s‖ ^ 2 - ‖g‖ ^ 2) - (4 / 5 : ℝ) * ⟪u, d⟫_ℝ := by
    rw [vraf_init_sos_identity]; positivity
  linarith

/-! ### 4. Deterministic Tightness of VRAF -/

/-- Deterministic anchored forward iteration
$z_{k+1} = z_k - \alpha_k F(z_k) + \beta_k (z_0 - z_k)$. -/
def anchoredForwardIter {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (α β : ℕ → ℝ) (z₀ : H) : ℕ → H
  | 0 => z₀
  | k + 1 => anchoredForwardIter F α β z₀ k - α k • F (anchoredForwardIter F α β z₀ k) +
      β k • (z₀ - anchoredForwardIter F α β z₀ k)

/-- Stepwise definitional equation for `anchoredForwardIter`. -/
theorem anchoredForwardIter_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (α β : ℕ → ℝ) (z₀ : H) : ∀ k : ℕ, anchoredForwardIter F α β z₀ k =
      match k with
      | 0 => z₀
      | m + 1 => anchoredForwardIter F α β z₀ m - α m • F (anchoredForwardIter F α β z₀ m) +
          β m • (z₀ - anchoredForwardIter F α β z₀ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial iterate `anchoredForwardIter F α β z₀ 0 = z₀`. -/
@[simp, grind =]
theorem anchoredForwardIter_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (α β : ℕ → ℝ) (z₀ : H) : anchoredForwardIter F α β z₀ 0 = z₀ := rfl

/-- Recurrence step for `anchoredForwardIter`. -/
@[simp, grind =]
theorem anchoredForwardIter_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (α β : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    anchoredForwardIter F α β z₀ (k + 1) =
      anchoredForwardIter F α β z₀ k - α k • F (anchoredForwardIter F α β z₀ k) +
        β k • (z₀ - anchoredForwardIter F α β z₀ k) := rfl

private theorem linear_iter_succ (L D : ℝ) (α β : ℕ → ℝ) (k : ℕ) :
    anchoredForwardIter (fun z : ℝ ↦ L * z) α β D (k + 1) =
      (1 - L * α k - β k) * anchoredForwardIter (fun z : ℝ ↦ L * z) α β D k + D * β k := by
  rw [anchoredForwardIter_succ, smul_eq_mul, smul_eq_mul]; ring

private theorem sum_range_one_div_add_atTop (K₀ : ℕ) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range n, (1 / ((K₀ + j : ℝ) + 1))) atTop atTop := by
  have hsplit : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / ((K₀ + j : ℝ) + 1)) =
      (∑ i ∈ Finset.range (K₀ + n), (1 / (i + 1 : ℝ))) +
        (-(∑ i ∈ Finset.range K₀, (1 / (i + 1 : ℝ)))) := fun n => by
    rw [← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, Finset.sum_range_add]
    congr 1; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp_rw [hsplit]
  exact tendsto_atTop_add_const_right _ _ (Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
    ((tendsto_add_atTop_nat K₀).congr fun n => add_comm n K₀))

private lemma tendsto_zero_of_isBigO {f g : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k)
    (hg_nonneg : ∀ k, 0 ≤ g k) (hg0 : Tendsto g atTop (𝓝 0)) (hfg : f =O[atTop] g) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, _, hO⟩ := hfg.exists_pos
  obtain ⟨K, hK⟩ := eventually_atTop.mp (isBigOWith_iff.mp hO)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hg0.const_mul C) (Eventually.of_forall fun k => (hf_pos k).le) ?_
  filter_upwards [eventually_ge_atTop K] with k hk
  have hbd := hK k hk
  rwa [Real.norm_of_nonneg (hf_pos k).le, Real.norm_of_nonneg (hg_nonneg k)] at hbd

/-- Equivalence between `k ^ (-1/2)` and `1 / Real.sqrt k` under `Asymptotics.IsTheta`. -/
theorem isTheta_rpow_neg_half_iff_one_div_sqrt (f : ℕ → ℝ) :
    f =Θ[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ))) ↔
      f =Θ[atTop] (fun k : ℕ ↦ 1 / Real.sqrt k) := by
  refine IsTheta.isTheta_congr_right (IsTheta.of_norm_eventuallyEq_norm ?_)
  refine Eventually.of_forall fun k => ?_
  dsimp only; congr 1; rw [Real.rpow_neg (Nat.cast_nonneg k), ← Real.sqrt_eq_rpow, one_div]

/-- Explicit constant-and-threshold lower bound for deterministic tightness of the anchored forward
iteration on the 1D operator `z ↦ L * z`. -/
theorem anchoredForwardIter_tightness_explicit
    {L D : ℝ} (hL : 0 < L) (hD : 0 < D) {α β : ℕ → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hβ_pos : ∀ k, 0 < β k)
    (hα : (fun k : ℕ ↦ L * α k) =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ)))
    (hβ : β =Θ[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹) :
    ∃ c > 0, ∃ K : ℕ, ∀ k ≥ K,
      c * (L ^ 2 * D ^ 2 / (k + 1 : ℝ)) ≤
        ‖(fun z : ℝ ↦ L * z) (anchoredForwardIter (fun z : ℝ ↦ L * z) α β D k)‖ ^ 2 := by
  let z : ℕ → ℝ := anchoredForwardIter (fun z : ℝ ↦ L * z) α β D
  have hz_succ : ∀ k, z (k + 1) = (1 - L * α k - β k) * z k + D * β k := linear_iter_succ L D α β
  obtain ⟨C₁, hC₁, hαO⟩ := hα.1.exists_pos
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (isBigOWith_iff.mp hαO)
  obtain ⟨C₃, hC₃, hβO_lo⟩ := hβ.2.exists_pos
  obtain ⟨K₂l, hK₂l⟩ := eventually_atTop.mp (isBigOWith_iff.mp hβO_lo)
  set a : ℝ := C₁ * Real.sqrt 2; set b : ℝ := 1 / C₃
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hsum_lim : Tendsto (fun k : ℕ ↦ L * α k + β k) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa using
      (tendsto_zero_of_isBigO (fun k => mul_pos hL (hα_pos k))
        (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _) hrpow hα.1).add
        (tendsto_zero_of_isBigO hβ_pos (fun k => inv_nonneg.mpr (Nat.cast_nonneg k)) hinv hβ.1)
  obtain ⟨K_sum, hK_sum⟩ := eventually_atTop.mp (hsum_lim.eventually (Iic_mem_nhds one_pos))
  let K₀ : ℕ := max (max K₁ (max K₂l K_sum)) 1
  have hcoeff : ∀ k ≥ K₀, 0 ≤ 1 - L * α k - β k := fun k hk => by
    have hs : L * α k + β k ≤ 1 := hK_sum k (by omega); linarith
  have hα_bd : ∀ k ≥ K₀, L * α k ≤ a / Real.sqrt (k + 1 : ℝ) := fun k hk => by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hbd := hK₁ k (by omega)
    rw [Real.norm_of_nonneg (mul_pos hL (hα_pos k)).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
      Real.rpow_neg (Nat.cast_nonneg k), ← Real.sqrt_eq_rpow] at hbd
    refine hbd.trans ?_
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : Real.sqrt (k + 1 : ℝ) ≤ Real.sqrt 2 * Real.sqrt k := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    nlinarith [hC₁]
  have hβ_bd : ∀ k ≥ K₀, b / (k + 1 : ℝ) ≤ β k := fun k hk => by
    have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbd := hK₂l k (by omega)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)),
      Real.norm_of_nonneg (hβ_pos k).le] at hbd
    refine (div_le_div_of_nonneg_left hb_pos.le hk_r (by linarith)).trans ?_
    change (1 / C₃) / (k : ℝ) ≤ β k
    rw [div_div, div_le_iff₀ (mul_pos hC₃ hk_r)]
    have hbd' := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ (k : ℝ))
    rw [mul_inv_cancel₀ hk_r.ne'] at hbd'; linarith
  have hex_pos : ∃ K ≥ K₀, 0 < z K := by
    by_contra! hnonpos
    have hstep : ∀ n : ℕ,
        z K₀ + D * b * ∑ j ∈ Finset.range n, (1 / ((K₀ + j : ℝ) + 1)) ≤ z (K₀ + n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← add_assoc, hz_succ, Finset.sum_range_succ, mul_add, ← add_assoc]
        have hk : K₀ ≤ K₀ + n := Nat.le_add_right K₀ n
        have hz_le : z (K₀ + n) ≤ 0 := hnonpos (K₀ + n) hk
        have hpos_sum : 0 ≤ L * α (K₀ + n) + β (K₀ + n) :=
          add_nonneg (mul_pos hL (hα_pos _)).le (hβ_pos _).le
        have hinc : D * β (K₀ + n) ≤ (1 - L * α (K₀ + n) - β (K₀ + n)) * z (K₀ + n) +
            D * β (K₀ + n) - z (K₀ + n) := by nlinarith
        have hβ_n : D * b * (1 / ((K₀ + n : ℝ) + 1)) ≤ D * β (K₀ + n) := by
          rw [mul_assoc, mul_one_div]
          exact mul_le_mul_of_nonneg_left (by simpa [Nat.cast_add] using hβ_bd (K₀ + n) hk) hD.le
        linarith
    have hdiv := tendsto_atTop_add_const_left _ (z K₀)
      ((sum_range_one_div_add_atTop K₀).const_mul_atTop (mul_pos hD hb_pos))
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hdiv.eventually (Ioi_mem_atTop 0))
    linarith [(hn n le_rfl).trans_le (hstep n), hnonpos (K₀ + n) (Nat.le_add_right K₀ n)]
  obtain ⟨K, hKK₀, hzK_pos⟩ := hex_pos
  set c : ℝ := min (1 / 2) (min (z K * Real.sqrt (K + 1 : ℝ) / D) (b / (4 * a)))
  have hc_pos : 0 < c := by positivity
  have hc_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_K : c * D / Real.sqrt (K + 1 : ℝ) ≤ z K := (div_le_iff₀ (by positivity)).mpr
    ((le_div_iff₀ hD).mp ((min_le_right _ _).trans (min_le_left _ _)))
  have hca : a * c < b / 2 := by
    have h1 : c ≤ b / (4 * a) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : a * c ≤ b / 4 := (mul_le_mul_of_nonneg_left h1 ha_pos.le).trans_eq (by field_simp)
    linarith
  have hz_lower : ∀ k ≥ K, c * D / Real.sqrt (k + 1 : ℝ) ≤ z k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact hc_K
    | succ k hk ih =>
      have hk₀ : K₀ ≤ k := hKK₀.trans hk
      have hrec : (1 - L * α k - β k) * (c * D / Real.sqrt (k + 1 : ℝ)) + D * β k ≤ z (k + 1) := by
        rw [hz_succ]; exact add_le_add_left (mul_le_mul_of_nonneg_left ih (hcoeff k hk₀)) _
      refine le_trans ?_ hrec
      set w : ℝ := c * D / Real.sqrt (k + 1 : ℝ)
      set w' : ℝ := c * D / Real.sqrt ((k + 1 : ℕ) + 1 : ℝ)
      have hw_pos : 0 < w := by positivity
      have hk1_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by
        linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      have hw_le_half : w ≤ D / 2 := by
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (k + 1 : ℝ) :=
          Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hk1_ge)
        have hdiv : w ≤ c * D / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hsqrt1
        rw [div_one] at hdiv; nlinarith
      have hw_mono : w' ≤ w := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.sqrt_le_sqrt (by push_cast; linarith))
      have hβ_term : b * D / (2 * (k + 1 : ℝ)) ≤ β k * (D - w) := by
        have h1 := mul_le_mul (hβ_bd k hk₀) (by linarith : D / 2 ≤ D - w)
          (by positivity) (hβ_pos k).le
        have h2 : b / (k + 1 : ℝ) * (D / 2) = b * D / (2 * (k + 1 : ℝ)) := by field_simp
        linarith
      have hα_term : L * α k * w ≤ a * c * D / (k + 1 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right (hα_bd k hk₀) hw_pos.le
        refine h1.trans_eq ?_; rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity)]; ring
      have halg : (b / 2 - a * c) * D / (k + 1 : ℝ) =
          b * D / (2 * (k + 1 : ℝ)) - a * c * D / (k + 1 : ℝ) := by field_simp
      have hdiff_pos : 0 < (b / 2 - a * c) * D / (k + 1 : ℝ) := by positivity
      linarith
  refine ⟨c ^ 2, sq_pos_of_pos hc_pos, K, fun k hk => ?_⟩
  have hzk := hz_lower k hk
  have hw_nonneg : 0 ≤ c * D / Real.sqrt (k + 1 : ℝ) := by positivity
  have hsq : (c * D / Real.sqrt (k + 1 : ℝ)) ^ 2 ≤ z k ^ 2 := sq_le_sq' (by linarith) hzk
  rw [Real.norm_eq_abs, sq_abs, mul_pow]
  calc c ^ 2 * (L ^ 2 * D ^ 2 / (k + 1 : ℝ)) = L ^ 2 * (c * D / Real.sqrt (k + 1 : ℝ)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    _ ≤ L ^ 2 * z k ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Asymptotic lower bound `Ω(L^2 * D^2 / k)` for the anchored forward iteration on
`z ↦ L * z`. -/
theorem anchoredForwardIter_tightness_isBigO
    {L D : ℝ} (hL : 0 < L) (hD : 0 < D) {α β : ℕ → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hβ_pos : ∀ k, 0 < β k)
    (hα : (fun k : ℕ ↦ L * α k) =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ)))
    (hβ : β =Θ[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹) :
    (fun k : ℕ ↦ (L ^ 2 * D ^ 2) / (k : ℝ)) =O[atTop]
      fun k : ℕ ↦
        ‖(fun z : ℝ ↦ L * z) (anchoredForwardIter (fun z : ℝ ↦ L * z) α β D k)‖ ^ 2 := by
  obtain ⟨c, hc, K, hK⟩ := anchoredForwardIter_tightness_explicit hL hD hα_pos hβ_pos hα hβ
  refine IsBigO.of_bound (2 / c) (eventually_atTop.mpr ⟨max K 1, fun k hk => ?_⟩)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr ((le_max_right _ _).trans hk)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h1 : (L ^ 2 * D ^ 2) / (k : ℝ) ≤ 2 * (L ^ 2 * D ^ 2 / (k + 1 : ℝ)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hk_pos (by positivity)]
    have hle1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right K 1).trans hk
    nlinarith [show 0 ≤ L ^ 2 * D ^ 2 by positivity]
  have h2 : (2 / c) * (c * (L ^ 2 * D ^ 2 / (k + 1 : ℝ))) =
      2 * (L ^ 2 * D ^ 2 / (k + 1 : ℝ)) := by field_simp [hc.ne']
  exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left
    (hK k ((le_max_left _ _).trans hk)) (by positivity))

/-- Deterministic tightness for the 1D monotone `L`-Lipschitz operator `F(z) = L * z` and
`z₀ = D`: operator monotonicity, Lipschitz constant, unique zero at distance `D`, and
`Ω(L^2 * D^2 / k)` lower bound on `‖F(z_k)‖^2`. -/
theorem vraf_deterministic_tightness_lemma
    {L D : ℝ} (hL : 0 < L) (hD : 0 < D) {α β : ℕ → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hβ_pos : ∀ k, 0 < β k)
    (hα : (fun k : ℕ ↦ L * α k) =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ)))
    (hβ : β =Θ[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹) :
    let F : ℝ → ℝ := fun z ↦ L * z
    (∀ x y : ℝ, 0 ≤ ⟪F x - F y, x - y⟫_ℝ) ∧ Monotone F ∧ LipschitzWith ⟨L, hL.le⟩ F ∧
      (∀ z : ℝ, F z = 0 ↔ z = 0) ∧ ‖D - (0 : ℝ)‖ = D ∧
      (fun k : ℕ ↦ (L ^ 2 * D ^ 2) / (k : ℝ)) =O[atTop]
        (fun k : ℕ ↦ ‖F (anchoredForwardIter F α β D k)‖ ^ 2) := by
  refine ⟨?_, fun x y hxy => mul_le_mul_of_nonneg_left hxy hL.le, ?_,
    fun z => mul_eq_zero.trans (or_iff_right hL.ne'), by simp [abs_of_pos hD],
    anchoredForwardIter_tightness_isBigO hL hD hα_pos hβ_pos hα hβ⟩
  · intro x y
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    linarith [mul_nonneg hL.le (sq_nonneg (x - y))]
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hL]; rfl

/-- Explicit deterministic tightness bound instantiated on the VRAF schedule. -/
theorem vraf_deterministic_tightness_explicit {L D : ℝ} (hL : 0 < L) (hD : 0 < D) :
    ∃ c > 0, ∃ K : ℕ, ∀ k ≥ K,
      c * (L ^ 2 * D ^ 2 / (k + 1 : ℝ)) ≤
        ‖(fun z : ℝ ↦ L * z)
          (anchoredForwardIter (fun z : ℝ ↦ L * z) (vrafAlpha L) vrafBeta D k)‖ ^ 2 :=
  anchoredForwardIter_tightness_explicit hL hD (vrafAlpha_pos hL) vrafBeta_pos
    (isTheta_mul_vrafAlpha_rpow hL) isTheta_vrafBeta_inv

/-- Asymptotic deterministic tightness `Ω(L^2 * D^2 / k)` instantiated on the VRAF schedule. -/
theorem vraf_deterministic_tightness_isBigO {L D : ℝ} (hL : 0 < L) (hD : 0 < D) :
    (fun k : ℕ ↦ (L ^ 2 * D ^ 2) / (k : ℝ)) =O[atTop]
      fun k : ℕ ↦
        ‖(fun z : ℝ ↦ L * z)
          (anchoredForwardIter (fun z : ℝ ↦ L * z) (vrafAlpha L) vrafBeta D k)‖ ^ 2 :=
  anchoredForwardIter_tightness_isBigO hL hD (vrafAlpha_pos hL) vrafBeta_pos
    (isTheta_mul_vrafAlpha_rpow hL) isTheta_vrafBeta_inv

end Papers.arxiv_2609_35631
