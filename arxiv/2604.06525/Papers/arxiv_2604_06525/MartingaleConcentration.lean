module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Sub-Gaussian Martingale Concentration and Orlicz Exponential Tail Bounds

This module formalizes the concentration inequalities for conditionally sub-Gaussian martingale
difference sequences and nonnegative Orlicz exponential random variables used in the
high-probability convergence analysis of `arXiv:2604.06525`:

1. **Scalar exponential-quadratic inequalities**
   (`exp_sub_le_exp_three_quarters_sq`, `exp_mul_sub_le_exp_sq_sub_one_add`): sharp elementary
   bounds `exp u - u ≤ exp (3 / 4 * u ^ 2)` for all `u : ℝ` and
   `exp (t * x) - t * x ≤ exp (x ^ 2 - 1 + 3 / 4 * t ^ 2)` for `2 / √3 ≤ t`.
2. **One-step conditional sub-Gaussian moment-generating function bounds**
   (`integrable_exp_mul_of_sq_le`, `condExp_exp_mul_le_of_sq_le`): exponential integrability and
   conditional MGF bound `μ[exp (t * ν) | ℱ] ≤ᵐ[μ] exp (3 / 4 * t ^ 2 * σ ^ 2)` under conditional
   centering `μ[ν | ℱ] =ᵐ[μ] 0`, conditional exponential moment `μ[exp Z | ℱ] ≤ᵐ[μ] exp 1`, and
   quadratic domination `ν ^ 2 ≤ᵐ[μ] σ ^ 2 * Z`.
3. **Sub-Gaussian martingale concentration**
   (`subgaussian_martingale_concentration_of_sq_le`, `subgaussian_martingale_concentration`):
   upper-tail bound `μ.real {ω | Λ * √(∑ σ_k ^ 2) < ∑ ν_k ω} ≤ exp (-Λ ^ 2 / 3)` over general
   intervals `Finset.Icc m n` (`1 ≤ m`) with nonnegative scales `0 ≤ σ_k` and specialized to
   `Finset.Icc 2 (N + 1)` with positive scales `0 < σ_k` and `Z_k = ν_k ^ 2 / σ_k ^ 2`.
4. **Orlicz exponential Markov tail bounds**
   (`measureReal_gt_one_add_le_exp_neg`, `measureReal_sum_mul_gt_le_exp_neg`): tail probability
   bounds `≤ exp (-Λ)` for a single variable satisfying `∫ exp Z ∂μ ≤ exp 1` and for nonnegative
   weighted sums via convexity of `Real.exp`.
5. **Non-vacuity witness** (`exists_nontrivial_subgaussian_martingale_witness`): concrete two-step
   centered Rademacher martingale difference sequence on `Bool × Bool` satisfying all hypotheses of
   `subgaussian_martingale_concentration` for `N = 2` with `ν 2 ≠ 0` and strictly positive tail
   probability.

## Main declarations

* `Papers.«arxiv-2604.06525».exp_sub_le_exp_three_quarters_sq`
* `Papers.«arxiv-2604.06525».exp_mul_sub_le_exp_sq_sub_one_add`
* `Papers.«arxiv-2604.06525».integrable_exp_mul_of_sq_le`
* `Papers.«arxiv-2604.06525».condExp_exp_mul_le_of_sq_le`
* `Papers.«arxiv-2604.06525».subgaussian_martingale_concentration_of_sq_le`
* `Papers.«arxiv-2604.06525».subgaussian_martingale_concentration`
* `Papers.«arxiv-2604.06525».measureReal_gt_one_add_le_exp_neg`
* `Papers.«arxiv-2604.06525».measureReal_sum_mul_gt_le_exp_neg`
* `Papers.«arxiv-2604.06525».exists_nontrivial_subgaussian_martingale_witness`

## Source correspondence

* `main.tex` (`arXiv:2604.06525`),
  `\label{Lem:concentration-martingale}`:
  `subgaussian_martingale_concentration` and its dominated-increment generalization
  `subgaussian_martingale_concentration_of_sq_le` (proved via
  `exp_sub_le_exp_three_quarters_sq`, `exp_mul_sub_le_exp_sq_sub_one_add`,
  `integrable_exp_mul_of_sq_le`, and `condExp_exp_mul_le_of_sq_le`).
* `main.tex` (`arXiv:2604.06525`),
  `\label{eqn:martingale-diff}` (`\eqref{markov-1}` and `\eqref{markov-2}`):
  `measureReal_gt_one_add_le_exp_neg` and `measureReal_sum_mul_gt_le_exp_neg`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2604_06525

/-! ### 1. Scalar exponential-quadratic inequalities -/

section ScalarInequalities

/-- Quartic Taylor upper bound `exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 15` on
`[0, 3 / 2]`, obtained by bounding the power-series tail `∑_{n ≥ 0} u ^ (n + 4) / (n + 4)!` by a
geometric series of ratio `(3 / 2) / 4 = 3 / 8`. -/
private lemma exp_le_quartic_of_le_three_halves {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 3 / 2) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 15 := by
  have hs : HasSum (fun n : ℕ ↦ u ^ n / (n ! : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have hs4 : HasSum (fun n : ℕ ↦ u ^ (n + 4) / ((n + 4)! : ℝ))
      (Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)) := by
    have hshift := (hasSum_nat_add_iff' 4).2 hs
    convert hshift using 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one]
    norm_num
  have hg : HasSum (fun n : ℕ ↦ u ^ 4 / 24 * (3 / 8 : ℝ) ^ n)
      (u ^ 4 / 24 * (1 - 3 / 8 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm (n : ℕ) : u ^ (n + 4) / ((n + 4)! : ℝ) ≤ u ^ 4 / 24 * (3 / 8 : ℝ) ^ n := by
    have hfac : (24 * 4 ^ n : ℝ) ≤ ((n + 4)! : ℝ) := by
      have hnat := Nat.factorial_mul_pow_le_factorial (m := 4) (n := n)
      rw [Nat.add_comm 4 n] at hnat
      have h24 : 4! = 24 := by decide
      rw [h24] at hnat
      have h45 : 24 * 4 ^ n ≤ 24 * (4 + 1) ^ n :=
        Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left (by decide) n)
      exact_mod_cast h45.trans hnat
    have hun : u ^ n ≤ (3 / 2 : ℝ) ^ n := pow_le_pow_left₀ hu0 hu n
    have hpos : (0 : ℝ) < ((n + 4)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [div_le_iff₀ hpos, pow_add]
    calc
      u ^ n * u ^ 4 ≤ (3 / 2 : ℝ) ^ n * u ^ 4 :=
        mul_le_mul_of_nonneg_right hun (by positivity)
      _ = u ^ 4 / 24 * (3 / 8 : ℝ) ^ n * (24 * 4 ^ n) := by
        rw [div_pow, div_pow]
        field_simp
        have h8 : (8 : ℝ) ^ n = 2 ^ n * 4 ^ n := by rw [← mul_pow]; norm_num
        rw [h8]
        ring
      _ ≤ u ^ 4 / 24 * (3 / 8 : ℝ) ^ n * ((n + 4)! : ℝ) := by gcongr
  have hle := hasSum_le hterm hs4 hg
  linarith

/-- Global scalar inequality `exp u - u ≤ exp (3 / 4 * u ^ 2)` for every real `u`. -/
theorem exp_sub_le_exp_three_quarters_sq (u : ℝ) :
    Real.exp u - u ≤ Real.exp (3 / 4 * u ^ 2) := by
  by_cases hu1 : u ≤ 1
  · have hbern := Real.exp_le_one_add_add_sq_div_of_le hu1 (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) < 3)
    norm_num at hbern
    have hlin : Real.exp u - u ≤ 1 + 3 / 4 * u ^ 2 := by linarith
    exact hlin.trans (by linarith [Real.add_one_le_exp (3 / 4 * u ^ 2)])
  · push Not at hu1
    by_cases hu2 : 4 / 3 ≤ u
    · have hsq : u ≤ 3 / 4 * u ^ 2 := by nlinarith
      have hexp : Real.exp u ≤ Real.exp (3 / 4 * u ^ 2) := Real.exp_le_exp.mpr hsq
      linarith
    · push Not at hu2
      have hup := exp_le_quartic_of_le_three_halves (by linarith : 0 ≤ u) (by linarith : u ≤ 3 / 2)
      have hlo := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 3 / 4 * u ^ 2) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hlo
      have hlo' : 1 + 3 / 4 * u ^ 2 + 9 / 32 * u ^ 4 ≤ Real.exp (3 / 4 * u ^ 2) := by
        norm_num at hlo ⊢
        linarith
      nlinarith [sq_nonneg (u * (u - 40 / 103))]

/-- Scalar exponential-quadratic inequality: for `2 / √3 ≤ t` and every `x : ℝ`,
`exp (t * x) - t * x ≤ exp (x ^ 2 - 1 + 3 / 4 * t ^ 2)`. -/
theorem exp_mul_sub_le_exp_sq_sub_one_add {t x : ℝ} (ht : 2 / Real.sqrt 3 ≤ t) :
    Real.exp (t * x) - t * x ≤ Real.exp (x ^ 2 - 1 + 3 / 4 * t ^ 2) := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (by norm_num) hsqrt3_pos) ht
  have ht_sq : 4 / 3 ≤ t ^ 2 := by
    have h1 : (2 / Real.sqrt 3) ^ 2 ≤ t ^ 2 :=
      pow_le_pow_left₀ (by positivity) ht 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h1
    linarith
  let w : ℝ := x ^ 2 - 1 + 3 / 4 * t ^ 2
  by_cases ht2 : 2 ≤ t ^ 2
  · by_cases hx : 0 ≤ x
    · have htx_nn : 0 ≤ t * x := mul_nonneg ht_pos.le hx
      have htx_le_w : t * x ≤ w := by
        dsimp only [w]
        nlinarith [sq_nonneg (x - t / 2)]
      linarith [Real.exp_le_exp.mpr htx_le_w]
    · push Not at hx
      have htx_np : t * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hx.le
      have hexp_le : Real.exp (t * x) ≤ 1 := Real.exp_le_one_iff.mpr htx_np
      have hneg_le_w : -t * x ≤ w := by
        dsimp only [w]
        nlinarith [sq_nonneg (x + t / 2)]
      linarith [Real.add_one_le_exp w]
  · push Not at ht2
    by_cases hx_sq : x ^ 2 ≤ 1
    · have h1 : Real.exp (t * x) - t * x ≤ Real.exp (3 / 4 * (t * x) ^ 2) :=
        exp_sub_le_exp_three_quarters_sq (t * x)
      have h2 : 3 / 4 * (t * x) ^ 2 ≤ w := by
        dsimp only [w]
        nlinarith [mul_nonneg (by linarith : 0 ≤ 3 / 4 * t ^ 2 - 1) (by linarith : 0 ≤ 1 - x ^ 2)]
      exact h1.trans (Real.exp_le_exp.mpr h2)
    · push Not at hx_sq
      by_cases hx_neg : x ≤ 0
      · have htx_np : t * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hx_neg
        have hquad := Real.exp_le_one_add_add_sq_div_two_of_nonpos htx_np
        have hw_ge : (t * x) ^ 2 / 2 ≤ w := by
          dsimp only [w]
          nlinarith
        linarith [Real.add_one_le_exp w]
      · push Not at hx_neg
        by_cases htx_le_w : t * x ≤ w
        · have htx_nn : 0 ≤ t * x := mul_nonneg ht_pos.le hx_neg.le
          linarith [Real.exp_le_exp.mpr htx_le_w]
        · push Not at htx_le_w
          let u : ℝ := t * x
          have hu0 : 0 ≤ u := mul_nonneg ht_pos.le hx_neg.le
          have hu_lt : u < 7 / 5 := by
            by_contra! hu_ge
            have hmul : t ^ 2 * (w - u) < 0 :=
              mul_neg_of_pos_of_neg (by positivity) (by linarith)
            have hid : (u - 7 / 5) * (u + 7 / 5 - t ^ 2) + 3 / 4 * (t ^ 2 - 8 / 5) ^ 2 + 1 / 25 =
                t ^ 2 * (w - u) := by
              dsimp only [u, w]
              ring
            have hpos1 : 0 ≤ (u - 7 / 5) * (u + 7 / 5 - t ^ 2) :=
              mul_nonneg (by linarith) (by linarith)
            nlinarith [sq_nonneg (t ^ 2 - 8 / 5)]
          have hup := exp_le_quartic_of_le_three_halves hu0 (by linarith : u ≤ 3 / 2)
          have hu_num : 1 + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 15 ≤ 8417 / 3125 := by
            have hu2 : u ^ 2 ≤ (7 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu_lt.le 2
            have hu3 : u ^ 3 ≤ (7 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu_lt.le 3
            have hu4 : u ^ 4 ≤ (7 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hu0 hu_lt.le 4
            linarith
          have hw1 : 1 ≤ w := by
            dsimp only [w]
            nlinarith
          have hlo1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow,
            Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one] at hlo1
          have hexp1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
            norm_num at hlo1 ⊢
            exact hlo1
          have hexp_w : Real.exp 1 ≤ Real.exp w := Real.exp_le_exp.mpr hw1
          change Real.exp u - u ≤ Real.exp w
          linarith

end ScalarInequalities

/-! ### 2. One-step conditional sub-Gaussian MGF bound -/

section OneStepMGF

/-- Pointwise quadratic-domination bound `t * v ≤ t ^ 2 * σ ^ 2 / 4 + z` when `0 ≤ z` and
`v ^ 2 ≤ σ ^ 2 * z`. -/
private lemma mul_le_quarter_sq_add_of_sq_le {v z σ t : ℝ} (hz : 0 ≤ z)
    (hsq : v ^ 2 ≤ σ ^ 2 * z) : t * v ≤ t ^ 2 * σ ^ 2 / 4 + z := by
  by_cases hσ : σ = 0
  · subst hσ
    have hv0 : v = 0 := by nlinarith
    subst hv0
    linarith
  · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have hprod : 0 ≤ σ ^ 2 * (t ^ 2 * σ ^ 2 / 4 + z - t * v) := by
      nlinarith [sq_nonneg (v - t * σ ^ 2 / 2)]
    have hnn : 0 ≤ t ^ 2 * σ ^ 2 / 4 + z - t * v :=
      (mul_nonneg_iff_of_pos_left hσ2).mp hprod
    linarith

/-- If `ν` is integrable, `Z` is nonnegative with `exp Z` integrable, and `ν ^ 2 ≤ σ ^ 2 * Z`
`μ`-almost everywhere, then `exp (t * ν)` is integrable for every `t : ℝ`. -/
theorem integrable_exp_mul_of_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ν Z : Ω → ℝ} {σ t : ℝ} (hν_int : Integrable ν μ) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hZ_int : Integrable (fun ω ↦ Real.exp (Z ω)) μ)
    (hsq : ∀ᵐ ω ∂μ, ν ω ^ 2 ≤ σ ^ 2 * Z ω) :
    Integrable (fun ω ↦ Real.exp (t * ν ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (t * ν ω)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).comp_aestronglyMeasurable
      hν_int.aestronglyMeasurable
  refine (hZ_int.const_mul (Real.exp (t ^ 2 * σ ^ 2 / 4))).mono' hmeas ?_
  filter_upwards [hsq] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (mul_le_quarter_sq_add_of_sq_le (hZ_nn ω) hω)

/-- **One-step conditional sub-Gaussian MGF bound**: if `μ[ν | ℱ] =ᵐ[μ] 0`,
`μ[exp Z | ℱ] ≤ᵐ[μ] exp 1`, and `ν ^ 2 ≤ᵐ[μ] σ ^ 2 * Z` with `0 ≤ σ` and `0 ≤ t`, then
`μ[exp (t * ν) | ℱ] ≤ᵐ[μ] exp (3 / 4 * t ^ 2 * σ ^ 2)`. -/
theorem condExp_exp_mul_le_of_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ)
    {ν Z : Ω → ℝ} {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (hν_int : Integrable ν μ) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hZ_int : Integrable (fun ω ↦ Real.exp (Z ω)) μ)
    (hmean : μ[ν | ℱ] =ᵐ[μ] 0)
    (hsubg : μ[fun ω ↦ Real.exp (Z ω) | ℱ] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    (hsq : ∀ᵐ ω ∂μ, ν ω ^ 2 ≤ σ ^ 2 * Z ω) :
    μ[fun ω ↦ Real.exp (t * ν ω) | ℱ] ≤ᵐ[μ] fun _ ↦ Real.exp (3 / 4 * t ^ 2 * σ ^ 2) := by
  have hexp_int : Integrable (fun ω ↦ Real.exp (t * ν ω)) μ :=
    integrable_exp_mul_of_sq_le hν_int hZ_nn hZ_int hsq
  have htν_int : Integrable (t • ν) μ := hν_int.smul t
  have hsub_ce : μ[fun ω ↦ Real.exp (t * ν ω) | ℱ] =ᵐ[μ]
      μ[(fun ω ↦ Real.exp (t * ν ω)) - (t • ν) | ℱ] := by
    filter_upwards [condExp_sub hexp_int htν_int ℱ,
      condExp_smul t ν ℱ, hmean] with ω h1 h2 h3
    simp only [Pi.sub_apply, smul_eq_mul, Pi.smul_apply, Pi.zero_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3, mul_zero, sub_zero]
  by_cases hsmall : t * σ ≤ 2 / Real.sqrt 3
  · let p : ℝ := 3 / 4 * t ^ 2 * σ ^ 2
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      have hts_sq : (t * σ) ^ 2 ≤ (2 / Real.sqrt 3) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg ht hσ) hsmall 2
      rw [div_pow, Real.sq_sqrt (by norm_num)] at hts_sq
      dsimp only [p]
      nlinarith
    let maj : Ω → ℝ :=
      Real.exp p • (((p * Real.exp (-1)) • fun ω ↦ Real.exp (Z ω)) + fun _ ↦ 1 - p)
    have hmaj_int : Integrable maj μ :=
      ((hZ_int.smul (p * Real.exp (-1))).add (integrable_const (1 - p))).smul (Real.exp p)
    have hpt : ((fun ω ↦ Real.exp (t * ν ω)) - (t • ν)) ≤ᵐ[μ] maj := by
      filter_upwards [hsq] with ω hω
      simp only [maj, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have h1 : Real.exp (t * ν ω) - t * ν ω ≤ Real.exp (3 / 4 * (t * ν ω) ^ 2) :=
        exp_sub_le_exp_three_quarters_sq (t * ν ω)
      have h2 : 3 / 4 * (t * ν ω) ^ 2 ≤ p * Z ω := by
        dsimp only [p]
        nlinarith [mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ 3 / 4 * t ^ 2)]
      have hconv := convexOn_exp.2 (mem_univ (Z ω - 1)) (mem_univ (0 : ℝ))
        hp0 (sub_nonneg.mpr hp1) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero] at hconv
      have h3 : Real.exp (p * Z ω) ≤
          Real.exp p * ((p * Real.exp (-1)) * Real.exp (Z ω) + (1 - p)) := by
        have heq : p * Z ω = p + p * (Z ω - 1) := by ring
        rw [heq, Real.exp_add]
        calc
          Real.exp p * Real.exp (p * (Z ω - 1))
            ≤ Real.exp p * (p * Real.exp (Z ω - 1) + (1 - p) * 1) :=
              mul_le_mul_of_nonneg_left hconv (Real.exp_pos p).le
          _ = Real.exp p * ((p * Real.exp (-1)) * Real.exp (Z ω) + (1 - p)) := by
            rw [sub_eq_add_neg, Real.exp_add]
            ring
      exact h1.trans ((Real.exp_le_exp.mpr h2).trans h3)
    have hmono := condExp_mono (m := ℱ) (hexp_int.sub htν_int) hmaj_int hpt
    have hmaj_ce : μ[maj | ℱ] ≤ᵐ[μ] fun _ ↦ Real.exp p := by
      have hlin_int1 : Integrable ((p * Real.exp (-1)) • fun ω ↦ Real.exp (Z ω)) μ :=
        hZ_int.smul _
      have hlin_int2 : Integrable (fun _ : Ω ↦ 1 - p) μ := integrable_const _
      have h_const := condExp_const (μ := μ) hℱ (1 - p)
      filter_upwards [condExp_smul (Real.exp p)
          (((p * Real.exp (-1)) • fun ω ↦ Real.exp (Z ω)) + fun _ ↦ 1 - p) ℱ,
        condExp_add hlin_int1 hlin_int2 ℱ,
        condExp_smul (p * Real.exp (-1)) (fun ω ↦ Real.exp (Z ω)) ℱ, hsubg] with
        ω h_outer h_add h_smul h_sg
      have hmaj_eq : μ[maj | ℱ] ω = Real.exp p *
          ((p * Real.exp (-1)) * μ[fun ω' ↦ Real.exp (Z ω') | ℱ] ω + (1 - p)) := by
        dsimp only [maj]
        rw [h_outer, Pi.smul_apply, smul_eq_mul, h_add, Pi.add_apply, h_smul, Pi.smul_apply,
          smul_eq_mul, h_const]
      rw [hmaj_eq]
      have hprod_le : (p * Real.exp (-1)) * μ[fun ω' ↦ Real.exp (Z ω') | ℱ] ω ≤ p := by
        calc
          (p * Real.exp (-1)) * μ[fun ω' ↦ Real.exp (Z ω') | ℱ] ω
            ≤ (p * Real.exp (-1)) * Real.exp 1 :=
              mul_le_mul_of_nonneg_left h_sg (by positivity)
          _ = p := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hsum_le : (p * Real.exp (-1)) * μ[fun ω' ↦ Real.exp (Z ω') | ℱ] ω + (1 - p) ≤ 1 := by
        linarith
      calc
        Real.exp p * ((p * Real.exp (-1)) * μ[fun ω' ↦ Real.exp (Z ω') | ℱ] ω + (1 - p))
          ≤ Real.exp p * 1 := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos p).le
        _ = Real.exp p := mul_one _
    exact hsub_ce.trans_le (hmono.trans hmaj_ce)
  · push Not at hsmall
    have hts_pos : 0 < t * σ :=
      lt_trans (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) hsmall
    have hσ_pos : 0 < σ := pos_of_mul_pos_right hts_pos ht
    let c : ℝ := Real.exp (3 / 4 * t ^ 2 * σ ^ 2 - 1)
    let maj : Ω → ℝ := c • fun ω ↦ Real.exp (Z ω)
    have hmaj_int : Integrable maj μ := hZ_int.smul c
    have hpt : ((fun ω ↦ Real.exp (t * ν ω)) - (t • ν)) ≤ᵐ[μ] maj := by
      filter_upwards [hsq] with ω hω
      simp only [maj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hrewrite : t * ν ω = (t * σ) * (ν ω / σ) := by field_simp
      have h1 : Real.exp (t * ν ω) - t * ν ω ≤
          Real.exp ((ν ω / σ) ^ 2 - 1 + 3 / 4 * (t * σ) ^ 2) := by
        rw [hrewrite]
        exact exp_mul_sub_le_exp_sq_sub_one_add hsmall.le
      have hdiv_le : (ν ω / σ) ^ 2 ≤ Z ω := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hσ_pos), mul_comm]
        exact hω
      have h2 : (ν ω / σ) ^ 2 - 1 + 3 / 4 * (t * σ) ^ 2 ≤
          (3 / 4 * t ^ 2 * σ ^ 2 - 1) + Z ω := by nlinarith
      exact h1.trans ((Real.exp_le_exp.mpr h2).trans_eq (Real.exp_add _ _))
    have hmono := condExp_mono (m := ℱ) (hexp_int.sub htν_int) hmaj_int hpt
    have hmaj_ce : μ[maj | ℱ] ≤ᵐ[μ] fun _ ↦ Real.exp (3 / 4 * t ^ 2 * σ ^ 2) := by
      filter_upwards [condExp_smul c (fun ω ↦ Real.exp (Z ω)) ℱ, hsubg] with ω h_smul h_sg
      dsimp only [maj]
      rw [h_smul, Pi.smul_apply, smul_eq_mul]
      calc
        c * μ[fun ω' ↦ Real.exp (Z ω') | ℱ] ω ≤ c * Real.exp 1 :=
          mul_le_mul_of_nonneg_left h_sg (Real.exp_pos _).le
        _ = Real.exp (3 / 4 * t ^ 2 * σ ^ 2) := by
          dsimp only [c]
          rw [← Real.exp_add]
          congr 1
          ring
    exact hsub_ce.trans_le (hmono.trans hmaj_ce)

end OneStepMGF

/-! ### 3. Sub-Gaussian martingale concentration -/

section MartingaleConcentration

/-- Automatic `L¹` integrability of `ν` from measurability, `ν ^ 2 ≤ᵐ[μ] σ ^ 2 * Z`, and
exponential integrability of `Z`. -/
private lemma integrable_of_sq_le_exp_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ν Z : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hν_meas : AEStronglyMeasurable ν μ)
    (hZ_int : Integrable (fun ω ↦ Real.exp (Z ω)) μ)
    (hsq : ∀ᵐ ω ∂μ, ν ω ^ 2 ≤ σ ^ 2 * Z ω) : Integrable ν μ := by
  refine (hZ_int.const_mul σ).mono' hν_meas ?_
  filter_upwards [hsq] with ω hω
  rw [Real.norm_eq_abs]
  by_cases hσ0 : σ = 0
  · subst hσ0
    have h0 : ν ω = 0 := by nlinarith
    simp [h0]
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
    have hprod : 0 ≤ σ ^ 2 * (1 + Z ω) - σ * |ν ω| := by
      have habs_sq : |ν ω| ^ 2 = ν ω ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|ν ω| - σ / 2)]
    have hle1 : |ν ω| ≤ σ * (1 + Z ω) := by
      have hmul : σ * |ν ω| ≤ σ * (σ * (1 + Z ω)) := by linarith
      exact le_of_mul_le_mul_left hmul hσ_pos
    have hexp : 1 + Z ω ≤ Real.exp (Z ω) := by linarith [Real.add_one_le_exp (Z ω)]
    exact hle1.trans (mul_le_mul_of_nonneg_left hexp hσ)

/-- Monotone truncation step: if `f ≥ 0` is `ℱ`-strongly measurable and integrable, and `g ≥ 0` is
integrable with `μ[g | ℱ] ≤ᵐ[μ] C` (`C ≥ 0`), then `f * g` is integrable and
`∫ ω, f ω * g ω ∂μ ≤ C * ∫ ω, f ω ∂μ`. -/
private lemma integrable_and_integral_mul_le_of_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ)
    {f g : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_meas : StronglyMeasurable[ℱ] f) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ)
    (hg_nn : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g μ)
    (hg_ce : μ[g | ℱ] ≤ᵐ[μ] fun _ ↦ C) :
    Integrable (fun ω ↦ f ω * g ω) μ ∧ ∫ ω, f ω * g ω ∂μ ≤ C * ∫ ω, f ω ∂μ := by
  let f_trunc : ℕ → Ω → ℝ := fun M ω ↦ min (f ω) (M : ℝ)
  have hf_trunc_meas : ∀ M, StronglyMeasurable[ℱ] (f_trunc M) :=
    fun M ↦ (continuous_id'.min continuous_const).comp_stronglyMeasurable hf_meas
  have hf_trunc_nn : ∀ M ω, 0 ≤ f_trunc M ω :=
    fun M ω ↦ le_min (hf_nn ω) (Nat.cast_nonneg M)
  have hf_trunc_int : ∀ M, Integrable (f_trunc M * g) μ := fun M ↦ by
    have hmeas_prod : AEStronglyMeasurable (m := mΩ) (f_trunc M * g) μ :=
      (((hf_trunc_meas M).mono hℱ).aestronglyMeasurable).mul hg_int.aestronglyMeasurable
    refine (hg_int.const_mul (M : ℝ)).mono' hmeas_prod (ae_of_all μ fun ω ↦ ?_)
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_trunc_nn M ω) (hg_nn ω))]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hg_nn ω)
  have htrunc_bound : ∀ M, ∫ ω, f_trunc M ω * g ω ∂μ ≤ C * ∫ ω, f ω ∂μ := fun M ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hf_trunc_meas M) (hf_trunc_int M) hg_int
    have hce_le : μ[f_trunc M * g | ℱ] ≤ᵐ[μ] fun ω ↦ C * f ω := by
      filter_upwards [hpull, hg_ce] with ω h1 h2
      rw [h1, Pi.mul_apply]
      calc
        f_trunc M ω * μ[g | ℱ] ω ≤ f_trunc M ω * C :=
          mul_le_mul_of_nonneg_left h2 (hf_trunc_nn M ω)
        _ ≤ f ω * C := mul_le_mul_of_nonneg_right (min_le_left _ _) hC
        _ = C * f ω := mul_comm _ _
    calc
      ∫ ω, f_trunc M ω * g ω ∂μ
        = ∫ ω, (f_trunc M * g) ω ∂μ := by simp only [Pi.mul_apply]
      _ = ∫ ω, μ[f_trunc M * g | ℱ] ω ∂μ := (integral_condExp hℱ).symm
      _ ≤ ∫ ω, C * f ω ∂μ := integral_mono_ae integrable_condExp (hf_int.const_mul C) hce_le
      _ = C * ∫ ω, f ω ∂μ := integral_const_mul C f
  let F : ℕ → Ω → ℝ≥0∞ := fun M ω ↦ ENNReal.ofReal ((f_trunc M * g) ω)
  have hF_meas : ∀ M, AEMeasurable (F M) μ :=
    fun M ↦ (hf_trunc_int M).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hF_mono : ∀ᵐ ω ∂μ, Monotone (fun M ↦ F M ω) :=
    ae_of_all μ fun ω M₁ M₂ hle ↦ by
      simp only [F, Pi.mul_apply]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_min_left (f ω) (Nat.cast_le.mpr hle)) (hg_nn ω))
  have hF_sup : ∀ ω, (⨆ M : ℕ, F M ω) = ENNReal.ofReal (f ω * g ω) := fun ω ↦ by
    apply le_antisymm
    · refine iSup_le fun M ↦ ?_
      simp only [F, Pi.mul_apply]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (hg_nn ω))
    · refine le_iSup_of_le ⌈f ω⌉₊ (le_of_eq ?_)
      have hceil : f ω ≤ (⌈f ω⌉₊ : ℝ) := Nat.le_ceil (f ω)
      simp [F, f_trunc, min_eq_left hceil]
  have hlintegral_le : ∫⁻ ω, ENNReal.ofReal (f ω * g ω) ∂μ ≤
      ENNReal.ofReal (C * ∫ ω, f ω ∂μ) := by
    have hsup_eq : (fun ω ↦ ENNReal.ofReal (f ω * g ω)) = fun ω ↦ ⨆ M : ℕ, F M ω := by
      ext ω; exact (hF_sup ω).symm
    rw [hsup_eq, lintegral_iSup' hF_meas hF_mono]
    refine iSup_le fun M ↦ ?_
    have heq := ofReal_integral_eq_lintegral_ofReal (hf_trunc_int M)
      (ae_of_all μ fun ω ↦ by
        simp only [Pi.mul_apply]
        exact mul_nonneg (hf_trunc_nn M ω) (hg_nn ω))
    rw [← heq]
    exact ENNReal.ofReal_le_ofReal (htrunc_bound M)
  have hprod_eq_fn : (fun ω ↦ f ω * g ω) = f * g := by
    ext ω; simp only [Pi.mul_apply]
  have hprod_meas : AEStronglyMeasurable (m := mΩ) (fun ω ↦ f ω * g ω) μ := by
    rw [hprod_eq_fn]
    exact (((hf_meas.mono hℱ).aestronglyMeasurable).mul hg_int.aestronglyMeasurable)
  have hprod_nn : 0 ≤ᵐ[μ] fun ω ↦ f ω * g ω :=
    ae_of_all μ fun ω ↦ mul_nonneg (hf_nn ω) (hg_nn ω)
  have hprod_int : Integrable (fun ω ↦ f ω * g ω) μ :=
    ⟨hprod_meas, (hasFiniteIntegral_iff_ofReal hprod_nn).mpr
      (lt_of_le_of_lt hlintegral_le ENNReal.ofReal_lt_top)⟩
  refine ⟨hprod_int, ?_⟩
  have h_nn_rhs : 0 ≤ C * ∫ ω, f ω ∂μ :=
    mul_nonneg hC (integral_nonneg hf_nn)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn] at hlintegral_le
  exact (ENNReal.ofReal_le_ofReal_iff h_nn_rhs).mp hlintegral_le

/-- Multi-step exponential moment bound over `Finset.Icc m n` (`1 ≤ m`). -/
private lemma integrable_and_integral_exp_mul_sum_Icc_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {ν Z : ℕ → Ω → ℝ} {σ : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hσ : ∀ k ∈ Finset.Icc m n, 0 ≤ σ k)
    (hν_adapt : ∀ k ∈ Finset.Icc m n, StronglyMeasurable[ℱ k] (ν k))
    (hZ_nn : ∀ k ∈ Finset.Icc m n, ∀ ω, 0 ≤ Z k ω)
    (hZ_int : ∀ k ∈ Finset.Icc m n, Integrable (fun ω ↦ Real.exp (Z k ω)) μ)
    (hmean : ∀ k ∈ Finset.Icc m n, μ[ν k | ℱ (k - 1)] =ᵐ[μ] 0)
    (hsubg : ∀ k ∈ Finset.Icc m n,
      μ[fun ω ↦ Real.exp (Z k ω) | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    (hsq : ∀ k ∈ Finset.Icc m n, ∀ᵐ ω ∂μ, ν k ω ^ 2 ≤ σ k ^ 2 * Z k ω) :
    Integrable (fun ω ↦ Real.exp (t * ∑ k ∈ Finset.Icc m n, ν k ω)) μ ∧
      ∫ ω, Real.exp (t * ∑ k ∈ Finset.Icc m n, ν k ω) ∂μ ≤
        Real.exp (3 / 4 * t ^ 2 * ∑ k ∈ Finset.Icc m n, σ k ^ 2) := by
  induction n with
  | zero =>
    have hempty : Finset.Icc m 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hempty]
  | succ k ih =>
    by_cases hmk : m ≤ k + 1
    · have hsub_Icc : Finset.Icc m k ⊆ Finset.Icc m (k + 1) :=
        Finset.Icc_subset_Icc_right (Nat.le_succ k)
      rcases ih (fun j hj ↦ hσ j (hsub_Icc hj))
          (fun j hj ↦ hν_adapt j (hsub_Icc hj))
          (fun j hj ↦ hZ_nn j (hsub_Icc hj))
          (fun j hj ↦ hZ_int j (hsub_Icc hj))
          (fun j hj ↦ hmean j (hsub_Icc hj))
          (fun j hj ↦ hsubg j (hsub_Icc hj))
          (fun j hj ↦ hsq j (hsub_Icc hj)) with ⟨hf_int, hf_le⟩
      have hmem_last : k + 1 ∈ Finset.Icc m (k + 1) := Finset.mem_Icc.mpr ⟨hmk, le_rfl⟩
      have hν_last_int : Integrable (ν (k + 1)) μ :=
        integrable_of_sq_le_exp_integrable (hσ (k + 1) hmem_last)
          ((hν_adapt (k + 1) hmem_last).mono (ℱ.le (k + 1))).aestronglyMeasurable
          (hZ_int (k + 1) hmem_last) (hsq (k + 1) hmem_last)
      have hg_int : Integrable (fun ω ↦ Real.exp (t * ν (k + 1) ω)) μ :=
        integrable_exp_mul_of_sq_le hν_last_int (hZ_nn (k + 1) hmem_last)
          (hZ_int (k + 1) hmem_last) (hsq (k + 1) hmem_last)
      have hg_ce : μ[fun ω ↦ Real.exp (t * ν (k + 1) ω) | ℱ k] ≤ᵐ[μ]
          fun _ ↦ Real.exp (3 / 4 * t ^ 2 * σ (k + 1) ^ 2) :=
        condExp_exp_mul_le_of_sq_le (ℱ.le k) (hσ (k + 1) hmem_last) ht hν_last_int
          (hZ_nn (k + 1) hmem_last) (hZ_int (k + 1) hmem_last)
          (by simpa using hmean (k + 1) hmem_last)
          (by simpa using hsubg (k + 1) hmem_last) (hsq (k + 1) hmem_last)
      have hsum_meas : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ j ∈ Finset.Icc m k, ν j ω) :=
        Finset.stronglyMeasurable_fun_sum (m := ℱ k) (Finset.Icc m k) fun j hj ↦
          (hν_adapt j (hsub_Icc hj)).mono (ℱ.mono (Finset.mem_Icc.mp hj).2)
      have hf_meas : StronglyMeasurable[ℱ k]
          (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.Icc m k, ν j ω)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id')).comp_stronglyMeasurable
          hsum_meas
      rcases integrable_and_integral_mul_le_of_condExp_le (ℱ.le k) (Real.exp_pos _).le
          hf_meas (fun _ ↦ (Real.exp_pos _).le) hf_int (fun _ ↦ (Real.exp_pos _).le) hg_int hg_ce
          with ⟨hprod_int, hprod_le⟩
      have hsplit : (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.Icc m (k + 1), ν j ω)) =
          fun ω ↦ Real.exp (t * ∑ j ∈ Finset.Icc m k, ν j ω) *
            Real.exp (t * ν (k + 1) ω) := by
        ext ω
        rw [Finset.sum_Icc_succ_top hmk, mul_add, Real.exp_add]
      rw [hsplit]
      refine ⟨hprod_int, ?_⟩
      calc
        ∫ ω, Real.exp (t * ∑ j ∈ Finset.Icc m k, ν j ω) * Real.exp (t * ν (k + 1) ω) ∂μ
          ≤ Real.exp (3 / 4 * t ^ 2 * σ (k + 1) ^ 2) *
              ∫ ω, Real.exp (t * ∑ j ∈ Finset.Icc m k, ν j ω) ∂μ := hprod_le
        _ ≤ Real.exp (3 / 4 * t ^ 2 * σ (k + 1) ^ 2) *
              Real.exp (3 / 4 * t ^ 2 * ∑ j ∈ Finset.Icc m k, σ j ^ 2) :=
            mul_le_mul_of_nonneg_left hf_le (Real.exp_pos _).le
        _ = Real.exp (3 / 4 * t ^ 2 * ∑ j ∈ Finset.Icc m (k + 1), σ j ^ 2) := by
            rw [← Real.exp_add, Finset.sum_Icc_succ_top hmk]
            congr 1
            ring
    · have hempty : Finset.Icc m (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hempty]

/-- **Sub-Gaussian martingale concentration (dominated quadratic form)**: for an adapted sequence
`ν` on `Finset.Icc m n` (`1 ≤ m`) satisfying `μ[ν k | ℱ (k - 1)] =ᵐ[μ] 0`,
`μ[exp (Z k) | ℱ (k - 1)] ≤ᵐ[μ] exp 1`, and `ν k ^ 2 ≤ᵐ[μ] σ k ^ 2 * Z k` with `0 ≤ σ k`,
every `Λ ≥ 0` satisfies the upper-tail bound
`μ.real {ω | Λ * √(∑ k ∈ Finset.Icc m n, σ k ^ 2) < ∑ k ∈ Finset.Icc m n, ν k ω}`
at most `exp (-Λ ^ 2 / 3)`. -/
theorem subgaussian_martingale_concentration_of_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {ν Z : ℕ → Ω → ℝ} {σ : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m)
    (hσ : ∀ k ∈ Finset.Icc m n, 0 ≤ σ k)
    (hν_adapt : ∀ k ∈ Finset.Icc m n, StronglyMeasurable[ℱ k] (ν k))
    (hZ_nn : ∀ k ∈ Finset.Icc m n, ∀ ω, 0 ≤ Z k ω)
    (hZ_int : ∀ k ∈ Finset.Icc m n, Integrable (fun ω ↦ Real.exp (Z k ω)) μ)
    (hmean : ∀ k ∈ Finset.Icc m n, μ[ν k | ℱ (k - 1)] =ᵐ[μ] 0)
    (hsubg : ∀ k ∈ Finset.Icc m n,
      μ[fun ω ↦ Real.exp (Z k ω) | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    (hsq : ∀ k ∈ Finset.Icc m n, ∀ᵐ ω ∂μ, ν k ω ^ 2 ≤ σ k ^ 2 * Z k ω)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    μ.real {ω | Λ * Real.sqrt (∑ k ∈ Finset.Icc m n, σ k ^ 2) <
      ∑ k ∈ Finset.Icc m n, ν k ω} ≤ Real.exp (-Λ ^ 2 / 3) := by
  let S : ℝ := ∑ k ∈ Finset.Icc m n, σ k ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ sq_nonneg (σ k)
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hσ_zero : ∀ k ∈ Finset.Icc m n, σ k = 0 := fun k hk ↦ by
      have hsq0 : σ k ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (σ j))).mp hS0.symm k hk
      exact sq_eq_zero_iff.mp hsq0
    have hν_ae_zero : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc m n, ν k ω = 0 := by
      rw [eventually_all_finset]
      intro k hk
      filter_upwards [hsq k hk] with ω hω
      rw [hσ_zero k hk] at hω
      nlinarith
    have hnull : μ {ω | Λ * Real.sqrt S < ∑ k ∈ Finset.Icc m n, ν k ω} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hν_ae_zero] with ω hω
      rw [← hS0, Real.sqrt_zero, mul_zero, Finset.sum_eq_zero hω]
      exact lt_irrefl 0
    have hreal0 : μ.real {ω | Λ * Real.sqrt S < ∑ k ∈ Finset.Icc m n, ν k ω} = 0 := by
      simp [Measure.real, hnull]
    rw [hreal0]
    exact (Real.exp_pos _).le
  · rcases hΛ.eq_or_lt with rfl | hΛ_pos
    · simp
    · let V : ℝ := Real.sqrt S
      have hV_pos : 0 < V := Real.sqrt_pos.mpr hS_pos
      have hV_sq : V ^ 2 = S := Real.sq_sqrt hS_pos.le
      let t : ℝ := 2 * Λ / (3 * V)
      have ht_pos : 0 < t := div_pos (by positivity) (by positivity)
      rcases integrable_and_integral_exp_mul_sum_Icc_le hm n ht_pos.le hσ hν_adapt hZ_nn hZ_int
          hmean hsubg hsq with ⟨hexp_int, hexp_le⟩
      have hsub_event : {ω | Λ * V < ∑ k ∈ Finset.Icc m n, ν k ω} ⊆
          {ω | Real.exp (t * (Λ * V)) ≤ Real.exp (t * ∑ k ∈ Finset.Icc m n, ν k ω)} := by
        intro ω hω
        rw [Set.mem_ofPred_eq] at hω ⊢
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le ht_pos.le)
      have hmarkov : Real.exp (t * (Λ * V)) *
          μ.real {ω | Real.exp (t * (Λ * V)) ≤ Real.exp (t * ∑ k ∈ Finset.Icc m n, ν k ω)} ≤
          ∫ ω, Real.exp (t * ∑ k ∈ Finset.Icc m n, ν k ω) ∂μ :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun _ ↦ (Real.exp_pos _).le) hexp_int _
      have hmono : μ.real {ω | Λ * V < ∑ k ∈ Finset.Icc m n, ν k ω} ≤
          μ.real {ω | Real.exp (t * (Λ * V)) ≤ Real.exp (t * ∑ k ∈ Finset.Icc m n, ν k ω)} :=
        measureReal_mono hsub_event
      have hmul_le : Real.exp (t * (Λ * V)) *
          μ.real {ω | Λ * V < ∑ k ∈ Finset.Icc m n, ν k ω} ≤
          Real.exp (3 / 4 * t ^ 2 * S) := by
        calc
          Real.exp (t * (Λ * V)) * μ.real {ω | Λ * V < ∑ k ∈ Finset.Icc m n, ν k ω}
            ≤ Real.exp (t * (Λ * V)) * μ.real
                {ω | Real.exp (t * (Λ * V)) ≤ Real.exp (t * ∑ k ∈ Finset.Icc m n, ν k ω)} :=
              mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
          _ ≤ ∫ ω, Real.exp (t * ∑ k ∈ Finset.Icc m n, ν k ω) ∂μ := hmarkov
          _ ≤ Real.exp (3 / 4 * t ^ 2 * S) := hexp_le
      rw [← le_div_iff₀' (Real.exp_pos (t * (Λ * V)))] at hmul_le
      refine hmul_le.trans_eq ?_
      rw [← Real.exp_sub]
      congr 1
      rw [← hV_sq]
      dsimp only [t]
      field_simp [hV_pos.ne']
      ring

/-- **Sub-Gaussian martingale concentration**: for an adapted martingale difference sequence `ν`
on `Finset.Icc 2 (N + 1)` with positive sub-Gaussian scales `0 < σ k` satisfying
`μ[ν k | ℱ (k - 1)] =ᵐ[μ] 0` and `μ[exp (ν k ^ 2 / σ k ^ 2) | ℱ (k - 1)] ≤ᵐ[μ] exp 1`, every
`Λ ≥ 0` satisfies the upper-tail bound
`μ.real {ω | Λ * √(∑ k ∈ Finset.Icc 2 (N + 1), σ k ^ 2) < ∑ k ∈ Finset.Icc 2 (N + 1), ν k ω}`
at most `exp (-Λ ^ 2 / 3)`. -/
theorem subgaussian_martingale_concentration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {ν : ℕ → Ω → ℝ} {σ : ℕ → ℝ} {N : ℕ}
    (hσ : ∀ k ∈ Finset.Icc 2 (N + 1), 0 < σ k)
    (hν_adapt : ∀ k ∈ Finset.Icc 2 (N + 1), StronglyMeasurable[ℱ k] (ν k))
    (hZ_int : ∀ k ∈ Finset.Icc 2 (N + 1),
      Integrable (fun ω ↦ Real.exp (ν k ω ^ 2 / σ k ^ 2)) μ)
    (hmean : ∀ k ∈ Finset.Icc 2 (N + 1), μ[ν k | ℱ (k - 1)] =ᵐ[μ] 0)
    (hsubg : ∀ k ∈ Finset.Icc 2 (N + 1),
      μ[fun ω ↦ Real.exp (ν k ω ^ 2 / σ k ^ 2) | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    μ.real {ω | Λ * Real.sqrt (∑ k ∈ Finset.Icc 2 (N + 1), σ k ^ 2) <
      ∑ k ∈ Finset.Icc 2 (N + 1), ν k ω} ≤ Real.exp (-Λ ^ 2 / 3) := by
  refine subgaussian_martingale_concentration_of_sq_le (Z := fun k ω ↦ ν k ω ^ 2 / σ k ^ 2)
    (by decide : 1 ≤ 2) (fun k hk ↦ (hσ k hk).le) hν_adapt
    (fun k _ ω ↦ by positivity) hZ_int hmean hsubg
    (fun k hk ↦ ae_of_all μ fun ω ↦ ?_) hΛ
  have hne : σ k ^ 2 ≠ 0 := pow_ne_zero 2 (hσ k hk).ne'
  rw [mul_div_cancel₀ _ hne]

end MartingaleConcentration

/-! ### 4. Orlicz exponential Markov tail bounds -/

section OrliczTailBounds

/-- **Orlicz exponential Markov tail bound**: on a probability space, if `exp Z` is integrable
with `∫ ω, exp (Z ω) ∂μ ≤ exp 1`, then `μ.real {ω | 1 + Λ < Z ω} ≤ exp (-Λ)`. -/
theorem measureReal_gt_one_add_le_exp_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ_int : Integrable (fun ω ↦ Real.exp (Z ω)) μ)
    (hZ_le : ∫ ω, Real.exp (Z ω) ∂μ ≤ Real.exp 1) (Λ : ℝ) :
    μ.real {ω | 1 + Λ < Z ω} ≤ Real.exp (-Λ) := by
  have hsub : {ω | 1 + Λ < Z ω} ⊆ {ω | Real.exp (1 + Λ) ≤ Real.exp (Z ω)} := fun ω hω ↦
    Real.exp_le_exp.mpr (le_of_lt hω)
  have hmono : μ.real {ω | 1 + Λ < Z ω} ≤ μ.real {ω | Real.exp (1 + Λ) ≤ Real.exp (Z ω)} :=
    measureReal_mono hsub
  have hmarkov : Real.exp (1 + Λ) * μ.real {ω | Real.exp (1 + Λ) ≤ Real.exp (Z ω)} ≤
      ∫ ω, Real.exp (Z ω) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun _ ↦ (Real.exp_pos _).le) hZ_int _
  have hmul_le : Real.exp (1 + Λ) * μ.real {ω | 1 + Λ < Z ω} ≤ Real.exp 1 :=
    (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans (hmarkov.trans hZ_le)
  rw [← le_div_iff₀' (Real.exp_pos (1 + Λ))] at hmul_le
  refine hmul_le.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  ring

/-- **Weighted-sum Orlicz exponential Markov tail bound**: on a probability space, if `w` assigns
nonnegative weights on `s : Finset ℕ` and each `Z k` (`k ∈ s`) satisfies
`∫ ω, exp (Z k ω) ∂μ ≤ exp 1`, then
`μ.real {ω | (1 + Λ) * ∑ k ∈ s, w k < ∑ k ∈ s, w k * Z k ω} ≤ exp (-Λ)`. -/
theorem measureReal_sum_mul_gt_le_exp_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ℕ} {w : ℕ → ℝ} {Z : ℕ → Ω → ℝ}
    (hw : ∀ k ∈ s, 0 ≤ w k)
    (hZ_int : ∀ k ∈ s, Integrable (fun ω ↦ Real.exp (Z k ω)) μ)
    (hZ_le : ∀ k ∈ s, ∫ ω, Real.exp (Z k ω) ∂μ ≤ Real.exp 1) (Λ : ℝ) :
    μ.real {ω | (1 + Λ) * (∑ k ∈ s, w k) < ∑ k ∈ s, w k * Z k ω} ≤ Real.exp (-Λ) := by
  let W : ℝ := ∑ k ∈ s, w k
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  rcases hW_nn.eq_or_lt with hW0 | hW_pos
  · have hw_zero : ∀ k ∈ s, w k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0.symm
    have hempty : {ω : Ω | (1 + Λ) * W < ∑ k ∈ s, w k * Z k ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      rw [← hW0, mul_zero, Finset.sum_eq_zero fun k hk ↦ by simp [hw_zero k hk]]
    change μ.real {ω | (1 + Λ) * W < ∑ k ∈ s, w k * Z k ω} ≤ Real.exp (-Λ)
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · let θ : ℕ → ℝ := fun k ↦ w k / W
    have hθ_nn : ∀ k ∈ s, 0 ≤ θ k := fun k hk ↦ div_nonneg (hw k hk) hW_pos.le
    have hθ_sum : ∑ k ∈ s, θ k = 1 := by
      simp only [θ, ← Finset.sum_div]
      exact div_self hW_pos.ne'
    let Y : Ω → ℝ := fun ω ↦ ∑ k ∈ s, θ k * Z k ω
    have hZ_meas : ∀ k ∈ s, AEStronglyMeasurable (Z k) μ := fun k hk ↦ by
      have hlog : Z k = fun ω ↦ Real.log (Real.exp (Z k ω)) := by
        ext ω; exact (Real.log_exp (Z k ω)).symm
      rw [hlog]
      exact (Real.measurable_log.comp_aemeasurable
        (hZ_int k hk).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hY_meas : AEStronglyMeasurable Y μ := by
      refine Finset.aestronglyMeasurable_fun_sum s fun k hk ↦ ?_
      exact (hZ_meas k hk).const_mul (θ k)
    have hexpY_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (Y ω)) μ :=
      Real.continuous_exp.comp_aestronglyMeasurable hY_meas
    have hmaj_int : Integrable (fun ω ↦ ∑ k ∈ s, θ k * Real.exp (Z k ω)) μ :=
      integrable_finsetSum s fun k hk ↦ (hZ_int k hk).const_mul (θ k)
    have hconv_pt : ∀ ω, Real.exp (Y ω) ≤ ∑ k ∈ s, θ k * Real.exp (Z k ω) := fun ω ↦ by
      simpa only [Y, smul_eq_mul] using
        convexOn_exp.map_sum_le hθ_nn hθ_sum (fun k _ ↦ mem_univ (Z k ω))
    have hexpY_int : Integrable (fun ω ↦ Real.exp (Y ω)) μ := by
      refine hmaj_int.mono' hexpY_meas (ae_of_all μ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hconv_pt ω
    have hexpY_le : ∫ ω, Real.exp (Y ω) ∂μ ≤ Real.exp 1 := by
      calc
        ∫ ω, Real.exp (Y ω) ∂μ
          ≤ ∫ ω, ∑ k ∈ s, θ k * Real.exp (Z k ω) ∂μ :=
            integral_mono hexpY_int hmaj_int hconv_pt
        _ = ∑ k ∈ s, ∫ ω, θ k * Real.exp (Z k ω) ∂μ :=
            integral_finsetSum s fun k hk ↦ (hZ_int k hk).const_mul (θ k)
        _ = ∑ k ∈ s, θ k * ∫ ω, Real.exp (Z k ω) ∂μ := by
            refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul (θ k) _
        _ ≤ ∑ k ∈ s, θ k * Real.exp 1 :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hZ_le k hk) (hθ_nn k hk)
        _ = (∑ k ∈ s, θ k) * Real.exp 1 := (Finset.sum_mul _ _ _).symm
        _ = Real.exp 1 := by rw [hθ_sum, one_mul]
    have hevent : {ω : Ω | (1 + Λ) * W < ∑ k ∈ s, w k * Z k ω} = {ω | 1 + Λ < Y ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Y, θ]
      rw [← lt_div_iff₀ hW_pos, Finset.sum_div]
      congr! 2 with k
      ring
    change μ.real {ω | (1 + Λ) * W < ∑ k ∈ s, w k * Z k ω} ≤ Real.exp (-Λ)
    rw [hevent]
    exact measureReal_gt_one_add_le_exp_neg hexpY_int hexpY_le Λ

end OrliczTailBounds

/-! ### 5. Non-vacuity witness -/

section Witness

/-- Concrete two-step filtration on `Bool × Bool`: trivial at times `0` and `1`, revealing the
first coin flip at time `2`, and discrete (`⊤`) from time `3` onward. -/
private def twoCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) where
  seq n := if n ≤ 1 then ⊥
    else if n = 2 then MeasurableSpace.comap Prod.fst inferInstance
    else inferInstance
  mono' i j hij := by
    dsimp only
    split_ifs with h1 h2 h3 h4 <;> try omega
    · exact bot_le
    · exact bot_le
    · exact bot_le
    · exact le_rfl
    · exact measurable_fst.comap_le
    · exact le_rfl
  le' n := by
    split_ifs
    · exact bot_le
    · exact measurable_fst.comap_le
    · exact le_rfl

/-- **Non-vacuity witness for `subgaussian_martingale_concentration`**: on `Bool × Bool` equipped
with the product of two fair Bernoulli laws and a two-step filtration, the independent centered
Rademacher sequence `ν 2 (b₁, b₂) = ±1`, `ν 3 (b₁, b₂) = ±1` has `ν 2 ≠ 0` and `ν 3 ≠ 0`,
satisfies all hypotheses of `subgaussian_martingale_concentration` for `N = 2` with unit scales
`σ k = 1`, and has strictly positive crossing probability at `Λ = 1`. -/
theorem exists_nontrivial_subgaussian_martingale_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (ν : ℕ → Ω → ℝ) (σ : ℕ → ℝ),
      IsProbabilityMeasure μ ∧
      ν 2 ≠ 0 ∧
      ν 3 ≠ 0 ∧
      (∀ k ∈ Finset.Icc 2 (2 + 1), 0 < σ k) ∧
      (∀ k ∈ Finset.Icc 2 (2 + 1), StronglyMeasurable[ℱ k] (ν k)) ∧
      (∀ k ∈ Finset.Icc 2 (2 + 1),
        Integrable (fun ω ↦ Real.exp (ν k ω ^ 2 / σ k ^ 2)) μ) ∧
      (∀ k ∈ Finset.Icc 2 (2 + 1), μ[ν k | ℱ (k - 1)] =ᵐ[μ] 0) ∧
      (∀ k ∈ Finset.Icc 2 (2 + 1),
        μ[fun ω ↦ Real.exp (ν k ω ^ 2 / σ k ^ 2) | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ Real.exp 1) ∧
      0 < μ.real {ω | 1 * Real.sqrt (∑ k ∈ Finset.Icc 2 (2 + 1), σ k ^ 2) <
        ∑ k ∈ Finset.Icc 2 (2 + 1), ν k ω} ∧
      μ.real {ω | 1 * Real.sqrt (∑ k ∈ Finset.Icc 2 (2 + 1), σ k ^ 2) <
        ∑ k ∈ Finset.Icc 2 (2 + 1), ν k ω} ≤ Real.exp (-1 ^ 2 / 3) := by
  let μ₁ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure (Bool × Bool) := μ₁.prod μ₁
  let r : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ν : ℕ → Bool × Bool → ℝ := fun k ω ↦
    if k = 2 then r ω.1 else if k = 3 then r ω.2 else 0
  let σ : ℕ → ℝ := fun _ ↦ 1
  have hr_int_zero : ∫ b, r b ∂μ₁ = 0 := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp only [r, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    norm_num
  have hν2_ne : ν 2 ≠ 0 := by
    intro h0
    have hval := congrFun h0 (true, true)
    simp [ν, r] at hval
  have hν3_ne : ν 3 ≠ 0 := by
    intro h0
    have hval := congrFun h0 (true, true)
    simp [ν, r] at hval
  have hσ_pos : ∀ k ∈ Finset.Icc 2 (2 + 1), 0 < σ k := fun _ _ ↦ zero_lt_one
  have hν_adapt : ∀ k ∈ Finset.Icc 2 (2 + 1), StronglyMeasurable[twoCoinFiltration k] (ν k) := by
    intro k hk
    have hk_cases : k = 2 ∨ k = 3 := by
      rw [Finset.mem_Icc] at hk
      omega
    rcases hk_cases with rfl | rfl
    · have hmeas : Measurable[twoCoinFiltration 2] (ν 2) := by
        have hfst : @Measurable (Bool × Bool) Bool (twoCoinFiltration 2) inferInstance Prod.fst :=
          measurable_iff_comap_le.mpr le_rfl
        exact (measurable_of_countable r).comp hfst
      exact hmeas.stronglyMeasurable
    · change StronglyMeasurable (ν 3)
      exact (measurable_of_countable (ν 3)).stronglyMeasurable
  have hsq_one : ∀ k ∈ Finset.Icc 2 (2 + 1),
      (fun ω ↦ Real.exp (ν k ω ^ 2 / σ k ^ 2)) = fun _ ↦ Real.exp 1 := by
    intro k hk
    ext ⟨b₁, b₂⟩
    have hk_cases : k = 2 ∨ k = 3 := by rw [Finset.mem_Icc] at hk; omega
    rcases hk_cases with rfl | rfl <;> cases b₁ <;> cases b₂ <;> simp [ν, r, σ]
  have hZ_int : ∀ k ∈ Finset.Icc 2 (2 + 1),
      Integrable (fun ω ↦ Real.exp (ν k ω ^ 2 / σ k ^ 2)) μ := by
    intro k hk
    rw [hsq_one k hk]
    exact integrable_const (Real.exp 1)
  have hmean : ∀ k ∈ Finset.Icc 2 (2 + 1),
      μ[ν k | twoCoinFiltration (k - 1)] =ᵐ[μ] 0 := by
    intro k hk
    have hk_cases : k = 2 ∨ k = 3 := by rw [Finset.mem_Icc] at hk; omega
    rcases hk_cases with rfl | rfl
    · change μ[ν 2 | twoCoinFiltration 1] =ᵐ[μ] 0
      have hbot : twoCoinFiltration 1 = ⊥ := rfl
      rw [hbot, condExp_bot]
      have hint2 : ∫ ω, ν 2 ω ∂μ = 0 := by
        have heq2 : ∀ ω : Bool × Bool, ν 2 ω = r ω.1 * (1 : ℝ) := fun ω ↦ by simp [ν]
        simp_rw [heq2, μ]
        rw [integral_prod_mul (f := r) (g := fun _ ↦ (1 : ℝ)), hr_int_zero, zero_mul]
      rw [hint2]
      rfl
    · change μ[ν 3 | twoCoinFiltration 2] =ᵐ[μ] 0
      symm
      refine ae_eq_condExp_of_forall_setIntegral_eq (twoCoinFiltration.le 2) Integrable.of_finite
        (fun s _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero
      change MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] s at hs
      rcases hs with ⟨t, -, rfl⟩
      have ht_meas : MeasurableSet (Prod.fst ⁻¹' t : Set (Bool × Bool)) :=
        measurable_fst (DiscreteMeasurableSpace.forall_measurableSet t)
      simp only [Pi.zero_apply, integral_zero]
      rw [← integral_indicator ht_meas]
      have hind_eq : ∀ ω : Bool × Bool, (Prod.fst ⁻¹' t).indicator (ν 3) ω =
          (t.indicator (fun _ ↦ (1 : ℝ)) ω.1) * r ω.2 := fun ⟨b₁, b₂⟩ ↦ by
        by_cases hb : b₁ ∈ t <;> simp [Set.indicator, hb, ν, r]
      simp_rw [hind_eq, μ]
      rw [integral_prod_mul, hr_int_zero, mul_zero]
  have hsubg : ∀ k ∈ Finset.Icc 2 (2 + 1),
      μ[fun ω ↦ Real.exp (ν k ω ^ 2 / σ k ^ 2) | twoCoinFiltration (k - 1)] ≤ᵐ[μ]
        fun _ ↦ Real.exp 1 := by
    intro k hk
    rw [hsq_one k hk, condExp_const (twoCoinFiltration.le (k - 1)) (Real.exp 1)]
  have htail_pos : 0 < μ.real {ω | 1 * Real.sqrt (∑ k ∈ Finset.Icc 2 (2 + 1), σ k ^ 2) <
      ∑ k ∈ Finset.Icc 2 (2 + 1), ν k ω} := by
    have hIcc : Finset.Icc 2 (2 + 1) = {2, 3} := by decide
    have hsum_σ : ∑ k ∈ Finset.Icc 2 (2 + 1), σ k ^ 2 = 2 := by
      rw [hIcc]
      norm_num [σ]
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hset : {ω : Bool × Bool | 1 * Real.sqrt (∑ k ∈ Finset.Icc 2 (2 + 1), σ k ^ 2) <
        ∑ k ∈ Finset.Icc 2 (2 + 1), ν k ω} = {(true, true)} := by
      rw [hsum_σ, one_mul, hIcc]
      ext ⟨b₁, b₂⟩
      simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
        Finset.sum_singleton, Set.mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
      cases b₁ <;> cases b₂ <;> simp only [ν, r, Nat.reduceEqDiff, ↓reduceIte,
        Bool.false_eq_true, and_self, and_false, false_and]
      · exact ⟨fun h ↦ by linarith, False.elim⟩
      · exact ⟨fun h ↦ by linarith, False.elim⟩
      · exact ⟨fun h ↦ by linarith, False.elim⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ by linarith⟩
    rw [hset]
    have hprod_eq : ({(true, true)} : Set (Bool × Bool)) = ({true} : Set Bool) ×ˢ {true} := by
      ext ⟨b₁, b₂⟩; simp
    have htrue_real : μ₁.real {true} = 1 / 2 :=
      ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
        (p := ⟨1 / 2, by constructor <;> norm_num⟩) (measurableSet_singleton true)
        (mem_singleton true) (by decide)
    rw [measureReal_def, hprod_eq, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, htrue_real]
    norm_num
  have hconc := subgaussian_martingale_concentration (μ := μ) hσ_pos hν_adapt hZ_int hmean hsubg
    (Λ := 1) zero_le_one
  exact ⟨Bool × Bool, inferInstance, μ, twoCoinFiltration, ν, σ,
    inferInstance, hν2_ne, hν3_ne, hσ_pos, hν_adapt, hZ_int, hmean, hsubg, htail_pos, hconc⟩

end Witness

end Papers.arxiv_2604_06525
