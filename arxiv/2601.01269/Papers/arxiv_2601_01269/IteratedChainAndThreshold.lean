module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valerii Kremnev, "Critical volatility
   threshold for log-normal to power-law transition", arXiv:2601.01269 (v1),
   https://arxiv.org/abs/2601.01269. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01269.BlackScholesAndRectification
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import PaperLib.Probability.Distributions.RectifiedGaussian.Univariate
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Iterated Options, Geometric Regime, and Critical Volatility Threshold (Sections 3–5, 6.1)

Formalization of Sections 3, 4, 5, and 6.1 of Valerii Kremnev's *Critical Volatility Threshold
for Log-Normal to Power-Law Transition* (`arXiv:2601.01269v1`):

1. **General and self-similar iteration schemes (Sections 3.1–3.3)**: defines the mean recursion
   `iteratedMean σSeq μ₀ n`, proves `μ_{n+1} = (σ_n / √(2π)) * g(μ_n / σ_n)`, derives the
   normalized recursion `w_{n+1} = g(α_n * w_n)` (specializing to `w_{n+1} = g(α * w_n)` under
   constant inter-stage volatility ratio `r = σ_n / σ_{n+1}`, `α = r / √(2π)`), and establishes
   the pure self-similar iteration `w_{n+1} = g(w_n)` when `α = 1` (`r = √(2π)`).
2. **Recentered ATM case and geometric regime (Sections 4.1–4.3)**: introduces the strike shift
   `s_n`, proves `z_n^s = 0` and `𝔼_n^s[Y] = σ_n / √(2π)` when `s_n = μ_n`, and under constant
   percentage volatility `σ_n = σ * μ_n` establishes the geometric progression `μ_n = μ_1 * β^n`
   with `β = σ / √(2π)` (note: `0`-indexed `n` corresponds to 1-indexed stage `n + 1`).
3. **Convergence, critical volatility `σ* = √(2π)`, and closed-form sum (Sections 5.1–5.3, 6.1)**:
   proves `Summable (fun n ↦ μ₁ * β ^ n)` iff `σ < √(2π)` (for `μ₁ > 0`, `σ ≥ 0`), derives the
   exact infinite sum `∑' n, μ₁ * β ^ n = μ₁ * √(2π) / (√(2π) - σ)`, and shows exponential
   growth (`Tendsto atTop atTop`) and divergence (`¬ Summable`) when `σ > √(2π)`.

## Main declarations

* `Papers.arxiv_2601_01269.iteratedMean`: unshifted rectified-Gaussian mean sequence `μ_n`.
* `Papers.arxiv_2601_01269.iteratedGain`: normalized sequence `w_n = g(z_n)`.
* `Papers.arxiv_2601_01269.iteratedGain_succ_constRatio`: `w_{n+1} = g(α * w_n)`.
* `Papers.arxiv_2601_01269.iteratedGain_selfSimilar`: `w_{n+1} = g(w_n)` for `α = 1`.
* `Papers.arxiv_2601_01269.shiftedRectifiedExpectation`: shifted expectation
  `𝔼[max(X - s, 0)]`.
* `Papers.arxiv_2601_01269.shiftedRectifiedExpectation_atm`: `𝔼[max(X - μ, 0)] = σ / √(2π)`.
* `Papers.arxiv_2601_01269.criticalVolatility`: `σ* = √(2π)`.
* `Papers.arxiv_2601_01269.unconditionalGrowthRatio`: `β = σ / √(2π)`.
* `Papers.arxiv_2601_01269.atmChainMean`: geometric sequence `μ₁ * β ^ n`.
* `Papers.arxiv_2601_01269.summable_atmChainMean_iff`: convergence iff `σ < √(2π)`.
* `Papers.arxiv_2601_01269.tsum_atmChainMean_eq`: closed-form sum
  `μ₁ * √(2π) / (√(2π) - σ)`.
* `Papers.arxiv_2601_01269.tendsto_atmChainMean_atTop`: exponential divergence for `σ > √(2π)`.

## Source correspondence

* `main.tex`:
  - Section 3.1 (`#the-iteration-scheme`): `iteratedMean`, `iteratedMean_succ`.
  - Section 3.2 (`#general-recursion`): `iteratedGain`, `iteratedGain_succ`,
    `iteratedGain_succ_constRatio`.
  - Section 3.3 (`#the-self-similar-case`): `iteratedGain_selfSimilar`.
  - Sections 4.1–4.3 (`#the-recentered-atm-case`): `shiftedRectifiedExpectation`,
    `shiftedRectifiedExpectation_atm`, `atmGeometricMean`, `atmChainMean`, `atmChainMean_eq`.
  - Sections 5.1–5.3 (`#convergence-and-the-critical-threshold`): `criticalVolatility`,
    `unconditionalGrowthRatio`, `summable_atmChainMean_iff`, `tsum_atmChainMean_eq`.
  - Section 6.1 (`#exponential-growth-in-the-supercritical-regime`): `tendsto_atmChainMean_atTop`,
    `not_summable_atmChainMean_of_gt`.

## Formalization Notes

None for Sections 3–5 and 6.1 (`main.tex` lines 401–584).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2601_01269

/-! ### Section 3: Unshifted Iterated Options and Self-Similar Recursion -/

section UnshiftedIteration

/-- **Section 3.1**: mean sequence `μ_n` defined by feeding the rectified Gaussian expectation of
`N(μ_n, σ_n²)` into stage `n + 1`: `μ_{n+1} = E[max(X_n, 0)]` where `X_n ~ N(μ_n, (σSeq n)²)`. -/
def iteratedMean (σSeq : ℕ → ℝ) (μ₀ : ℝ) : ℕ → ℝ
  | 0 => μ₀
  | n + 1 => rectifiedGaussianExpectation (iteratedMean σSeq μ₀ n) (σSeq n)

/-- Base case `iteratedMean σSeq μ₀ 0 = μ₀`. -/
@[simp]
theorem iteratedMean_zero (σSeq : ℕ → ℝ) (μ₀ : ℝ) :
    iteratedMean σSeq μ₀ 0 = μ₀ := by
  unfold iteratedMean
  rfl

/-- Step recurrence for `iteratedMean`. -/
@[simp]
theorem iteratedMean_succ (σSeq : ℕ → ℝ) (μ₀ : ℝ) (n : ℕ) :
    iteratedMean σSeq μ₀ (n + 1) =
      rectifiedGaussianExpectation (iteratedMean σSeq μ₀ n) (σSeq n) := by
  conv_lhs => unfold iteratedMean

/-- Closed form of one iteration step in terms of `rectifiedGain` when `σSeq n > 0`:
`μ_{n+1} = (σ_n / √(2π)) * g(μ_n / σ_n)`. -/
theorem iteratedMean_succ_eq (σSeq : ℕ → ℝ) (μ₀ : ℝ) {n : ℕ} (hσ : 0 < σSeq n) :
    iteratedMean σSeq μ₀ (n + 1) =
      σSeq n / √(2 * π) * rectifiedGain (iteratedMean σSeq μ₀ n / σSeq n) := by
  rw [iteratedMean_succ]
  exact rectifiedGaussianExpectation_eq_rectifiedGain (iteratedMean σSeq μ₀ n) hσ

/-- **Section 3.2**: the sequence `w_n = g(z_n)` with `z_n = μ_n / σ_n`. -/
def iteratedGain (σSeq : ℕ → ℝ) (μ₀ : ℕ → ℝ) (n : ℕ) : ℝ :=
  rectifiedGain (μ₀ n / σSeq n)

/-- Definitional unfolding of `iteratedGain`. -/
theorem iteratedGain_def (σSeq : ℕ → ℝ) (μ₀ : ℕ → ℝ) (n : ℕ) :
    iteratedGain σSeq μ₀ n = rectifiedGain (μ₀ n / σSeq n) := by
  unfold iteratedGain
  rfl

/-- General normalized recursion: `z_{n+1} = (σ_n / σ_{n+1}) / √(2π) * w_n` and
`w_{n+1} = g((σ_n / σ_{n+1}) / √(2π) * w_n)` whenever `σ_n > 0` and `σ_{n+1} ≠ 0`. -/
theorem iteratedGain_succ {σSeq : ℕ → ℝ} {μ₀ : ℝ} {n : ℕ}
    (hσn : 0 < σSeq n) (hσn1 : σSeq (n + 1) ≠ 0) :
    iteratedGain σSeq (iteratedMean σSeq μ₀) (n + 1) =
      rectifiedGain ((σSeq n / σSeq (n + 1)) / √(2 * π) *
        iteratedGain σSeq (iteratedMean σSeq μ₀) n) := by
  rw [iteratedGain_def, iteratedGain_def, iteratedMean_succ_eq σSeq μ₀ hσn]
  congr 1
  field_simp [hσn1]

/-- Constant volatility ratio specialization (`σ_n / σ_{n+1} = r`): letting `α = r / √(2π)`,
the normalized sequence satisfies the autonomous recursion `w_{n+1} = g(α * w_n)`. -/
theorem iteratedGain_succ_constRatio {σSeq : ℕ → ℝ} {μ₀ r : ℝ}
    (hσ : ∀ n : ℕ, 0 < σSeq n) (hratio : ∀ n : ℕ, σSeq n / σSeq (n + 1) = r) (n : ℕ) :
    iteratedGain σSeq (iteratedMean σSeq μ₀) (n + 1) =
      rectifiedGain (r / √(2 * π) * iteratedGain σSeq (iteratedMean σSeq μ₀) n) := by
  rw [iteratedGain_succ (hσ n) (hσ (n + 1)).ne', hratio n]

/-- **Section 3.3 (Self-Similar Case)**: when `α = 1` (equivalently `σ_n = √(2π) * σ_{n+1}`),
the recursion reduces to pure iteration `w_{n+1} = g(w_n)`. -/
theorem iteratedGain_selfSimilar {σSeq : ℕ → ℝ} {μ₀ : ℝ}
    (hσ : ∀ n : ℕ, 0 < σSeq n) (hself : ∀ n : ℕ, σSeq n = √(2 * π) * σSeq (n + 1)) (n : ℕ) :
    iteratedGain σSeq (iteratedMean σSeq μ₀) (n + 1) =
      rectifiedGain (iteratedGain σSeq (iteratedMean σSeq μ₀) n) := by
  have hratio : ∀ k : ℕ, σSeq k / σSeq (k + 1) = √(2 * π) := fun k ↦ by
    rw [hself k]
    field_simp [(hσ (k + 1)).ne']
  rw [iteratedGain_succ_constRatio hσ hratio n, div_self (Real.sqrt_pos.mpr (by positivity)).ne',
    one_mul]

/-- The ratio `w_n / w_{n+1}` in the self-similar regime equals `w_n / g(w_n)`. -/
theorem iteratedGain_selfSimilar_ratio {σSeq : ℕ → ℝ} {μ₀ : ℝ}
    (hσ : ∀ n : ℕ, 0 < σSeq n) (hself : ∀ n : ℕ, σSeq n = √(2 * π) * σSeq (n + 1)) (n : ℕ) :
    iteratedGain σSeq (iteratedMean σSeq μ₀) n /
        iteratedGain σSeq (iteratedMean σSeq μ₀) (n + 1) =
      iteratedGain σSeq (iteratedMean σSeq μ₀) n /
        rectifiedGain (iteratedGain σSeq (iteratedMean σSeq μ₀) n) := by
  rw [iteratedGain_selfSimilar hσ hself n]

end UnshiftedIteration

/-! ### Sections 4–5 & 6.1: Recentered ATM Case, Geometric Regime, and Critical Volatility -/

section GeometricRegime

/-- **Section 4.1**: expected rectified payout of `X ~ N(μ, σ²)` struck/recentered at `s`:
`𝔼_n^s[Y] = 𝔼[max(X - s, 0)]`, modeled by shifting `X` to `N(μ - s, σ²)`. -/
def shiftedRectifiedExpectation (μ s σ : ℝ) : ℝ :=
  ∫ x : ℝ, max (x - s) 0 ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)

/-- Shifting `X ~ N(μ, σ²)` by `s` reduces `shiftedRectifiedExpectation μ s σ` to
`rectifiedGaussianExpectation (μ - s) σ`. -/
theorem shiftedRectifiedExpectation_eq (μ s σ : ℝ) :
    shiftedRectifiedExpectation μ s σ = rectifiedGaussianExpectation (μ - s) σ := by
  unfold shiftedRectifiedExpectation
  rw [rectifiedGaussianExpectation_def]
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hmap : gaussianReal (μ - s) v = (gaussianReal μ v).map (fun x : ℝ ↦ x - s) :=
    (gaussianReal_map_sub_const s).symm
  change ∫ x : ℝ, max (x - s) 0 ∂(gaussianReal μ v) =
    ∫ x : ℝ, max x 0 ∂(gaussianReal (μ - s) v)
  rw [hmap, integral_map (by fun_prop)
    ((by fun_prop : Continuous fun x : ℝ ↦ max x 0).aestronglyMeasurable)]

/-- **Section 4.1–4.2 (ATM Recentering)**: when the strike equals the mean (`s = μ`), the
standardized parameter `z^s = (μ - s) / σ = 0`, and for `σ > 0` the expected rectified payout is
`𝔼_n^s[Y] = σ / √(2π)`. -/
@[simp]
theorem shiftedRectifiedExpectation_atm (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    shiftedRectifiedExpectation μ μ σ = σ / √(2 * π) := by
  rw [shiftedRectifiedExpectation_eq, sub_self, rectifiedGaussianExpectation_eq_rectifiedGain 0 hσ,
    zero_div, rectifiedGain_zero, mul_one]

/-- **Section 5.2**: the unconditional critical volatility threshold `σ* = √(2π)`. -/
def criticalVolatility : ℝ := √(2 * π)

/-- Definitional unfolding of `criticalVolatility`. -/
theorem criticalVolatility_def : criticalVolatility = √(2 * π) := by
  unfold criticalVolatility
  rfl

/-- `criticalVolatility` is strictly positive. -/
theorem criticalVolatility_pos : 0 < criticalVolatility := by
  rw [criticalVolatility_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- **Section 4.3**: unconditional geometric growth factor `β = σ / √(2π)`. -/
def unconditionalGrowthRatio (σ : ℝ) : ℝ := σ / √(2 * π)

/-- Definitional unfolding of `unconditionalGrowthRatio`. -/
theorem unconditionalGrowthRatio_def (σ : ℝ) :
    unconditionalGrowthRatio σ = σ / √(2 * π) := by
  unfold unconditionalGrowthRatio
  rfl

/-- Characterization `β < 1 ↔ σ < √(2π)`. -/
theorem unconditionalGrowthRatio_lt_one_iff (σ : ℝ) :
    unconditionalGrowthRatio σ < 1 ↔ σ < criticalVolatility := by
  rw [unconditionalGrowthRatio_def, criticalVolatility_def,
    div_lt_one (Real.sqrt_pos.mpr (by positivity))]

/-- Characterization `β = 1 ↔ σ = √(2π)`. -/
theorem unconditionalGrowthRatio_eq_one_iff (σ : ℝ) :
    unconditionalGrowthRatio σ = 1 ↔ σ = criticalVolatility := by
  rw [unconditionalGrowthRatio_def, criticalVolatility_def,
    div_eq_one_iff_eq (Real.sqrt_pos.mpr (by positivity)).ne']

/-- Characterization `1 < β ↔ √(2π) < σ`. -/
theorem one_lt_unconditionalGrowthRatio_iff (σ : ℝ) :
    1 < unconditionalGrowthRatio σ ↔ criticalVolatility < σ := by
  rw [unconditionalGrowthRatio_def, criticalVolatility_def,
    one_lt_div (Real.sqrt_pos.mpr (by positivity))]

/-- **Section 4.3**: recursive expected values
`μ_{n+1} = shiftedRectifiedExpectation μ_n μ_n (σ * μ_n)` with constant percentage volatility
`σ > 0` (`μ_0 = μ₁ ≥ 0`). Here `0`-indexed `n` corresponds to 1-indexed stage `n + 1`. -/
def atmGeometricMean (σ μ₁ : ℝ) : ℕ → ℝ
  | 0 => μ₁
  | n + 1 => shiftedRectifiedExpectation (atmGeometricMean σ μ₁ n) (atmGeometricMean σ μ₁ n)
      (σ * atmGeometricMean σ μ₁ n)

/-- Closed-form geometric formula `μ_{n+1} = μ₁ * β^n` for `0`-indexed `n` when `σ > 0` and
`μ₁ > 0`. -/
theorem atmGeometricMean_eq {σ μ₁ : ℝ} (hσ : 0 < σ) (hμ₁ : 0 < μ₁) (n : ℕ) :
    atmGeometricMean σ μ₁ n = μ₁ * (unconditionalGrowthRatio σ) ^ n := by
  induction n with
  | zero =>
    unfold atmGeometricMean
    simp
  | succ k ih =>
    have hpos_k : 0 < atmGeometricMean σ μ₁ k := by
      rw [ih]
      exact mul_pos hμ₁ (pow_pos (div_pos hσ criticalVolatility_pos) k)
    conv_lhs => unfold atmGeometricMean
    rw [shiftedRectifiedExpectation_atm _ (mul_pos hσ hpos_k), ih,
      unconditionalGrowthRatio_def, pow_succ]
    ring

/-- Explicit geometric chain terms `μ₁ * (σ / √(2π)) ^ n` (`0`-indexed `n`, i.e., stage `n + 1`). -/
def atmChainMean (σ μ₁ : ℝ) (n : ℕ) : ℝ :=
  μ₁ * (unconditionalGrowthRatio σ) ^ n

/-- Definitional unfolding of `atmChainMean`. -/
theorem atmChainMean_def (σ μ₁ : ℝ) (n : ℕ) :
    atmChainMean σ μ₁ n = μ₁ * (unconditionalGrowthRatio σ) ^ n := by
  unfold atmChainMean
  rfl

/-- `atmGeometricMean` coincides with `atmChainMean` whenever `σ > 0` and `μ₁ > 0`. -/
theorem atmGeometricMean_eq_atmChainMean {σ μ₁ : ℝ} (hσ : 0 < σ) (hμ₁ : 0 < μ₁) (n : ℕ) :
    atmGeometricMean σ μ₁ n = atmChainMean σ μ₁ n :=
  atmGeometricMean_eq hσ hμ₁ n

/-- **Section 5.1–5.2**: for `μ₁ > 0` and `σ ≥ 0`, the infinite ATM option chain sum converges
if and only if `σ < σ* = √(2π)`. -/
theorem summable_atmChainMean_iff {σ μ₁ : ℝ} (hσ : 0 ≤ σ) (hμ₁ : 0 < μ₁) :
    Summable (atmChainMean σ μ₁) ↔ σ < criticalVolatility := by
  have hfn : atmChainMean σ μ₁ = fun n : ℕ ↦ μ₁ * (unconditionalGrowthRatio σ) ^ n :=
    funext (atmChainMean_def σ μ₁)
  have hβ0 : 0 ≤ unconditionalGrowthRatio σ := by
    rw [unconditionalGrowthRatio_def]
    exact div_nonneg hσ (Real.sqrt_pos.mpr (by positivity)).le
  rw [hfn, summable_mul_left_iff hμ₁.ne', summable_geometric_iff_norm_lt_one,
    Real.norm_of_nonneg hβ0, unconditionalGrowthRatio_lt_one_iff]

/-- **Section 5.3**: in the subcritical regime `0 ≤ σ < √(2π)`, the infinite ATM chain has exact
closed-form sum `∑' n, μ₁ * β ^ n = μ₁ * √(2π) / (√(2π) - σ)`. -/
theorem tsum_atmChainMean_eq {σ μ₁ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < criticalVolatility) :
    ∑' n : ℕ, atmChainMean σ μ₁ n = μ₁ * √(2 * π) / (√(2 * π) - σ) := by
  have hβ0 : 0 ≤ unconditionalGrowthRatio σ := div_nonneg hσ0 criticalVolatility_pos.le
  have hβ1 : unconditionalGrowthRatio σ < 1 := (unconditionalGrowthRatio_lt_one_iff σ).mpr hσ
  have hfn : atmChainMean σ μ₁ = fun n : ℕ ↦ μ₁ * (unconditionalGrowthRatio σ) ^ n :=
    funext (atmChainMean_def σ μ₁)
  rw [hfn, tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1, unconditionalGrowthRatio_def]
  have hpos : 0 < √(2 * π) := criticalVolatility_pos
  have hdiff : √(2 * π) - σ ≠ 0 := sub_ne_zero.mpr hσ.ne'
  field_simp [hpos.ne', hdiff]

/-- **Section 5.3 (finite partial sums)**: `∑ n ∈ Finset.range N, μ₁ * β ^ n` equals
`μ₁ * (1 - β ^ N) / (1 - β)` whenever `σ ≠ √(2π)`. -/
theorem sum_range_atmChainMean_eq {σ : ℝ} (hσ : σ ≠ criticalVolatility) (μ₁ : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, atmChainMean σ μ₁ n =
      μ₁ * (1 - (unconditionalGrowthRatio σ) ^ N) / (1 - unconditionalGrowthRatio σ) := by
  have hβ : unconditionalGrowthRatio σ ≠ 1 := by
    intro h
    exact hσ ((unconditionalGrowthRatio_eq_one_iff σ).mp h)
  simp_rw [atmChainMean_def]
  rw [← Finset.mul_sum, geom_sum_eq hβ]
  have hsub : unconditionalGrowthRatio σ - 1 ≠ 0 := sub_ne_zero.mpr hβ
  have hsub' : 1 - unconditionalGrowthRatio σ ≠ 0 := sub_ne_zero.mpr hβ.symm
  field_simp [hsub, hsub']
  ring

/-- **Section 6.1 (Supercritical Regime)**: when `σ > √(2π)` and `μ₁ > 0`, expected values grow
exponentially to `+∞`. -/
theorem tendsto_atmChainMean_atTop {σ μ₁ : ℝ} (hσ : criticalVolatility < σ) (hμ₁ : 0 < μ₁) :
    Tendsto (atmChainMean σ μ₁) atTop atTop := by
  have hβ : 1 < unconditionalGrowthRatio σ := (one_lt_unconditionalGrowthRatio_iff σ).mpr hσ
  have hfn : atmChainMean σ μ₁ = fun n : ℕ ↦ μ₁ * (unconditionalGrowthRatio σ) ^ n :=
    funext (atmChainMean_def σ μ₁)
  rw [hfn]
  exact (tendsto_pow_atTop_atTop_of_one_lt hβ).const_mul_atTop hμ₁

/-- **Section 6.1 (Supercritical Divergence)**: when `σ ≥ √(2π)` and `μ₁ > 0`, the infinite ATM
option chain diverges (`¬ Summable`). -/
theorem not_summable_atmChainMean_of_le {σ μ₁ : ℝ} (hσ : criticalVolatility ≤ σ) (hμ₁ : 0 < μ₁) :
    ¬ Summable (atmChainMean σ μ₁) := by
  have hnn : 0 ≤ σ := criticalVolatility_pos.le.trans hσ
  rw [summable_atmChainMean_iff hnn hμ₁]
  exact not_lt.mpr hσ

/-- **Critical Regime (Section 4.3 / 8.1)**: at `σ = √(2π)`, `atmChainMean` is constant equal to
`μ₁` (`β = 1`). -/
@[simp]
theorem atmChainMean_critical (μ₁ : ℝ) (n : ℕ) :
    atmChainMean criticalVolatility μ₁ n = μ₁ := by
  rw [atmChainMean_def, (unconditionalGrowthRatio_eq_one_iff _).mpr rfl, one_pow, mul_one]

end GeometricRegime

end Papers.arxiv_2601_01269
