module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Carles Falcó, Ruth E.
   Baker, "An Optimal Control Approach to Nonlinear Wave Speed Selection in Reaction-Diffusion
   Equations", arXiv:2603.17601 (v1), https://arxiv.org/abs/2603.17601v1, DOI:
   https://doi.org/10.1137/26m186345x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17601.TwoSpeciesWeakCoupling

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Boundedness of the Adjoint Contribution and Weak-Coupling Residual Bounds

Formalizes Appendix A (`\label{app:reg}`, lines 902–925) and the weak-coupling cubic optimality
residual estimates of Section 4 (lines 683, 697–701) of `arXiv:2603.17601v1`
(`main.tex`) under standard Lean axioms.

## Main declarations

- Power-ratio and kernel bounds: `one_sub_rpow_le_powerRatioTest`, `powerRatioTest_le_rpow_neg`,
  `mul_one_sub_rpow_le_powerRatioTestNegDeriv`,
  `powerRatioTestNegDeriv_le_mul_rpow_neg_of_one_le`,
  `tendsto_powerRatioTestNegDeriv_div_rpow_atTop_of_lt_one`,
  `powerRatioTestNegDeriv_mul_sq_le_mul_rpow_neg`, `intervalIntegrable_rpow_neg_of_mem_Ioc`,
  `mul_integral_rpow_neg_le_one_sub`, `mul_integral_rpow_neg_le_one`,
  `integral_sq_mul_one_sub_sq_zero_one`, `mul_integral_sq_mul_one_sub_sq_le`.
- Cubic residual, adjoint bounds, and benchmark: `twoSpeciesCubicResidual`,
  `IsTwoSpeciesOptimalitySystem.twoSpeciesCubicResidual_eq_zero`,
  `twoSpeciesCubicResidual_optimalSlope`, `twoSpeciesOptimalSlope_powerRatioTest_le`,
  `abs_mul_adjoint_le_at_optimalSlope`, `bddAbove_abs_mul_adjoint_at_optimalSlope`,
  `sSup_abs_mul_adjoint_le_at_optimalSlope`, `abs_twoSpeciesCubicResidual_le_at_optimalSlope`,
  `mul_perturbation_sq_sub_eq`, `abs_mul_adjoint_le_of_perturbation`,
  `abs_twoSpeciesCubicResidual_le_of_perturbation`, `mul_undividedSlope_sq_sub_eq`,
  `abs_mul_adjoint_le_sq_kernel_add_rpow`, `twoSpeciesWeakCoupling_benchmark`.

## Source correspondence

- `\label{app:reg}` test-function and kernel bounds (lines 905–919): Section 1.
- `\label{eq: oc 2species v}` adjoint and cubic residual bounds (lines 683, 697–701, 903,
  915–925): Sections 2 and 3.

## Formalization Notes

- **README.md#formalization-notes Item 11 (`\label{app:reg}`, line 911 of `arXiv:2603.17601v1`)**:
  For the power-ratio
  family `φ_β(u₁) = ((1 - u₁) / u₁) ^ β` (`ϕ_β = -φ_β'`, `β ∈ (0, 2)`), `ϕ ≤ a₄ u₁ ^ (-β - 1)` on
  line 911 holds for `1 ≤ β` (`powerRatioTestNegDeriv_le_mul_rpow_neg_of_one_le`) but fails for
  `β ∈ (0, 1)` since `ϕ_β(u₁) / u₁ ^ (-β - 1) → +∞` as `u₁ → 1⁻`
  (`tendsto_powerRatioTestNegDeriv_div_rpow_atTop_of_lt_one`); for
  `|δv(q)| ≤ M_δ * ε * q * (1 - q)`, `ϕ_β(q) * q² * (1 - q)² ≤ β * q ^ (-β)` yields the uniform
  `O(ν)` and `O(ε)` bounds across all `β ∈ (0, 2)` (`powerRatioTestNegDeriv_mul_sq_le_mul_rpow_neg`,
  `abs_twoSpeciesCubicResidual_le_of_perturbation`).
-/

public section

namespace Papers.arxiv_2603_17601

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Power-ratio test-function bounds and uniform kernel integral estimates -/

section RegularityAndKernelBounds

/-- For `0 ≤ β` and `u₁ ∈ (0, 1)`, `(1 - u₁) ^ β ≤ powerRatioTest β u₁`. -/
theorem one_sub_rpow_le_powerRatioTest {β u₁ : ℝ} (hβ : 0 ≤ β) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) :
    (1 - u₁) ^ β ≤ powerRatioTest β u₁ := by
  rw [powerRatioTest_eq_mul_rpow β hu₁]
  nlinarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu₁.1 hu₁.2.le (neg_nonpos.mpr hβ),
    Real.rpow_nonneg (sub_pos.mpr hu₁.2).le β]

/-- For `0 ≤ β` and `u₁ ∈ (0, 1)`, `powerRatioTest β u₁ ≤ u₁ ^ (-β)`. -/
theorem powerRatioTest_le_rpow_neg {β u₁ : ℝ} (hβ : 0 ≤ β) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) :
    powerRatioTest β u₁ ≤ u₁ ^ (-β) := by
  rw [powerRatioTest_eq_mul_rpow β hu₁]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hu₁.1.le (-β))
    (Real.rpow_le_one (sub_pos.mpr hu₁.2).le (by linarith [hu₁.1]) hβ)

/-- For `0 ≤ β` and `u₁ ∈ (0, 1)`, `β * (1 - u₁) ^ (β - 1) ≤ powerRatioTestNegDeriv β u₁`. -/
theorem mul_one_sub_rpow_le_powerRatioTestNegDeriv {β u₁ : ℝ} (hβ : 0 ≤ β)
    (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) : β * (1 - u₁) ^ (β - 1) ≤ powerRatioTestNegDeriv β u₁ := by
  rw [powerRatioTestNegDeriv_apply]
  nlinarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu₁.1 hu₁.2.le (z := -β - 1)
    (by linarith), mul_nonneg hβ (Real.rpow_nonneg (sub_pos.mpr hu₁.2).le (β - 1))]

/-- For `1 ≤ β` and `u₁ ∈ (0, 1)`, `powerRatioTestNegDeriv β u₁ ≤ β * u₁ ^ (-β - 1)`. -/
theorem powerRatioTestNegDeriv_le_mul_rpow_neg_of_one_le {β u₁ : ℝ} (hβ : 1 ≤ β)
    (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) : powerRatioTestNegDeriv β u₁ ≤ β * u₁ ^ (-β - 1) := by
  rw [powerRatioTestNegDeriv_apply]
  exact mul_le_of_le_one_right (mul_nonneg (by linarith) (Real.rpow_nonneg hu₁.1.le _))
    (Real.rpow_le_one (sub_pos.mpr hu₁.2).le (by linarith [hu₁.1]) (by linarith))

/-- When `0 < β < 1`, `powerRatioTestNegDeriv β u₁ / u₁ ^ (-β - 1)` diverges to `+∞` as `u₁ → 1⁻`;
quadratic endpoint perturbations `δv = O(u₁ * (1 - u₁))` absorb `(1 - u₁) ^ (β - 1)` into
`(1 - u₁) ^ (β + 1) ≤ 1`, avoiding any unguarded upper bound on `powerRatioTestNegDeriv β`. -/
theorem tendsto_powerRatioTestNegDeriv_div_rpow_atTop_of_lt_one {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    Tendsto (fun u₁ ↦ powerRatioTestNegDeriv β u₁ / u₁ ^ (-β - 1)) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun u₁ : ℝ ↦ 1 - u₁) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub continuous_id).tendsto' (1 : ℝ) 0 (sub_self 1)).mono_left
        nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with u₁ hu₁; exact sub_pos.mpr hu₁)
  have hrpow0 : Tendsto (fun x : ℝ ↦ x ^ (1 - β)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((Real.continuous_rpow_const (sub_pos.mpr hβ1).le).tendsto' 0 0
        (Real.zero_rpow (sub_pos.mpr hβ1).ne')).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with x hx; exact Real.rpow_pos_of_pos hx _)
  refine ((tendsto_inv_nhdsGT_zero.comp (hrpow0.comp hsub)).const_mul_atTop hβ0).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u₁ hu₁
  change β * ((1 - u₁) ^ (1 - β))⁻¹ = powerRatioTestNegDeriv β u₁ / u₁ ^ (-β - 1)
  rw [powerRatioTestNegDeriv_apply, ← Real.rpow_neg (sub_pos.mpr hu₁.2).le,
    show -(1 - β) = β - 1 by ring]; field_simp [(Real.rpow_pos_of_pos hu₁.1 _).ne']

private lemma powerRatioTestNegDeriv_mul_pow_eq {β q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    powerRatioTestNegDeriv β q * (q * (1 - q)) ^ k =
      β * q ^ ((k : ℝ) - 1 - β) * (1 - q) ^ ((k : ℝ) - 1 + β) := by
  rw [powerRatioTestNegDeriv_apply, mul_pow, ← Real.rpow_natCast q k,
    ← Real.rpow_natCast (1 - q) k, show β * q ^ (-β - 1) * (1 - q) ^ (β - 1) *
      (q ^ (k : ℝ) * (1 - q) ^ (k : ℝ)) = β * (q ^ (-β - 1) * q ^ (k : ℝ)) *
      ((1 - q) ^ (β - 1) * (1 - q) ^ (k : ℝ)) by ring,
    ← Real.rpow_add hq.1, ← Real.rpow_add (sub_pos.mpr hq.2),
    show -β - 1 + (k : ℝ) = k - 1 - β by ring, show β - 1 + (k : ℝ) = k - 1 + β by ring]

/-- For `0 ≤ β` and `q ∈ (0, 1)`, `powerRatioTestNegDeriv β q * (q * (1 - q)) ^ 2 ≤ β * q ^ (-β)`.
-/
theorem powerRatioTestNegDeriv_mul_sq_le_mul_rpow_neg {β q : ℝ} (hβ : 0 ≤ β)
    (hq : q ∈ Ioo (0 : ℝ) 1) : powerRatioTestNegDeriv β q * (q * (1 - q)) ^ 2 ≤ β * q ^ (-β) := by
  rw [powerRatioTestNegDeriv_mul_pow_eq hq 2, show ((2 : ℕ) : ℝ) - 1 - β = -β + 1 by norm_num; ring,
    Real.rpow_add_one hq.1.ne' (-β)]
  exact (mul_le_of_le_one_right (mul_nonneg hβ (mul_nonneg (Real.rpow_nonneg hq.1.le _) hq.1.le))
    (Real.rpow_le_one (sub_pos.mpr hq.2).le (by linarith [hq.1]) (by push_cast; linarith))).trans
    (by nlinarith [hq.2, mul_nonneg hβ (Real.rpow_nonneg hq.1.le (-β))])

/-- For every `β : ℝ` and `u₁ ∈ (0, 1]`, `q ↦ q ^ (-β)` is interval-integrable on `u₁..1`. -/
theorem intervalIntegrable_rpow_neg_of_mem_Ioc (β : ℝ) {u₁ : ℝ} (hu₁ : u₁ ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun q ↦ q ^ (-β)) volume u₁ 1 :=
  (continuousOn_id.rpow_const fun _ hq ↦ Or.inl
    (lt_of_lt_of_le hu₁.1 ((uIcc_of_le hu₁.2 ▸ hq).1)).ne').intervalIntegrable

/-- Uniform kernel bound `u₁ * (∫ q in u₁..1, q ^ (-β)) ≤ 1 - u₁` for `β ≤ 2` and `u₁ ∈ (0, 1]`. -/
theorem mul_integral_rpow_neg_le_one_sub {β u₁ : ℝ} (hβ : β ≤ 2) (hu₁ : u₁ ∈ Ioc (0 : ℝ) 1) :
    u₁ * (∫ q in u₁..1, q ^ (-β)) ≤ 1 - u₁ := by
  have hderiv : ∀ q ∈ uIcc u₁ 1, HasDerivAt (fun r : ℝ ↦ -r⁻¹) (q ^ (-2 : ℝ)) q := fun q hq ↦ by
    have hq_pos : 0 < q := lt_of_lt_of_le hu₁.1 ((uIcc_of_le hu₁.2 ▸ hq).1)
    exact ((hasDerivAt_inv hq_pos.ne').neg).congr_deriv
      (by rw [neg_neg, Real.rpow_neg hq_pos.le, show (2 : ℝ) = (2 : ℕ) by norm_num,
            Real.rpow_natCast])
  have hint_le : (∫ q in u₁..1, q ^ (-β)) ≤ ∫ q in u₁..1, q ^ (-2 : ℝ) :=
    intervalIntegral.integral_mono_on hu₁.2 (intervalIntegrable_rpow_neg_of_mem_Ioc β hu₁)
      (intervalIntegrable_rpow_neg_of_mem_Ioc 2 hu₁) fun q hq ↦ by
      have hq_pos : 0 < q := lt_of_lt_of_le hu₁.1 hq.1
      rw [show -β = (2 - β) + (-2 : ℝ) by ring, Real.rpow_add hq_pos]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hq_pos.le _)
        (Real.rpow_le_one hq_pos.le hq.2 (by linarith))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_rpow_neg_of_mem_Ioc 2 hu₁), show -1⁻¹ - -u₁⁻¹ = u₁⁻¹ - 1 by ring] at hint_le
  exact (mul_le_mul_of_nonneg_left hint_le hu₁.1.le).trans_eq (by field_simp [hu₁.1.ne'])

/-- Uniform bound `u₁ * (∫ q in u₁..1, q ^ (-β)) ≤ 1` for every `β ≤ 2` and `u₁ ∈ (0, 1]`. -/
theorem mul_integral_rpow_neg_le_one {β u₁ : ℝ} (hβ : β ≤ 2) (hu₁ : u₁ ∈ Ioc (0 : ℝ) 1) :
    u₁ * (∫ q in u₁..1, q ^ (-β)) ≤ 1 :=
  (mul_integral_rpow_neg_le_one_sub hβ hu₁).trans (by linarith [hu₁.1])

/-- Exact Beta-polynomial evaluation `∫ q in 0..1, q ^ 2 * (1 - q) ^ 2 = 1 / 30`. -/
theorem integral_sq_mul_one_sub_sq_zero_one :
    ∫ q in (0 : ℝ)..1, q ^ 2 * (1 - q) ^ 2 = 1 / 30 := by
  have hderiv : ∀ q ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ r ^ 3 / 3 - r ^ 4 / 2 + r ^ 5 / 5) (q ^ 2 * (1 - q) ^ 2) q :=
    fun q _ ↦ ((((hasDerivAt_pow 3 q).div_const 3).sub ((hasDerivAt_pow 4 q).div_const 2)).add
      ((hasDerivAt_pow 5 q).div_const 5)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun q : ℝ ↦ q ^ 2 * (1 - q) ^ 2).intervalIntegrable 0 1)]; norm_num

/-- For all `u₁ ∈ [0, 1]`, `0 ≤ u₁ * ∫ q in u₁..1, q ^ 2 * (1 - q) ^ 2 ≤ 1 / 30`. -/
theorem mul_integral_sq_mul_one_sub_sq_le {u₁ : ℝ} (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) :
    0 ≤ u₁ * (∫ q in u₁..1, q ^ 2 * (1 - q) ^ 2) ∧
      u₁ * (∫ q in u₁..1, q ^ 2 * (1 - q) ^ 2) ≤ 1 / 30 := by
  have hcont : Continuous fun q : ℝ ↦ q ^ 2 * (1 - q) ^ 2 := by fun_prop
  have hint_pos : 0 ≤ ∫ q in u₁..1, q ^ 2 * (1 - q) ^ 2 :=
    intervalIntegral.integral_nonneg hu₁.2 fun q _ ↦ by positivity
  have hint_left : 0 ≤ ∫ q in (0 : ℝ)..u₁, q ^ 2 * (1 - q) ^ 2 :=
    intervalIntegral.integral_nonneg hu₁.1 fun q _ ↦ by positivity
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 u₁)
    (hcont.intervalIntegrable (μ := volume) u₁ 1)).trans integral_sq_mul_one_sub_sq_zero_one
  exact ⟨mul_nonneg hu₁.1 hint_pos, (mul_le_of_le_one_left hint_pos hu₁.2).trans (by linarith)⟩

end RegularityAndKernelBounds

/-! ### 2. Cubic stationarity residual and uniform `O(ν)` / `O(ε)` bounds -/

section CubicResidualAndAdjointBounds

/-- Left-hand side of the two-species Pontryagin cubic control stationarity equation
`-ϕ(u₁) * D(u₁, u₂)² * v³ + c * D(u₁, u₂) * φ(u₁) * v² + (κ / c) * (ω * u₁ * u₂)`. -/
noncomputable def twoSpeciesCubicResidual
    (c κ : ℝ) (D : ℝ → ℝ → ℝ) (φ ϕ : ℝ → ℝ) (u₁ v u₂ ω : ℝ) : ℝ :=
  -ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 3 + c * D u₁ u₂ * φ u₁ * v ^ 2 + (κ / c) * (ω * u₁ * u₂)

/-- Definitional unfolding of `twoSpeciesCubicResidual`. -/
theorem twoSpeciesCubicResidual_def (c κ : ℝ) (D : ℝ → ℝ → ℝ) (φ ϕ : ℝ → ℝ) (u₁ v u₂ ω : ℝ) :
    twoSpeciesCubicResidual c κ D φ ϕ u₁ v u₂ ω =
      -ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 3 + c * D u₁ u₂ * φ u₁ * v ^ 2 + (κ / c) * (ω * u₁ * u₂) := by
  rfl

@[simp, grind =]
theorem twoSpeciesCubicResidual_apply (c κ : ℝ) (D : ℝ → ℝ → ℝ) (φ ϕ : ℝ → ℝ) (u₁ v u₂ ω : ℝ) :
    twoSpeciesCubicResidual c κ D φ ϕ u₁ v u₂ ω =
      -ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 3 + c * D u₁ u₂ * φ u₁ * v ^ 2 + (κ / c) * (ω * u₁ * u₂) := by
  rfl

/-- Along any solution of `IsTwoSpeciesOptimalitySystem`, `twoSpeciesCubicResidual` vanishes on
`(0, 1)`. -/
theorem IsTwoSpeciesOptimalitySystem.twoSpeciesCubicResidual_eq_zero {c κ : ℝ}
    {D f : ℝ → ℝ → ℝ} {φ ϕ v u₂ ω : ℝ → ℝ}
    (hopt : IsTwoSpeciesOptimalitySystem c κ D f φ ϕ v u₂ ω) {u₁ : ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) :
    twoSpeciesCubicResidual c κ D φ ϕ u₁ (v u₁) (u₂ u₁) (ω u₁) = 0 := by
  rw [twoSpeciesCubicResidual_apply]; exact (isTwoSpeciesOptimalitySystem_iff.mp hopt u₁ hu₁).1

/-- At `twoSpeciesOptimalSlope c D φ ϕ u₂ u₁` (`D u₁ (u₂ u₁) ≠ 0`, `ϕ u₁ ≠ 0`), the cubic and
quadratic slope terms cancel, leaving `(κ / c) * (ω * u₁ * u₂ u₁)`. -/
theorem twoSpeciesCubicResidual_optimalSlope {c κ : ℝ} {D : ℝ → ℝ → ℝ} {φ ϕ u₂ : ℝ → ℝ}
    {u₁ ω : ℝ} (hD : D u₁ (u₂ u₁) ≠ 0) (hϕ : ϕ u₁ ≠ 0) :
    twoSpeciesCubicResidual c κ D φ ϕ u₁ (twoSpeciesOptimalSlope c D φ ϕ u₂ u₁) (u₂ u₁) ω =
      (κ / c) * (ω * u₁ * u₂ u₁) := by
  rw [twoSpeciesCubicResidual_apply]
  linear_combination -D u₁ (u₂ u₁) * twoSpeciesOptimalSlope c D φ ϕ u₂ u₁ *
    mul_optimalSlope_sq_sub_eq_zero (c := c) (φ := φ) hD hϕ

/-- Endpoint-linear bound on `twoSpeciesOptimalSlope` for the power-ratio test pair. -/
theorem twoSpeciesOptimalSlope_powerRatioTest_le {c β a₂ : ℝ} {D : ℝ → ℝ → ℝ} {u₂ : ℝ → ℝ}
    {u₁ : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (ha₂ : 0 < a₂) (hD_lo : a₂ ≤ D u₁ (u₂ u₁))
    (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) :
    0 ≤ twoSpeciesOptimalSlope c D (powerRatioTest β) (powerRatioTestNegDeriv β) u₂ u₁ ∧
      twoSpeciesOptimalSlope c D (powerRatioTest β) (powerRatioTestNegDeriv β) u₂ u₁ ≤
        (c / (β * a₂)) * (u₁ * (1 - u₁)) := by
  have hprod_nn : 0 ≤ c * (u₁ * (1 - u₁)) := mul_nonneg hc (mul_pos hu₁.1 (sub_pos.mpr hu₁.2)).le
  rw [twoSpeciesOptimalSlope_powerRatioTest_eq D u₂ hβ.ne' hu₁,
    show c * u₁ * (1 - u₁) / (β * D u₁ (u₂ u₁)) = (c * (u₁ * (1 - u₁))) / (β * D u₁ (u₂ u₁)) by
      ring, show (c / (β * a₂)) * (u₁ * (1 - u₁)) = (c * (u₁ * (1 - u₁))) / (β * a₂) by ring]
  exact ⟨div_nonneg hprod_nn (mul_pos hβ (lt_of_lt_of_le ha₂ hD_lo)).le,
    div_le_div_of_nonneg_left hprod_nn (mul_pos hβ ha₂) (mul_le_mul_of_nonneg_left hD_lo hβ.le)⟩

private lemma sq_le_of_abs_le {x B : ℝ} (h : |x| ≤ B) : x ^ 2 ≤ B ^ 2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
private lemma abs_mul₃_le {x y z X Y Z : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ X) (hy : |y| ≤ Y)
    (hz : |z| ≤ Z) : |x * y * z| ≤ X * Y * Z := by
  rw [abs_mul, abs_mul, abs_of_nonneg hx0]
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) (hx0.trans hx)) hz (abs_nonneg _)
    (mul_nonneg (hx0.trans hx) ((abs_nonneg _).trans hy))
private lemma abs_mul_adjoint_le_of_ae_bound {c κ u₁ : ℝ} {D f : ℝ → ℝ → ℝ}
    {φ ϕ v u₂ ω g B : ℝ → ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousOn (fun q ↦ u₂ q * ω q) (Icc u₁ 1)) (hterm : u₂ 1 * ω 1 = 0)
    (hodes : ∀ q ∈ Ioo u₁ 1, HasDerivAt u₂ (-(κ / c) * (q * u₂ q / v q)) q ∧
      HasDerivAt ω ((ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
        deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q + (κ / c) * (q * ω q / v q)) q)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo u₁ 1)))
    (hB_int : IntervalIntegrable B volume u₁ 1)
    (hg_eq : ∀ q ∈ Ioo u₁ 1, g q = u₂ q * (ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) *
      deriv (D q) (u₂ q) + u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q)
    (hbound : ∀ q ∈ Ioo u₁ 1, |g q| ≤ B q) : |u₁ * u₂ u₁ * ω u₁| ≤ u₁ * ∫ q in u₁..1, B q := by
  have hg_Ioc : AEStronglyMeasurable g (volume.restrict (Ioc u₁ 1)) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hB_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu₁.2.le).mp hB_int
  have hae : ∀ᵐ q ∂volume.restrict (Ioc u₁ 1), q ∈ Ioo u₁ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)))] with q hq hne
    exact ⟨hq.1, lt_of_le_of_ne hq.2 hne⟩
  have hae_le : ∀ᵐ q ∂volume.restrict (Ioc u₁ 1), ‖g q‖ ≤ B q :=
    hae.mono fun q hq ↦ (Real.norm_eq_abs _).trans_le (hbound q hq)
  have hg_int_Ioc : IntegrableOn g (Ioc u₁ 1) volume := hB_Ioc.mono' hg_Ioc hae_le
  have hg_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu₁.2.le).mpr hg_int_Ioc
  have hae_eq : g =ᵐ[volume.restrict (uIoc u₁ 1)] fun q ↦
      u₂ q * (ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
        u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q := by
    rw [uIoc_of_le hu₁.2.le]; exact hae.mono hg_eq
  rw [show u₁ * u₂ u₁ * ω u₁ = u₁ * (u₂ u₁ * ω u₁) by ring, abs_mul, abs_of_pos hu₁.1,
    mul_adjoint_eq_neg_integral hu₁.2.le hcont hterm hodes (hg_int.congr_ae hae_eq), abs_neg,
    ← intervalIntegral.integral_congr_ae_restrict hae_eq]
  refine mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
    ((intervalIntegral.norm_integral_le_integral_norm hu₁.2.le).trans ?_)) hu₁.1.le
  rw [intervalIntegral.integral_of_le hu₁.2.le, intervalIntegral.integral_of_le hu₁.2.le]
  exact integral_mono_ae hg_int_Ioc.norm hB_Ioc hae_le

/-- Leading-order uniform `O(ν)` bound `|u₁ * u₂(u₁) * ω(u₁)| ≤ ν * (a₁ * a₄)` across `u₁ ∈ (0, 1)`
and `β ≤ 2` when `v = twoSpeciesOptimalSlope c D φ ϕ u₂`. -/
theorem abs_mul_adjoint_le_at_optimalSlope {c κ ν a₁ a₄ β u₁ : ℝ} {D f : ℝ → ℝ → ℝ}
    {φ ϕ v u₂ ω : ℝ → ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hβ : β ≤ 2)
    (hcont : ContinuousOn (fun q ↦ u₂ q * ω q) (Icc u₁ 1)) (hterm : u₂ 1 * ω 1 = 0)
    (hodes : ∀ q ∈ Ioo u₁ 1, HasDerivAt u₂ (-(κ / c) * (q * u₂ q / v q)) q ∧
      HasDerivAt ω ((ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
        deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q + (κ / c) * (q * ω q / v q)) q)
    (hv_opt : ∀ q ∈ Ioo u₁ 1, v q = twoSpeciesOptimalSlope c D φ ϕ u₂ q)
    (hD_ne : ∀ q ∈ Ioo u₁ 1, D q (u₂ q) ≠ 0) (hϕ_ne : ∀ q ∈ Ioo u₁ 1, ϕ q ≠ 0)
    (hu₂ : ∀ q ∈ Ioo u₁ 1, u₂ q ∈ Icc 0 ν) (hφ : ∀ q ∈ Ioo u₁ 1, φ q ∈ Icc 0 (a₄ * q ^ (-β)))
    (hDf : ∀ q ∈ Ioo u₁ 1, |deriv (fun y ↦ D q y * f q y) (u₂ q)| ≤ a₁)
    (hmeas : AEStronglyMeasurable (fun q ↦ u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q)
      (volume.restrict (Ioo u₁ 1))) : |u₁ * u₂ u₁ * ω u₁| ≤ ν * (a₁ * a₄) := by
  have hq₀ : (u₁ + 1) / 2 ∈ Ioo u₁ 1 := ⟨by linarith [hu₁.2], by linarith [hu₁.2]⟩
  have hK_nn : 0 ≤ ν * (a₁ * a₄) := mul_nonneg ((hu₂ _ hq₀).1.trans (hu₂ _ hq₀).2)
    (mul_nonneg ((abs_nonneg _).trans (hDf _ hq₀)) (nonneg_of_mul_nonneg_left
      ((hφ _ hq₀).1.trans (hφ _ hq₀).2) (Real.rpow_pos_of_pos (lt_trans hu₁.1 hq₀.1) _)))
  refine ((abs_mul_adjoint_le_of_ae_bound hu₁ hcont hterm hodes hmeas
    ((intervalIntegrable_rpow_neg_of_mem_Ioc β ⟨hu₁.1, hu₁.2.le⟩).const_mul (ν * (a₁ * a₄)))
    (fun q hq ↦ by
      rw [hv_opt q hq, mul_optimalSlope_sq_sub_eq_zero (hD_ne q hq) (hϕ_ne q hq)]; ring)
    fun q hq ↦ (abs_mul₃_le (hu₂ q hq).1 (hu₂ q hq).2 (hDf q hq)
      ((abs_of_nonneg (hφ q hq).1).trans_le (hφ q hq).2)).trans_eq (by ring)).trans_eq
    (by rw [intervalIntegral.integral_const_mul]; ring)).trans
    (mul_le_of_le_one_right hK_nn (mul_integral_rpow_neg_le_one hβ ⟨hu₁.1, hu₁.2.le⟩))

/-- Boundedness-above guard for `|u₁ * u₂(β, u₁) * ω(β, u₁)|` on `(0, 2) × (0, 1)`. -/
theorem bddAbove_abs_mul_adjoint_at_optimalSlope {ν a₁ a₄ : ℝ} {u₂ ω : ℝ → ℝ → ℝ}
    (hbound : ∀ β ∈ Ioo (0 : ℝ) 2, ∀ u₁ ∈ Ioo (0 : ℝ) 1,
      |u₁ * u₂ β u₁ * ω β u₁| ≤ ν * (a₁ * a₄)) :
    BddAbove ((fun p : ℝ × ℝ ↦ |p.2 * u₂ p.1 p.2 * ω p.1 p.2|) ''
      (Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1)) :=
  ⟨ν * (a₁ * a₄), by rintro _ ⟨⟨β, u₁⟩, ⟨hβ, hu₁⟩, rfl⟩; exact hbound β hβ u₁ hu₁⟩

/-- Joint supremum bound on `|u₁ * u₂(β, u₁) * ω(β, u₁)|` over `(β, u₁) ∈ (0, 2) × (0, 1)`. -/
theorem sSup_abs_mul_adjoint_le_at_optimalSlope {ν a₁ a₄ : ℝ} {u₂ ω : ℝ → ℝ → ℝ}
    (hbound : ∀ β ∈ Ioo (0 : ℝ) 2, ∀ u₁ ∈ Ioo (0 : ℝ) 1,
      |u₁ * u₂ β u₁ * ω β u₁| ≤ ν * (a₁ * a₄)) :
    sSup ((fun p : ℝ × ℝ ↦ |p.2 * u₂ p.1 p.2 * ω p.1 p.2|) ''
      (Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1)) ≤ ν * (a₁ * a₄) :=
  csSup_le ⟨_, ⟨(1, 1 / 2), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩⟩
    (by rintro _ ⟨⟨β, u₁⟩, ⟨hβ, hu₁⟩, rfl⟩; exact hbound β hβ u₁ hu₁)

/-- Uniform `O(ε)` bound on `twoSpeciesCubicResidual` at `twoSpeciesOptimalSlope c D φ ϕ u₂`. -/
theorem abs_twoSpeciesCubicResidual_le_at_optimalSlope {c κ ν a₁ a₄ β u₁ : ℝ} {D f : ℝ → ℝ → ℝ}
    {φ ϕ v u₂ ω : ℝ → ℝ} (hκ : 0 ≤ κ) (hc : 0 < c) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hβ : β ≤ 2)
    (hcont : ContinuousOn (fun q ↦ u₂ q * ω q) (Icc u₁ 1)) (hterm : u₂ 1 * ω 1 = 0)
    (hodes : ∀ q ∈ Ioo u₁ 1, HasDerivAt u₂ (-(κ / c) * (q * u₂ q / v q)) q ∧
      HasDerivAt ω ((ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
        deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q + (κ / c) * (q * ω q / v q)) q)
    (hv_opt : ∀ q ∈ Ico u₁ 1, v q = twoSpeciesOptimalSlope c D φ ϕ u₂ q)
    (hD_ne : ∀ q ∈ Ico u₁ 1, D q (u₂ q) ≠ 0) (hϕ_ne : ∀ q ∈ Ico u₁ 1, ϕ q ≠ 0)
    (hu₂ : ∀ q ∈ Ioo u₁ 1, u₂ q ∈ Icc 0 ν) (hφ : ∀ q ∈ Ioo u₁ 1, φ q ∈ Icc 0 (a₄ * q ^ (-β)))
    (hDf : ∀ q ∈ Ioo u₁ 1, |deriv (fun y ↦ D q y * f q y) (u₂ q)| ≤ a₁)
    (hmeas : AEStronglyMeasurable (fun q ↦ u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q)
      (volume.restrict (Ioo u₁ 1))) :
    |twoSpeciesCubicResidual c κ D φ ϕ u₁ (v u₁) (u₂ u₁) (ω u₁)| ≤
      a₁ * a₄ * weakCouplingParam κ ν c := by
  have hu₁_Ico : u₁ ∈ Ico u₁ 1 := ⟨le_rfl, hu₁.2⟩
  have hsub : Ioo u₁ 1 ⊆ Ico u₁ 1 := Ioo_subset_Ico_self
  have hadj := abs_mul_adjoint_le_at_optimalSlope hu₁ hβ hcont hterm hodes
    (fun q hq ↦ hv_opt q (hsub hq)) (fun q hq ↦ hD_ne q (hsub hq))
    (fun q hq ↦ hϕ_ne q (hsub hq)) hu₂ hφ hDf hmeas
  rw [hv_opt u₁ hu₁_Ico, twoSpeciesCubicResidual_optimalSlope
    (hD_ne u₁ hu₁_Ico) (hϕ_ne u₁ hu₁_Ico), show ω u₁ * u₁ * u₂ u₁ = u₁ * u₂ u₁ * ω u₁ by ring,
    abs_mul, abs_of_nonneg (div_nonneg hκ hc.le), weakCouplingParam_apply]
  exact (mul_le_mul_of_nonneg_left hadj (div_nonneg hκ hc.le)).trans_eq (by ring)

/-- Expansion of `ϕ * d * (v* + δv) ^ 2 - c * (v* + δv) * φ` around `v* = c * φ / (d * ϕ)`. -/
theorem mul_perturbation_sq_sub_eq {c d φ ϕ δv : ℝ} (hd : d ≠ 0) (hϕ : ϕ ≠ 0) :
    ϕ * d * (c * φ / (d * ϕ) + δv) ^ 2 - c * (c * φ / (d * ϕ) + δv) * φ =
      c * φ * δv + ϕ * d * δv ^ 2 := by field_simp [hd, hϕ]; ring

/-- Uniform `O(ν)` adjoint bound for `v = twoSpeciesOptimalSlope + δv` with
`|δv(q)| ≤ M_δ * ε * (q * (1 - q))` across all `u₁ ∈ (0, 1)` and `β ∈ (0, 2)`. -/
theorem abs_mul_adjoint_le_of_perturbation {c κ ν a₁ M_δ ε β u₁ : ℝ} {D f : ℝ → ℝ → ℝ}
    {v δv u₂ ω : ℝ → ℝ} (hc : 0 ≤ c) (hβ : β ∈ Ioo (0 : ℝ) 2) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousOn (fun q ↦ u₂ q * ω q) (Icc u₁ 1)) (hterm : u₂ 1 * ω 1 = 0)
    (hodes : ∀ q ∈ Ioo u₁ 1, HasDerivAt u₂ (-(κ / c) * (q * u₂ q / v q)) q ∧
      HasDerivAt ω ((powerRatioTestNegDeriv β q * D q (u₂ q) * (v q) ^ 2 -
        c * v q * powerRatioTest β q) * deriv (D q) (u₂ q) +
        deriv (fun y ↦ D q y * f q y) (u₂ q) * powerRatioTest β q + (κ / c) * (q * ω q / v q)) q)
    (hv_eq : ∀ q ∈ Ioo u₁ 1,
      v q = twoSpeciesOptimalSlope c D (powerRatioTest β) (powerRatioTestNegDeriv β) u₂ q + δv q)
    (hD : ∀ q ∈ Ioo u₁ 1, D q (u₂ q) ∈ Ioc 0 a₁) (hu₂ : ∀ q ∈ Ioo u₁ 1, u₂ q ∈ Icc 0 ν)
    (hdD : ∀ q ∈ Ioo u₁ 1, |deriv (D q) (u₂ q)| ≤ a₁)
    (hDf : ∀ q ∈ Ioo u₁ 1, |deriv (fun y ↦ D q y * f q y) (u₂ q)| ≤ a₁)
    (hδv : ∀ q ∈ Ioo u₁ 1, |δv q| ≤ M_δ * ε * (q * (1 - q)))
    (hmeas : AEStronglyMeasurable (fun q ↦
      u₂ q * (powerRatioTestNegDeriv β q * D q (u₂ q) * (v q) ^ 2 -
        c * v q * powerRatioTest β q) * deriv (D q) (u₂ q) +
      u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * powerRatioTest β q)
      (volume.restrict (Ioo u₁ 1))) :
    |u₁ * u₂ u₁ * ω u₁| ≤ ν * a₁ + ν * (c * a₁ * M_δ * ε + 2 * a₁ ^ 2 * M_δ ^ 2 * ε ^ 2) := by
  have hq₀ : (u₁ + 1) / 2 ∈ Ioo u₁ 1 := ⟨by linarith [hu₁.2], by linarith [hu₁.2]⟩
  have hν_nn := (hu₂ _ hq₀).1.trans (hu₂ _ hq₀).2
  have ha₁_nn := (hD _ hq₀).1.le.trans (hD _ hq₀).2
  have hMε_nn := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hδv _ hq₀))
    (mul_pos (lt_trans hu₁.1 hq₀.1) (sub_pos.mpr hq₀.2))
  set K : ℝ := ν * a₁ + ν * (c * a₁ * M_δ * ε + 2 * a₁ ^ 2 * M_δ ^ 2 * ε ^ 2) with hK_def
  have hK_nn : 0 ≤ K := by
    rw [hK_def, show ν * a₁ + ν * (c * a₁ * M_δ * ε + 2 * a₁ ^ 2 * M_δ ^ 2 * ε ^ 2) =
      ν * a₁ + ν * ((c * a₁) * (M_δ * ε) + 2 * (a₁ * (M_δ * ε)) ^ 2) by ring]
    positivity
  refine ((abs_mul_adjoint_le_of_ae_bound hu₁ hcont hterm hodes hmeas
    ((intervalIntegrable_rpow_neg_of_mem_Ioc β ⟨hu₁.1, hu₁.2.le⟩).const_mul K) (fun _ _ ↦ rfl)
    fun q hq ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const_mul]; ring)).trans
    (mul_le_of_le_one_right hK_nn (mul_integral_rpow_neg_le_one hβ.2.le ⟨hu₁.1, hu₁.2.le⟩))
  have hq_Ioo : q ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hu₁.1 hq.1, hq.2⟩
  have hϕ_pos := powerRatioTestNegDeriv_pos hβ.1 hq_Ioo
  have hφ_abs : |powerRatioTest β q| ≤ q ^ (-β) := (abs_of_pos
    (powerRatioTest_pos β hq_Ioo)).trans_le (powerRatioTest_le_rpow_neg hβ.1.le hq_Ioo)
  have hδ1 : |δv q| ≤ M_δ * ε :=
    (hδv q hq).trans (mul_le_of_le_one_right hMε_nn (by nlinarith [hq_Ioo.1, hq_Ioo.2]))
  have hδ2 : (δv q) ^ 2 ≤ (M_δ * ε) ^ 2 * (q * (1 - q)) ^ 2 := by
    simpa only [mul_pow] using sq_le_of_abs_le (hδv q hq)
  rw [hv_eq q hq, twoSpeciesOptimalSlope_apply,
    mul_perturbation_sq_sub_eq (hD q hq).1.ne' hϕ_pos.ne']
  have ht1 := (abs_mul₃_le hc le_rfl hφ_abs hδ1).trans_eq
    (show c * q ^ (-β) * (M_δ * ε) = (c * (M_δ * ε)) * q ^ (-β) by ring)
  have ht2 : |powerRatioTestNegDeriv β q * D q (u₂ q) * (δv q) ^ 2| ≤
      (2 * a₁ * M_δ ^ 2 * ε ^ 2) * q ^ (-β) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hϕ_pos.le (hD q hq).1.le) (sq_nonneg _))]
    have hq_ker := (powerRatioTestNegDeriv_mul_sq_le_mul_rpow_neg hβ.1.le hq_Ioo).trans
      (mul_le_mul_of_nonneg_right hβ.2.le (Real.rpow_nonneg hq_Ioo.1.le _))
    exact (((mul_le_mul (mul_le_mul_of_nonneg_left (hD q hq).2 hϕ_pos.le) hδ2 (sq_nonneg _)
      (mul_nonneg hϕ_pos.le ha₁_nn)).trans_eq
      (show _ = a₁ * (M_δ * ε) ^ 2 * (powerRatioTestNegDeriv β q * (q * (1 - q)) ^ 2) by ring)
      ).trans (mul_le_mul_of_nonneg_left hq_ker (mul_nonneg ha₁_nn (sq_nonneg _)))).trans_eq
      (by ring)
  have hdrift : |c * powerRatioTest β q * δv q +
      powerRatioTestNegDeriv β q * D q (u₂ q) * (δv q) ^ 2| ≤
      (c * (M_δ * ε) + 2 * a₁ * M_δ ^ 2 * ε ^ 2) * q ^ (-β) :=
    (abs_add_le _ _).trans (by linarith [ht1, ht2])
  have hp1 := (abs_mul₃_le (hu₂ q hq).1 (hu₂ q hq).2 hdrift (hdD q hq)).trans_eq
    (show _ = ν * (c * a₁ * M_δ * ε + 2 * a₁ ^ 2 * M_δ ^ 2 * ε ^ 2) * q ^ (-β) by ring)
  have hp2 := abs_mul₃_le (hu₂ q hq).1 (hu₂ q hq).2 (hDf q hq) hφ_abs
  exact (abs_add_le _ _).trans (by rw [hK_def]; linarith)

/-- Uniform `O(ε)` bound in `u₁ ∈ (0, 1)` on `twoSpeciesCubicResidual` for perturbed controls
`v = twoSpeciesOptimalSlope + δv` when `ε = weakCouplingParam κ ν c ≤ 1` and `β ∈ (0, 2)`. -/
theorem abs_twoSpeciesCubicResidual_le_of_perturbation {c κ ν a₁ M_δ β u₁ : ℝ} {D f : ℝ → ℝ → ℝ}
    {v δv u₂ ω : ℝ → ℝ} (hκ : 0 ≤ κ) (hc : 0 < c) (hM : 0 ≤ M_δ) (hβ : β ∈ Ioo (0 : ℝ) 2)
    (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hε_le : weakCouplingParam κ ν c ≤ 1)
    (hcont : ContinuousOn (fun q ↦ u₂ q * ω q) (Icc u₁ 1)) (hterm : u₂ 1 * ω 1 = 0)
    (hodes : ∀ q ∈ Ioo u₁ 1, HasDerivAt u₂ (-(κ / c) * (q * u₂ q / v q)) q ∧
      HasDerivAt ω ((powerRatioTestNegDeriv β q * D q (u₂ q) * (v q) ^ 2 -
        c * v q * powerRatioTest β q) * deriv (D q) (u₂ q) +
        deriv (fun y ↦ D q y * f q y) (u₂ q) * powerRatioTest β q + (κ / c) * (q * ω q / v q)) q)
    (hv_eq : ∀ q ∈ Ico u₁ 1,
      v q = twoSpeciesOptimalSlope c D (powerRatioTest β) (powerRatioTestNegDeriv β) u₂ q + δv q)
    (hD : ∀ q ∈ Ico u₁ 1, D q (u₂ q) ∈ Ioc 0 a₁) (hu₂ : ∀ q ∈ Ioo u₁ 1, u₂ q ∈ Icc 0 ν)
    (hdD : ∀ q ∈ Ioo u₁ 1, |deriv (D q) (u₂ q)| ≤ a₁)
    (hDf : ∀ q ∈ Ioo u₁ 1, |deriv (fun y ↦ D q y * f q y) (u₂ q)| ≤ a₁)
    (hδv : ∀ q ∈ Ico u₁ 1, |δv q| ≤ M_δ * weakCouplingParam κ ν c * (q * (1 - q)))
    (hmeas : AEStronglyMeasurable (fun q ↦
      u₂ q * (powerRatioTestNegDeriv β q * D q (u₂ q) * (v q) ^ 2 -
        c * v q * powerRatioTest β q) * deriv (D q) (u₂ q) +
      u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * powerRatioTest β q)
      (volume.restrict (Ioo u₁ 1))) :
    |twoSpeciesCubicResidual c κ D (powerRatioTest β) (powerRatioTestNegDeriv β)
        u₁ (v u₁) (u₂ u₁) (ω u₁)| ≤
      (c ^ 2 * M_δ / β + 2 * c * a₁ * M_δ ^ 2 + 2 * a₁ ^ 2 * M_δ ^ 3 +
        a₁ + c * a₁ * M_δ + 2 * a₁ ^ 2 * M_δ ^ 2) * weakCouplingParam κ ν c := by
  set ε : ℝ := weakCouplingParam κ ν c with hε_def
  have hq₀ : (u₁ + 1) / 2 ∈ Ioo u₁ 1 := ⟨by linarith [hu₁.2], by linarith [hu₁.2]⟩
  have hν_nn : 0 ≤ ν := (hu₂ _ hq₀).1.trans (hu₂ _ hq₀).2
  have hε_nn : 0 ≤ ε := by rw [hε_def, weakCouplingParam_apply]; positivity
  have hε_sq_le : ε ^ 2 ≤ ε := by nlinarith
  have hε_cube_le : ε ^ 3 ≤ ε := by nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hε_le)]
  have hu₁_Ico : u₁ ∈ Ico u₁ 1 := ⟨le_rfl, hu₁.2⟩
  have hsub : Ioo u₁ 1 ⊆ Ico u₁ 1 := Ioo_subset_Ico_self
  have hadj := abs_mul_adjoint_le_of_perturbation hc.le hβ hu₁ hcont hterm hodes
    (fun q hq ↦ hv_eq q (hsub hq)) (fun q hq ↦ hD q (hsub hq)) hu₂ hdD hDf
    (fun q hq ↦ hδv q (hsub hq)) hmeas
  rw [twoSpeciesCubicResidual_apply, hv_eq u₁ hu₁_Ico, twoSpeciesOptimalSlope_apply]
  set φ₁ := powerRatioTest β u₁; set ϕ₁ := powerRatioTestNegDeriv β u₁ with hϕ₁_def
  set d₁ := D u₁ (u₂ u₁); set w₁ := u₁ * (1 - u₁) with hw₁_def
  have hβ_pos : 0 < β := hβ.1; have hϕ_pos : 0 < ϕ₁ := powerRatioTestNegDeriv_pos hβ_pos hu₁
  have hφ_pos : 0 < φ₁ := powerRatioTest_pos β hu₁; have hDu_pos : 0 < d₁ := (hD u₁ hu₁_Ico).1
  have ha₁_nn : 0 ≤ a₁ := hDu_pos.le.trans (hD u₁ hu₁_Ico).2
  have hcubic : -ϕ₁ * d₁ ^ 2 * (c * φ₁ / (d₁ * ϕ₁) + δv u₁) ^ 3 +
      c * d₁ * φ₁ * (c * φ₁ / (d₁ * ϕ₁) + δv u₁) ^ 2 = -(c ^ 2 * φ₁ ^ 2 / ϕ₁) * δv u₁ -
        2 * c * d₁ * φ₁ * (δv u₁) ^ 2 - ϕ₁ * d₁ ^ 2 * (δv u₁) ^ 3 := by
    field_simp [hDu_pos.ne', hϕ_pos.ne']; ring
  rw [hcubic]; have hδ1 : |δv u₁| ≤ M_δ * ε * w₁ := hδv u₁ hu₁_Ico
  have hδ2 : (δv u₁) ^ 2 ≤ M_δ ^ 2 * ε ^ 2 * w₁ ^ 2 := by
    simpa only [mul_pow] using sq_le_of_abs_le hδ1
  have hδ3 : |δv u₁| ^ 3 ≤ M_δ ^ 3 * ε ^ 3 * w₁ ^ 3 :=
    (pow_le_pow_left₀ (abs_nonneg _) hδ1 3).trans_eq (by ring)
  have hϕ_cube_β : ϕ₁ * w₁ ^ 3 ≤ β := by
    rw [hϕ₁_def, hw₁_def, powerRatioTestNegDeriv_mul_pow_eq hu₁ 3]; push_cast
    rw [show 3 - 1 - β = 2 - β by ring, show 3 - 1 + β = 2 + β by ring, mul_assoc]
    exact mul_le_of_le_one_right hβ_pos.le ((mul_le_of_le_one_right (Real.rpow_nonneg hu₁.1.le _)
      (Real.rpow_le_one (sub_pos.mpr hu₁.2).le (by linarith [hu₁.1]) (by linarith [hβ.1]))).trans
      (Real.rpow_le_one hu₁.1.le hu₁.2.le (by linarith [hβ.2])))
  have hratio : φ₁ / ϕ₁ = w₁ / β := by
    simpa [twoSpeciesOptimalSlope_apply, φ₁, ϕ₁, w₁] using
      twoSpeciesOptimalSlope_powerRatioTest_eq (c := 1) (fun _ _ ↦ (1 : ℝ)) u₂ hβ_pos.ne' hu₁
  have hφ_sq : φ₁ * w₁ ^ 2 ≤ 1 := by
    rw [show φ₁ * w₁ ^ 2 = (ϕ₁ * w₁ ^ 3) / β by
      rw [show φ₁ = (φ₁ / ϕ₁) * ϕ₁ by field_simp [hϕ_pos.ne'], hratio]; ring]
    exact (div_le_one hβ_pos).mpr hϕ_cube_β
  have ht1 : |-(c ^ 2 * φ₁ ^ 2 / ϕ₁) * δv u₁| ≤ (c ^ 2 * M_δ / β) * ε := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos (by positivity)]
    exact (((mul_le_mul_of_nonneg_left hδ1 (by positivity)).trans_eq
      (show _ = (c ^ 2 * M_δ / β) * ε * (φ₁ * w₁ ^ 2) by
        rw [show c ^ 2 * φ₁ ^ 2 / ϕ₁ * (M_δ * ε * w₁) = c ^ 2 * M_δ * ε * (φ₁ * (φ₁ / ϕ₁) * w₁) by
          ring, hratio]; ring)).trans (mul_le_of_le_one_right (by positivity) hφ_sq))
  have ht2 : |2 * c * d₁ * φ₁ * (δv u₁) ^ 2| ≤ (2 * c * a₁ * M_δ ^ 2) * ε := by
    rw [abs_of_nonneg (by positivity)]
    exact (((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hD u₁ hu₁_Ico).2 (by positivity)) hφ_pos.le) hδ2 (sq_nonneg _) (by positivity)).trans_eq
      (by ring)).trans (mul_le_of_le_one_right (by positivity) hφ_sq)).trans
      (mul_le_mul_of_nonneg_left hε_sq_le (by positivity))
  have ht3 : |ϕ₁ * d₁ ^ 2 * (δv u₁) ^ 3| ≤ (2 * a₁ ^ 2 * M_δ ^ 3) * ε := by
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity)]
    exact (((mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hDu_pos.le (hD u₁ hu₁_Ico).2 2) hϕ_pos.le) hδ3 (by positivity)
      (by positivity)).trans_eq (show _ = a₁ ^ 2 * M_δ ^ 3 * ε ^ 3 * (ϕ₁ * w₁ ^ 3) by ring)).trans
      ((mul_le_mul_of_nonneg_left (hϕ_cube_β.trans hβ.2.le) (by positivity)).trans_eq
        (by ring))).trans (mul_le_mul_of_nonneg_left hε_cube_le (by positivity))
  have ht4 : |(κ / c) * (ω u₁ * u₁ * u₂ u₁)| ≤
      (a₁ + c * a₁ * M_δ + 2 * a₁ ^ 2 * M_δ ^ 2) * ε := by
    rw [show ω u₁ * u₁ * u₂ u₁ = u₁ * u₂ u₁ * ω u₁ by ring, abs_mul,
      abs_of_nonneg (div_nonneg hκ hc.le)]
    have hκν : (κ / c) * ν = ε := by rw [hε_def, weakCouplingParam_apply]; ring
    exact ((mul_le_mul_of_nonneg_left hadj (div_nonneg hκ hc.le)).trans_eq
      (show _ = a₁ * ε + c * a₁ * M_δ * ε ^ 2 + 2 * a₁ ^ 2 * M_δ ^ 2 * ε ^ 3 by
        linear_combination (a₁ + c * a₁ * M_δ * ε + 2 * a₁ ^ 2 * M_δ ^ 2 * ε ^ 2) * hκν)).trans
      ((add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hε_sq_le (by positivity)))
        (mul_le_mul_of_nonneg_left hε_cube_le (by positivity))).trans_eq (by ring))
  linarith [abs_add_le (-(c ^ 2 * φ₁ ^ 2 / ϕ₁) * δv u₁ - 2 * c * d₁ * φ₁ * (δv u₁) ^ 2 -
    ϕ₁ * d₁ ^ 2 * (δv u₁) ^ 3) ((κ / c) * (ω u₁ * u₁ * u₂ u₁)),
    abs_sub (-(c ^ 2 * φ₁ ^ 2 / ϕ₁) * δv u₁ - 2 * c * d₁ * φ₁ * (δv u₁) ^ 2)
      (ϕ₁ * d₁ ^ 2 * (δv u₁) ^ 3),
    abs_sub (-(c ^ 2 * φ₁ ^ 2 / ϕ₁) * δv u₁) (2 * c * d₁ * φ₁ * (δv u₁) ^ 2)]

/-- Un-divided slope drift identity at `v₀ = c * φ / ϕ` when `ϕ ≠ 0`. -/
theorem mul_undividedSlope_sq_sub_eq {c d φ ϕ : ℝ} (hϕ : ϕ ≠ 0) :
    ϕ * d * (c * φ / ϕ) ^ 2 - c * (c * φ / ϕ) * φ = c ^ 2 * (φ ^ 2 / ϕ) * (d - 1) := by
  field_simp [hϕ]

/-- Two-kernel bound on `|u₁ * u₂(u₁) * ω(u₁)|` under `|v(q)| ≤ M_v * c * (q * (1 - q))` and
`|ϕ(q)| ≤ M_ϕ`, bounded uniformly via the `1 / 30` polynomial kernel and `q ^ (-β)` kernel. -/
theorem abs_mul_adjoint_le_sq_kernel_add_rpow {c κ ν a₁ a₄ M_ϕ M_v β u₁ : ℝ} {D f : ℝ → ℝ → ℝ}
    {φ ϕ v u₂ ω : ℝ → ℝ} (hc : 0 ≤ c) (hβ : β ≤ 2) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousOn (fun q ↦ u₂ q * ω q) (Icc u₁ 1)) (hterm : u₂ 1 * ω 1 = 0)
    (hodes : ∀ q ∈ Ioo u₁ 1, HasDerivAt u₂ (-(κ / c) * (q * u₂ q / v q)) q ∧
      HasDerivAt ω ((ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
        deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q + (κ / c) * (q * ω q / v q)) q)
    (hD : ∀ q ∈ Ioo u₁ 1, D q (u₂ q) ∈ Icc 0 a₁) (hu₂ : ∀ q ∈ Ioo u₁ 1, u₂ q ∈ Icc 0 ν)
    (hdD : ∀ q ∈ Ioo u₁ 1, |deriv (D q) (u₂ q)| ≤ a₁)
    (hDf : ∀ q ∈ Ioo u₁ 1, |deriv (fun y ↦ D q y * f q y) (u₂ q)| ≤ a₁)
    (hφ : ∀ q ∈ Ioo u₁ 1, φ q ∈ Icc 0 (a₄ * q ^ (-β))) (hϕ : ∀ q ∈ Ioo u₁ 1, |ϕ q| ≤ M_ϕ)
    (hv : ∀ q ∈ Ioo u₁ 1, |v q| ≤ M_v * c * (q * (1 - q)))
    (hmeas : AEStronglyMeasurable (fun q ↦
      u₂ q * (ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
      u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q) (volume.restrict (Ioo u₁ 1))) :
    |u₁ * u₂ u₁ * ω u₁| ≤
        M_ϕ * a₁ ^ 2 * M_v ^ 2 * (ν * c ^ 2 * u₁ * ∫ q in u₁..1, q ^ 2 * (1 - q) ^ 2) +
          (M_v * c ^ 2 * a₁ * a₄ / 4 + a₁ * a₄) * (ν * u₁ * ∫ q in u₁..1, q ^ (-β)) ∧
      |u₁ * u₂ u₁ * ω u₁| ≤
        (1 / 30) * (M_ϕ * a₁ ^ 2 * M_v ^ 2 * ν * c ^ 2) +
          (M_v * c ^ 2 * a₁ * a₄ / 4 + a₁ * a₄) * ν := by
  have hq₀ : (u₁ + 1) / 2 ∈ Ioo u₁ 1 := ⟨by linarith [hu₁.2], by linarith [hu₁.2]⟩
  have hq₀_pos : 0 < (u₁ + 1) / 2 := lt_trans hu₁.1 hq₀.1
  have hν_nn := (hu₂ _ hq₀).1.trans (hu₂ _ hq₀).2
  have ha₁_nn := (hD _ hq₀).1.trans (hD _ hq₀).2
  have ha₄_nn := nonneg_of_mul_nonneg_left ((hφ _ hq₀).1.trans (hφ _ hq₀).2)
    (Real.rpow_pos_of_pos hq₀_pos _)
  have hMϕ_nn := (abs_nonneg _).trans (hϕ _ hq₀)
  have hMvc_nn := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hv _ hq₀))
    (mul_pos hq₀_pos (sub_pos.mpr hq₀.2))
  set C₁ : ℝ := M_ϕ * a₁ ^ 2 * M_v ^ 2 * ν * c ^ 2 with hC₁_def
  set C₂ : ℝ := (M_v * c ^ 2 * a₁ * a₄ / 4 + a₁ * a₄) * ν with hC₂_def
  have hC₁_nn : 0 ≤ C₁ := by
    rw [hC₁_def, show M_ϕ * a₁ ^ 2 * M_v ^ 2 * ν * c ^ 2 = M_ϕ * ν * (a₁ * M_v * c) ^ 2 by ring]
    positivity
  have hC₂_nn : 0 ≤ C₂ := by
    rw [hC₂_def, show (M_v * c ^ 2 * a₁ * a₄ / 4 + a₁ * a₄) * ν =
      ((M_v * c) * c * a₁ * a₄ / 4 + a₁ * a₄) * ν by ring]; positivity
  have hint_sq : IntervalIntegrable (fun q : ℝ ↦ q ^ 2 * (1 - q) ^ 2) volume u₁ 1 :=
    (by fun_prop : Continuous fun q : ℝ ↦ q ^ 2 * (1 - q) ^ 2).intervalIntegrable u₁ 1
  have hint_rp := intervalIntegrable_rpow_neg_of_mem_Ioc β ⟨hu₁.1, hu₁.2.le⟩
  have hpt : ∀ q ∈ Ioo u₁ 1, |u₂ q * (ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) *
      deriv (D q) (u₂ q) + u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q| ≤
      C₁ * (q ^ 2 * (1 - q) ^ 2) + C₂ * q ^ (-β) := fun q hq ↦ by
    have hφ_abs := (abs_of_nonneg (hφ q hq).1).trans_le (hφ q hq).2
    have hv_qtr : |v q| ≤ M_v * c / 4 := (hv q hq).trans ((mul_le_mul_of_nonneg_left
      (show q * (1 - q) ≤ (1 / 4 : ℝ) by nlinarith [sq_nonneg (q - 1 / 2)]) hMvc_nn).trans_eq
      (by ring))
    have hv_sq : |(v q) ^ 2| ≤ (M_v * c) ^ 2 * (q ^ 2 * (1 - q) ^ 2) :=
      (abs_of_nonneg (sq_nonneg _)).trans_le (by simpa [mul_pow] using sq_le_of_abs_le (hv q hq))
    have ht_quad : |ϕ q * D q (u₂ q) * (v q) ^ 2| ≤
        M_ϕ * a₁ * (M_v * c) ^ 2 * (q ^ 2 * (1 - q) ^ 2) := by
      rw [show ϕ q * D q (u₂ q) * (v q) ^ 2 = D q (u₂ q) * ϕ q * (v q) ^ 2 by ring]
      exact (abs_mul₃_le (hD q hq).1 (hD q hq).2 (hϕ q hq) hv_sq).trans_eq (by ring)
    have ht_lin := (abs_mul₃_le hc le_rfl hv_qtr hφ_abs).trans_eq
      (show c * (M_v * c / 4) * (a₄ * q ^ (-β)) = (M_v * c ^ 2 * a₄ / 4) * q ^ (-β) by ring)
    have hdrift := (abs_sub _ _).trans (add_le_add ht_quad ht_lin)
    have hp1 := (abs_mul₃_le (hu₂ q hq).1 (hu₂ q hq).2 hdrift (hdD q hq)).trans_eq
      (show _ = C₁ * (q ^ 2 * (1 - q) ^ 2) + (M_v * c ^ 2 * a₁ * a₄ / 4 * ν) * q ^ (-β) by
        rw [hC₁_def]; ring)
    have hp2 := (abs_mul₃_le (hu₂ q hq).1 (hu₂ q hq).2 (hDf q hq) hφ_abs).trans_eq
      (show ν * a₁ * (a₄ * q ^ (-β)) = (a₁ * a₄ * ν) * q ^ (-β) by ring)
    exact (abs_add_le _ _).trans (by rw [hC₂_def]; linarith)
  have hfirst : |u₁ * u₂ u₁ * ω u₁| ≤
      M_ϕ * a₁ ^ 2 * M_v ^ 2 * (ν * c ^ 2 * u₁ * ∫ q in u₁..1, q ^ 2 * (1 - q) ^ 2) +
        (M_v * c ^ 2 * a₁ * a₄ / 4 + a₁ * a₄) * (ν * u₁ * ∫ q in u₁..1, q ^ (-β)) :=
    (abs_mul_adjoint_le_of_ae_bound hu₁ hcont hterm hodes hmeas
      ((hint_sq.const_mul C₁).add (hint_rp.const_mul C₂)) (fun _ _ ↦ rfl) hpt).trans_eq
      (by rw [intervalIntegral.integral_add (hint_sq.const_mul C₁) (hint_rp.const_mul C₂),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hC₁_def, hC₂_def]; ring)
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hb1 := mul_le_mul_of_nonneg_left
    (mul_integral_sq_mul_one_sub_sq_le ⟨hu₁.1.le, hu₁.2.le⟩).2 hC₁_nn
  have hb2 := mul_le_mul_of_nonneg_left
    (mul_integral_rpow_neg_le_one hβ ⟨hu₁.1, hu₁.2.le⟩) hC₂_nn
  rw [hC₁_def] at hb1; rw [hC₂_def] at hb2; linarith

end CubicResidualAndAdjointBounds

/-! ### 3. Concrete coupled two-species degradation weak-coupling benchmark -/

section WeakCouplingBenchmark

/-- Explicit coupled two-species degradation travelling-wave benchmark for `ν ∈ (0, 1)` (`κ = 2`,
`c = 2`, `D(u₁, u₂) = 2 + 2 * u₂`, `u₁_prof(z) = (1 + exp z)⁻¹`, `v(q) = q * (1 - q)`,
`u₂(q) = ν * (1 - q)`) jointly satisfying the PDE, moving-frame ODE, phase-plane ODE,
`degradationSecondaryProfile` identity, regularity bounds, variational speed bound, and exact
costate ODE with uniform `O(ε)` cubic residual bound. -/
theorem twoSpeciesWeakCoupling_benchmark {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) :
    let κ : ℝ := 2; let c : ℝ := 2; let D : ℝ → ℝ → ℝ := fun _ y ↦ 2 + 2 * y
    let f : ℝ → ℝ → ℝ := fun q y ↦ q * (1 - q) * (2 - (2 + 2 * y) * (1 - 2 * q) + 2 * q * y)
    let u₁_prof : ℝ → ℝ := fun z ↦ (1 + Real.exp z)⁻¹
    let v : ℝ → ℝ := fun q ↦ q * (1 - q); let u₂ : ℝ → ℝ := fun q ↦ ν * (1 - q)
    let a₁ : ℝ := 20; let a₂ : ℝ := 2
    0 < κ ∧ 0 < c ∧
      IsMultispeciesRDSolution D f (degradationReaction κ)
        (fun x t ↦ u₁_prof (x - c * t)) (fun x t ↦ u₂ (u₁_prof (x - c * t))) ∧
      IsMultispeciesTravellingWaveODE c D f (degradationReaction κ)
        u₁_prof (fun z ↦ v (u₁_prof z)) (fun z ↦ u₂ (u₁_prof z)) ∧
      IsMultispeciesPhasePlaneODE c D f (degradationReaction κ) v u₂ ∧
      (∀ q ∈ Ico (0 : ℝ) 1, u₂ q = degradationSecondaryProfile κ c ν v q) ∧
      u₂ 0 = ν ∧ u₂ 1 = 0 ∧ 0 < a₁ ∧ 0 < a₂ ∧
      (∀ q ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) ν, a₂ ≤ D q y ∧ D q y ≤ a₁ ∧
        |deriv (D q) y| ≤ a₁ ∧ |deriv (fun y' ↦ D q y' * f q y') y| ≤ a₁) ∧
      sSup (twoSpeciesBetaFunctional D f u₂ '' Ico (0 : ℝ) 2) ≤ 1 / 2 * c ^ 2 ∧
      ∃ ω : ℝ → ℝ, u₂ 1 * ω 1 = 0 ∧
        (∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt ω
          ((powerRatioTestNegDeriv 1 q * D q (u₂ q) * (v q) ^ 2 -
            c * v q * powerRatioTest 1 q) * deriv (D q) (u₂ q) +
            deriv (fun y ↦ D q y * f q y) (u₂ q) * powerRatioTest 1 q +
            (κ / c) * (q * ω q / v q)) q) ∧
        (∀ u₁ ∈ Ioo (0 : ℝ) 1,
          |twoSpeciesCubicResidual c κ D (powerRatioTest 1) (powerRatioTestNegDeriv 1)
            u₁ (v u₁) (u₂ u₁) (ω u₁)| ≤
            (c ^ 2 + 2 * c * a₁ + 2 * a₁ ^ 2 + a₁ + c * a₁ + 2 * a₁ ^ 2) *
              weakCouplingParam κ ν c) := by
  intro κ c D f u₁_prof v u₂ a₁ a₂
  have hu₁_deriv : ∀ z : ℝ, HasDerivAt u₁_prof (-v (u₁_prof z)) z := fun z ↦
    ((((Real.hasDerivAt_exp z).const_add 1).inv (add_pos one_pos (Real.exp_pos z)).ne'
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [u₁_prof, v]; field_simp; ring)
  have hu₁_anti : StrictAnti u₁_prof := fun z₁ z₂ hz ↦
    inv_strictAnti₀ (add_pos one_pos (Real.exp_pos z₁)) (by linarith [Real.exp_lt_exp.mpr hz])
  have hu₁_range : Set.range u₁_prof = Ioo (0 : ℝ) 1 := range_eq_Ioo_of_strictAnti_tendsto
    ((continuous_const.add Real.continuous_exp).inv₀ fun z ↦
      (add_pos one_pos (Real.exp_pos z)).ne') hu₁_anti
    (by simpa [u₁_prof] using (Real.tendsto_exp_atBot.const_add 1).inv₀ (by norm_num))
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop))
  have hv_pos : ∀ q ∈ Ioo (0 : ℝ) 1, 0 < v q := fun q hq ↦ mul_pos hq.1 (sub_pos.mpr hq.2)
  have hu₂_deriv_neg : ∀ q : ℝ, HasDerivAt u₂ (-ν) q := fun q ↦
    (((hasDerivAt_id q).const_sub 1).const_mul ν).congr_deriv (by ring)
  have hu₂_deriv : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt u₂ (-(κ / c) * (q * u₂ q / v q)) q :=
    fun q hq ↦ (hu₂_deriv_neg q).congr_deriv
      (by simp only [κ, c, u₂, v]; field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne'])
  have hpp : IsMultispeciesPhasePlaneODE c D f (degradationReaction κ) v u₂ := by
    rw [isMultispeciesPhasePlaneODE_iff]; intro q _
    have hflux : HasDerivAt (fun r ↦ D r (u₂ r) * v r) (-2 * ν * v q + D q (u₂ q) * (1 - 2 * q))
        q := ((((hu₂_deriv_neg q).const_mul 2).const_add 2).congr_deriv (by ring)).mul
        ((((hasDerivAt_id q).mul ((hasDerivAt_id q).const_sub 1)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [id_eq]; ring))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact ⟨hflux.differentiableAt, by rw [hflux.deriv]; simp only [c, D, f, v, u₂]; ring,
      (hu₂_deriv_neg q).differentiableAt,
      by rw [(hu₂_deriv_neg q).deriv, smul_eq_mul, degradationReaction_apply]
         simp only [κ, c, v, u₂]; ring⟩
  have htw := (isMultispeciesTravellingWaveODE_comp_iff hu₁_deriv hu₁_range hv_pos).mpr hpp
  have hu₂_eq_deg : ∀ q ∈ Ico (0 : ℝ) 1, u₂ q = degradationSecondaryProfile κ c ν v q := by
    intro q hq; rcases eq_or_lt_of_le hq.1 with rfl | hq0
    · simp [u₂]
    · rw [degradationSecondaryProfile_apply, intervalIntegral.integral_of_le hq0.le,
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ show r / v r = (1 - r)⁻¹ by
          simp only [v]; field_simp [hr.1.ne', (sub_pos.mpr (lt_of_le_of_lt hr.2 hq.2)).ne'],
        ← intervalIntegral.integral_of_le hq0.le]
      have hlog : ∀ r ∈ uIcc (0 : ℝ) q,
          HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) ((1 - r)⁻¹) r := fun r hr ↦
        ((((hasDerivAt_id r).const_sub 1).log
          (sub_pos.mpr (lt_of_le_of_lt ((uIcc_of_le hq0.le ▸ hr).2) hq.2)).ne').neg).congr_deriv
          (by simp only [id_eq]; ring)
      have hint : IntervalIntegrable (fun r : ℝ ↦ (1 - r)⁻¹) volume 0 q :=
        ((continuous_const.sub continuous_id).continuousOn.inv₀ fun r hr ↦
          (sub_pos.mpr (lt_of_le_of_lt ((uIcc_of_le hq0.le ▸ hr).2) hq.2)).ne').intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hint]; simp only [κ, c, u₂]
      rw [sub_zero, Real.log_one, neg_zero, sub_zero,
        show -(2 / 2 : ℝ) * -Real.log (1 - q) = Real.log (1 - q) by ring,
        Real.exp_log (sub_pos.mpr hq.2)]
  have hdD_eq : ∀ q y : ℝ, deriv (D q) y = 2 := fun _ y ↦
    ((((hasDerivAt_id y).const_mul 2).const_add 2).congr_deriv (mul_one 2)).deriv
  have hDf_deriv : ∀ q y : ℝ, deriv (fun y' ↦ D q y' * f q y') y =
      q * (1 - q) * (4 - 4 * (2 + 2 * y) * (1 - 2 * q) + 4 * q * (1 + 2 * y)) := fun q y ↦ by
    have hyD := (((hasDerivAt_id y).const_mul (2 : ℝ)).const_add 2).congr_deriv (mul_one 2)
    have hf_y : HasDerivAt (f q) (q * (1 - q) * (-2 * (1 - 2 * q) + 2 * q)) y :=
      (((((hyD.mul_const (1 - 2 * q)).const_sub 2).add
        (((hasDerivAt_id y).const_mul (2 * q)).congr_deriv (mul_one _))).const_mul (q * (1 - q))
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact (((hyD.mul hf_y).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [f, id_eq]; ring)).deriv
  have hreg : ∀ q ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) ν,
      a₂ ≤ D q y ∧ D q y ≤ a₁ ∧ |deriv (D q) y| ≤ a₁ ∧
        |deriv (fun y' ↦ D q y' * f q y') y| ≤ a₁ := fun q hq y hy ↦ by
    have hy1 : y ≤ 1 := hy.2.trans hν.2.le
    refine ⟨by simp only [a₂, D]; linarith [hy.1], by simp only [a₁, D]; linarith,
      by rw [hdD_eq q]; norm_num [a₁], ?_⟩
    rw [hDf_deriv q y, abs_mul, abs_of_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hq.2))]
    have habs32 : |4 - 4 * (2 + 2 * y) * (1 - 2 * q) + 4 * q * (1 + 2 * y)| ≤ 32 :=
      abs_le.mpr ⟨by nlinarith [hq.1, hq.2, hy.1, hy1], by nlinarith [hq.1, hq.2, hy.1, hy1]⟩
    exact (mul_le_mul (show q * (1 - q) ≤ (1 / 4 : ℝ) by nlinarith [sq_nonneg (q - 1 / 2)])
      habs32 (abs_nonneg _) (by norm_num)).trans (by norm_num [a₁])
  have hu₂_Icc : ∀ q ∈ Icc (0 : ℝ) 1, u₂ q ∈ Icc (0 : ℝ) ν := fun q hq ↦
    ⟨mul_nonneg hν.1.le (sub_nonneg.mpr hq.2), by simp only [u₂]; nlinarith [hq.1, hν.1]⟩
  have hsSup_le : sSup (twoSpeciesBetaFunctional D f u₂ '' Ico (0 : ℝ) 2) ≤ 1 / 2 * c ^ 2 := by
    refine sSup_twoSpeciesBetaFunctional_le_half_sq_speed_of_flux_bound (M_f := 40) (M_p := 4) hpp
      (by simp only [D, f, u₂]; fun_prop : Continuous _).aestronglyMeasurable (fun q hq ↦ ?_)
      (fun q hq ↦ ?_)
    · have hy := hu₂_Icc q ⟨hq.1.le, hq.2.le⟩; have hy1 : u₂ q ≤ 1 := hy.2.trans hν.2.le
      simp only [D, f]; rw [show (2 + 2 * u₂ q) * (q * (1 - q) *
          (2 - (2 + 2 * u₂ q) * (1 - 2 * q) + 2 * q * u₂ q)) =
        ((2 + 2 * u₂ q) * (2 - (2 + 2 * u₂ q) * (1 - 2 * q) + 2 * q * u₂ q)) * (q * (1 - q)) by
          ring, abs_mul, abs_of_pos (hv_pos q hq)]
      refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (hv_pos q hq).le <;>
        nlinarith [hq.1, hq.2, hy.1, hy1, sq_nonneg (u₂ q), mul_nonneg hq.1.le (sq_nonneg (u₂ q)),
          mul_nonneg (sub_pos.mpr hq.2).le (sq_nonneg (u₂ q))]
    · have hy := hu₂_Icc q ⟨hq.1.le, hq.2.le⟩
      simp only [D]; rw [abs_mul, abs_of_nonneg (by linarith [hy.1]), abs_of_pos (hv_pos q hq)]
      exact mul_le_mul_of_nonneg_right (by linarith [hy.2, hν.2]) (hv_pos q hq).le
  let ω : ℝ → ℝ := fun q ↦ -4 * (1 - q) ^ 3 + 4 * (1 - ν) * (1 - q) ^ 4 + 4 * ν * (1 - q) ^ 5
  have hφ1 : ∀ q ∈ Ioo (0 : ℝ) 1, powerRatioTest 1 q = (1 - q) / q := fun q _ ↦ Real.rpow_one _
  have hϕ1 : ∀ q ∈ Ioo (0 : ℝ) 1, powerRatioTestNegDeriv 1 q = (q ^ 2)⁻¹ := fun q hq ↦ by
    rw [powerRatioTestNegDeriv_apply, show (-1 - 1 : ℝ) = -(2 : ℕ) by norm_num, sub_self,
      Real.rpow_zero, Real.rpow_neg hq.1.le, Real.rpow_natCast]; ring
  have hω_deriv : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt ω
      ((powerRatioTestNegDeriv 1 q * D q (u₂ q) * (v q) ^ 2 -
        c * v q * powerRatioTest 1 q) * deriv (D q) (u₂ q) +
        deriv (fun y ↦ D q y * f q y) (u₂ q) * powerRatioTest 1 q +
        (κ / c) * (q * ω q / v q)) q := fun q hq ↦ by
    have hp : ∀ n : ℕ, HasDerivAt (fun r : ℝ ↦ (1 - r) ^ (n + 1)) (-(n + 1 : ℝ) * (1 - q) ^ n) q :=
      fun n ↦ ((((hasDerivAt_id q).const_sub 1).pow (n + 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [id_eq]; push_cast; ring)
    refine (((((hp 2).const_mul (-4)).add ((hp 3).const_mul (4 * (1 - ν)))).add
      ((hp 4).const_mul (4 * ν))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [hφ1 q hq, hϕ1 q hq, hdD_eq q, hDf_deriv q]
    simp only [κ, c, D, v, u₂, ω]; field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']; ring
  let δv : ℝ → ℝ := fun q ↦
    v q - twoSpeciesOptimalSlope c D (powerRatioTest 1) (powerRatioTestNegDeriv 1) u₂ q
  have hδv_bound : ∀ q ∈ Ioo (0 : ℝ) 1,
      |δv q| ≤ 1 * weakCouplingParam κ ν c * (q * (1 - q)) := fun q hq ↦ by
    have hy := hu₂_Icc q ⟨hq.1.le, hq.2.le⟩
    have hδ_eq : δv q = q * (1 - q) * (2 * u₂ q / (2 + 2 * u₂ q)) := by
      simp only [δv]; rw [twoSpeciesOptimalSlope_powerRatioTest_eq D u₂ one_ne_zero hq]
      simp only [v, c, D]; field_simp [(by linarith [hy.1] : (1 : ℝ) + u₂ q ≠ 0)]; ring
    rw [hδ_eq, abs_of_nonneg (mul_nonneg (hv_pos q hq).le (div_nonneg (by linarith [hy.1])
      (by linarith [hy.1]))), weakCouplingParam_apply, one_mul]; simp only [κ, c]
    have hdiv_le : 2 * u₂ q / (2 + 2 * u₂ q) ≤ 2 * ν / 2 := by
      rw [div_le_div_iff₀ (by linarith [hy.1]) two_pos]; nlinarith [hy.1, hy.2, hν.1]
    exact (mul_le_mul_of_nonneg_left hdiv_le (hv_pos q hq).le).trans_eq (by ring)
  have hu₂_one : u₂ 1 = 0 := by simp only [u₂]; ring
  have hterm_ω : u₂ 1 * ω 1 = 0 := by simp [hu₂_one]
  refine ⟨two_pos, two_pos, htw.isMultispeciesRDSolution, htw, hpp, hu₂_eq_deg,
    by simp only [u₂]; ring, hu₂_one, by norm_num [a₁], two_pos, hreg, hsSup_le,
    ω, hterm_ω, hω_deriv, fun u₁ hu₁ ↦ ?_⟩
  have hε_le : weakCouplingParam κ ν c ≤ 1 := by
    rw [weakCouplingParam_apply]; simp only [κ, c]; linarith [hν.2]
  have hqIcc : ∀ {q : ℝ}, q ∈ Ico u₁ 1 → q ∈ Icc (0 : ℝ) 1 :=
    fun hq ↦ ⟨(lt_of_lt_of_le hu₁.1 hq.1).le, hq.2.le⟩
  have hsub : Ioo u₁ 1 ⊆ Ico u₁ 1 := Ioo_subset_Ico_self
  have hreg_u₂ := fun {q : ℝ} (hq : q ∈ Ico u₁ 1) ↦ hreg q (hqIcc hq) _ (hu₂_Icc q (hqIcc hq))
  simpa only [mul_one, one_mul, one_pow, div_one] using
    abs_twoSpeciesCubicResidual_le_of_perturbation (c := c) (κ := κ) (M_δ := 1)
      (by positivity) (by positivity) zero_le_one ⟨one_pos, one_lt_two⟩ hu₁ hε_le
      (by simp only [u₂, ω]; fun_prop : Continuous _).continuousOn hterm_ω
      (fun q hq ↦ ⟨hu₂_deriv q ⟨lt_trans hu₁.1 hq.1, hq.2⟩,
        hω_deriv q ⟨lt_trans hu₁.1 hq.1, hq.2⟩⟩) (fun q _ ↦ by simp only [δv]; ring)
      (fun _ hq ↦ ⟨lt_of_lt_of_le two_pos (hreg_u₂ hq).1, (hreg_u₂ hq).2.1⟩)
      (fun q hq ↦ hu₂_Icc q (hqIcc (hsub hq))) (fun _ hq ↦ (hreg_u₂ (hsub hq)).2.2.1)
      (fun _ hq ↦ (hreg_u₂ (hsub hq)).2.2.2)
      (fun q hq ↦ hδv_bound q ⟨lt_of_lt_of_le hu₁.1 hq.1, hq.2⟩) (by
        refine (by fun_prop : Continuous fun q : ℝ ↦
          16 * ν * (1 - q) ^ 3 - 20 * ν * (1 - ν) * (1 - q) ^ 4 -
            24 * ν ^ 2 * (1 - q) ^ 5).aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
        have hq01 : q ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hu₁.1 hq.1, hq.2⟩
        rw [hφ1 q hq01, hϕ1 q hq01, hdD_eq q, hDf_deriv q]
        simp only [c, D, v, u₂]; field_simp [hq01.1.ne']; ring)

end WeakCouplingBenchmark

end Papers.arxiv_2603_17601
