module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. M. Mallikarjunaiah,
"An HHT-alpha-based finite element framework for wave propagation in constitutively
nonlinear elastic materials", arXiv:2601.04628v1 (2026), https://arxiv.org/abs/2601.04628.
Original paper copyright (c) 2026 S. M. Mallikarjunaiah, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Dimensional Strain-Limiting Constitutive Law, Compliance Derivatives, and Wave Speed

This module formalizes the one-dimensional Rajagopal strain-limiting scalar constitutive relation,
its exact compliance derivatives and regularity hierarchy across all positive exponent regimes,
its state-dependent hyperbolic stress-wave propagation speed, and its nonlinear least-squares
biomechanical goodness-of-fit functional from `arXiv:2601.04628v1`:

* **1D strain-limiting response** (`strainLimiting1D`):
  $\mathfrak{f}(\sigma) = \sigma / (1 + (b |\sigma|)^a)^{1/a}$, odd symmetry, linear-elastic
  limit at $b = 0$, sign preservation, uniform strain saturation $|\mathfrak{f}(\sigma)| < 1 / b$,
  and exact asymptotic limits $\lim_{\sigma \to \pm\infty} \mathfrak{f}(\sigma) = \pm 1 / b$.
* **Tangent compliance and global $C^1(\mathbb{R})$ regularity** (`tangentCompliance1D`):
  $\mathfrak{f}'(\sigma) = (1 + (b |\sigma|)^a)^{-(1 + 1/a)}$, positivity, upper bound $\le 1$,
  uniform strict hyperbolicity lower bound on $[-M, M]$, global differentiability and $C^1$
  regularity for all $a > 0$ and $b \ge 0$ (including sub-unity $0 < a < 1$), strict monotonicity,
  and $1$-Lipschitz continuity.
* **Second and smooth ($a = 2$) third compliance derivatives** (`secondCompliance1D`,
  `thirdComplianceSmooth`): exact second derivative and $C^2(\mathbb{R})$ regularity for
  $a > 1$, real-analytic $C^\omega(\mathbb{R})$ smoothness and radical/rational-exponent identities
  at $a = 2$, and the exact third derivative entering the consistent Newton--Raphson geometric
  tangent operator.
* **State-dependent stress-wave speed** (`stressWaveSpeed`):
  $c(\sigma) = \sqrt{1 / (\rho \mathfrak{f}'(\sigma))} =
  \rho^{-1/2} (1 + (b |\sigma|)^a)^{(a + 1)/(2a)}$, baseline linear wave speed $\rho^{-1/2}$, and
  strict supersonic wave-speed elevation under nonzero stress for $b > 0$.
* **Biomechanical least-squares goodness-of-fit** (`sumSquaredError`,
  `totalSumSquares`, `rSquaredFit`): nonnegativity, upper bound $R^2 \le 1$,
  exact interpolation characterization $R^2 = 1$, and concrete verification on the sub-unity
  longitudinal thoracic-artery parameters $(a, b) = (0.1765, 0.38106)$.

## Main declarations

* `strainLimiting1D`, `strainLimiting1D_def`,
  `strainLimiting1D_apply`, `strainLimiting1D_zero_stress`,
  `strainLimiting1D_zero_b`, `strainLimiting1D_neg`,
  `strainLimiting1D_pos_iff`, `strainLimiting1D_nonneg_iff`,
  `abs_strainLimiting1D_lt`, `abs_strainLimiting1D_le`,
  `tendsto_strainLimiting1D_atTop`, `tendsto_strainLimiting1D_atBot`
* `tangentCompliance1D`, `tangentCompliance1D_def`,
  `tangentCompliance1D_apply`, `tangentCompliance1D_zero_stress`,
  `tangentCompliance1D_zero_b`, `tangentCompliance1D_neg`,
  `tangentCompliance1D_pos`, `tangentCompliance1D_le_one`,
  `tangentCompliance1D_lower_bound_pos`,
  `le_tangentCompliance1D_of_abs_le`,
  `strictHyperbolicity_tangentCompliance1D`,
  `hasDerivAt_strainLimiting1D`, `deriv_strainLimiting1D`,
  `continuous_tangentCompliance1D`, `contDiff_one_strainLimiting1D`,
  `strictMono_strainLimiting1D`, `lipschitzWith_one_strainLimiting1D`
* `secondCompliance1D`, `secondCompliance1D_def`,
  `secondCompliance1D_apply`, `secondCompliance1D_zero_stress`,
  `secondCompliance1D_zero_b`, `secondCompliance1D_neg`,
  `hasDerivAt_tangentCompliance1D`, `deriv_tangentCompliance1D`,
  `continuous_secondCompliance1D`, `contDiff_two_strainLimiting1D`
* `strainLimiting1D_two_eq`, `tangentCompliance1D_two_eq`,
  `secondCompliance1D_two_eq`, `contDiff_top_strainLimiting1D_two`,
  `thirdComplianceSmooth`, `thirdComplianceSmooth_def`,
  `thirdComplianceSmooth_apply`, `thirdComplianceSmooth_zero`,
  `continuous_thirdComplianceSmooth`, `hasDerivAt_secondCompliance1D_two`
* `stressWaveSpeed`, `stressWaveSpeed_def`,
  `stressWaveSpeed_apply`, `stressWaveSpeed_eq_rpow`,
  `stressWaveSpeed_pos`, `stressWaveSpeed_neg`,
  `stressWaveSpeed_zero_stress`, `stressWaveSpeed_zero_b`,
  `le_stressWaveSpeed`, `lt_stressWaveSpeed`
* `sumSquaredError`, `sumSquaredError_def`,
  `sumSquaredError_apply`, `sumSquaredError_nonneg`,
  `sumSquaredError_eq_zero_iff`,
  `totalSumSquares`, `totalSumSquares_def`,
  `totalSumSquares_apply`, `totalSumSquares_nonneg`,
  `rSquaredFit`, `rSquaredFit_def`, `rSquaredFit_apply`,
  `rSquaredFit_le_one`, `rSquaredFit_eq_one_iff`,
  `thoracicArtery_strainLimiting1D`

## Source correspondence

* `WaveSLM-draft.tex` (`arXiv:2601.04628v1`):
  * Section 2.3–2.4 (`\label{eq:specific_F}`, lines 253–296): `strainLimiting1D`, boundedness,
    strict monotonicity, Lipschitz continuity, `sumSquaredError`,
    `totalSumSquares`, `rSquaredFit`, `thoracicArtery_strainLimiting1D`.
  * Section 2.5–2.6.1 (`\label{1Dmodel}`, lines 305–385): `tangentCompliance1D`,
    `secondCompliance1D`, `stressWaveSpeed`, and wave-speed comparison theorems.
  * Section 3.2.1 (Eq. (30), lines 447–453): `le_tangentCompliance1D_of_abs_le`,
    `tangentCompliance1D_lower_bound_pos`, `strictHyperbolicity_tangentCompliance1D`.
  * Section 3.4.2 & Section 4.2–4.3 (`\label{tangent_matrix_expanded}`, Algorithm 1 line 643,
    Section 4.3 line 686): smooth $a = 2$ specialization and `thirdComplianceSmooth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_04628

/-! ### 1. One-Dimensional Rajagopal Strain-Limiting Response -/

/-- One-dimensional strain-limiting constitutive response mapping Cauchy stress `σ` to linearized
strain `σ / (1 + (b * |σ|) ^ a) ^ (1 / a)` for exponent parameter `a` and nonlinearity magnitude
parameter `b`. -/
noncomputable def strainLimiting1D (a b σ : ℝ) : ℝ :=
  σ / (1 + (b * |σ|) ^ a) ^ (1 / a)

/-- Function-level unfolding of `strainLimiting1D`. -/
theorem strainLimiting1D_def (a b : ℝ) :
    strainLimiting1D a b = fun σ ↦ σ / (1 + (b * |σ|) ^ a) ^ (1 / a) := by
  rfl

/-- Pointwise evaluation of `strainLimiting1D`. -/
@[simp, grind =]
theorem strainLimiting1D_apply (a b σ : ℝ) :
    strainLimiting1D a b σ = σ / (1 + (b * |σ|) ^ a) ^ (1 / a) := by
  rfl

/-- Zero Cauchy stress produces zero linearized strain. -/
@[grind =]
theorem strainLimiting1D_zero_stress (a b : ℝ) : strainLimiting1D a b 0 = 0 := by
  simp

/-- When the nonlinearity parameter `b` vanishes and `0 < a`, the strain-limiting response reduces
to the linear identity law `σ ↦ σ`. -/
theorem strainLimiting1D_zero_b {a : ℝ} (ha : 0 < a) (σ : ℝ) :
    strainLimiting1D a 0 σ = σ := by
  rw [strainLimiting1D_apply, zero_mul, Real.zero_rpow ha.ne', add_zero, Real.one_rpow, div_one]

/-- Odd symmetry of the one-dimensional strain-limiting response under stress reversal. -/
theorem strainLimiting1D_neg (a b σ : ℝ) :
    strainLimiting1D a b (-σ) = -strainLimiting1D a b σ := by
  rw [strainLimiting1D_apply, strainLimiting1D_apply, abs_neg, neg_div]

private lemma one_le_base {b : ℝ} (hb : 0 ≤ b) (a σ : ℝ) :
    1 ≤ 1 + (b * |σ|) ^ a :=
  le_add_of_nonneg_right (Real.rpow_nonneg (mul_nonneg hb (abs_nonneg σ)) a)

private lemma base_pos {b : ℝ} (hb : 0 ≤ b) (a σ : ℝ) :
    0 < 1 + (b * |σ|) ^ a :=
  zero_lt_one.trans_le (one_le_base hb a σ)

private lemma one_le_denom {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    1 ≤ (1 + (b * |σ|) ^ a) ^ (1 / a) :=
  Real.one_le_rpow (one_le_base hb a σ) (one_div_nonneg.mpr ha.le)

private lemma denom_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    0 < (1 + (b * |σ|) ^ a) ^ (1 / a) :=
  zero_lt_one.trans_le (one_le_denom ha hb σ)

/-- For `0 < a` and `0 ≤ b`, the strain-limiting response is strictly positive if and only if the
applied stress is strictly positive. -/
theorem strainLimiting1D_pos_iff {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    0 < strainLimiting1D a b σ ↔ 0 < σ := by
  rw [strainLimiting1D_apply, div_pos_iff_of_pos_right (denom_pos ha hb σ)]

/-- For `0 < a` and `0 ≤ b`, the strain-limiting response is nonnegative if and only if the applied
stress is nonnegative. -/
theorem strainLimiting1D_nonneg_iff {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    0 ≤ strainLimiting1D a b σ ↔ 0 ≤ σ := by
  have hd : 0 < (1 + (b * |σ|) ^ a) ^ (1 / a) := denom_pos ha hb σ
  rw [strainLimiting1D_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ div_nonneg h hd.le⟩
  have hm := mul_nonneg h hd.le
  rwa [div_mul_cancel₀ σ hd.ne'] at hm

/-- Strict uniform strain saturation bound: for `0 < a` and `0 < b`, every stress `σ` produces
strain magnitude strictly below `1 / b`. -/
theorem abs_strainLimiting1D_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (σ : ℝ) :
    |strainLimiting1D a b σ| < 1 / b := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · rw [strainLimiting1D_zero_stress, abs_zero]
    exact one_div_pos.mpr hb
  · have hden : 0 < (1 + (b * |σ|) ^ a) ^ (1 / a) := denom_pos ha hb.le σ
    rw [strainLimiting1D_apply, abs_div, abs_of_pos hden, div_lt_div_iff₀ hden hb, one_mul,
      mul_comm |σ| b]
    have hbs_nonneg : 0 ≤ b * |σ| := mul_nonneg hb.le (abs_nonneg σ)
    have hpow : ((b * |σ|) ^ a) ^ (1 / a) = b * |σ| := by
      rw [← Real.rpow_mul hbs_nonneg, mul_one_div_cancel ha.ne', Real.rpow_one]
    calc
      b * |σ| = ((b * |σ|) ^ a) ^ (1 / a) := hpow.symm
      _ < (1 + (b * |σ|) ^ a) ^ (1 / a) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hbs_nonneg a) (lt_one_add _) (one_div_pos.mpr ha)

/-- Uniform strain saturation bound: for `0 < a` and `0 < b`, `|strainLimiting1D a b σ| ≤ 1 / b`. -/
theorem abs_strainLimiting1D_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (σ : ℝ) :
    |strainLimiting1D a b σ| ≤ 1 / b :=
  (abs_strainLimiting1D_lt ha hb σ).le

/-- Positive saturation limit: as `σ → +∞`, `strainLimiting1D a b σ` converges to `1 / b`. -/
theorem tendsto_strainLimiting1D_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (strainLimiting1D a b) Filter.atTop (nhds (1 / b)) := by
  have hba : Filter.Tendsto (fun σ : ℝ ↦ (b * σ) ^ a) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp (Filter.Tendsto.const_mul_atTop hb Filter.tendsto_id)
  have hinv : Filter.Tendsto (fun σ : ℝ ↦ ((b * σ) ^ a)⁻¹ + 1) Filter.atTop (nhds 1) := by
    simpa using (tendsto_inv_atTop_zero.comp hba).add_const (1 : ℝ)
  have hrpow :
      Filter.Tendsto (fun σ : ℝ ↦ (((b * σ) ^ a)⁻¹ + 1) ^ (1 / a)) Filter.atTop (nhds 1) := by
    have h1 :=
      (Real.continuousAt_rpow_const 1 (1 / a) (Or.inl one_ne_zero)).tendsto.comp hinv
    simpa only [Function.comp_def, Real.one_rpow] using h1
  have hlim :
      Filter.Tendsto (fun σ : ℝ ↦ 1 / (b * (((b * σ) ^ a)⁻¹ + 1) ^ (1 / a)))
        Filter.atTop (nhds (1 / b)) := by
    have hmul : Filter.Tendsto (fun σ : ℝ ↦ b * (((b * σ) ^ a)⁻¹ + 1) ^ (1 / a))
        Filter.atTop (nhds b) := by
      simpa using hrpow.const_mul b
    exact tendsto_const_nhds.div hmul hb.ne'
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with σ hσ
  have hbs : 0 < b * σ := mul_pos hb hσ
  have hbsa : 0 < (b * σ) ^ a := Real.rpow_pos_of_pos hbs a
  have hfac : 1 + (b * σ) ^ a = (b * σ) ^ a * (((b * σ) ^ a)⁻¹ + 1) := by
    rw [mul_add, mul_inv_cancel₀ hbsa.ne', mul_one, add_comm]
  have hfac_rpow :
      (1 + (b * σ) ^ a) ^ (1 / a) = b * σ * (((b * σ) ^ a)⁻¹ + 1) ^ (1 / a) := by
    rw [hfac, Real.mul_rpow hbsa.le (by positivity), ← Real.rpow_mul hbs.le,
      mul_one_div_cancel ha.ne', Real.rpow_one]
  rw [strainLimiting1D_apply, abs_of_pos hσ, hfac_rpow]
  field_simp [hσ.ne', hb.ne']

/-- Negative saturation limit: as `σ → -∞`, `strainLimiting1D a b σ` converges to `-(1 / b)`. -/
theorem tendsto_strainLimiting1D_atBot {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (strainLimiting1D a b) Filter.atBot (nhds (-(1 / b))) := by
  have h := (tendsto_strainLimiting1D_atTop ha hb).neg.comp Filter.tendsto_neg_atBot_atTop
  refine h.congr fun σ ↦ ?_
  rw [Function.comp_apply, strainLimiting1D_neg, neg_neg]

/-! ### 2. Tangent Compliance, Second Derivative, Smooth Specialization, and Regularity -/

/-- First stress derivative (tangent compliance) `(1 + (b * |σ|) ^ a) ^ (-(1 + 1 / a))` of the
one-dimensional strain-limiting response. -/
noncomputable def tangentCompliance1D (a b σ : ℝ) : ℝ :=
  (1 + (b * |σ|) ^ a) ^ (-(1 + 1 / a))

/-- Function-level unfolding of `tangentCompliance1D`. -/
theorem tangentCompliance1D_def (a b : ℝ) :
    tangentCompliance1D a b = fun σ ↦ (1 + (b * |σ|) ^ a) ^ (-(1 + 1 / a)) := by
  rfl

/-- Pointwise evaluation of `tangentCompliance1D`. -/
@[simp, grind =]
theorem tangentCompliance1D_apply (a b σ : ℝ) :
    tangentCompliance1D a b σ = (1 + (b * |σ|) ^ a) ^ (-(1 + 1 / a)) := by
  rfl

/-- At zero stress and `0 < a`, the tangent compliance equals unity. -/
theorem tangentCompliance1D_zero_stress {a : ℝ} (ha : 0 < a) (b : ℝ) :
    tangentCompliance1D a b 0 = 1 := by
  rw [tangentCompliance1D_apply, abs_zero, mul_zero, Real.zero_rpow ha.ne', add_zero,
    Real.one_rpow]

/-- When `b = 0` and `0 < a`, the tangent compliance is identically equal to unity. -/
theorem tangentCompliance1D_zero_b {a : ℝ} (ha : 0 < a) (σ : ℝ) :
    tangentCompliance1D a 0 σ = 1 := by
  rw [tangentCompliance1D_apply, zero_mul, Real.zero_rpow ha.ne', add_zero, Real.one_rpow]

/-- Even symmetry of the tangent compliance under stress reversal. -/
theorem tangentCompliance1D_neg (a b σ : ℝ) :
    tangentCompliance1D a b (-σ) = tangentCompliance1D a b σ := by
  rw [tangentCompliance1D_apply, tangentCompliance1D_apply, abs_neg]

private lemma one_le_base_rpow_one_add_inv {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    1 ≤ (1 + (b * |σ|) ^ a) ^ (1 + 1 / a) :=
  Real.one_le_rpow (one_le_base hb a σ) (by positivity)

/-- Strict positivity of the tangent compliance for `0 < a` and `0 ≤ b` over all stresses. -/
theorem tangentCompliance1D_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    0 < tangentCompliance1D a b σ := by
  rw [tangentCompliance1D_apply, Real.rpow_neg (base_pos hb a σ).le]
  exact inv_pos.mpr (zero_lt_one.trans_le (one_le_base_rpow_one_add_inv ha hb σ))

/-- Upper bound on the tangent compliance: for `0 < a` and `0 ≤ b`,
`tangentCompliance1D a b σ ≤ 1`. -/
theorem tangentCompliance1D_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    tangentCompliance1D a b σ ≤ 1 := by
  rw [tangentCompliance1D_apply, Real.rpow_neg (base_pos hb a σ).le]
  exact inv_le_one_of_one_le₀ (one_le_base_rpow_one_add_inv ha hb σ)

/-- Strict positivity of the uniform hyperbolicity lower-bound constant
`(1 + (b * M) ^ a) ^ (-(1 + 1 / a))` on bounded stress intervals `[-M, M]`. -/
theorem tangentCompliance1D_lower_bound_pos {a b M : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hM : 0 ≤ M) :
    0 < (1 + (b * M) ^ a) ^ (-(1 + 1 / a)) := by
  have h := tangentCompliance1D_pos ha hb M
  rwa [tangentCompliance1D_apply, abs_of_nonneg hM] at h

/-- Uniform strict hyperbolicity lower bound on `[-M, M]`: for `0 < a`, `0 ≤ b`, and `|σ| ≤ M`,
`(1 + (b * M) ^ a) ^ (-(1 + 1 / a)) ≤ tangentCompliance1D a b σ`. -/
theorem le_tangentCompliance1D_of_abs_le {a b σ : ℝ} (M : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hσ : |σ| ≤ M) :
    (1 + (b * M) ^ a) ^ (-(1 + 1 / a)) ≤ tangentCompliance1D a b σ := by
  have hM : 0 ≤ M := (abs_nonneg σ).trans hσ
  have hbM_pos : 0 < 1 + (b * M) ^ a := by
    have h0 := base_pos hb a M
    rwa [abs_of_nonneg hM] at h0
  have hbase_le : 1 + (b * |σ|) ^ a ≤ 1 + (b * M) ^ a := by
    have hr :=
      Real.rpow_le_rpow (mul_nonneg hb (abs_nonneg σ)) (mul_le_mul_of_nonneg_left hσ hb) ha.le
    linarith
  have hrpow_le :
      (1 + (b * |σ|) ^ a) ^ (1 + 1 / a) ≤ (1 + (b * M) ^ a) ^ (1 + 1 / a) :=
    Real.rpow_le_rpow (base_pos hb a σ).le hbase_le (by positivity)
  rw [tangentCompliance1D_apply, Real.rpow_neg hbM_pos.le, Real.rpow_neg (base_pos hb a σ).le]
  exact inv_anti₀ (zero_lt_one.trans_le (one_le_base_rpow_one_add_inv ha hb σ)) hrpow_le

/-- Combined uniform strict hyperbolicity bound on `[-M, M]`: for `0 < a`, `0 ≤ b`, and `0 ≤ M`,
the constant `c₀ = (1 + (b * M) ^ a) ^ (-(1 + 1 / a))` is strictly positive and bounds
`tangentCompliance1D a b σ` from below whenever `|σ| ≤ M`. -/
theorem strictHyperbolicity_tangentCompliance1D {a b M : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hM : 0 ≤ M) :
    0 < (1 + (b * M) ^ a) ^ (-(1 + 1 / a)) ∧
      ∀ σ : ℝ, |σ| ≤ M → (1 + (b * M) ^ a) ^ (-(1 + 1 / a)) ≤ tangentCompliance1D a b σ :=
  ⟨tangentCompliance1D_lower_bound_pos ha hb hM, fun _ hσ ↦
    le_tangentCompliance1D_of_abs_le M ha hb hσ⟩

private lemma hasDerivAt_strainLimiting1D_pos {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) :
    HasDerivAt (strainLimiting1D a b) (tangentCompliance1D a b σ) σ := by
  have hbs : 0 < b * σ := mul_pos hb hσ
  have hu_pos : 0 < 1 + (b * σ) ^ a := by positivity
  have h_bx : HasDerivAt (fun x : ℝ ↦ b * x) b σ := by
    simpa using (hasDerivAt_id σ).const_mul b
  have h_u : HasDerivAt (fun x : ℝ ↦ 1 + (b * x) ^ a) (b * a * (b * σ) ^ (a - 1)) σ := by
    simpa using (h_bx.rpow_const (Or.inl hbs.ne')).const_add 1
  have h_v : HasDerivAt (fun x : ℝ ↦ (1 + (b * x) ^ a) ^ (-(1 / a)))
      ((b * a * (b * σ) ^ (a - 1)) * (-(1 / a)) * (1 + (b * σ) ^ a) ^ (-(1 / a) - 1)) σ :=
    h_u.rpow_const (Or.inl hu_pos.ne')
  have h_prod : HasDerivAt (fun x : ℝ ↦ x * (1 + (b * x) ^ a) ^ (-(1 / a)))
      (1 * (1 + (b * σ) ^ a) ^ (-(1 / a)) +
        σ * ((b * a * (b * σ) ^ (a - 1)) * (-(1 / a)) * (1 + (b * σ) ^ a) ^ (-(1 / a) - 1))) σ :=
    (hasDerivAt_id σ).mul h_v
  have h_eq_fn :
      (fun x : ℝ ↦ x * (1 + (b * x) ^ a) ^ (-(1 / a))) =ᶠ[nhds σ] strainLimiting1D a b := by
    filter_upwards [Ioi_mem_nhds hσ] with x hx
    have hux : 0 ≤ 1 + (b * x) ^ a := by
      have : 0 ≤ b * x := mul_nonneg hb.le hx.le
      positivity
    change x * (1 + (b * x) ^ a) ^ (-(1 / a)) = strainLimiting1D a b x
    rw [strainLimiting1D_apply, abs_of_pos hx, Real.rpow_neg hux, ← div_eq_mul_inv]
  refine (h_prod.congr_of_eventuallyEq h_eq_fn.symm).congr_deriv ?_
  have hexp1 : -(1 / a) - 1 = -(1 + 1 / a) := by ring
  have hexp2 : (1 + (b * σ) ^ a) ^ (-(1 / a)) =
      (1 + (b * σ) ^ a) * (1 + (b * σ) ^ a) ^ (-(1 + 1 / a)) := by
    have h1 : -(1 / a) = 1 + -(1 + 1 / a) := by ring
    rw [h1, Real.rpow_add hu_pos, Real.rpow_one]
  have hbs_pow : (b * σ) ^ (a - 1) * (b * σ) = (b * σ) ^ a := by
    rw [← Real.rpow_add_one hbs.ne', sub_add_cancel]
  have hcancel :
      σ * ((b * a * (b * σ) ^ (a - 1)) * (-(1 / a)) * (1 + (b * σ) ^ a) ^ (-(1 / a) - 1)) =
        -((b * σ) ^ a) * (1 + (b * σ) ^ a) ^ (-(1 + 1 / a)) := by
    rw [hexp1]
    calc
      σ * ((b * a * (b * σ) ^ (a - 1)) * (-(1 / a)) * (1 + (b * σ) ^ a) ^ (-(1 + 1 / a)))
          = -(a * (1 / a)) * ((b * σ) ^ (a - 1) * (b * σ)) *
              (1 + (b * σ) ^ a) ^ (-(1 + 1 / a)) := by ring
      _ = -((b * σ) ^ a) * (1 + (b * σ) ^ a) ^ (-(1 + 1 / a)) := by
          rw [mul_one_div_cancel ha.ne', hbs_pow, neg_one_mul]
  rw [tangentCompliance1D_apply, abs_of_pos hσ, one_mul, hexp2, hcancel]
  ring

/-- Global differentiability of `strainLimiting1D` across all stresses `σ : ℝ` for all `0 < a` and
`0 ≤ b` (including the sub-unity exponent regime `0 < a < 1`). -/
theorem hasDerivAt_strainLimiting1D {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    HasDerivAt (strainLimiting1D a b) (tangentCompliance1D a b σ) σ := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hfn : strainLimiting1D a 0 = id := funext (strainLimiting1D_zero_b ha)
    rw [hfn, tangentCompliance1D_zero_b ha σ]
    exact hasDerivAt_id σ
  · rcases lt_trichotomy σ 0 with hσ_neg | rfl | hσ_pos
    · have hpos := hasDerivAt_strainLimiting1D_pos ha hb_pos (neg_pos.mpr hσ_neg)
      have hcomp := (hpos.comp σ (hasDerivAt_id σ).neg).neg
      have hfn : (-strainLimiting1D a b ∘ Neg.neg) =ᶠ[nhds σ] strainLimiting1D a b :=
        Filter.Eventually.of_forall fun x ↦ by
          change -strainLimiting1D a b (-x) = strainLimiting1D a b x
          rw [strainLimiting1D_neg, neg_neg]
      refine (hcomp.congr_of_eventuallyEq hfn.symm).congr_deriv ?_
      rw [tangentCompliance1D_neg]
      ring
    · rw [hasDerivAt_iff_tendsto_slope_zero, tangentCompliance1D_zero_stress ha b]
      have hcont_abs : Continuous (fun t : ℝ ↦ 1 + (b * |t|) ^ a) :=
        continuous_const.add
          ((continuous_const.mul continuous_abs).rpow_const fun _ ↦ Or.inr ha.le)
      have hcont_denom : Continuous (fun t : ℝ ↦ (1 + (b * |t|) ^ a) ^ (1 / a)) :=
        hcont_abs.rpow_const fun t ↦ Or.inl (base_pos hb_pos.le a t).ne'
      have hcont_inv : ContinuousAt (fun t : ℝ ↦ ((1 + (b * |t|) ^ a) ^ (1 / a))⁻¹) 0 :=
        hcont_denom.continuousAt.inv₀ (denom_pos ha hb_pos.le 0).ne'
      have hlim0 : Filter.Tendsto (fun t : ℝ ↦ ((1 + (b * |t|) ^ a) ^ (1 / a))⁻¹)
          (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
        have hv : ((1 + (b * |(0 : ℝ)|) ^ a) ^ (1 / a))⁻¹ = 1 := by
          rw [abs_zero, mul_zero, Real.zero_rpow ha.ne', add_zero, Real.one_rpow, inv_one]
        have htend := hcont_inv.tendsto
        rw [hv] at htend
        exact tendsto_nhdsWithin_of_tendsto_nhds htend
      refine hlim0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
      change ((1 + (b * |t|) ^ a) ^ (1 / a))⁻¹ =
        t⁻¹ • (strainLimiting1D a b (0 + t) - strainLimiting1D a b 0)
      rw [zero_add, strainLimiting1D_zero_stress, sub_zero, strainLimiting1D_apply, smul_eq_mul]
      field_simp [ht']
    · exact hasDerivAt_strainLimiting1D_pos ha hb_pos hσ_pos

/-- Exact derivative formula `deriv (strainLimiting1D a b) σ = tangentCompliance1D a b σ` for
`0 < a` and `0 ≤ b`. -/
theorem deriv_strainLimiting1D {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    deriv (strainLimiting1D a b) σ = tangentCompliance1D a b σ :=
  (hasDerivAt_strainLimiting1D ha hb σ).deriv

/-- Continuity of the tangent compliance `tangentCompliance1D a b` on `ℝ` for `0 < a` and
`0 ≤ b`. -/
theorem continuous_tangentCompliance1D {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Continuous (tangentCompliance1D a b) := by
  rw [tangentCompliance1D_def]
  have hbase : Continuous (fun σ : ℝ ↦ 1 + (b * |σ|) ^ a) :=
    continuous_const.add ((continuous_const.mul continuous_abs).rpow_const fun _ ↦ Or.inr ha.le)
  exact hbase.rpow_const fun σ ↦ Or.inl (base_pos hb a σ).ne'

/-- Global `C^1(ℝ)` regularity of `strainLimiting1D a b` for all `0 < a` and `0 ≤ b`. -/
theorem contDiff_one_strainLimiting1D {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ContDiff ℝ 1 (strainLimiting1D a b) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun σ ↦ (hasDerivAt_strainLimiting1D ha hb σ).differentiableAt, ?_⟩
  have hd : deriv (strainLimiting1D a b) = tangentCompliance1D a b :=
    funext (deriv_strainLimiting1D ha hb)
  rw [hd]
  exact continuous_tangentCompliance1D ha hb

/-- Strict monotonicity of `strainLimiting1D a b` on `ℝ` for `0 < a` and `0 ≤ b`. -/
theorem strictMono_strainLimiting1D {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    StrictMono (strainLimiting1D a b) := by
  refine strictMono_of_deriv_pos fun σ ↦ ?_
  rw [deriv_strainLimiting1D ha hb]
  exact tangentCompliance1D_pos ha hb σ

/-- Global `1`-Lipschitz continuity of `strainLimiting1D a b` on `ℝ` for `0 < a` and `0 ≤ b`. -/
theorem lipschitzWith_one_strainLimiting1D {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    LipschitzWith 1 (strainLimiting1D a b) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun σ ↦ (hasDerivAt_strainLimiting1D ha hb σ).differentiableAt) fun σ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_strainLimiting1D ha hb,
    abs_of_pos (tangentCompliance1D_pos ha hb σ), NNReal.coe_one]
  exact tangentCompliance1D_le_one ha hb σ

/-- Second stress derivative `-(a + 1) * b ^ a * sign(σ) * |σ| ^ (a - 1) *
(1 + (b * |σ|) ^ a) ^ (-(2 + 1 / a))` of the one-dimensional strain-limiting response. -/
noncomputable def secondCompliance1D (a b σ : ℝ) : ℝ :=
  -(a + 1) * b ^ a * Real.sign σ * |σ| ^ (a - 1) * (1 + (b * |σ|) ^ a) ^ (-(2 + 1 / a))

/-- Function-level unfolding of `secondCompliance1D`. -/
theorem secondCompliance1D_def (a b : ℝ) :
    secondCompliance1D a b = fun σ ↦
      -(a + 1) * b ^ a * Real.sign σ * |σ| ^ (a - 1) * (1 + (b * |σ|) ^ a) ^ (-(2 + 1 / a)) := by
  rfl

/-- Pointwise evaluation of `secondCompliance1D`. -/
@[simp, grind =]
theorem secondCompliance1D_apply (a b σ : ℝ) :
    secondCompliance1D a b σ =
      -(a + 1) * b ^ a * Real.sign σ * |σ| ^ (a - 1) * (1 + (b * |σ|) ^ a) ^ (-(2 + 1 / a)) := by
  rfl

/-- At zero stress and `1 < a`, the second compliance derivative vanishes. -/
theorem secondCompliance1D_zero_stress {a : ℝ} (ha : 1 < a) (b : ℝ) :
    secondCompliance1D a b 0 = 0 := by
  rw [secondCompliance1D_apply, abs_zero, Real.zero_rpow (sub_pos.mpr ha).ne', mul_zero, zero_mul]

/-- When `b = 0` and `0 < a`, the second compliance derivative vanishes identically. -/
theorem secondCompliance1D_zero_b {a : ℝ} (ha : 0 < a) (σ : ℝ) :
    secondCompliance1D a 0 σ = 0 := by
  rw [secondCompliance1D_apply, Real.zero_rpow ha.ne', mul_zero, zero_mul, zero_mul, zero_mul]

/-- Odd symmetry of `secondCompliance1D` under stress reversal. -/
theorem secondCompliance1D_neg (a b σ : ℝ) :
    secondCompliance1D a b (-σ) = -secondCompliance1D a b σ := by
  rw [secondCompliance1D_apply, secondCompliance1D_apply, Real.sign_neg, abs_neg]
  ring

private lemma hasDerivAt_abs_rpow_zero {a : ℝ} (ha : 1 < a) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ a) 0 0 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : Continuous (fun t : ℝ ↦ |t| ^ (a - 1)) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr ha1.le
  have hlim_abs : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (a - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hv : |(0 : ℝ)| ^ (a - 1) = 0 := by rw [abs_zero, Real.zero_rpow ha1.ne']
    have htend := (hcont.continuousAt (x := 0)).tendsto
    rw [hv] at htend
    exact tendsto_nhdsWithin_of_tendsto_nhds htend
  refine squeeze_zero_norm' ?_ hlim_abs
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  have hta : 0 < |t| := abs_pos.mpr ht'
  rw [zero_add, abs_zero, Real.zero_rpow ha0.ne', sub_zero, smul_eq_mul, Real.norm_eq_abs,
    abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg hta.le a), Real.rpow_sub hta, Real.rpow_one,
    div_eq_inv_mul]

private lemma hasDerivAt_tangentCompliance1D_pos {a b σ : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hσ : 0 < σ) :
    HasDerivAt (tangentCompliance1D a b) (secondCompliance1D a b σ) σ := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hbs : 0 < b * σ := mul_pos hb hσ
  have hu_pos : 0 < 1 + (b * σ) ^ a := by positivity
  have h_bx : HasDerivAt (fun x : ℝ ↦ b * x) b σ := by
    simpa using (hasDerivAt_id σ).const_mul b
  have h_u : HasDerivAt (fun x : ℝ ↦ 1 + (b * x) ^ a) (b * a * (b * σ) ^ (a - 1)) σ := by
    simpa using (h_bx.rpow_const (Or.inl hbs.ne')).const_add 1
  have h_comp : HasDerivAt (fun x : ℝ ↦ (1 + (b * x) ^ a) ^ (-(1 + 1 / a)))
      ((b * a * (b * σ) ^ (a - 1)) * (-(1 + 1 / a)) *
        (1 + (b * σ) ^ a) ^ (-(1 + 1 / a) - 1)) σ :=
    h_u.rpow_const (Or.inl hu_pos.ne')
  have h_eq : (fun x : ℝ ↦ (1 + (b * x) ^ a) ^ (-(1 + 1 / a))) =ᶠ[nhds σ]
      tangentCompliance1D a b := by
    filter_upwards [Ioi_mem_nhds hσ] with x hx
    rw [tangentCompliance1D_apply, abs_of_pos hx]
  refine (h_comp.congr_of_eventuallyEq h_eq.symm).congr_deriv ?_
  have hb_split : b * (b * σ) ^ (a - 1) = b ^ a * σ ^ (a - 1) := by
    rw [Real.mul_rpow hb.le hσ.le, ← mul_assoc, mul_comm b (b ^ (a - 1)),
      ← Real.rpow_add_one hb.ne', sub_add_cancel]
  have ha_mul : a * (-(1 + 1 / a)) = -(a + 1) := by
    field_simp [ha0.ne']
  have hexp : -(1 + 1 / a) - 1 = -(2 + 1 / a) := by ring
  rw [secondCompliance1D_apply, Real.sign_of_pos hσ, abs_of_pos hσ, hexp]
  calc
    (b * a * (b * σ) ^ (a - 1)) * (-(1 + 1 / a)) * (1 + (b * σ) ^ a) ^ (-(2 + 1 / a))
        = (a * (-(1 + 1 / a))) * (b * (b * σ) ^ (a - 1)) *
            (1 + (b * σ) ^ a) ^ (-(2 + 1 / a)) := by ring
    _ = -(a + 1) * b ^ a * 1 * σ ^ (a - 1) * (1 + (b * σ) ^ a) ^ (-(2 + 1 / a)) := by
        rw [ha_mul, hb_split]
        ring

/-- Differentiability of `tangentCompliance1D a b` across all stresses `σ : ℝ` whenever `1 < a`
and `0 ≤ b`. -/
theorem hasDerivAt_tangentCompliance1D {a b : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (σ : ℝ) :
    HasDerivAt (tangentCompliance1D a b) (secondCompliance1D a b σ) σ := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hfn : tangentCompliance1D a 0 = fun _ ↦ 1 := funext (tangentCompliance1D_zero_b ha0)
    rw [hfn, secondCompliance1D_zero_b ha0 σ]
    exact hasDerivAt_const σ 1
  · rcases lt_trichotomy σ 0 with hσ_neg | rfl | hσ_pos
    · have hpos := hasDerivAt_tangentCompliance1D_pos ha hb_pos (neg_pos.mpr hσ_neg)
      have hcomp := hpos.comp σ (hasDerivAt_id σ).neg
      have hfn : (tangentCompliance1D a b ∘ Neg.neg) =ᶠ[nhds σ] tangentCompliance1D a b :=
        Filter.Eventually.of_forall (tangentCompliance1D_neg a b)
      refine (hcomp.congr_of_eventuallyEq hfn.symm).congr_deriv ?_
      rw [secondCompliance1D_neg]
      ring
    · have hfn : tangentCompliance1D a b =
          fun x : ℝ ↦ (1 + b ^ a * |x| ^ a) ^ (-(1 + 1 / a)) := by
        ext x
        rw [tangentCompliance1D_apply, Real.mul_rpow hb_pos.le (abs_nonneg x)]
      have h_inner : HasDerivAt (fun x : ℝ ↦ 1 + b ^ a * |x| ^ a) (b ^ a * 0) 0 :=
        ((hasDerivAt_abs_rpow_zero ha).const_mul (b ^ a)).const_add 1
      have h0_base : 1 + b ^ a * |(0 : ℝ)| ^ a ≠ 0 := by
        rw [abs_zero, Real.zero_rpow ha0.ne', mul_zero, add_zero]
        exact one_ne_zero
      have h_rpow := h_inner.rpow_const (p := -(1 + 1 / a)) (Or.inl h0_base)
      rw [hfn, secondCompliance1D_zero_stress ha b]
      refine h_rpow.congr_deriv ?_
      ring
    · exact hasDerivAt_tangentCompliance1D_pos ha hb_pos hσ_pos

/-- Exact derivative formula `deriv (tangentCompliance1D a b) σ = secondCompliance1D a b σ` for
`1 < a` and `0 ≤ b`. -/
theorem deriv_tangentCompliance1D {a b : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (σ : ℝ) :
    deriv (tangentCompliance1D a b) σ = secondCompliance1D a b σ :=
  (hasDerivAt_tangentCompliance1D ha hb σ).deriv

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

private lemma continuous_sign_mul_abs_rpow {p : ℝ} (hp : 0 < p) :
    Continuous (fun σ : ℝ ↦ Real.sign σ * |σ| ^ p) := by
  rw [continuous_iff_continuousAt]
  intro σ
  rcases lt_trichotomy σ 0 with hneg | rfl | hpos
  · have h_eq : (fun x : ℝ ↦ -(|x| ^ p)) =ᶠ[nhds σ] fun x : ℝ ↦ Real.sign x * |x| ^ p := by
      filter_upwards [Iio_mem_nhds hneg] with x hx
      rw [Real.sign_of_neg hx, neg_one_mul]
    exact ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).neg.continuousAt).congr h_eq
  · rw [ContinuousAt, Real.sign_zero, zero_mul]
    have hcont : Continuous (fun x : ℝ ↦ |x| ^ p) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
    have hlim : Filter.Tendsto (fun x : ℝ ↦ |x| ^ p) (nhds 0) (nhds 0) := by
      have hv : |(0 : ℝ)| ^ p = 0 := by rw [abs_zero, Real.zero_rpow hp.ne']
      have htend := (hcont.continuousAt (x := 0)).tendsto
      rwa [hv] at htend
    refine squeeze_zero_norm (fun x ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg x) p) (abs_sign_le_one x)
  · have h_eq : (fun x : ℝ ↦ |x| ^ p) =ᶠ[nhds σ] fun x : ℝ ↦ Real.sign x * |x| ^ p := by
      filter_upwards [Ioi_mem_nhds hpos] with x hx
      rw [Real.sign_of_pos hx, one_mul]
    exact ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).continuousAt).congr h_eq

/-- Continuity of `secondCompliance1D a b` on `ℝ` for `1 < a` and `0 ≤ b`. -/
theorem continuous_secondCompliance1D {a b : ℝ} (ha : 1 < a) (hb : 0 ≤ b) :
    Continuous (secondCompliance1D a b) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have h_sig : Continuous (fun σ : ℝ ↦ -(a + 1) * b ^ a * (Real.sign σ * |σ| ^ (a - 1))) :=
    continuous_const.mul (continuous_sign_mul_abs_rpow (sub_pos.mpr ha))
  have h_base : Continuous (fun σ : ℝ ↦ (1 + (b * |σ|) ^ a) ^ (-(2 + 1 / a))) :=
    (continuous_const.add ((continuous_const.mul continuous_abs).rpow_const fun _ ↦ Or.inr ha0.le))
      |>.rpow_const fun σ ↦ Or.inl (base_pos hb a σ).ne'
  have h_eq : secondCompliance1D a b = fun σ : ℝ ↦
      (-(a + 1) * b ^ a * (Real.sign σ * |σ| ^ (a - 1))) *
        (1 + (b * |σ|) ^ a) ^ (-(2 + 1 / a)) := by
    ext σ
    rw [secondCompliance1D_apply]
    ring
  rw [h_eq]
  exact h_sig.mul h_base

/-- Global `C^2(ℝ)` regularity of `strainLimiting1D a b` for `1 < a` and `0 ≤ b`. -/
theorem contDiff_two_strainLimiting1D {a b : ℝ} (ha : 1 < a) (hb : 0 ≤ b) :
    ContDiff ℝ 2 (strainLimiting1D a b) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hderiv1 : deriv (strainLimiting1D a b) = tangentCompliance1D a b :=
    funext (deriv_strainLimiting1D ha0 hb)
  have hderiv2 : deriv (tangentCompliance1D a b) = secondCompliance1D a b :=
    funext (deriv_tangentCompliance1D ha hb)
  have hc1_tan : ContDiff ℝ 1 (tangentCompliance1D a b) := by
    rw [contDiff_one_iff_deriv, hderiv2]
    exact ⟨fun σ ↦ (hasDerivAt_tangentCompliance1D ha hb σ).differentiableAt,
      continuous_secondCompliance1D ha hb⟩
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv, hderiv1]
  exact ⟨fun σ ↦ (hasDerivAt_strainLimiting1D ha0 hb σ).differentiableAt,
    fun hω ↦ absurd hω (by simp), hc1_tan⟩

private lemma mul_abs_rpow_two {b : ℝ} (hb : 0 ≤ b) (σ : ℝ) :
    (b * |σ|) ^ (2 : ℝ) = b ^ 2 * σ ^ 2 := by
  rw [Real.mul_rpow hb (abs_nonneg σ), Real.rpow_two, Real.rpow_two, sq_abs]

private lemma sign_mul_abs_self (σ : ℝ) : Real.sign σ * |σ| = σ := by
  rcases lt_trichotomy σ 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
    ring
  · simp
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

/-- Smooth (`a = 2`) radical representation `strainLimiting1D 2 b σ = σ / √(1 + b ^ 2 * σ ^ 2)` for
`0 ≤ b`. -/
theorem strainLimiting1D_two_eq {b : ℝ} (hb : 0 ≤ b) (σ : ℝ) :
    strainLimiting1D 2 b σ = σ / Real.sqrt (1 + b ^ 2 * σ ^ 2) := by
  rw [strainLimiting1D_apply, mul_abs_rpow_two hb σ, Real.sqrt_eq_rpow]

/-- Smooth (`a = 2`) tangent compliance identity
`tangentCompliance1D 2 b σ = (1 + b ^ 2 * σ ^ 2) ^ (-(3 / 2 : ℝ))` for `0 ≤ b`. -/
theorem tangentCompliance1D_two_eq {b : ℝ} (hb : 0 ≤ b) (σ : ℝ) :
    tangentCompliance1D 2 b σ = (1 + b ^ 2 * σ ^ 2) ^ (-(3 / 2 : ℝ)) := by
  rw [tangentCompliance1D_apply, mul_abs_rpow_two hb σ]
  congr 1
  norm_num

/-- Smooth (`a = 2`) second compliance derivative identity
`secondCompliance1D 2 b σ = -3 * b ^ 2 * σ * (1 + b ^ 2 * σ ^ 2) ^ (-(5 / 2 : ℝ))` for `0 ≤ b`. -/
theorem secondCompliance1D_two_eq {b : ℝ} (hb : 0 ≤ b) (σ : ℝ) :
    secondCompliance1D 2 b σ = -3 * b ^ 2 * σ * (1 + b ^ 2 * σ ^ 2) ^ (-(5 / 2 : ℝ)) := by
  rw [secondCompliance1D_apply, mul_abs_rpow_two hb σ, Real.rpow_two b,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    show -(2 + 1 / (2 : ℝ)) = -(5 / 2 : ℝ) by norm_num]
  calc
    -((2 : ℝ) + 1) * b ^ 2 * Real.sign σ * |σ| * (1 + b ^ 2 * σ ^ 2) ^ (-(5 / 2 : ℝ))
        = -3 * b ^ 2 * (Real.sign σ * |σ|) * (1 + b ^ 2 * σ ^ 2) ^ (-(5 / 2 : ℝ)) := by ring
    _ = -3 * b ^ 2 * σ * (1 + b ^ 2 * σ ^ 2) ^ (-(5 / 2 : ℝ)) := by rw [sign_mul_abs_self]

/-- Smooth (`C^ω`, hence `C^∞`) regularity of `strainLimiting1D 2 b` on `ℝ` for `0 ≤ b`. -/
theorem contDiff_top_strainLimiting1D_two {b : ℝ} (hb : 0 ≤ b) :
    ContDiff ℝ ⊤ (strainLimiting1D 2 b) := by
  have hfn : strainLimiting1D 2 b =
      fun σ : ℝ ↦ σ * (1 + b ^ 2 * σ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    ext σ
    have hq : 0 ≤ 1 + b ^ 2 * σ ^ 2 := by positivity
    rw [strainLimiting1D_two_eq hb σ, Real.sqrt_eq_rpow, Real.rpow_neg hq, div_eq_mul_inv]
  rw [hfn]
  have hpoly : ContDiff ℝ ⊤ (fun σ : ℝ ↦ 1 + b ^ 2 * σ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  exact contDiff_id.mul (hpoly.rpow_const_of_ne fun σ ↦ by positivity)

/-- Exact third stress derivative `3 * b ^ 2 * (4 * b ^ 2 * σ ^ 2 - 1) *
(1 + b ^ 2 * σ ^ 2) ^ (-(7 / 2 : ℝ))` of the smooth (`a = 2`) strain-limiting response. -/
noncomputable def thirdComplianceSmooth (b σ : ℝ) : ℝ :=
  3 * b ^ 2 * (4 * b ^ 2 * σ ^ 2 - 1) * (1 + b ^ 2 * σ ^ 2) ^ (-(7 / 2 : ℝ))

/-- Function-level unfolding of `thirdComplianceSmooth`. -/
theorem thirdComplianceSmooth_def (b : ℝ) :
    thirdComplianceSmooth b = fun σ ↦
      3 * b ^ 2 * (4 * b ^ 2 * σ ^ 2 - 1) * (1 + b ^ 2 * σ ^ 2) ^ (-(7 / 2 : ℝ)) := by
  rfl

/-- Pointwise evaluation of `thirdComplianceSmooth`. -/
@[simp, grind =]
theorem thirdComplianceSmooth_apply (b σ : ℝ) :
    thirdComplianceSmooth b σ =
      3 * b ^ 2 * (4 * b ^ 2 * σ ^ 2 - 1) * (1 + b ^ 2 * σ ^ 2) ^ (-(7 / 2 : ℝ)) := by
  rfl

/-- At zero stress, `thirdComplianceSmooth b 0 = -3 * b ^ 2`. -/
theorem thirdComplianceSmooth_zero (b : ℝ) : thirdComplianceSmooth b 0 = -3 * b ^ 2 := by
  rw [thirdComplianceSmooth_apply]
  norm_num

/-- Continuity of `thirdComplianceSmooth b` on `ℝ`. -/
theorem continuous_thirdComplianceSmooth (b : ℝ) : Continuous (thirdComplianceSmooth b) := by
  rw [thirdComplianceSmooth_def]
  have hpoly1 : Continuous (fun σ : ℝ ↦ 3 * b ^ 2 * (4 * b ^ 2 * σ ^ 2 - 1)) :=
    continuous_const.mul ((continuous_const.mul (continuous_id.pow 2)).sub continuous_const)
  have hpoly2 : Continuous (fun σ : ℝ ↦ 1 + b ^ 2 * σ ^ 2) :=
    continuous_const.add (continuous_const.mul (continuous_id.pow 2))
  exact hpoly1.mul (hpoly2.rpow_const fun σ ↦ Or.inl (by positivity))

/-- Exact differentiation of `secondCompliance1D 2 b` with derivative `thirdComplianceSmooth b σ`
for `0 ≤ b` and all `σ : ℝ`. -/
theorem hasDerivAt_secondCompliance1D_two {b : ℝ} (hb : 0 ≤ b) (σ : ℝ) :
    HasDerivAt (secondCompliance1D 2 b) (thirdComplianceSmooth b σ) σ := by
  have hfn : secondCompliance1D 2 b =
      fun x : ℝ ↦ (-3 * b ^ 2 * x) * (1 + b ^ 2 * x ^ 2) ^ (-(5 / 2 : ℝ)) :=
    funext (secondCompliance1D_two_eq hb)
  rw [hfn]
  have hq_pos : 0 < 1 + b ^ 2 * σ ^ 2 := by positivity
  have h_lin : HasDerivAt (fun x : ℝ ↦ -3 * b ^ 2 * x) (-3 * b ^ 2 * 1) σ :=
    (hasDerivAt_id σ).const_mul (-3 * b ^ 2)
  have h_quad : HasDerivAt (fun x : ℝ ↦ 1 + b ^ 2 * x ^ 2) (b ^ 2 * (2 * σ)) σ := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * σ) σ := by
      simpa using hasDerivAt_pow 2 σ
    simpa using (hpow.const_mul (b ^ 2)).const_add 1
  have h_rpow : HasDerivAt (fun x : ℝ ↦ (1 + b ^ 2 * x ^ 2) ^ (-(5 / 2 : ℝ)))
      ((b ^ 2 * (2 * σ)) * (-(5 / 2 : ℝ)) * (1 + b ^ 2 * σ ^ 2) ^ (-(5 / 2 : ℝ) - 1)) σ :=
    h_quad.rpow_const (Or.inl hq_pos.ne')
  refine (h_lin.mul h_rpow).congr_deriv ?_
  have hexp1 : -(5 / 2 : ℝ) - 1 = -(7 / 2 : ℝ) := by norm_num
  have hexp2 : (1 + b ^ 2 * σ ^ 2) ^ (-(5 / 2 : ℝ)) =
      (1 + b ^ 2 * σ ^ 2) * (1 + b ^ 2 * σ ^ 2) ^ (-(7 / 2 : ℝ)) := by
    have h1 : -(5 / 2 : ℝ) = 1 + -(7 / 2 : ℝ) := by norm_num
    rw [h1, Real.rpow_add hq_pos, Real.rpow_one]
  rw [hexp1, hexp2, thirdComplianceSmooth_apply]
  ring

/-! ### 3. One-Dimensional State-Dependent Stress-Wave Speed -/

/-- State-dependent propagation speed `√(1 / (ρ * tangentCompliance1D a b σ))` of one-dimensional
stress waves in a strain-limiting medium of mass density `ρ`. -/
noncomputable def stressWaveSpeed (ρ a b σ : ℝ) : ℝ :=
  Real.sqrt (1 / (ρ * tangentCompliance1D a b σ))

/-- Function-level unfolding of `stressWaveSpeed`. -/
theorem stressWaveSpeed_def (ρ a b : ℝ) :
    stressWaveSpeed ρ a b = fun σ ↦ Real.sqrt (1 / (ρ * tangentCompliance1D a b σ)) := by
  rfl

/-- Pointwise evaluation of `stressWaveSpeed`. -/
@[simp, grind =]
theorem stressWaveSpeed_apply (ρ a b σ : ℝ) :
    stressWaveSpeed ρ a b σ = Real.sqrt (1 / (ρ * tangentCompliance1D a b σ)) := by
  rfl

/-- Explicit power-law representation
`stressWaveSpeed ρ a b σ = (1 / √ρ) * (1 + (b * |σ|) ^ a) ^ ((a + 1) / (2 * a))` for `0 < ρ`,
`0 < a`, and `0 ≤ b`. -/
theorem stressWaveSpeed_eq_rpow {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    stressWaveSpeed ρ a b σ =
      (1 / Real.sqrt ρ) * (1 + (b * |σ|) ^ a) ^ ((a + 1) / (2 * a)) := by
  have hu : 0 < 1 + (b * |σ|) ^ a := base_pos hb a σ
  have hrew : 1 / (ρ * tangentCompliance1D a b σ) =
      (1 / ρ) * (1 + (b * |σ|) ^ a) ^ (1 + 1 / a) := by
    rw [tangentCompliance1D_apply, Real.rpow_neg hu.le]
    field_simp [hρ.ne']
  have hexp : (1 + 1 / a) * (1 / 2) = (a + 1) / (2 * a) := by
    field_simp [ha.ne']
  rw [stressWaveSpeed_apply, hrew, Real.sqrt_mul (one_div_nonneg.mpr hρ.le),
    Real.sqrt_div zero_le_one ρ, Real.sqrt_one,
    Real.sqrt_eq_rpow ((1 + (b * |σ|) ^ a) ^ (1 + 1 / a)), ← Real.rpow_mul hu.le, hexp]

/-- Strict positivity of the stress-wave speed for `0 < ρ`, `0 < a`, and `0 ≤ b`. -/
theorem stressWaveSpeed_pos {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    0 < stressWaveSpeed ρ a b σ :=
  Real.sqrt_pos_of_pos (one_div_pos.mpr (mul_pos hρ (tangentCompliance1D_pos ha hb σ)))

/-- Even symmetry of the stress-wave speed under stress reversal. -/
theorem stressWaveSpeed_neg (ρ a b σ : ℝ) :
    stressWaveSpeed ρ a b (-σ) = stressWaveSpeed ρ a b σ := by
  rw [stressWaveSpeed_apply, stressWaveSpeed_apply, tangentCompliance1D_neg]

/-- At zero stress, the stress-wave speed equals the baseline linear wave speed `1 / √ρ`. -/
theorem stressWaveSpeed_zero_stress {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 ≤ b) :
    stressWaveSpeed ρ a b 0 = 1 / Real.sqrt ρ := by
  rw [stressWaveSpeed_eq_rpow hρ ha hb 0, abs_zero, mul_zero, Real.zero_rpow ha.ne', add_zero,
    Real.one_rpow, mul_one]

/-- In the linear limit `b = 0`, the stress-wave speed is identically constant at `1 / √ρ`. -/
theorem stressWaveSpeed_zero_b {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (σ : ℝ) :
    stressWaveSpeed ρ a 0 σ = 1 / Real.sqrt ρ := by
  rw [stressWaveSpeed_eq_rpow hρ ha le_rfl σ, zero_mul, Real.zero_rpow ha.ne', add_zero,
    Real.one_rpow, mul_one]

/-- The state-dependent stress-wave speed is bounded below by the linear wave speed `1 / √ρ` for
all `0 < ρ`, `0 < a`, and `0 ≤ b`. -/
theorem le_stressWaveSpeed {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    1 / Real.sqrt ρ ≤ stressWaveSpeed ρ a b σ := by
  rw [stressWaveSpeed_eq_rpow hρ ha hb σ]
  have hrpow : 1 ≤ (1 + (b * |σ|) ^ a) ^ ((a + 1) / (2 * a)) :=
    Real.one_le_rpow (one_le_base hb a σ) (by positivity)
  exact le_mul_of_one_le_right (one_div_nonneg.mpr (Real.sqrt_nonneg ρ)) hrpow

/-- For `0 < ρ`, `0 < a`, `0 < b`, and any nonzero stress `σ ≠ 0`, the stress-wave speed strictly
exceeds the baseline linear wave speed `1 / √ρ`. -/
theorem lt_stressWaveSpeed {ρ a b σ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b) (hσ : σ ≠ 0) :
    1 / Real.sqrt ρ < stressWaveSpeed ρ a b σ := by
  rw [stressWaveSpeed_eq_rpow hρ ha hb.le σ]
  have hbs_pos : 0 < (b * |σ|) ^ a := Real.rpow_pos_of_pos (mul_pos hb (abs_pos.mpr hσ)) a
  have hrpow : 1 < (1 + (b * |σ|) ^ a) ^ ((a + 1) / (2 * a)) :=
    Real.one_lt_rpow (lt_add_of_pos_right 1 hbs_pos) (by positivity)
  exact lt_mul_of_one_lt_right (one_div_pos.mpr (Real.sqrt_pos_of_pos hρ)) hrpow

/-! ### 4. Biomechanical Parameter Identification and Goodness-of-Fit -/

/-- Sum of squared errors `∑ i, (strainLimiting1D a b (σData i) - εData i) ^ 2` between the
one-dimensional strain-limiting response and experimental stress-strain observations. -/
noncomputable def sumSquaredError {m : ℕ} (a b : ℝ) (σData εData : Fin m → ℝ) : ℝ :=
  ∑ i, (strainLimiting1D a b (σData i) - εData i) ^ 2

/-- Function-level unfolding of `sumSquaredError`. -/
theorem sumSquaredError_def {m : ℕ} (a b : ℝ) :
    sumSquaredError (m := m) a b =
      fun σData εData ↦ ∑ i, (strainLimiting1D a b (σData i) - εData i) ^ 2 := by
  rfl

/-- Evaluation formula for `sumSquaredError`. -/
@[simp, grind =]
theorem sumSquaredError_apply {m : ℕ} (a b : ℝ) (σData εData : Fin m → ℝ) :
    sumSquaredError a b σData εData = ∑ i, (strainLimiting1D a b (σData i) - εData i) ^ 2 := by
  rfl

/-- Nonnegativity of the sum of squared errors. -/
theorem sumSquaredError_nonneg {m : ℕ} (a b : ℝ) (σData εData : Fin m → ℝ) :
    0 ≤ sumSquaredError a b σData εData :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (strainLimiting1D a b (σData i) - εData i)

/-- The sum of squared errors vanishes if and only if the model exactly interpolates every
experimental strain sample. -/
theorem sumSquaredError_eq_zero_iff {m : ℕ} (a b : ℝ) (σData εData : Fin m → ℝ) :
    sumSquaredError a b σData εData = 0 ↔ ∀ i, εData i = strainLimiting1D a b (σData i) := by
  rw [sumSquaredError_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))).symm
  · rw [h i, sub_self, sq_eq_zero_iff]

/-- Total sum of squares `∑ i, (εData i - μ) ^ 2` of experimental strain observations around their
sample mean `μ = (∑ i, εData i) / m`. -/
noncomputable def totalSumSquares {m : ℕ} (εData : Fin m → ℝ) : ℝ :=
  let μ := (∑ i, εData i) / m
  ∑ i, (εData i - μ) ^ 2

/-- Function-level unfolding of `totalSumSquares`. -/
theorem totalSumSquares_def {m : ℕ} :
    totalSumSquares (m := m) = fun (εData : Fin m → ℝ) ↦
      let μ := (∑ i, εData i) / m
      ∑ i, (εData i - μ) ^ 2 := by
  rfl

/-- Evaluation formula for `totalSumSquares`. -/
@[simp, grind =]
theorem totalSumSquares_apply {m : ℕ} (εData : Fin m → ℝ) :
    totalSumSquares εData = ∑ i, (εData i - (∑ j, εData j) / m) ^ 2 := by
  rfl

/-- Nonnegativity of the total sum of squares. -/
theorem totalSumSquares_nonneg {m : ℕ} (εData : Fin m → ℝ) :
    0 ≤ totalSumSquares εData :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Coefficient of determination `1 - sumSquaredError a b σData εData / totalSumSquares εData`
measuring goodness-of-fit of the one-dimensional strain-limiting model. -/
noncomputable def rSquaredFit {m : ℕ} (a b : ℝ) (σData εData : Fin m → ℝ) : ℝ :=
  1 - sumSquaredError a b σData εData / totalSumSquares εData

/-- Function-level unfolding of `rSquaredFit`. -/
theorem rSquaredFit_def {m : ℕ} (a b : ℝ) :
    rSquaredFit (m := m) a b =
      fun σData εData ↦ 1 - sumSquaredError a b σData εData / totalSumSquares εData := by
  rfl

/-- Evaluation formula for `rSquaredFit`. -/
@[simp, grind =]
theorem rSquaredFit_apply {m : ℕ} (a b : ℝ) (σData εData : Fin m → ℝ) :
    rSquaredFit a b σData εData =
      1 - sumSquaredError a b σData εData / totalSumSquares εData := by
  rfl

/-- Whenever the sample strain variance is strictly positive (`0 < totalSumSquares εData`), the
coefficient of determination satisfies `rSquaredFit a b σData εData ≤ 1`. -/
theorem rSquaredFit_le_one {m : ℕ} {a b : ℝ} {σData εData : Fin m → ℝ}
    (hTSS : 0 < totalSumSquares εData) :
    rSquaredFit a b σData εData ≤ 1 := by
  rw [rSquaredFit_apply]
  exact sub_le_self 1 (div_nonneg (sumSquaredError_nonneg a b σData εData) hTSS.le)

/-- Whenever `0 < totalSumSquares εData`, unit goodness-of-fit `rSquaredFit a b σData εData = 1`
holds if and only if every strain observation equals the constitutive prediction
`strainLimiting1D a b (σData i)`. -/
theorem rSquaredFit_eq_one_iff {m : ℕ} {a b : ℝ} {σData εData : Fin m → ℝ}
    (hTSS : 0 < totalSumSquares εData) :
    rSquaredFit a b σData εData = 1 ↔ ∀ i, εData i = strainLimiting1D a b (σData i) := by
  rw [rSquaredFit_apply, sub_eq_self, div_eq_zero_iff, or_iff_left hTSS.ne',
    sumSquaredError_eq_zero_iff]

/-- Concrete biomechanical verification for the sub-unity longitudinal thoracic-artery parameters
`a = 1765 / 10000` and `b = 38106 / 100000`: the calibrated strain-limiting response is globally
`C^1(ℝ)`, strictly increasing, and uniformly bounded in magnitude below `1 / b`. -/
theorem thoracicArtery_strainLimiting1D :
    ContDiff ℝ 1 (strainLimiting1D (1765 / 10000) (38106 / 100000)) ∧
      StrictMono (strainLimiting1D (1765 / 10000) (38106 / 100000)) ∧
      ∀ σ : ℝ,
        |strainLimiting1D (1765 / 10000) (38106 / 100000) σ| < 1 / (38106 / 100000) := by
  have ha : (0 : ℝ) < 1765 / 10000 := by norm_num
  have hb : (0 : ℝ) < 38106 / 100000 := by norm_num
  exact ⟨contDiff_one_strainLimiting1D ha hb.le, strictMono_strainLimiting1D ha hb.le,
    abs_strainLimiting1D_lt ha hb⟩

end Papers.arxiv_2601_04628
