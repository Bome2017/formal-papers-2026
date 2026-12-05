module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Wiman-Valiron
   inequalities in the unit disk outside sets of finite logarithmic measure", arXiv:2609.28814
   (v3), https://arxiv.org/abs/2609.28814v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28814.Defs
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Khinchin Families, Lattice Atom Lemma, Fulcrum, and Cumulant Identities

This module develops the probabilistic core of Víctor J. Maciá's paper
*"Wiman-Valiron inequalities in the unit disk outside sets of finite logarithmic measure"*
(`arXiv:2609.28814v3`, Sections 2.1 and 2.3):

1. **Khinchin family** (`eq:khinchin`): `khinchinPMF`, `khinchinMeasure`, `khinchinMean`,
   `khinchinVar`, derivative identities, variance positivity, and largest-atom equality.
2. **Lattice atom bound** (`lem:lattice`, `eq:lattice_atom`): `lattice_atom_bound` for any
   `ℤ`-valued `L²` random variable via Chebyshev's inequality.
3. **Rosenbloom bound** (`eq:maxterm_variance`): `re_le_maxTerm_variance`,
   `diskMaxModulus_eq_re_of_nonneg`, `diskMaxModulus_le_maxTerm_variance`, and geometric-series
   optimality (`f(z) = (1 - z)⁻¹`).
4. **Fulcrum** (`eq:fulcrum_mean`): `fulcrum`, `C^∞` regularity on `(-∞, 0)`, first and second
   derivatives `F'(s) = m_f(e^s)` and `F''(s) = σ_f²(e^s)`, strict monotonicity, strict
   convexity, and divergence as `s ↑ 0` for unbounded `f`.
5. **Tilting and cumulants** (`lem:cumulants`, `eq:tilting_translation`,
   `eq:rescaled_cumulants`): `khinchinMeasure_tilted`, `tilting_translation_cgf`,
   `rescaled_expectation_eq`, and `rescaled_variance_eq`.

## Source correspondence

- Section 2.1 (`eq:khinchin`, L205–219): `khinchinPMF`, `khinchinMeasure`, `khinchinMean`,
  `khinchinVar`, `khinchinMean_eq_mul_deriv_div`, `khinchinVar_eq_mul_deriv`, `khinchinVar_pos`,
  `iSup_khinchinPMF_eq`.
- Lemma `lem:lattice` (`eq:lattice_atom`, L226–246): `lattice_atom_bound`.
- Rosenbloom estimate & optimality (`eq:maxterm_variance`, L248–252): `re_le_maxTerm_variance`,
  `diskMaxModulus_eq_re_of_nonneg`, `diskMaxModulus_le_maxTerm_variance`,
  `khinchinVar_geomSeries`, `tendsto_geomSeries_ratio`.
- Fulcrum (`eq:fulcrum_mean`, L255–260): `fulcrum`, `contDiffOn_fulcrum`, `hasDerivAt_fulcrum`,
  `hasDerivAt_deriv_fulcrum`, `strictMonoOn_fulcrum`, `strictConvexOn_fulcrum`,
  `tendsto_fulcrum_atTop`.
- Section 2.3 & Lemma `lem:cumulants` (`eq:tilting_translation`, `eq:rescaled_cumulants`,
  L294–330): `khinchinMeasure_tilted`, `tilting_translation_cgf`, `rescaled_expectation_eq`,
  `rescaled_variance_eq`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ProbabilityTheory

namespace Papers.arxiv_2609_28814

/-! ### 1. Nonnegative-coefficient analytic functions and the Khinchin family -/

section KhinchinFamily

/-- A nonnegative real Taylor coefficient equals the real coercion of its real part. -/
theorem taylorCoeffAtZero_eq_ofReal_re {f : ℂ → ℂ}
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0) (k : ℕ) :
    taylorCoeffAtZero f k = ((taylorCoeffAtZero f k).re : ℂ) :=
  Complex.ext rfl (hnn k).2

/-- The norm of a nonnegative real Taylor coefficient equals its real part. -/
theorem norm_taylorCoeffAtZero_eq_re {f : ℂ → ℂ}
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0) (k : ℕ) :
    ‖taylorCoeffAtZero f k‖ = (taylorCoeffAtZero f k).re := by
  conv_lhs =>
    rw [taylorCoeffAtZero_eq_ofReal_re hnn k, Complex.norm_real, Real.norm_of_nonneg (hnn k).1]

/-- Real Taylor expansion of a nonnegative-coefficient analytic function on `(-1, 1)`. -/
theorem hasSum_re_taylorCoeffAtZero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k : ℕ ↦ (taylorCoeffAtZero f k).re * r ^ k) (f (r : ℂ)).re ∧
      (f (r : ℂ)).im = 0 := by
  have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hr
  have hsum := hasSum_taylorCoeffAtZero_mul_pow hf hmem
  have heq : (fun k : ℕ ↦ taylorCoeffAtZero f k * (r : ℂ) ^ k) =
      fun k : ℕ ↦ (((taylorCoeffAtZero f k).re * r ^ k : ℝ) : ℂ) := by
    funext k; rw [taylorCoeffAtZero_eq_ofReal_re hnn k]; push_cast; rfl
  rw [heq] at hsum
  have hre := Complex.reCLM.hasSum hsum
  have him := Complex.imCLM.hasSum hsum
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  simp only [Complex.imCLM_apply, Complex.ofReal_im] at him
  exact ⟨hre, him.unique hasSum_zero⟩

/-- For `r ∈ (-1, 1)`, `f (r : ℂ)` is real when `f` has real Taylor coefficients. -/
theorem im_apply_eq_zero_of_nonneg {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    {r : ℝ} (hr : |r| < 1) : (f (r : ℂ)).im = 0 :=
  (hasSum_re_taylorCoeffAtZero hf hnn hr).2

private lemma re_taylorCoeffAtZero_pos {f : ℂ → ℂ}
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    {k : ℕ} (hk : taylorCoeffAtZero f k ≠ 0) : 0 < (taylorCoeffAtZero f k).re := by
  refine lt_of_le_of_ne (hnn k).1 fun heq ↦ hk ?_
  rw [taylorCoeffAtZero_eq_ofReal_re hnn k, ← heq, Complex.ofReal_zero]

/-- For `t ∈ (0, 1)` and `hne : ∃ k, a_k ≠ 0`, `(f (t : ℂ)).re > 0`. -/
theorem re_apply_pos_of_nonneg {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < (f (t : ℂ)).re := by
  obtain ⟨hsum, _⟩ := hasSum_re_taylorCoeffAtZero hf hnn (by rwa [abs_of_pos ht0])
  obtain ⟨k₀, hk₀⟩ := hne
  have hterm : 0 < (taylorCoeffAtZero f k₀).re * t ^ k₀ :=
    mul_pos (re_taylorCoeffAtZero_pos hnn hk₀) (pow_pos ht0 k₀)
  refine hterm.trans_le ?_
  rw [← hsum.tsum_eq]
  exact hsum.summable.le_tsum k₀ fun k _ ↦ mul_nonneg (hnn k).1 (pow_nonneg ht0.le k)

private lemma mul_exp_lt_one_of_lt_neg_log {t u : ℝ} (ht0 : 0 < t) (hu : u < -Real.log t) :
    t * Real.exp u < 1 := by
  have hexp : Real.exp u < t⁻¹ := by
    rw [← Real.exp_log ht0, ← Real.exp_neg]
    exact Real.exp_lt_exp.mpr hu
  calc t * Real.exp u < t * t⁻¹ := mul_lt_mul_of_pos_left hexp ht0
    _ = 1 := mul_inv_cancel₀ ht0.ne'

private lemma hasSum_khinchin_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasSum (fun k : ℕ ↦ ENNReal.ofReal ((taylorCoeffAtZero f k).re * t ^ k / (f (t : ℂ)).re))
      1 := by
  obtain ⟨hsum, _⟩ := hasSum_re_taylorCoeffAtZero hf hnn (by rwa [abs_of_pos ht0])
  have hf_pos : 0 < (f (t : ℂ)).re := re_apply_pos_of_nonneg hf hnn hne ht0 ht1
  have hsum_div : HasSum (fun k : ℕ ↦ (taylorCoeffAtZero f k).re * t ^ k / (f (t : ℂ)).re) 1 := by
    simpa [div_self hf_pos.ne'] using hsum.div_const (f (t : ℂ)).re
  let g : ℕ → ℝ≥0 := fun k ↦
    ⟨(taylorCoeffAtZero f k).re * t ^ k / (f (t : ℂ)).re,
      div_nonneg (mul_nonneg (hnn k).1 (pow_nonneg ht0.le k)) hf_pos.le⟩
  have hsum_nn : HasSum g (1 : ℝ≥0) := by
    rw [← NNReal.hasSum_coe, NNReal.coe_one]
    exact hsum_div
  have hsum_enn : HasSum (fun k : ℕ ↦ (g k : ℝ≥0∞)) 1 := by
    simpa using ENNReal.hasSum_coe.mpr hsum_nn
  refine hsum_enn.congr_fun fun k ↦ ?_
  rw [ENNReal.ofReal_eq_coe_nnreal
    (div_nonneg (mul_nonneg (hnn k).1 (pow_nonneg ht0.le k)) hf_pos.le)]
  rfl

/-- The Khinchin probability mass function `k ↦ a_k t^k / f(t)` on `ℕ` (`eq:khinchin`). -/
noncomputable def khinchinPMF (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : PMF ℕ :=
  ⟨fun k : ℕ ↦ ENNReal.ofReal ((taylorCoeffAtZero f k).re * t ^ k / (f (t : ℂ)).re),
    hasSum_khinchin_one hf hnn hne ht0 ht1⟩

/-- Definitional formula for `khinchinPMF` as a function `ℕ → ℝ≥0∞`. -/
theorem khinchinPMF_def (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ⇑(khinchinPMF f hf hnn hne t ht0 ht1) =
      fun k : ℕ ↦ ENNReal.ofReal ((taylorCoeffAtZero f k).re * t ^ k / (f (t : ℂ)).re) :=
  (rfl)

/-- Evaluation of `khinchinPMF` at `k : ℕ`. -/
@[simp]
theorem khinchinPMF_apply (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (k : ℕ) :
    khinchinPMF f hf hnn hne t ht0 ht1 k =
      ENNReal.ofReal ((taylorCoeffAtZero f k).re * t ^ k / (f (t : ℂ)).re) :=
  (rfl)

/-- Real-valued probability mass `(khinchinPMF ... k).toReal`. -/
theorem khinchinPMF_toReal (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (k : ℕ) :
    (khinchinPMF f hf hnn hne t ht0 ht1 k).toReal =
      (taylorCoeffAtZero f k).re * t ^ k / (f (t : ℂ)).re := by
  have hf_pos : 0 < (f (t : ℂ)).re := re_apply_pos_of_nonneg hf hnn hne ht0 ht1
  rw [khinchinPMF_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (hnn k).1 (pow_nonneg ht0.le k)) hf_pos.le

/-- The probability measure on `ℕ` associated to `khinchinPMF`. -/
noncomputable def khinchinMeasure (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : Measure ℕ :=
  (khinchinPMF f hf hnn hne t ht0 ht1).toMeasure

/-- Definitional formula for `khinchinMeasure`. -/
theorem khinchinMeasure_def (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    khinchinMeasure f hf hnn hne t ht0 ht1 = (khinchinPMF f hf hnn hne t ht0 ht1).toMeasure :=
  (rfl)

/-- Application formula for `khinchinMeasure` on any set `s : Set ℕ`. -/
theorem khinchinMeasure_apply (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (s : Set ℕ) :
    khinchinMeasure f hf hnn hne t ht0 ht1 s =
      ∑' k : ℕ, s.indicator (khinchinPMF f hf hnn hne t ht0 ht1) k := by
  rw [khinchinMeasure_def, PMF.toMeasure_apply_eq_tsum]

/-- `khinchinMeasure` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_khinchinMeasure (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    IsProbabilityMeasure (khinchinMeasure f hf hnn hne t ht0 ht1) := by
  rw [khinchinMeasure_def]; infer_instance

/-- Singleton mass of `khinchinMeasure`. -/
@[simp]
theorem khinchinMeasure_singleton (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (k : ℕ) :
    khinchinMeasure f hf hnn hne t ht0 ht1 {k} =
      ENNReal.ofReal ((taylorCoeffAtZero f k).re * t ^ k / (f (t : ℂ)).re) := by
  rw [khinchinMeasure_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
    khinchinPMF_apply]

/-- Real singleton mass `(khinchinMeasure ...).real {k}`. -/
@[simp]
theorem khinchinMeasure_real_singleton (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (k : ℕ) :
    (khinchinMeasure f hf hnn hne t ht0 ht1).real {k} =
      (taylorCoeffAtZero f k).re * t ^ k / (f (t : ℂ)).re := by
  have hf_pos : 0 < (f (t : ℂ)).re := re_apply_pos_of_nonneg hf hnn hne ht0 ht1
  rw [measureReal_def, khinchinMeasure_singleton]
  exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hnn k).1 (pow_nonneg ht0.le k)) hf_pos.le)

/-- Exponential integrability of `k ↦ exp (u * k)` under `khinchinMeasure` when `t * exp u < 1`.
-/
theorem integrable_exp_mul_khinchinMeasure {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (htu : t * Real.exp u < 1) :
    Integrable (fun k : ℕ ↦ Real.exp (u * (k : ℝ))) (khinchinMeasure f hf hnn hne t ht0 ht1) := by
  let μ := khinchinMeasure f hf hnn hne t ht0 ht1
  change Integrable (fun k : ℕ ↦ Real.exp (u * (k : ℝ))) μ
  rw [← Measure.sum_smul_dirac μ, integrable_sum_dirac_iff (fun k ↦ measure_ne_top μ {k})]
  have hpos : 0 < t * Real.exp u := mul_pos ht0 (Real.exp_pos u)
  have hsum := (hasSum_re_taylorCoeffAtZero hf hnn (r := t * Real.exp u)
    (by rwa [abs_of_pos hpos])).1.summable.div_const (f (t : ℂ)).re
  refine hsum.congr fun k ↦ ?_
  change (taylorCoeffAtZero f k).re * (t * Real.exp u) ^ k / (f (t : ℂ)).re =
    (μ {k}).toReal * ‖Real.exp (u * (k : ℝ))‖
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← measureReal_def, khinchinMeasure_real_singleton,
    mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) u]
  ring

/-- Every `u` with `t * exp u < 1` lies in the interior of `integrableExpSet` for `khinchinMeasure`.
-/
theorem mem_interior_integrableExpSet_khinchinMeasure {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (htu : t * Real.exp u < 1) :
    u ∈ interior (ProbabilityTheory.integrableExpSet (fun k : ℕ ↦ (k : ℝ))
      (khinchinMeasure f hf hnn hne t ht0 ht1)) := by
  have hsub : Set.Iio (-Real.log t) ⊆ ProbabilityTheory.integrableExpSet
      (fun k : ℕ ↦ (k : ℝ)) (khinchinMeasure f hf hnn hne t ht0 ht1) := fun v hv ↦
    integrable_exp_mul_khinchinMeasure hf hnn hne ht0 ht1
      (mul_exp_lt_one_of_lt_neg_log ht0 hv)
  refine interior_maximal hsub isOpen_Iio ?_
  rw [Set.mem_Iio, ← Real.exp_lt_exp, Real.exp_neg, Real.exp_log ht0, inv_eq_one_div,
    lt_div_iff₀ ht0, mul_comm]
  exact htu

/-- `0` lies in the interior of `integrableExpSet` for `khinchinMeasure`. -/
theorem zero_mem_interior_integrableExpSet_khinchinMeasure {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (fun k : ℕ ↦ (k : ℝ))
      (khinchinMeasure f hf hnn hne t ht0 ht1)) :=
  mem_interior_integrableExpSet_khinchinMeasure hf hnn hne ht0 ht1 (by simpa using ht1)

/-- The coordinate `k ↦ (k : ℝ)` belongs to `ℒ^p` under `khinchinMeasure` for all finite `p`. -/
theorem memLp_natCast_khinchinMeasure {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (p : ℝ≥0) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) p (khinchinMeasure f hf hnn hne t ht0 ht1) :=
  ProbabilityTheory.memLp_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_khinchinMeasure hf hnn hne ht0 ht1) p

/-- Moment-generating function of `k ↦ (k : ℝ)` under `khinchinMeasure` for `t * exp u < 1`. -/
theorem mgf_khinchinMeasure {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (htu : t * Real.exp u < 1) :
    ProbabilityTheory.mgf (fun k : ℕ ↦ (k : ℝ)) (khinchinMeasure f hf hnn hne t ht0 ht1) u =
      (f ((t * Real.exp u : ℝ) : ℂ)).re / (f (t : ℂ)).re := by
  have hint := integrable_exp_mul_khinchinMeasure hf hnn hne ht0 ht1 htu
  rw [ProbabilityTheory.mgf, khinchinMeasure_def, PMF.integral_eq_tsum _ _ hint]
  have hpos : 0 < t * Real.exp u := mul_pos ht0 (Real.exp_pos u)
  have hsum := (hasSum_re_taylorCoeffAtZero hf hnn (r := t * Real.exp u)
    (by rwa [abs_of_pos hpos])).1.div_const (f (t : ℂ)).re
  have heq : (fun k : ℕ ↦ (khinchinPMF f hf hnn hne t ht0 ht1 k).toReal • Real.exp (u * (k : ℝ))) =
      fun k : ℕ ↦ (taylorCoeffAtZero f k).re * (t * Real.exp u) ^ k / (f (t : ℂ)).re := by
    funext k
    rw [smul_eq_mul, khinchinPMF_toReal, mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) u]
    ring
  rw [heq]
  exact hsum.tsum_eq

/-- Cumulant-generating function of `k ↦ (k : ℝ)` under `khinchinMeasure` for `t * exp u < 1`. -/
theorem cgf_khinchinMeasure {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (htu : t * Real.exp u < 1) :
    ProbabilityTheory.cgf (fun k : ℕ ↦ (k : ℝ)) (khinchinMeasure f hf hnn hne t ht0 ht1) u =
      Real.log (f ((t * Real.exp u : ℝ) : ℂ)).re - Real.log (f (t : ℂ)).re := by
  have h1 : 0 < (f ((t * Real.exp u : ℝ) : ℂ)).re :=
    re_apply_pos_of_nonneg hf hnn hne (mul_pos ht0 (Real.exp_pos u)) htu
  have h2 : 0 < (f (t : ℂ)).re := re_apply_pos_of_nonneg hf hnn hne ht0 ht1
  rw [ProbabilityTheory.cgf, mgf_khinchinMeasure hf hnn hne ht0 ht1 htu, Real.log_div h1.ne' h2.ne']

/-- Mean `m_f(t) = E[X_t]` of the Khinchin family. -/
noncomputable def khinchinMean (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : ℝ :=
  ∫ k : ℕ, (k : ℝ) ∂(khinchinMeasure f hf hnn hne t ht0 ht1)

/-- Definitional formula for `khinchinMean`. -/
theorem khinchinMean_def (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    khinchinMean f hf hnn hne t ht0 ht1 =
      ∫ k : ℕ, (k : ℝ) ∂(khinchinMeasure f hf hnn hne t ht0 ht1) :=
  (rfl)

/-- Variance `σ_f²(t) = Var(X_t)` of the Khinchin family. -/
noncomputable def khinchinVar (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : ℝ :=
  ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (khinchinMeasure f hf hnn hne t ht0 ht1)

/-- Definitional formula for `khinchinVar`. -/
theorem khinchinVar_def (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    khinchinVar f hf hnn hne t ht0 ht1 =
      ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ))
        (khinchinMeasure f hf hnn hne t ht0 ht1) :=
  (rfl)

/-- Nonnegativity of `khinchinMean`. -/
theorem khinchinMean_nonneg (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ khinchinMean f hf hnn hne t ht0 ht1 :=
  integral_nonneg fun k ↦ Nat.cast_nonneg k

/-- Nonnegativity of `khinchinVar`. -/
theorem khinchinVar_nonneg (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ khinchinVar f hf hnn hne t ht0 ht1 :=
  ProbabilityTheory.variance_nonneg _ _

/-- Real differentiability of `r ↦ (f (r : ℂ)).re` on `(-1, 1)`. -/
theorem hasDerivAt_re_ofReal {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : |r| < 1) :
    HasDerivAt (fun x : ℝ ↦ (f (x : ℂ)).re) (deriv f (r : ℂ)).re r := by
  have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hr
  exact (hf.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt.real_of_complex

private lemma cgf_khinchinMeasure_ev {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu : u < -Real.log t) :
    ProbabilityTheory.cgf (fun k : ℕ ↦ (k : ℝ)) (khinchinMeasure f hf hnn hne t ht0 ht1) =ᶠ[𝓝 u]
      fun v ↦ Real.log (f ((t * Real.exp v : ℝ) : ℂ)).re - Real.log (f (t : ℂ)).re := by
  filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
  exact cgf_khinchinMeasure hf hnn hne ht0 ht1 (mul_exp_lt_one_of_lt_neg_log ht0 hv)

/-- Derivative formula `m_f(t) = t * (deriv f t).re / (f t).re`. -/
theorem khinchinMean_eq_mul_deriv_re_div {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    khinchinMean f hf hnn hne t ht0 ht1 = t * (deriv f (t : ℂ)).re / (f (t : ℂ)).re := by
  let μ := khinchinMeasure f hf hnn hne t ht0 ht1
  have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (fun k : ℕ ↦ (k : ℝ)) μ) :=
    zero_mem_interior_integrableExpSet_khinchinMeasure hf hnn hne ht0 ht1
  have hint := ProbabilityTheory.integral_tilted_mul_self h0
  have htil : μ.tilted (fun k : ℕ ↦ (0 : ℝ) * (k : ℝ)) = μ := by
    rw [show (fun k : ℕ ↦ (0 : ℝ) * (k : ℝ)) = 0 from funext fun _ ↦ zero_mul _,
      MeasureTheory.tilted_zero μ]
  rw [htil] at hint
  change khinchinMean f hf hnn hne t ht0 ht1 =
    deriv (ProbabilityTheory.cgf (fun k : ℕ ↦ (k : ℝ)) μ) 0 at hint
  rw [hint, (cgf_khinchinMeasure_ev hf hnn hne ht0 ht1
    (neg_pos.mpr (Real.log_neg ht0 ht1))).deriv_eq]
  have hmul : HasDerivAt (fun u : ℝ ↦ t * Real.exp u) t 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul t
  have hre : HasDerivAt (fun x : ℝ ↦ (f (x : ℂ)).re) (deriv f (t : ℂ)).re (t * Real.exp 0) := by
    simpa using hasDerivAt_re_ofReal hf (by rwa [abs_of_pos ht0])
  have hf_pos : 0 < (f (t : ℂ)).re := re_apply_pos_of_nonneg hf hnn hne ht0 ht1
  have hcomp := hre.comp 0 hmul
  dsimp only [Function.comp_def] at hcomp
  have hlog : HasDerivAt (fun v : ℝ ↦ Real.log (f ((t * Real.exp v : ℝ) : ℂ)).re -
      Real.log (f (t : ℂ)).re) ((deriv f (t : ℂ)).re * t / (f (t : ℂ)).re) 0 := by
    simpa using (hcomp.log (by simpa using hf_pos.ne')).sub_const (Real.log (f (t : ℂ)).re)
  rw [hlog.deriv, mul_comm]

/-- Derivative formula `m_f(t) = t * deriv (fun r : ℝ ↦ (f (r : ℂ)).re) t / (f t).re`. -/
theorem khinchinMean_eq_mul_deriv_div {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    khinchinMean f hf hnn hne t ht0 ht1 =
      t * deriv (fun r : ℝ ↦ (f (r : ℂ)).re) t / (f (t : ℂ)).re := by
  rw [khinchinMean_eq_mul_deriv_re_div hf hnn hne ht0 ht1,
    (hasDerivAt_re_ofReal hf (by rwa [abs_of_pos ht0])).deriv]

/-- Strict positivity of `khinchinMean` when some coefficient of index `k ≥ 1` is nonzero. -/
theorem khinchinMean_pos_of_exists_pos {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0)
    (hne_pos : ∃ k : ℕ, 0 < k ∧ taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < khinchinMean f hf hnn hne t ht0 ht1 := by
  obtain ⟨k₀, hk₀_pos, hk₀⟩ := hne_pos
  let μ := khinchinMeasure f hf hnn hne t ht0 ht1
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
    (memLp_natCast_khinchinMeasure hf hnn hne ht0 ht1 1).integrable le_rfl
  rw [khinchinMean_def, khinchinMeasure_def, PMF.integral_eq_tsum _ _ hint]
  have hsum : Summable (fun k : ℕ ↦ (khinchinPMF f hf hnn hne t ht0 ht1 k).toReal • (k : ℝ)) := by
    rw [← Measure.sum_smul_dirac μ] at hint
    refine ((integrable_sum_dirac_iff (fun k ↦ measure_ne_top μ {k})).mp hint).congr fun k ↦ ?_
    rw [smul_eq_mul, ← measureReal_def, khinchinMeasure_real_singleton, khinchinPMF_toReal,
      Real.norm_of_nonneg (Nat.cast_nonneg k)]
  have hf_pos : 0 < (f (t : ℂ)).re := re_apply_pos_of_nonneg hf hnn hne ht0 ht1
  have hterm : 0 < (khinchinPMF f hf hnn hne t ht0 ht1 k₀).toReal • (k₀ : ℝ) := by
    rw [smul_eq_mul, khinchinPMF_toReal]
    exact mul_pos (div_pos (mul_pos (re_taylorCoeffAtZero_pos hnn hk₀) (pow_pos ht0 k₀)) hf_pos)
      (Nat.cast_pos.mpr hk₀_pos)
  exact hterm.trans_le (hsum.le_tsum k₀ fun k _ ↦ by
    rw [smul_eq_mul, khinchinPMF_toReal]
    exact mul_nonneg (div_nonneg (mul_nonneg (hnn k).1 (pow_nonneg ht0.le k)) hf_pos.le)
      (Nat.cast_nonneg k))

private lemma hasDerivAt_mul_deriv_re_div {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun r : ℝ ↦ r * deriv (fun x : ℝ ↦ (f (x : ℂ)).re) r / (f (r : ℂ)).re)
      (khinchinVar f hf hnn hne t ht0 ht1 / t) t := by
  let μ := khinchinMeasure f hf hnn hne t ht0 ht1
  have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (fun k : ℕ ↦ (k : ℝ)) μ) :=
    zero_mem_interior_integrableExpSet_khinchinMeasure hf hnn hne ht0 ht1
  have hvar := ProbabilityTheory.variance_tilted_mul h0
  have htil : μ.tilted (fun k : ℕ ↦ (0 : ℝ) * (k : ℝ)) = μ := by
    rw [show (fun k : ℕ ↦ (0 : ℝ) * (k : ℝ)) = 0 from funext fun _ ↦ zero_mul _,
      MeasureTheory.tilted_zero μ]
  rw [htil] at hvar
  change khinchinVar f hf hnn hne t ht0 ht1 =
    iteratedDeriv 2 (ProbabilityTheory.cgf (fun k : ℕ ↦ (k : ℝ)) μ) 0 at hvar
  let g : ℝ → ℝ := fun r ↦ (f (r : ℂ)).re
  let m : ℝ → ℝ := fun r ↦ r * deriv g r / g r
  have han_f : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := hf.analyticOnNhd isOpen_ball
  have hcd_g : ∀ {r : ℝ}, |r| < 1 → ContDiffAt ℝ ⊤ g r := fun {r} hr ↦ by
    have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hr
    exact (han_f (r : ℂ) hmem).contDiffAt.real_of_complex
  have hderiv_cgf : deriv (ProbabilityTheory.cgf (fun k : ℕ ↦ (k : ℝ)) μ) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ m (t * Real.exp u) := by
    filter_upwards [isOpen_Iio.mem_nhds (neg_pos.mpr (Real.log_neg ht0 ht1))] with u hu
    have htu := mul_exp_lt_one_of_lt_neg_log ht0 hu
    have hpos_tu : 0 < t * Real.exp u := mul_pos ht0 (Real.exp_pos u)
    rw [(cgf_khinchinMeasure_ev hf hnn hne ht0 ht1 hu).deriv_eq]
    have hg_diff : HasDerivAt g (deriv g (t * Real.exp u)) (t * Real.exp u) :=
      ((hcd_g (by rwa [abs_of_pos hpos_tu])).differentiableAt (by simp)).hasDerivAt
    have hmul : HasDerivAt (fun v : ℝ ↦ t * Real.exp v) (t * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul t
    have hg_pos : 0 < g (t * Real.exp u) := re_apply_pos_of_nonneg hf hnn hne hpos_tu htu
    have hcomp := hg_diff.comp u hmul
    dsimp only [Function.comp_def] at hcomp
    rw [((hcomp.log hg_pos.ne').sub_const (Real.log (g t))).deriv]
    dsimp [m]; ring
  have hcd_m : ContDiffAt ℝ ⊤ m t := by
    have hcd_gt := hcd_g (by rwa [abs_of_pos ht0])
    have hcd_dgt : ContDiffAt ℝ ⊤ (deriv g) t := hcd_gt.derivWithin (m := ⊤) le_top
    exact (contDiffAt_id.mul hcd_dgt).div hcd_gt (re_apply_pos_of_nonneg hf hnn hne ht0 ht1).ne'
  have hm_diff : HasDerivAt m (deriv m t) t :=
    (hcd_m.differentiableAt (by simp)).hasDerivAt
  have hmul0 : HasDerivAt (fun u : ℝ ↦ t * Real.exp u) t 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul t
  have hm_diff' : HasDerivAt m (deriv m t) (t * Real.exp 0) := by simpa using hm_diff
  have hcomp := hm_diff'.comp 0 hmul0
  dsimp only [Function.comp_def] at hcomp
  have hvar_eq : khinchinVar f hf hnn hne t ht0 ht1 = deriv m t * t := by
    rw [hvar, iteratedDeriv_succ, iteratedDeriv_one, hderiv_cgf.deriv_eq, hcomp.deriv]
  rw [hvar_eq, mul_div_cancel_right₀ _ ht0.ne']
  exact hm_diff

/-- `HasDerivAt` of `khinchinMean` on `(0, 1)`: `m_f'(t) = σ_f²(t) / t`. -/
theorem hasDerivAt_khinchinMean {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt
      (fun r : ℝ ↦ if h : 0 < r ∧ r < 1 then khinchinMean f hf hnn hne r h.1 h.2 else 0)
      (khinchinVar f hf hnn hne t ht0 ht1 / t) t := by
  have hev : (fun r : ℝ ↦ if h : 0 < r ∧ r < 1 then khinchinMean f hf hnn hne r h.1 h.2 else 0)
      =ᶠ[𝓝 t] fun r : ℝ ↦ r * deriv (fun x : ℝ ↦ (f (x : ℂ)).re) r / (f (r : ℂ)).re := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with r hr
    split_ifs with h
    · exact khinchinMean_eq_mul_deriv_div hf hnn hne h.1 h.2
    · exact absurd hr h
  rw [EventuallyEq.hasDerivAt_iff hev]
  exact hasDerivAt_mul_deriv_re_div hf hnn hne ht0 ht1

/-- Variance-derivative identity `σ_f²(t) = t * m_f'(t)` (`eq:khinchin` display). -/
theorem khinchinVar_eq_mul_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    khinchinVar f hf hnn hne t ht0 ht1 =
      t * deriv
        (fun r : ℝ ↦ if h : 0 < r ∧ r < 1 then khinchinMean f hf hnn hne r h.1 h.2 else 0) t := by
  rw [(hasDerivAt_khinchinMean hf hnn hne ht0 ht1).deriv, mul_div_cancel₀ _ ht0.ne']

/-- Variance-derivative identity for any extension `m : ℝ → ℝ` of `khinchinMean` on `(0, 1)`. -/
theorem hasDerivAt_khinchinMean_of_eqOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {m : ℝ → ℝ}
    (hm : ∀ r (hr0 : 0 < r) (hr1 : r < 1), m r = khinchinMean f hf hnn hne r hr0 hr1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt m (khinchinVar f hf hnn hne t ht0 ht1 / t) t := by
  have hev : m =ᶠ[𝓝 t]
      fun r : ℝ ↦ if h : 0 < r ∧ r < 1 then khinchinMean f hf hnn hne r h.1 h.2 else 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with r hr
    split_ifs with h
    · exact hm r h.1 h.2
    · exact absurd hr h
  rw [EventuallyEq.hasDerivAt_iff hev]
  exact hasDerivAt_khinchinMean hf hnn hne ht0 ht1

/-- Strict positivity of `khinchinVar` when `f` has at least two nonzero Taylor coefficients. -/
theorem khinchinVar_pos {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0)
    (hne2 : ∃ j k : ℕ, j ≠ k ∧ taylorCoeffAtZero f j ≠ 0 ∧ taylorCoeffAtZero f k ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < khinchinVar f hf hnn hne t ht0 ht1 := by
  obtain ⟨j, k, hjk, hj, hk⟩ := hne2
  refine lt_of_le_of_ne (khinchinVar_nonneg f hf hnn hne t ht0 ht1) fun hzero ↦ ?_
  let μ := khinchinMeasure f hf hnn hne t ht0 ht1
  have hmem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 μ :=
    memLp_natCast_khinchinMeasure hf hnn hne ht0 ht1 2
  have hae := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hmem hzero.symm
  rw [ae_iff] at hae
  have hf_pos : 0 < (f (t : ℂ)).re := re_apply_pos_of_nonneg hf hnn hne ht0 ht1
  have hsing : ∀ n : ℕ, taylorCoeffAtZero f n ≠ 0 → μ {n} ≠ 0 := fun n hn ↦ by
    rw [khinchinMeasure_singleton, ENNReal.ofReal_ne_zero_iff]
    exact div_pos (mul_pos (re_taylorCoeffAtZero_pos hnn hn) (pow_pos ht0 n)) hf_pos
  have heq : ∀ n : ℕ, taylorCoeffAtZero f n ≠ 0 → (n : ℝ) = ∫ m : ℕ, (m : ℝ) ∂μ := fun n hn ↦ by
    by_contra hne_mean
    refine hsing n hn <| measure_mono_null (fun m hm ↦ ?_) hae
    rcases Set.mem_singleton_iff.mp hm with rfl; exact hne_mean
  exact hjk (Nat.cast_injective ((heq j hj).trans (heq k hk).symm))

/-- The supremum of the Khinchin atoms equals `maxTerm f t / (f (t : ℂ)).re`. -/
theorem iSup_khinchinPMF_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (⨆ k : ℕ, (khinchinPMF f hf hnn hne t ht0 ht1 k).toReal) =
      maxTerm f t / (f (t : ℂ)).re := by
  have hf_pos : 0 < (f (t : ℂ)).re := re_apply_pos_of_nonneg hf hnn hne ht0 ht1
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ (khinchinPMF f hf hnn hne t ht0 ht1 k).toReal) :=
    ⟨1, by
      rintro _ ⟨k, rfl⟩
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        ((khinchinPMF f hf hnn hne t ht0 ht1).coe_le_one k)⟩
  refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
  · rw [khinchinPMF_toReal, ← norm_taylorCoeffAtZero_eq_re hnn k]
    exact div_le_div_of_nonneg_right
      (norm_taylorCoeffAtZero_mul_pow_le_maxTerm hf ht0.le ht1 k) hf_pos.le
  · obtain ⟨k_max, hk_max⟩ := exists_eq_maxTerm hf ht0.le ht1
    calc maxTerm f t / (f (t : ℂ)).re
        = (‖taylorCoeffAtZero f k_max‖ * t ^ k_max) / (f (t : ℂ)).re := by rw [hk_max]
      _ = (khinchinPMF f hf hnn hne t ht0 ht1 k_max).toReal := by
          rw [khinchinPMF_toReal, norm_taylorCoeffAtZero_eq_re hnn k_max]
      _ ≤ ⨆ k : ℕ, (khinchinPMF f hf hnn hne t ht0 ht1 k).toReal := le_ciSup hbdd k_max

end KhinchinFamily

/-! ### 2. Lattice atom lower bound (`lem:lattice`) -/

section LatticeAtom

/-- **Lemma `lem:lattice` (`eq:lattice_atom`)**: any `ℤ`-valued random variable `X` with finite
variance `σ² = Var(X)` satisfies `sup_{k ∈ ℤ} P(X = k) ≥ 3 / (4 * (4σ + 1))`. -/
theorem lattice_atom_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℤ} (hXm : Measurable X)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 P) :
    3 / (4 * (4 * Real.sqrt (ProbabilityTheory.variance (fun ω ↦ (X ω : ℝ)) P) + 1)) ≤
      ⨆ k : ℤ, (P (X ⁻¹' {k})).toReal := by
  let XR : Ω → ℝ := fun ω ↦ (X ω : ℝ)
  let σ : ℝ := Real.sqrt (ProbabilityTheory.variance XR P)
  have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg _
  have hbdd : BddAbove (Set.range fun k : ℤ ↦ (P (X ⁻¹' {k})).toReal) :=
    ⟨1, by
      rintro _ ⟨k, rfl⟩
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P))⟩
  rcases eq_or_lt_of_le hσ_nonneg with hσ0 | hσ_pos
  · have hvar0 : ProbabilityTheory.variance XR P = 0 := by
      have hsq : σ ^ 2 = ProbabilityTheory.variance XR P :=
        Real.sq_sqrt (ProbabilityTheory.variance_nonneg _ _)
      rw [← hsq, ← hσ0]; norm_num
    have hae := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hX2 hvar0
    obtain ⟨ω₀, hω₀⟩ := hae.exists
    let k₀ : ℤ := X ω₀
    have hae_int : ∀ᵐ ω ∂P, X ω = k₀ := by
      filter_upwards [hae] with ω hω
      exact Int.cast_injective (hω.trans hω₀.symm)
    have hnull : P (X ⁻¹' {k₀})ᶜ = 0 := by rw [ae_iff] at hae_int; exact hae_int
    have hone : P (X ⁻¹' {k₀}) = 1 :=
      (prob_compl_eq_zero_iff (hXm (measurableSet_singleton k₀))).mp hnull
    have hle1 : 3 / (4 * (4 * σ + 1)) ≤ 1 := by rw [← hσ0]; norm_num
    calc 3 / (4 * (4 * σ + 1)) ≤ 1 := hle1
      _ = (P (X ⁻¹' {k₀})).toReal := by simp [hone]
      _ ≤ ⨆ k : ℤ, (P (X ⁻¹' {k})).toReal := le_ciSup hbdd k₀
  · have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hX2 (by positivity : 0 < 2 * σ)
    have hdiv : ProbabilityTheory.variance XR P / (2 * σ) ^ 2 = 1 / 4 := by
      have hsq : σ ^ 2 = ProbabilityTheory.variance XR P :=
        Real.sq_sqrt (ProbabilityTheory.variance_nonneg XR P)
      change ProbabilityTheory.variance XR P / (2 * σ) ^ 2 = 1 / 4
      rw [← hsq]
      field_simp [hσ_pos.ne']
      norm_num
    rw [hdiv] at hcheb
    let S : Set Ω := {ω : Ω | |XR ω - P[XR]| ≤ 2 * σ}
    have hS_meas : MeasurableSet S :=
      measurableSet_le
        (continuous_abs.measurable.comp ((measurable_from_top.comp hXm).sub measurable_const))
        measurable_const
    have hSc_le : P Sᶜ ≤ ENNReal.ofReal (1 / 4) :=
      (measure_mono fun ω hω ↦ (lt_of_not_ge (by simpa [S] using hω)).le).trans hcheb
    have hS_ge : ENNReal.ofReal (3 / 4) ≤ P S := by
      rw [← compl_compl S, measure_compl hS_meas.compl (measure_ne_top P _), measure_univ]
      refine le_trans ?_ (tsub_le_tsub_left hSc_le 1)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
    let a : ℝ := P[XR] - 2 * σ
    let b : ℝ := P[XR] + 2 * σ
    let K : Finset ℤ := Finset.Icc ⌈a⌉ ⌊b⌋
    have hS_sub : S ⊆ ⋃ k ∈ K, X ⁻¹' {k} := fun ω hω ↦ by
      dsimp only [S, XR] at hω
      have h := abs_le.mp (Set.mem_ofPred_eq.mp hω)
      exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith [h.1]),
        Int.le_floor.mpr (by linarith [h.2])⟩) rfl
    have hsum_enn : ENNReal.ofReal (3 / 4) ≤ ∑ k ∈ K, P (X ⁻¹' {k}) :=
      hS_ge.trans ((measure_mono hS_sub).trans (measure_biUnion_finset_le K _))
    have hsum_real : (3 / 4 : ℝ) ≤ ∑ k ∈ K, (P (X ⁻¹' {k})).toReal := by
      have hto := ENNReal.toReal_mono
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top P _).ne hsum_enn
      simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4),
        ENNReal.toReal_sum (fun k _ ↦ measure_ne_top P _)] using hto
    let M : ℝ := ⨆ k : ℤ, (P (X ⁻¹' {k})).toReal
    have hM_nn : 0 ≤ M := le_trans ENNReal.toReal_nonneg (le_ciSup hbdd 0)
    have hsum_le : ∑ k ∈ K, (P (X ⁻¹' {k})).toReal ≤ (K.card : ℝ) * M := by
      calc ∑ k ∈ K, (P (X ⁻¹' {k})).toReal
          ≤ ∑ _k ∈ K, M := Finset.sum_le_sum fun k _ ↦ le_ciSup hbdd k
        _ = (K.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (K.card : ℝ) ≤ 4 * σ + 1 := by
      rw [show K.card = (⌊b⌋ + 1 - ⌈a⌉).toNat from Int.card_Icc ⌈a⌉ ⌊b⌋]
      rcases le_total (⌊b⌋ + 1 - ⌈a⌉) 0 with hneg | hpos
      · rw [Int.toNat_of_nonpos hneg, Nat.cast_zero]; linarith
      · have hcast : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hpos
        rw [hcast]; push_cast
        linarith [Int.floor_le b, Int.le_ceil a]
    have hbound : 3 / 4 ≤ (4 * σ + 1) * M :=
      hsum_real.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le hM_nn))
    rw [div_le_iff₀ (by linarith)]; linarith

/-- Identification of the integer-indexed atom supremum with the `ℕ`-indexed Khinchin atom
supremum. -/
theorem iSup_khinchinMeasure_int_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (⨆ n : ℤ, (khinchinMeasure f hf hnn hne t ht0 ht1 (Int.ofNat ⁻¹' {n})).toReal) =
      ⨆ k : ℕ, (khinchinPMF f hf hnn hne t ht0 ht1 k).toReal := by
  let μ := khinchinMeasure f hf hnn hne t ht0 ht1
  have hbdd_z : BddAbove (Set.range fun n : ℤ ↦ (μ (Int.ofNat ⁻¹' {n})).toReal) :=
    ⟨1, by
      rintro _ ⟨n, rfl⟩
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ))⟩
  have hbdd_n : BddAbove (Set.range fun k : ℕ ↦ (khinchinPMF f hf hnn hne t ht0 ht1 k).toReal) :=
    ⟨1, by
      rintro _ ⟨k, rfl⟩
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        ((khinchinPMF f hf hnn hne t ht0 ht1).coe_le_one k)⟩
  refine le_antisymm (ciSup_le fun n ↦ ?_) (ciSup_le fun k ↦ ?_)
  · rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · have hpre : (Int.ofNat ⁻¹' {(k : ℤ)} : Set ℕ) = {k} := by ext m; simp
      rw [hpre, khinchinMeasure_singleton, ← khinchinPMF_apply]
      exact le_ciSup hbdd_n k
    · rcases k with _ | k
      · have hpre : (Int.ofNat ⁻¹' {(-(0 : ℕ) : ℤ)} : Set ℕ) = {0} := by ext m; simp
        rw [hpre, khinchinMeasure_singleton, ← khinchinPMF_apply]
        exact le_ciSup hbdd_n 0
      · have hpre : (Int.ofNat ⁻¹' {(-((k + 1 : ℕ) : ℤ))} : Set ℕ) = ∅ := by
          ext m
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Int.ofNat_eq_natCast,
            Set.mem_empty_iff_false, iff_false]
          omega
        rw [hpre, measure_empty, ENNReal.toReal_zero]
        exact le_trans ENNReal.toReal_nonneg (le_ciSup hbdd_n 0)
  · have hpre : (Int.ofNat ⁻¹' {(k : ℤ)} : Set ℕ) = {k} := by ext m; simp
    calc (khinchinPMF f hf hnn hne t ht0 ht1 k).toReal
        = (μ (Int.ofNat ⁻¹' {(k : ℤ)})).toReal := by
          rw [hpre, khinchinMeasure_singleton, ← khinchinPMF_apply]
      _ ≤ ⨆ n : ℤ, (μ (Int.ofNat ⁻¹' {n})).toReal := le_ciSup hbdd_z (k : ℤ)

end LatticeAtom

/-! ### 3. Rosenbloom variance-to-maximum-term bound and geometric-series optimality -/

section MaxTermVariance

/-- Rosenbloom's estimate (`eq:maxterm_variance`) for a nonnegative-coefficient holomorphic
function: `(f t).re ≤ (4 / 3) * (4 * σ_f(t) + 1) * μ(f, t)`. -/
theorem re_le_maxTerm_variance {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (f (t : ℂ)).re ≤
      (4 / 3 : ℝ) * (4 * Real.sqrt (khinchinVar f hf hnn hne t ht0 ht1) + 1) *
        maxTerm f t := by
  let μ := khinchinMeasure f hf hnn hne t ht0 ht1
  have hmem : MemLp (fun k : ℕ ↦ ((Int.ofNat k : ℤ) : ℝ)) 2 μ := by
    simpa using memLp_natCast_khinchinMeasure hf hnn hne ht0 ht1 2
  have hlat := lattice_atom_bound μ measurable_from_top hmem
  have hvar_eq : ProbabilityTheory.variance (fun k : ℕ ↦ ((Int.ofNat k : ℤ) : ℝ)) μ =
      khinchinVar f hf hnn hne t ht0 ht1 := by
    rw [khinchinVar_def]; rfl
  rw [hvar_eq, iSup_khinchinMeasure_int_eq, iSup_khinchinPMF_eq] at hlat
  have hf_pos : 0 < (f (t : ℂ)).re := re_apply_pos_of_nonneg hf hnn hne ht0 ht1
  have hσ_nn : 0 ≤ Real.sqrt (khinchinVar f hf hnn hne t ht0 ht1) := Real.sqrt_nonneg _
  rw [div_le_div_iff₀ (by positivity) hf_pos] at hlat
  calc (f (t : ℂ)).re = (3 * (f (t : ℂ)).re) / 3 := by ring
    _ ≤ (maxTerm f t * (4 * (4 * Real.sqrt (khinchinVar f hf hnn hne t ht0 ht1) + 1))) / 3 :=
        div_le_div_of_nonneg_right hlat (by norm_num)
    _ = (4 / 3 : ℝ) * (4 * Real.sqrt (khinchinVar f hf hnn hne t ht0 ht1) + 1) *
        maxTerm f t := by ring

/-- Coarser form of `eq:maxterm_variance`: `(f t).re ≤ (16 / 3) * (1 + σ_f(t)) * μ(f, t)`. -/
theorem re_le_sixteen_thirds_maxTerm_variance {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (f (t : ℂ)).re ≤
      (16 / 3 : ℝ) * (1 + Real.sqrt (khinchinVar f hf hnn hne t ht0 ht1)) * maxTerm f t := by
  have hle := re_le_maxTerm_variance hf hnn hne ht0 ht1
  have hμ_nn : 0 ≤ maxTerm f t := maxTerm_nonneg hf ht0.le ht1
  have hσ_nn : 0 ≤ Real.sqrt (khinchinVar f hf hnn hne t ht0 ht1) := Real.sqrt_nonneg _
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) hμ_nn)

/-- For a nonnegative-coefficient analytic function on `Metric.ball (0 : ℂ) 1` and `0 ≤ t < 1`,
the maximum modulus equals `(f (t : ℂ)).re`. -/
theorem diskMaxModulus_eq_re_of_nonneg {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    diskMaxModulus f t = (f (t : ℂ)).re := by
  have hs : ContinuousOn f (Metric.sphere (0 : ℂ) t) := hf.continuousOn.mono
    (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball ht1))
  obtain ⟨hsum_t, him_t⟩ := hasSum_re_taylorCoeffAtZero hf hnn (by rwa [abs_of_nonneg ht0])
  have hre_nn : 0 ≤ (f (t : ℂ)).re := by
    rw [← hsum_t.tsum_eq]
    exact tsum_nonneg fun k ↦ mul_nonneg (hnn k).1 (pow_nonneg ht0 k)
  rw [diskMaxModulus_def]
  refine le_antisymm ((Complex.circleMaxNorm_le_iff ht0 hs).mpr fun z hz ↦ ?_) ?_
  · have hznorm : ‖z‖ = t := mem_sphere_zero_iff_norm.mp hz
    have hsum_z := hasSum_taylorCoeffAtZero_mul_pow hf (mem_ball_zero_iff.mpr (hznorm ▸ ht1))
    rw [← hsum_z.tsum_eq, ← hsum_t.tsum_eq]
    refine (norm_tsum_le_tsum_norm hsum_z.summable.norm).trans_eq ?_
    congr 1 with k; rw [norm_mul, norm_pow, norm_taylorCoeffAtZero_eq_re hnn k, hznorm]
  · have htmem : (t : ℂ) ∈ Metric.sphere (0 : ℂ) t := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg ht0]
    have hnorm := Complex.norm_le_circleMaxNorm hs htmem
    have hf_eq : f (t : ℂ) = ((f (t : ℂ)).re : ℂ) := Complex.ext rfl him_t
    rwa [hf_eq, Complex.norm_real, Real.norm_of_nonneg hre_nn] at hnorm

/-- Rosenbloom's estimate (`eq:maxterm_variance`) stated in terms of `diskMaxModulus`. -/
theorem diskMaxModulus_le_maxTerm_variance {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    diskMaxModulus f t ≤
      (4 / 3 : ℝ) * (4 * Real.sqrt (khinchinVar f hf hnn hne t ht0 ht1) + 1) *
        maxTerm f t := by
  rw [diskMaxModulus_eq_re_of_nonneg hf hnn ht0.le ht1]
  exact re_le_maxTerm_variance hf hnn hne ht0 ht1

/-- Coarser Rosenbloom estimate (`eq:maxterm_variance`) stated in terms of `diskMaxModulus`. -/
theorem diskMaxModulus_le_sixteen_thirds_maxTerm_variance {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    diskMaxModulus f t ≤
      (16 / 3 : ℝ) * (1 + Real.sqrt (khinchinVar f hf hnn hne t ht0 ht1)) * maxTerm f t := by
  rw [diskMaxModulus_eq_re_of_nonneg hf hnn ht0.le ht1]
  exact re_le_sixteen_thirds_maxTerm_variance hf hnn hne ht0 ht1

/-- The geometric series `z ↦ (1 - z)⁻¹` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_geomSeries :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hne : (1 : ℂ) - z ≠ 0 := by
    intro h0
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    have hlt := mem_ball_zero_iff.mp hz
    rw [hz1, norm_one] at hlt; exact lt_irrefl 1 hlt
  exact (differentiableWithinAt_id.const_sub (1 : ℂ)).inv hne

/-- All Taylor coefficients of `z ↦ (1 - z)⁻¹` at `0` equal `1`. -/
theorem taylorCoeffAtZero_geomSeries (k : ℕ) :
    taylorCoeffAtZero (fun z : ℂ ↦ (1 - z)⁻¹) k = 1 := by
  refine taylorCoeffAtZero_eq_of_hasSum_on_ball (a := fun _ ↦ 1) one_pos (fun z hz ↦ ?_) k
  simpa using hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)

/-- Maximum term of `z ↦ (1 - z)⁻¹` at `0 ≤ t < 1` equals `1`. -/
theorem maxTerm_geomSeries {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    maxTerm (fun z : ℂ ↦ (1 - z)⁻¹) t = 1 := by
  refine le_antisymm ?_ ?_
  · rw [maxTerm_def]
    exact ciSup_le fun k ↦ by
      rw [taylorCoeffAtZero_geomSeries k, norm_one, one_mul]
      exact pow_le_one₀ ht0 ht1.le
  · simpa [taylorCoeffAtZero_geomSeries] using
      norm_taylorCoeffAtZero_mul_pow_le_maxTerm differentiableOn_geomSeries ht0 ht1 0

/-- Maximum modulus of `z ↦ (1 - z)⁻¹` at `0 ≤ t < 1` equals `(1 - t)⁻¹`. -/
theorem diskMaxModulus_geomSeries {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    diskMaxModulus (fun z : ℂ ↦ (1 - z)⁻¹) t = (1 - t)⁻¹ := by
  have hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero (fun z : ℂ ↦ (1 - z)⁻¹) k).re ∧
      (taylorCoeffAtZero (fun z : ℂ ↦ (1 - z)⁻¹) k).im = 0 := fun k ↦ by
    simp [taylorCoeffAtZero_geomSeries]
  rw [diskMaxModulus_eq_re_of_nonneg differentiableOn_geomSeries hnn ht0 ht1]
  have heq : (1 - (t : ℂ))⁻¹ = (((1 - t)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [heq, Complex.ofReal_re]

/-- Khinchin variance of `z ↦ (1 - z)⁻¹` at `t ∈ (0, 1)` equals `t / (1 - t) ^ 2`. -/
theorem khinchinVar_geomSeries {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero (fun z : ℂ ↦ (1 - z)⁻¹) k).re ∧
      (taylorCoeffAtZero (fun z : ℂ ↦ (1 - z)⁻¹) k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero (fun z : ℂ ↦ (1 - z)⁻¹) k ≠ 0) :
    khinchinVar (fun z : ℂ ↦ (1 - z)⁻¹) differentiableOn_geomSeries hnn hne t ht0 ht1 =
      t / (1 - t) ^ 2 := by
  have hmean : ∀ r (hr0 : 0 < r) (hr1 : r < 1),
      khinchinMean (fun z : ℂ ↦ (1 - z)⁻¹) differentiableOn_geomSeries hnn hne r hr0 hr1 =
        r / (1 - r) := fun r hr0 hr1 ↦ by
    rw [khinchinMean_eq_mul_deriv_div differentiableOn_geomSeries hnn hne hr0 hr1]
    have hre : (fun x : ℝ ↦ ((1 - (x : ℂ))⁻¹).re) =ᶠ[𝓝 r] fun x : ℝ ↦ (1 - x)⁻¹ :=
      Eventually.of_forall fun x ↦ by
        have heq : (1 - (x : ℂ))⁻¹ = (((1 - x)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        dsimp only; rw [heq, Complex.ofReal_re]
    have hd : HasDerivAt (fun x : ℝ ↦ (1 - x)⁻¹) ((1 - r) ^ 2)⁻¹ r := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := (hasDerivAt_id r).const_sub 1
      refine (h1.inv (sub_pos.mpr hr1).ne').congr_deriv ?_
      ring
    have hval : ((1 - (r : ℂ))⁻¹).re = (1 - r)⁻¹ := by
      have heq : (1 - (r : ℂ))⁻¹ = (((1 - r)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [heq, Complex.ofReal_re]
    rw [hre.deriv_eq, hd.deriv, hval]
    have hne0 : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
    field_simp [hne0]
  have hd_m : HasDerivAt (fun r : ℝ ↦ r / (1 - r)) (1 / (1 - t) ^ 2) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t := (hasDerivAt_id t).const_sub 1
    refine ((hasDerivAt_id t).div h1 (sub_pos.mpr ht1).ne').congr_deriv ?_
    dsimp only [id]; ring
  have hev : (fun r : ℝ ↦ if h : 0 < r ∧ r < 1 then
      khinchinMean (fun z : ℂ ↦ (1 - z)⁻¹) differentiableOn_geomSeries hnn hne r h.1 h.2 else 0)
      =ᶠ[𝓝 t] fun r : ℝ ↦ r / (1 - r) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with r hr
    split_ifs with h
    · exact hmean r h.1 h.2
    · exact absurd hr h
  rw [khinchinVar_eq_mul_deriv differentiableOn_geomSeries hnn hne ht0 ht1, hev.deriv_eq,
    hd_m.deriv]
  ring

/-- Optimality of Rosenbloom's estimate for `f(z) = (1 - z)⁻¹`:
`M(f, t) / (σ_f(t) * μ(f, t)) → 1` as `t ↑ 1`. -/
theorem tendsto_geomSeries_ratio
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero (fun z : ℂ ↦ (1 - z)⁻¹) k).re ∧
      (taylorCoeffAtZero (fun z : ℂ ↦ (1 - z)⁻¹) k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero (fun z : ℂ ↦ (1 - z)⁻¹) k ≠ 0) :
    Tendsto
      (fun t : ℝ ↦ if h : 0 < t ∧ t < 1 then
        diskMaxModulus (fun z : ℂ ↦ (1 - z)⁻¹) t /
          (Real.sqrt (khinchinVar (fun z : ℂ ↦ (1 - z)⁻¹)
            differentiableOn_geomSeries hnn hne t h.1 h.2) *
            maxTerm (fun z : ℂ ↦ (1 - z)⁻¹) t) else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hev : (fun t : ℝ ↦ if h : 0 < t ∧ t < 1 then
      diskMaxModulus (fun z : ℂ ↦ (1 - z)⁻¹) t /
        (Real.sqrt (khinchinVar (fun z : ℂ ↦ (1 - z)⁻¹)
          differentiableOn_geomSeries hnn hne t h.1 h.2) *
          maxTerm (fun z : ℂ ↦ (1 - z)⁻¹) t) else 0)
      =ᶠ[𝓝[<] (1 : ℝ)] fun t : ℝ ↦ (Real.sqrt t)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    split_ifs with h
    · rw [diskMaxModulus_geomSeries h.1.le h.2, maxTerm_geomSeries h.1.le h.2,
        khinchinVar_geomSeries h.1 h.2 hnn hne, mul_one,
        Real.sqrt_div h.1.le, Real.sqrt_sq (sub_pos.mpr h.2).le]
      field_simp [(sub_pos.mpr h.2).ne', (Real.sqrt_pos.mpr h.1).ne']
    · exact absurd ht h
  rw [tendsto_congr' hev]
  simpa only [Pi.inv_def, Real.sqrt_one, inv_one] using
    ((Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).inv₀ (by norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds

end MaxTermVariance

/-! ### 4. The fulcrum `F(s) = log f(e^s)` (`eq:fulcrum_mean`) -/

section Fulcrum

/-- The fulcrum `F(s) = log (f (e^s)).re` for `s < 0`. -/
noncomputable def fulcrum (f : ℂ → ℂ) (s : ℝ) : ℝ :=
  Real.log (f (Real.exp s : ℂ)).re

/-- Unapplied definitional formula for `fulcrum`. -/
theorem fulcrum_def (f : ℂ → ℂ) :
    fulcrum f = fun s : ℝ ↦ Real.log (f (Real.exp s : ℂ)).re :=
  (rfl)

/-- Applied definitional formula for `fulcrum`. -/
@[simp]
theorem fulcrum_apply (f : ℂ → ℂ) (s : ℝ) :
    fulcrum f s = Real.log (f (Real.exp s : ℂ)).re :=
  (rfl)

/-- `fulcrum f` is `C^∞` (`ContDiffOn ℝ ⊤`, i.e., real-analytic) on `(-∞, 0)`. -/
theorem contDiffOn_fulcrum_top {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) :
    ContDiffOn ℝ ⊤ (fulcrum f) (Set.Iio 0) := by
  rw [fulcrum_def]
  intro s hs
  have hs0 : 0 < Real.exp s := Real.exp_pos s
  have hs1 : Real.exp s < 1 := Real.exp_lt_one_iff.mpr hs
  have hmem : (Real.exp s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs0.le]; exact hs1
  have hcd_re : ContDiffAt ℝ ⊤ (fun r : ℝ ↦ (f (r : ℂ)).re) (Real.exp s) :=
    ((hf.analyticOnNhd isOpen_ball) (Real.exp s : ℂ) hmem).contDiffAt.real_of_complex
  have hpos : (f (Real.exp s : ℂ)).re ≠ 0 :=
    (re_apply_pos_of_nonneg hf hnn hne hs0 hs1).ne'
  have hcd_comp : ContDiffAt ℝ ⊤ (fun u : ℝ ↦ (f (Real.exp u : ℂ)).re) s :=
    hcd_re.comp s Real.contDiff_exp.contDiffAt
  exact (hcd_comp.log hpos).contDiffWithinAt

/-- `fulcrum f` is `C^2` on `(-∞, 0)`. -/
theorem contDiffOn_fulcrum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) :
    ContDiffOn ℝ 2 (fulcrum f) (Set.Iio 0) :=
  (contDiffOn_fulcrum_top hf hnn hne).of_le le_top

/-- First derivative of `fulcrum` (`eq:fulcrum_mean`): `F'(s) = m_f(e^s)`. -/
theorem hasDerivAt_fulcrum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {s : ℝ} (hs : s < 0) :
    HasDerivAt (fulcrum f)
      (khinchinMean f hf hnn hne (Real.exp s) (Real.exp_pos s) (Real.exp_lt_one_iff.mpr hs)) s := by
  have hs0 : 0 < Real.exp s := Real.exp_pos s
  have hs1 : Real.exp s < 1 := Real.exp_lt_one_iff.mpr hs
  have hre := hasDerivAt_re_ofReal hf (by rwa [abs_of_pos hs0])
  have hf_pos := re_apply_pos_of_nonneg hf hnn hne hs0 hs1
  rw [fulcrum_def, khinchinMean_eq_mul_deriv_re_div hf hnn hne hs0 hs1, mul_comm (Real.exp s)]
  exact (hre.comp s (Real.hasDerivAt_exp s)).log hf_pos.ne'

/-- `deriv (fulcrum f) s = m_f(e^s)` for `s < 0`. -/
theorem deriv_fulcrum_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {s : ℝ} (hs : s < 0) :
    deriv (fulcrum f) s =
      khinchinMean f hf hnn hne (Real.exp s) (Real.exp_pos s) (Real.exp_lt_one_iff.mpr hs) :=
  (hasDerivAt_fulcrum hf hnn hne hs).deriv

/-- Second derivative of `fulcrum` (`eq:fulcrum_mean`): `F''(s) = σ_f²(e^s)`. -/
theorem hasDerivAt_deriv_fulcrum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {s : ℝ} (hs : s < 0) :
    HasDerivAt (deriv (fulcrum f))
      (khinchinVar f hf hnn hne (Real.exp s) (Real.exp_pos s) (Real.exp_lt_one_iff.mpr hs)) s := by
  have hev : deriv (fulcrum f) =ᶠ[𝓝 s] fun u : ℝ ↦
      if h : 0 < Real.exp u ∧ Real.exp u < 1 then
        khinchinMean f hf hnn hne (Real.exp u) h.1 h.2 else 0 := by
    filter_upwards [isOpen_Iio.mem_nhds hs] with u hu
    split_ifs with h
    · exact deriv_fulcrum_eq hf hnn hne hu
    · exact absurd ⟨Real.exp_pos u, Real.exp_lt_one_iff.mpr hu⟩ h
  rw [EventuallyEq.hasDerivAt_iff hev]
  have hs0 : 0 < Real.exp s := Real.exp_pos s
  have hcomp : HasDerivAt (fun u : ℝ ↦ if h : 0 < Real.exp u ∧ Real.exp u < 1 then
      khinchinMean f hf hnn hne (Real.exp u) h.1 h.2 else 0)
      (khinchinVar f hf hnn hne (Real.exp s) hs0 (Real.exp_lt_one_iff.mpr hs) /
        Real.exp s * Real.exp s) s :=
    (hasDerivAt_khinchinMean hf hnn hne hs0 (Real.exp_lt_one_iff.mpr hs)).comp s
      (Real.hasDerivAt_exp s)
  exact hcomp.congr_deriv (div_mul_cancel₀ _ hs0.ne')

/-- `iteratedDeriv 2 (fulcrum f) s = σ_f²(e^s)` for `s < 0`. -/
theorem iteratedDeriv_two_fulcrum_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {s : ℝ} (hs : s < 0) :
    iteratedDeriv 2 (fulcrum f) s =
      khinchinVar f hf hnn hne (Real.exp s) (Real.exp_pos s) (Real.exp_lt_one_iff.mpr hs) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_fulcrum hf hnn hne hs).deriv

/-- Nonnegativity of `deriv (fulcrum f)` on `(-∞, 0)`. -/
theorem deriv_fulcrum_nonneg {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {s : ℝ} (hs : s < 0) :
    0 ≤ deriv (fulcrum f) s := by
  rw [deriv_fulcrum_eq hf hnn hne hs]
  exact khinchinMean_nonneg f hf hnn hne _ _ _

/-- Nonnegativity of `iteratedDeriv 2 (fulcrum f)` on `(-∞, 0)`. -/
theorem iteratedDeriv_two_fulcrum_nonneg {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {s : ℝ} (hs : s < 0) :
    0 ≤ iteratedDeriv 2 (fulcrum f) s := by
  rw [iteratedDeriv_two_fulcrum_eq hf hnn hne hs]
  exact khinchinVar_nonneg f hf hnn hne _ _ _

/-- Monotonicity of `fulcrum f` on `(-∞, 0)` when `f` has at least one nonzero coefficient. -/
theorem monotoneOn_fulcrum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) :
    MonotoneOn (fulcrum f) (Set.Iio 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Iio 0)
    (contDiffOn_fulcrum hf hnn hne).continuousOn ?_ ?_
  · rw [interior_Iio]
    exact (contDiffOn_fulcrum hf hnn hne).differentiableOn (by norm_num)
  · rw [interior_Iio]
    exact fun s hs ↦ deriv_fulcrum_nonneg hf hnn hne hs

/-- Strict monotonicity of `fulcrum f` on `(-∞, 0)` when `f` has at least two nonzero Taylor
coefficients. -/
theorem strictMonoOn_fulcrum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne2 : ∃ j k : ℕ, j ≠ k ∧ taylorCoeffAtZero f j ≠ 0 ∧ taylorCoeffAtZero f k ≠ 0) :
    StrictMonoOn (fulcrum f) (Set.Iio 0) := by
  obtain ⟨j, k, hjk, hj, hk⟩ := hne2
  have hne_pos : ∃ n : ℕ, 0 < n ∧ taylorCoeffAtZero f n ≠ 0 := by
    by_cases hj0 : j = 0
    · exact ⟨k, Nat.pos_of_ne_zero (fun hk0 ↦ hjk (hj0.trans hk0.symm)), hk⟩
    · exact ⟨j, Nat.pos_of_ne_zero hj0, hj⟩
  have hne : ∃ n : ℕ, taylorCoeffAtZero f n ≠ 0 := ⟨j, hj⟩
  refine strictMonoOn_of_deriv_pos (convex_Iio 0)
    (contDiffOn_fulcrum hf hnn hne).continuousOn ?_
  rw [interior_Iio]
  intro s hs
  rw [deriv_fulcrum_eq hf hnn hne hs]
  exact khinchinMean_pos_of_exists_pos hf hnn hne hne_pos (Real.exp_pos s)
    (Real.exp_lt_one_iff.mpr hs)

/-- Strict convexity of `fulcrum f` on `(-∞, 0)` when `f` has at least two nonzero Taylor
coefficients. -/
theorem strictConvexOn_fulcrum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne2 : ∃ j k : ℕ, j ≠ k ∧ taylorCoeffAtZero f j ≠ 0 ∧ taylorCoeffAtZero f k ≠ 0) :
    StrictConvexOn ℝ (Set.Iio 0) (fulcrum f) := by
  have hne : ∃ n : ℕ, taylorCoeffAtZero f n ≠ 0 :=
    let ⟨j, _, _, hj, _⟩ := hne2; ⟨j, hj⟩
  refine strictConvexOn_of_deriv2_pos (convex_Iio 0)
    (contDiffOn_fulcrum hf hnn hne).continuousOn ?_
  rw [interior_Iio]
  intro s hs
  change 0 < deriv (deriv (fulcrum f)) s
  rw [show deriv (deriv (fulcrum f)) s = iteratedDeriv 2 (fulcrum f) s by
    rw [iteratedDeriv_succ, iteratedDeriv_one], iteratedDeriv_two_fulcrum_eq hf hnn hne hs]
  exact khinchinVar_pos hf hnn hne hne2 (Real.exp_pos s) (Real.exp_lt_one_iff.mpr hs)

/-- For an unbounded nonnegative-coefficient analytic function `f` on `Metric.ball (0 : ℂ) 1`,
`fulcrum f s → +∞` as `s ↑ 0`. -/
theorem tendsto_fulcrum_atTop {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1)) :
    Tendsto (fulcrum f) (𝓝[<] (0 : ℝ)) atTop := by
  have hM : Tendsto (fun t : ℝ ↦ (f (t : ℂ)).re) (𝓝[<] (1 : ℝ)) atTop := by
    refine (tendsto_diskMaxModulus_of_not_bddAbove hf hub).congr' ?_
    filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact diskMaxModulus_eq_re_of_nonneg hf hnn ht.1 ht.2
  have hexp : Tendsto Real.exp (𝓝[<] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.exp_lt_one_iff.mpr hs
  exact Real.tendsto_log_atTop.comp (hM.comp hexp)

end Fulcrum

/-! ### 5. Exponential tilting and rescaled cumulant identities (`lem:cumulants`) -/

section TiltingAndCumulants

/-- Exponential tilting identity: tilting `khinchinMeasure` at `t` by `k ↦ u * k`
produces `khinchinMeasure` at `t * exp u` whenever `t * exp u < 1`. -/
theorem khinchinMeasure_tilted {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (htu : t * Real.exp u < 1) :
    (khinchinMeasure f hf hnn hne t ht0 ht1).tilted (fun k : ℕ ↦ u * (k : ℝ)) =
      khinchinMeasure f hf hnn hne (t * Real.exp u) (mul_pos ht0 (Real.exp_pos u)) htu := by
  let μ := khinchinMeasure f hf hnn hne t ht0 ht1
  have hpos_tu : 0 < t * Real.exp u := mul_pos ht0 (Real.exp_pos u)
  have hf_t : 0 < (f (t : ℂ)).re := re_apply_pos_of_nonneg hf hnn hne ht0 ht1
  have hf_tu : 0 < (f ((t * Real.exp u : ℝ) : ℂ)).re :=
    re_apply_pos_of_nonneg hf hnn hne hpos_tu htu
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [MeasureTheory.tilted_apply' _ _ (measurableSet_singleton k),
    MeasureTheory.lintegral_singleton]
  have hmgf : ∫ n : ℕ, Real.exp (u * (n : ℝ)) ∂μ =
      (f ((t * Real.exp u : ℝ) : ℂ)).re / (f (t : ℂ)).re :=
    mgf_khinchinMeasure hf hnn hne ht0 ht1 htu
  rw [hmgf, khinchinMeasure_singleton, khinchinMeasure_singleton,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_comm u (k : ℝ), Real.exp_nat_mul, mul_pow]
  field_simp [hf_t.ne', hf_tu.ne']

private lemma exp_neg_exp_neg_neg_log_neg_log {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.exp (-Real.exp (-(-Real.log (-Real.log t)))) = t := by
  rw [neg_neg, Real.exp_log (neg_pos.mpr (Real.log_neg ht0 ht1)), neg_neg, Real.exp_log ht0]

private lemma rescaled_mul_exp_lt_one (x : ℝ) {lam : ℝ} (hlam : lam < 1) :
    Real.exp (-Real.exp (-x)) * Real.exp (Real.exp (-x) * lam) < 1 := by
  rw [← Real.exp_add, Real.exp_lt_one_iff]
  have h1 : 0 < Real.exp (-x) * (1 - lam) := mul_pos (Real.exp_pos _) (sub_pos.mpr hlam)
  linarith

/-- **Lemma `lem:cumulants` part 1 (`eq:tilting_translation`)**: for `x : ℝ` and `lam < 1`, the CGF
of the rescaled variable `Y_x = exp (-x) * X_{exp (-exp (-x))}` satisfies
`cgf Y_x μ lam = F(-exp(-(x - log(1 - lam)))) - F(-exp(-x))`. -/
theorem tilting_translation_cgf {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (x : ℝ) {lam : ℝ} (hlam : lam < 1) :
    ProbabilityTheory.cgf (fun k : ℕ ↦ Real.exp (-x) * (k : ℝ))
      (khinchinMeasure f hf hnn hne (Real.exp (-Real.exp (-x)))
        (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)))) lam =
      fulcrum f (-Real.exp (-(x - Real.log (1 - lam)))) - fulcrum f (-Real.exp (-x)) := by
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam
  have harg : Real.exp (-Real.exp (-x)) * Real.exp (Real.exp (-x) * lam) =
      Real.exp (-Real.exp (-(x - Real.log (1 - lam)))) := by
    rw [← Real.exp_add]
    congr 1
    rw [show -(x - Real.log (1 - lam)) = Real.log (1 - lam) - x by ring,
      Real.exp_sub, Real.exp_log h1mlam, Real.exp_neg]
    ring
  rw [ProbabilityTheory.cgf, ProbabilityTheory.mgf_const_mul, ← ProbabilityTheory.cgf,
    cgf_khinchinMeasure hf hnn hne (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)))
      (rescaled_mul_exp_lt_one x hlam), harg]
  simp only [fulcrum_apply]

/-- Radius-parametrized form of `tilting_translation_cgf` with `t ∈ (0, 1)` and
`x = -Real.log (-Real.log t)`. -/
theorem tilting_translation_cgf_of_radius {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {t lam : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hlam : lam < 1) :
    ProbabilityTheory.cgf (fun k : ℕ ↦ Real.exp (-(-Real.log (-Real.log t))) * (k : ℝ))
      (khinchinMeasure f hf hnn hne t ht0 ht1) lam =
      fulcrum f (-Real.exp (-(-Real.log (-Real.log t) - Real.log (1 - lam)))) -
        fulcrum f (-Real.exp (-(-Real.log (-Real.log t)))) := by
  let x : ℝ := -Real.log (-Real.log t)
  have ht_eq := exp_neg_exp_neg_neg_log_neg_log ht0 ht1
  have hmeas_eq : khinchinMeasure f hf hnn hne (Real.exp (-Real.exp (-x)))
        (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))) =
      khinchinMeasure f hf hnn hne t ht0 ht1 := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [khinchinMeasure_singleton, khinchinMeasure_singleton]
    dsimp only [x]; rw [ht_eq]
  simpa only [hmeas_eq] using tilting_translation_cgf hf hnn hne x hlam

/-- Smoothness (`C^∞`) of the boundary-rescaled fulcrum `u ↦ fulcrum f (-Real.exp (-u))` on `ℝ`. -/
theorem contDiff_fulcrum_comp {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) :
    ContDiff ℝ ⊤ (fun u : ℝ ↦ fulcrum f (-Real.exp (-u))) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hcd_f : ContDiffAt ℝ ⊤ (fulcrum f) (-Real.exp (-u)) :=
    (contDiffOn_fulcrum_top hf hnn hne).contDiffAt
      (isOpen_Iio.mem_nhds (neg_lt_zero.mpr (Real.exp_pos _)))
  have hcd_arg : ContDiffAt ℝ ⊤ (fun v : ℝ ↦ -Real.exp (-v)) u :=
    ((Real.contDiff_exp.contDiffAt.comp u contDiffAt_id.neg)).neg
  exact (hcd_f.comp u hcd_arg : ContDiffAt ℝ ⊤ (fulcrum f ∘ fun v : ℝ ↦ -Real.exp (-v)) u)

private lemma zero_mem_interior_integrableExpSet_rescaled {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (x : ℝ) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet
      (fun k : ℕ ↦ Real.exp (-x) * (k : ℝ))
      (khinchinMeasure f hf hnn hne (Real.exp (-Real.exp (-x)))
        (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))))) := by
  have hsub : Set.Iio (1 : ℝ) ⊆ ProbabilityTheory.integrableExpSet
      (fun k : ℕ ↦ Real.exp (-x) * (k : ℝ))
      (khinchinMeasure f hf hnn hne (Real.exp (-Real.exp (-x)))
        (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)))) :=
    fun lam hlam ↦ by
      have htu : Real.exp (-Real.exp (-x)) * Real.exp (lam * Real.exp (-x)) < 1 := by
        simpa [mul_comm lam] using rescaled_mul_exp_lt_one x hlam
      refine (integrable_exp_mul_khinchinMeasure hf hnn hne
        (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))) htu).congr
        (Eventually.of_forall fun k ↦ ?_)
      dsimp only; ring_nf
  exact interior_maximal hsub isOpen_Iio zero_lt_one

private lemma hasDerivAt_tilted_log_arg {x lam : ℝ} (hlam : lam < 1) :
    HasDerivAt (fun u : ℝ ↦ x - Real.log (1 - u)) (1 - lam)⁻¹ lam := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) lam := (hasDerivAt_id lam).const_sub 1
  exact ((h1.log (sub_pos.mpr hlam).ne').const_sub x).congr_deriv (by ring)

/-- **Lemma `lem:cumulants` part 2 (`eq:rescaled_cumulants`)**: expectation of `Y_x`. -/
theorem rescaled_expectation_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (x : ℝ) :
    ∫ k : ℕ, Real.exp (-x) * (k : ℝ) ∂
      (khinchinMeasure f hf hnn hne (Real.exp (-Real.exp (-x)))
        (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)))) =
      deriv (fun u : ℝ ↦ fulcrum f (-Real.exp (-u))) x := by
  let μ := khinchinMeasure f hf hnn hne (Real.exp (-Real.exp (-x)))
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)))
  let Y : ℕ → ℝ := fun k ↦ Real.exp (-x) * (k : ℝ)
  let H : ℝ → ℝ := fun u ↦ fulcrum f (-Real.exp (-u))
  have hint := ProbabilityTheory.integral_tilted_mul_self
    (zero_mem_interior_integrableExpSet_rescaled hf hnn hne x)
  have htil : μ.tilted (fun k : ℕ ↦ (0 : ℝ) * Y k) = μ := by
    rw [show (fun k : ℕ ↦ (0 : ℝ) * Y k) = 0 from funext fun _ ↦ zero_mul _,
      MeasureTheory.tilted_zero μ]
  rw [htil] at hint
  rw [hint]
  have hev : ProbabilityTheory.cgf Y μ =ᶠ[𝓝 (0 : ℝ)]
      fun lam ↦ H (x - Real.log (1 - lam)) - H x := by
    filter_upwards [isOpen_Iio.mem_nhds zero_lt_one] with lam hlam
    exact tilting_translation_cgf hf hnn hne x hlam
  rw [hev.deriv_eq]
  have hH : HasDerivAt H (deriv H x) (x - Real.log (1 - (0 : ℝ))) := by
    have hcd := (contDiff_fulcrum_comp hf hnn hne).contDiffAt (x := x)
    simpa only [sub_zero, Real.log_one] using (hcd.differentiableAt (by simp)).hasDerivAt
  have hv0 : HasDerivAt (fun u : ℝ ↦ x - Real.log (1 - u)) 1 0 := by
    simpa using hasDerivAt_tilted_log_arg zero_lt_one
  have hc := hH.comp 0 hv0
  dsimp only [Function.comp_def] at hc
  simpa only [mul_one] using (hc.sub_const (H x)).deriv

/-- **Lemma `lem:cumulants` part 3 (`eq:rescaled_cumulants`)**: variance of `Y_x` equals
`H''(x) + H'(x)`. -/
theorem rescaled_variance_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (x : ℝ) :
    ProbabilityTheory.variance (fun k : ℕ ↦ Real.exp (-x) * (k : ℝ))
      (khinchinMeasure f hf hnn hne (Real.exp (-Real.exp (-x)))
        (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)))) =
      iteratedDeriv 2 (fun u : ℝ ↦ fulcrum f (-Real.exp (-u))) x +
        deriv (fun u : ℝ ↦ fulcrum f (-Real.exp (-u))) x := by
  let μ := khinchinMeasure f hf hnn hne (Real.exp (-Real.exp (-x)))
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)))
  let Y : ℕ → ℝ := fun k ↦ Real.exp (-x) * (k : ℝ)
  let H : ℝ → ℝ := fun u ↦ fulcrum f (-Real.exp (-u))
  have hvar := ProbabilityTheory.variance_tilted_mul
    (zero_mem_interior_integrableExpSet_rescaled hf hnn hne x)
  have htil : μ.tilted (fun k : ℕ ↦ (0 : ℝ) * Y k) = μ := by
    rw [show (fun k : ℕ ↦ (0 : ℝ) * Y k) = 0 from funext fun _ ↦ zero_mul _,
      MeasureTheory.tilted_zero μ]
  rw [htil] at hvar
  rw [hvar, iteratedDeriv_succ, iteratedDeriv_one]
  have hcd_H : ContDiff ℝ ⊤ H := contDiff_fulcrum_comp hf hnn hne
  have hderiv_ev : deriv (ProbabilityTheory.cgf Y μ) =ᶠ[𝓝 (0 : ℝ)]
      fun lam : ℝ ↦ deriv H (x - Real.log (1 - lam)) * (1 - lam)⁻¹ := by
    filter_upwards [isOpen_Iio.mem_nhds zero_lt_one] with lam hlam
    have hev : ProbabilityTheory.cgf Y μ =ᶠ[𝓝 lam]
        fun u ↦ H (x - Real.log (1 - u)) - H x := by
      filter_upwards [isOpen_Iio.mem_nhds hlam] with u hu
      exact tilting_translation_cgf hf hnn hne x hu
    rw [hev.deriv_eq]
    have hH : HasDerivAt H (deriv H (x - Real.log (1 - lam))) (x - Real.log (1 - lam)) :=
      ((hcd_H.contDiffAt).differentiableAt (by simp)).hasDerivAt
    have hc := hH.comp lam (hasDerivAt_tilted_log_arg hlam)
    dsimp only [Function.comp_def] at hc
    exact (hc.sub_const (H x)).deriv
  rw [hderiv_ev.deriv_eq]
  have hv0 : HasDerivAt (fun lam : ℝ ↦ x - Real.log (1 - lam)) 1 0 := by
    simpa using hasDerivAt_tilted_log_arg zero_lt_one
  have hdH0 : HasDerivAt (deriv H) (deriv (deriv H) x) (x - Real.log (1 - (0 : ℝ))) := by
    have hd := ((hcd_H.of_le le_top).differentiable_deriv_two x).hasDerivAt
    simpa only [sub_zero, Real.log_one] using hd
  have hinv0 : HasDerivAt (fun lam : ℝ ↦ (1 - lam)⁻¹) 1 0 := by
    have h1 : HasDerivAt (fun lam : ℝ ↦ 1 - lam) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
    exact (h1.inv (by norm_num)).congr_deriv (by norm_num)
  have hcomp0 := hdH0.comp 0 hv0
  dsimp only [Function.comp_def] at hcomp0
  have hprod := hcomp0.mul hinv0
  rw [Pi.mul_def] at hprod
  rw [hprod.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [sub_zero, Real.log_one, inv_one, mul_one]
  rfl

/-- Relating the rescaled variance to `exp (-2 * x) * khinchinVar`. -/
theorem rescaled_variance_eq_exp_mul {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (x : ℝ) :
    ProbabilityTheory.variance (fun k : ℕ ↦ Real.exp (-x) * (k : ℝ))
      (khinchinMeasure f hf hnn hne (Real.exp (-Real.exp (-x)))
        (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)))) =
      Real.exp (-2 * x) *
        khinchinVar f hf hnn hne (Real.exp (-Real.exp (-x)))
          (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))) := by
  rw [ProbabilityTheory.variance_const_mul, khinchinVar_def, ← Real.exp_nat_mul]
  congr 2; ring

/-- Relating the rescaled variance to `(H + H')'(x)`. -/
theorem rescaled_variance_eq_deriv_add {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) (x : ℝ) :
    ProbabilityTheory.variance (fun k : ℕ ↦ Real.exp (-x) * (k : ℝ))
      (khinchinMeasure f hf hnn hne (Real.exp (-Real.exp (-x)))
        (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)))) =
      deriv (fun u : ℝ ↦ fulcrum f (-Real.exp (-u)) +
        deriv (fun v : ℝ ↦ fulcrum f (-Real.exp (-v))) u) x := by
  let H : ℝ → ℝ := fun u ↦ fulcrum f (-Real.exp (-u))
  have hcd_H : ContDiff ℝ ⊤ H := contDiff_fulcrum_comp hf hnn hne
  have h1 : HasDerivAt H (deriv H x) x :=
    ((hcd_H.contDiffAt (x := x)).differentiableAt (by simp)).hasDerivAt
  have h2 : HasDerivAt (deriv H) (iteratedDeriv 2 H x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hcd_H.of_le le_top).differentiable_deriv_two x).hasDerivAt
  have hsum : HasDerivAt (fun u : ℝ ↦ H u + deriv H u) (deriv H x + iteratedDeriv 2 H x) x :=
    h1.add h2
  rw [rescaled_variance_eq hf hnn hne x, hsum.deriv, add_comm]

end TiltingAndCumulants

end Papers.arxiv_2609_28814
