module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pratt, Oleh Savchuk, Eren Erdogan,
   Ekaksh Kataria, Christal Martin, Syed Afrid Jahan, Frederi Viens, "Optimally Emulating Smooth
   Functions for Bayesian Analyses", arXiv:2610.29685, https://arxiv.org/abs/2610.29685.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Parameter Priors, Polynomial Basis, and Gaussian Kernel Uniqueness

Formalization of Sections 2.1–2.4 and Appendix A of Pratt, Savchuk, Erdogan, Kataria, Martin,
Jahan, and Viens, *Optimally Emulating Smooth Functions for Bayesian Analyses* (`arXiv:2610.29685`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `uniformPriorPDF`, `gaussianPriorPDF`, `prodPriorPDF` — parameter prior densities, bridges to
  `TauCeti.Probability.uniformPDFReal` / `uniformMeasure` and `gaussianPDFReal`, affine and
  Cholesky standardizations, and variance matching (`β = 3` vs `Uniform(-1, 1)`).
* `mathcalT`, `phiBasisCoord`, `phiBasis`, `gramZCoord`, `gramZ` — polynomial basis functions,
  Appendix A Gram integrals, and smeared completeness (`tsum_mathcalT_mul`, `tsum_phiBasis_mul`).
* `gaussianKernel`, `envelopeKernel` — Gaussian correlation kernel (via
  `RadialBasis.gaussianKernel`), multinomial expansions (`inner_pow_eq_sum_piAntidiag`,
  `norm_sq_pow_eq_sum_piAntidiag`), converse rotational-invariance weight uniqueness
  (`multinomial_weights_unique`, `multinomial_weights_unique_on_sphere`,
  `factorial_inv_weights_unique_on_sphere`), redundant-tensor equivalence
  (`card_tensorCounts_fiber_eq_multinomial`, `sum_redundantTensor_eq_sum_piAntidiag`), and Gaussian
  envelope uniqueness (`gaussian_envelope_unique_of_continuousOn`, `gaussian_envelope_unique`).

## Source correspondence

* `smooth_theory.tex`:
  - Priors & standardization (, ,
    `smooth_theory.tex:32`) — `uniformPriorPDF`, `uniformPriorPDF_affine_standardize`,
    `gaussianPriorPDF`, `gaussianPrior_cholesky_standardize`,
    `variance_gaussianPriorPDF_three_eq_uniform_one`, `prodPriorPDF`.
  - Polynomial expansion, rotational-invariance weight uniqueness, & envelope uniqueness
    (, `smooth_theory.tex:73-95`, ,
    , , ,
    , ) — `mathcalT`, `gaussianKernel`,
    `envelopeKernel`, `inner_pow_eq_sum_piAntidiag`, `norm_sq_pow_eq_sum_piAntidiag`,
    `multinomial_weights_unique`, `multinomial_weights_unique_on_sphere`,
    `factorial_inv_weights_unique_on_sphere`, `gaussian_envelope_unique_of_continuousOn`,
    `gaussian_envelope_unique`.
* `smooth_appendix.tex`:
  - Basis normalization, Gram matrix, completeness, and redundant tensors — `phiBasis`,
    `gramZCoord`, `gramZ`, `integral_phiBasis_mul`,
    `gramZCoord_zero_zero_ne_one`, `gramZCoord_zero_two_ne_zero`, `tsum_phiBasis_mul`,
    `card_tensorCounts_fiber_eq_multinomial`, `sum_redundantTensor_eq_sum_piAntidiag`.

## Formalization Notes

* `smooth_theory.tex:32` states that multiplying `θ - μ` by a Cholesky factor `L` with `S = L Lᵀ`
  standardizes `𝒩(μ, S)` to unit-variance independent normal coordinates; the standardizing map
  multiplies `θ - μ` by `L⁻¹` (`gaussianPrior_cholesky_standardize`).
* `smooth_theory.tex:113-116` writes `|θ_a · θ_b|^K` on the
  left-hand side of the multinomial expansion; for odd `K` and `θ_a · θ_b < 0`, the multinomial
  sum equals the signed power `(θ_a · θ_b)^K` (`inner_pow_eq_sum_piAntidiag`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix Nat NNReal Topology

namespace Papers.arxiv_2610_29685

private lemma real_hasSum_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private lemma integral_mul_even_eq_zero {f : ℝ → ℝ} (heven : ∀ θ : ℝ, f (-θ) = f θ) :
    ∫ θ : ℝ, θ * f θ = 0 := by
  have hodd : ∀ θ : ℝ, (-θ) * f (-θ) = -(θ * f θ) := fun θ ↦ by rw [heven θ]; ring
  have hneg : (∫ θ : ℝ, θ * f θ) = -(∫ θ : ℝ, θ * f θ) :=
    calc ∫ θ : ℝ, θ * f θ
        = ∫ θ : ℝ, (-θ) * f (-θ) := (integral_neg_eq_self (μ := volume) _).symm
      _ = ∫ θ : ℝ, -(θ * f θ) := integral_congr_ae (ae_of_all _ hodd)
      _ = -(∫ θ : ℝ, θ * f θ) := integral_neg _
  linarith

/-! ### 1. Parameter Priors -/

section ParameterPriors

/-- Uniform parameter prior density on `(-tmax, tmax)`. -/
noncomputable def uniformPriorPDF (tmax θ : ℝ) : ℝ := if |θ| < tmax then (2 * tmax)⁻¹ else 0

/-- Definitional unfolding of `uniformPriorPDF`. -/
theorem uniformPriorPDF_def (tmax θ : ℝ) :
    uniformPriorPDF tmax θ = if |θ| < tmax then (2 * tmax)⁻¹ else 0 := rfl

/-- Nonnegativity of `uniformPriorPDF` for `0 ≤ tmax`. -/
lemma uniformPriorPDF_nonneg {tmax : ℝ} (htmax : 0 ≤ tmax) (θ : ℝ) :
    0 ≤ uniformPriorPDF tmax θ := by
  rw [uniformPriorPDF_def]; split_ifs <;> [positivity; exact le_rfl]

/-- Strict positivity of `uniformPriorPDF` inside `(-tmax, tmax)`. -/
theorem uniformPriorPDF_pos {tmax θ : ℝ} (htmax : 0 < tmax) (hθ : |θ| < tmax) :
    0 < uniformPriorPDF tmax θ := by
  simp only [uniformPriorPDF_def, hθ, ↓reduceIte]; positivity

/-- Indicator representation of `uniformPriorPDF` on `(-tmax, tmax)`. -/
lemma uniformPriorPDF_eq_indicator (tmax : ℝ) :
    uniformPriorPDF tmax = Set.indicator (Set.Ioo (-tmax) tmax) (fun _ ↦ (2 * tmax)⁻¹) :=
  funext fun θ ↦ by simp only [uniformPriorPDF_def, Set.indicator_apply, Set.mem_Ioo, abs_lt]

/-- Integrability of `uniformPriorPDF`. -/
lemma integrable_uniformPriorPDF (tmax : ℝ) : Integrable (uniformPriorPDF tmax) :=
  uniformPriorPDF_eq_indicator tmax ▸
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo

/-- Interval integral of `uniformPriorPDF tmax` over `[-tmax, tmax]` equals `1` for `0 < tmax`. -/
theorem intervalIntegral_uniformPriorPDF {tmax : ℝ} (htmax : 0 < tmax) :
    ∫ θ in (-tmax)..tmax, uniformPriorPDF tmax θ = 1 := by
  have hle : -tmax ≤ tmax := by linarith
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun θ hθ ↦
      show uniformPriorPDF tmax θ = (2 * tmax)⁻¹ by simp [uniformPriorPDF_def, abs_lt.mpr hθ]),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hle]; field_simp [htmax.ne']; ring

/-- Total integral of `uniformPriorPDF tmax` over `ℝ` equals `1` for `0 < tmax`. -/
theorem integral_uniformPriorPDF {tmax : ℝ} (htmax : 0 < tmax) :
    ∫ θ : ℝ, uniformPriorPDF tmax θ = 1 := by
  rw [uniformPriorPDF_eq_indicator, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const, smul_eq_mul]; field_simp [htmax.ne']; ring

/-- Mean zero of `uniformPriorPDF`. -/
theorem integral_mul_uniformPriorPDF (tmax : ℝ) : ∫ θ : ℝ, θ * uniformPriorPDF tmax θ = 0 :=
  integral_mul_even_eq_zero fun θ ↦ by simp [uniformPriorPDF_def]

/-- Second moment of `uniformPriorPDF tmax` equals `tmax ^ 2 / 3` for `0 < tmax`. -/
theorem integral_sq_mul_uniformPriorPDF {tmax : ℝ} (htmax : 0 < tmax) :
    ∫ θ : ℝ, θ ^ 2 * uniformPriorPDF tmax θ = tmax ^ 2 / 3 := by
  rw [show (fun θ : ℝ ↦ θ ^ 2 * uniformPriorPDF tmax θ) =
      Set.indicator (Set.Ioo (-tmax) tmax) (fun θ ↦ θ ^ 2 * (2 * tmax)⁻¹) from funext fun θ ↦ by
        simp [uniformPriorPDF_eq_indicator, Set.indicator_apply],
    integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_mul_const,
    integral_pow]; field_simp [htmax.ne']; ring

/-- Affine standardization map `x ↦ 2 * tmax / (b - a) * (x - (a + b) / 2)` sending `(a, b)`
onto `(-tmax, tmax)` (`smooth_theory.tex:14`). -/
noncomputable def uniformAffineMap (a b tmax x : ℝ) : ℝ :=
  (2 * tmax / (b - a)) * (x - (a + b) / 2)

/-- Definitional unfolding of `uniformAffineMap`. -/
theorem uniformAffineMap_def (a b tmax x : ℝ) :
    uniformAffineMap a b tmax x = (2 * tmax / (b - a)) * (x - (a + b) / 2) := rfl

/-- Expectation equivalence under `uniformAffineMap`: transforming a uniform distribution on
`(a, b)` via `θ = 2 * tmax / (b - a) * (x - (a + b) / 2)` yields `uniformPriorPDF tmax`. -/
theorem uniformPriorPDF_affine_standardize {a b tmax : ℝ} (hab : a < b) (htmax : 0 < tmax)
    (f : ℝ → ℝ) :
    (∫ x in a..b, (b - a)⁻¹ * f (uniformAffineMap a b tmax x)) =
      ∫ θ : ℝ, uniformPriorPDF tmax θ * f θ := by
  let c : ℝ := 2 * tmax / (b - a)
  have hc : 0 < c := div_pos (mul_pos two_pos htmax) (sub_pos.mpr hab)
  have hcomp := intervalIntegral.integral_comp_mul_sub (fun θ ↦ (2 * tmax)⁻¹ * f θ)
    (a := a) (b := b) hc.ne' (c * ((a + b) / 2))
  have ha_eq : c * a - c * ((a + b) / 2) = -tmax := by
    dsimp [c]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hb_eq : c * b - c * ((a + b) / 2) = tmax := by
    dsimp [c]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hlhs : ∫ x in a..b, (b - a)⁻¹ * f (uniformAffineMap a b tmax x) =
      c * ∫ x in a..b, (2 * tmax)⁻¹ * f (c * x - c * ((a + b) / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [uniformAffineMap, c]; field_simp [(sub_pos.mpr hab).ne', htmax.ne']
  rw [hlhs, ← smul_eq_mul (a := c), hcomp, ← mul_smul, mul_inv_cancel₀ hc.ne', one_smul,
    ha_eq, hb_eq, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  simp only [uniformPriorPDF_eq_indicator, Set.indicator_apply]
  split_ifs <;> ring

/-- Pointwise agreement of `uniformPriorPDF tmax` with `TauCeti.Probability.uniformPDFReal
(-tmax) tmax` away from the upper endpoint `θ = tmax`. -/
theorem uniformPriorPDF_eq_uniformPDFReal_of_ne (tmax : ℝ) {θ : ℝ} (hθ : θ ≠ tmax) :
    uniformPriorPDF tmax θ = TauCeti.Probability.uniformPDFReal (-tmax) tmax θ := by
  by_cases hmem : |θ| < tmax
  · have hIoc : θ ∈ Set.Ioc (-tmax) tmax := ⟨(abs_lt.mp hmem).1, (abs_lt.mp hmem).2.le⟩
    simp [uniformPriorPDF_def, hmem, TauCeti.Probability.uniformPDFReal_of_mem hIoc,
      sub_neg_eq_add, two_mul]
  · have hIoc : θ ∉ Set.Ioc (-tmax) tmax := fun ⟨h1, h2⟩ ↦
      hmem (abs_lt.mpr ⟨h1, lt_of_le_of_ne h2 hθ⟩)
    simp [uniformPriorPDF_def, hmem, TauCeti.Probability.uniformPDFReal_of_notMem hIoc]

/-- Almost-everywhere agreement of `uniformPriorPDF tmax` with `TauCeti.Probability.uniformPDFReal
(-tmax) tmax`. -/
theorem uniformPriorPDF_ae_eq_uniformPDFReal (tmax : ℝ) :
    uniformPriorPDF tmax =ᵐ[volume] TauCeti.Probability.uniformPDFReal (-tmax) tmax := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton tmax)] with θ hθ
  exact uniformPriorPDF_eq_uniformPDFReal_of_ne tmax hθ

/-- Equivalence between integration against `uniformPriorPDF tmax` and integration against
`TauCeti.Probability.uniformMeasure (-tmax) tmax` for `0 < tmax`. -/
theorem integral_uniformPriorPDF_mul_eq_uniformMeasure {tmax : ℝ} (htmax : 0 < tmax)
    (f : ℝ → ℝ) :
    (∫ θ : ℝ, uniformPriorPDF tmax θ * f θ) =
      ∫ θ : ℝ, f θ ∂TauCeti.Probability.uniformMeasure (-tmax) tmax := by
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith), smul_eq_mul,
    sub_neg_eq_add, ← two_mul, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  simp [uniformPriorPDF_eq_indicator, Set.indicator_apply]

/-- Gaussian parameter prior density with precision `β`: `(√(2π / β))⁻¹ exp (-β θ² / 2)`. -/
noncomputable def gaussianPriorPDF (β θ : ℝ) : ℝ :=
  (√(2 * Real.pi / β))⁻¹ * Real.exp (-β * θ ^ 2 / 2)

/-- Definitional unfolding of `gaussianPriorPDF`. -/
theorem gaussianPriorPDF_def (β θ : ℝ) :
    gaussianPriorPDF β θ = (√(2 * Real.pi / β))⁻¹ * Real.exp (-β * θ ^ 2 / 2) := rfl

/-- Nonnegativity of `gaussianPriorPDF`. -/
lemma gaussianPriorPDF_nonneg (β θ : ℝ) : 0 ≤ gaussianPriorPDF β θ := by
  rw [gaussianPriorPDF_def]; positivity

/-- Strict positivity of `gaussianPriorPDF` for `0 < β`. -/
theorem gaussianPriorPDF_pos {β : ℝ} (hβ : 0 < β) (θ : ℝ) : 0 < gaussianPriorPDF β θ := by
  rw [gaussianPriorPDF_def]; positivity

/-- Identification of `gaussianPriorPDF β` with `ProbabilityTheory.gaussianPDFReal 0 (β⁻¹)`. -/
lemma gaussianPriorPDF_eq_gaussianPDFReal {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    gaussianPriorPDF β θ = ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal β⁻¹) θ := by
  rw [gaussianPriorPDF_def, ProbabilityTheory.gaussianPDFReal.eq_1,
    Real.coe_toNNReal _ (inv_nonneg.mpr hβ.le)]
  simp only [sub_zero, div_eq_mul_inv]
  rw [show -β * θ ^ 2 * 2⁻¹ = -θ ^ 2 * (2 * β⁻¹)⁻¹ by field_simp [hβ.ne']]

/-- Integrability of `gaussianPriorPDF β` for `0 < β`. -/
lemma integrable_gaussianPriorPDF {β : ℝ} (hβ : 0 < β) : Integrable (gaussianPriorPDF β) := by
  rw [show gaussianPriorPDF β = ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal β⁻¹) from
    funext (gaussianPriorPDF_eq_gaussianPDFReal hβ)]
  exact ProbabilityTheory.integrable_gaussianPDFReal _ _

/-- Total integral of `gaussianPriorPDF β` equals `1` for `0 < β`. -/
theorem integral_gaussianPriorPDF {β : ℝ} (hβ : 0 < β) : ∫ θ : ℝ, gaussianPriorPDF β θ = 1 := by
  simp_rw [gaussianPriorPDF_eq_gaussianPDFReal hβ]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0
    (Real.toNNReal_pos.mpr (inv_pos.mpr hβ)).ne'

/-- Mean zero of `gaussianPriorPDF`. -/
theorem integral_mul_gaussianPriorPDF {β : ℝ} : ∫ θ : ℝ, θ * gaussianPriorPDF β θ = 0 :=
  integral_mul_even_eq_zero fun θ ↦ by simp [gaussianPriorPDF_def]

/-- Second moment of `gaussianPriorPDF β` equals `β⁻¹` for `0 < β`. -/
theorem integral_sq_mul_gaussianPriorPDF {β : ℝ} (hβ : 0 < β) :
    ∫ θ : ℝ, θ ^ 2 * gaussianPriorPDF β θ = β⁻¹ := by
  let v : ℝ≥0 := Real.toNNReal β⁻¹
  rw [show (∫ θ : ℝ, θ ^ 2 * gaussianPriorPDF β θ) = ∫ θ : ℝ, gaussianPDFReal 0 v θ • θ ^ 2 from
      integral_congr_ae (ae_of_all _ fun θ ↦ by
        dsimp [v]; rw [gaussianPriorPDF_eq_gaussianPDFReal hβ θ]; ring),
    ← integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr (inv_pos.mpr hβ)).ne'
      (f := fun θ : ℝ ↦ θ ^ 2), TauCeti.Probability.integral_sq_gaussianReal,
    Real.coe_toNNReal _ (inv_nonneg.mpr hβ.le)]; norm_num

/-- Variance matching: at `β = 3`, `gaussianPriorPDF 3` has variance `1 / 3`, matching the
uniform prior on `[-1, 1]`. -/
theorem variance_gaussianPriorPDF_three_eq_uniform_one :
    (∫ θ : ℝ, θ ^ 2 * gaussianPriorPDF 3 θ) = 1 / 3 ∧
      (∫ θ : ℝ, θ ^ 2 * uniformPriorPDF 1 θ) = 1 / 3 ∧
      (∫ θ in (-1 : ℝ)..1, θ ^ 2 * (1 / 2 : ℝ)) = 1 / 3 :=
  ⟨by simpa [one_div] using integral_sq_mul_gaussianPriorPDF (by norm_num : (0 : ℝ) < 3),
   by simpa using integral_sq_mul_uniformPriorPDF (by norm_num : (0 : ℝ) < 1),
   by rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num⟩

/-- Product parameter prior density on `ℝ^N`. -/
noncomputable def prodPriorPDF {N : ℕ} (P : Fin N → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∏ i : Fin N, P i (θ i)

/-- Definitional unfolding of `prodPriorPDF`. -/
theorem prodPriorPDF_def {N : ℕ} (P : Fin N → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    prodPriorPDF P θ = ∏ i : Fin N, P i (θ i) := rfl

/-- Integrability of a product of coordinatewise integrable densities on `EuclideanSpace ℝ (Fin N)`.
-/
lemma integrable_prodPriorPDF {N : ℕ} {P : Fin N → ℝ → ℝ}
    (hP : ∀ i : Fin N, Integrable (P i)) : Integrable (prodPriorPDF P) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).symm
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simpa [Function.comp_def, prodPriorPDF_def] using
    (by rw [MeasureTheory.volume_pi]; exact Integrable.fintype_prod hP :
      Integrable (fun x : Fin N → ℝ ↦ ∏ i : Fin N, P i (x i)) volume)

/-- Factorization of the Euclidean integral of `prodPriorPDF P`. -/
theorem integral_prodPriorPDF {N : ℕ} (P : Fin N → ℝ → ℝ) :
    ∫ θ : EuclideanSpace ℝ (Fin N), prodPriorPDF P θ = ∏ i : Fin N, ∫ u : ℝ, P i u := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).symm.integral_comp']
  simpa [Function.comp_def, prodPriorPDF_def] using
    MeasureTheory.integral_fintype_prod_volume_eq_prod (fun i u ↦ P i u)

/-- Normalization of `prodPriorPDF P` when each marginal prior integrates to `1`. -/
theorem integral_prodPriorPDF_eq_one {N : ℕ} {P : Fin N → ℝ → ℝ}
    (hP : ∀ i : Fin N, ∫ u : ℝ, P i u = 1) :
    ∫ θ : EuclideanSpace ℝ (Fin N), prodPriorPDF P θ = 1 := by
  rw [integral_prodPriorPDF]; exact Finset.prod_eq_one fun i _ ↦ hP i

/-- Density of `stdGaussian` coincides with the unit-precision product Gaussian prior density
`prodPriorPDF (fun _ ↦ gaussianPriorPDF 1)` (`smooth_theory.tex:32`). -/
theorem multivariateGaussianPDFReal_one_eq_prodPriorPDF {N : ℕ}
    (θ : EuclideanSpace ℝ (Fin N)) :
    TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin N)) 1 θ =
      prodPriorPDF (fun _ ↦ gaussianPriorPDF 1) θ := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, prodPriorPDF_def]
  simp only [Fintype.card_fin, Matrix.det_one, Real.one_rpow, mul_one, sub_zero, inv_one,
    gaussianPriorPDF_def, div_one, neg_mul, one_mul]
  rw [show (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin θ = θ from by
      ext i; simp [Matrix.toEuclideanLin],
    real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  have hpi : (2 * Real.pi) ^ (-(N : ℝ) / 2) = ∏ _i : Fin N, (√(2 * Real.pi))⁻¹ := by
    rw [Finset.prod_const, Finset.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hexp : Real.exp ((-∑ i : Fin N, θ i ^ 2) / 2) =
      ∏ i : Fin N, Real.exp (-(θ i) ^ 2 / 2) := by
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  rw [hpi, hexp, ← Finset.prod_mul_distrib]

/-- Cholesky Gaussian prior standardization (`smooth_theory.tex:32`): for any mean `μ` and
positive-definite covariance matrix `S`, there exists a lower-triangular matrix `L` with positive
diagonal satisfying `L * Lᵀ = S` such that `θ ↦ L⁻¹ (θ - μ)` pushes forward
`multivariateGaussian μ S` to `stdGaussian (EuclideanSpace ℝ (Fin N))`. -/
theorem gaussianPrior_cholesky_standardize {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef) :
    ∃ L : Matrix (Fin N) (Fin N) ℝ, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧
      L * Lᵀ = S ∧
      (multivariateGaussian μ S).map (fun θ ↦ L⁻¹.toEuclideanLin (θ - μ)) =
        stdGaussian (EuclideanSpace ℝ (Fin N)) := by
  let A : TauCeti.PosDefMatrix N :=
    ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩
  let ch := TauCeti.cholesky A
  let L : Matrix (Fin N) (Fin N) ℝ := ch.1
  have hL_tri : L.IsLowerTriangular := ch.2.1
  have hL_diag : ∀ i, 0 < L i i := ch.2.2
  have hL_fac : L * Lᵀ = S := TauCeti.cholesky_mul_transpose A
  have hL_det : L.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hL_diag i).ne'
  refine ⟨L, hL_tri, hL_diag, hL_fac, ?_⟩
  have hfun : (fun θ : EuclideanSpace ℝ (Fin N) ↦ L⁻¹.toEuclideanLin (θ - μ)) =
      fun θ ↦ L⁻¹.toEuclideanLin θ + (-(L⁻¹.toEuclideanLin μ)) := funext fun θ ↦ by
    rw [map_sub, sub_eq_add_neg]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian μ hS.posSemidef L⁻¹
      (-(L⁻¹.toEuclideanLin μ)), add_neg_cancel]
  have hcov : L⁻¹ * S * L⁻¹ᵀ = (1 : Matrix (Fin N) (Fin N) ℝ) := by
    calc L⁻¹ * S * L⁻¹ᵀ = L⁻¹ * (L * Lᵀ) * L⁻¹ᵀ := by rw [← hL_fac]
      _ = (L⁻¹ * L) * (Lᵀ * L⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul L hL_det.isUnit, Matrix.transpose_one,
            Matrix.mul_one]
  rw [hcov]; exact multivariateGaussian_zero_one

end ParameterPriors

/-! ### 2. Polynomial Basis, Gram Matrix, Completeness, and Multinomial Identities -/

section BasisAndCompleteness

/-- Normalized Hermite-type polynomial-Gaussian basis function `𝒯_{\vec n}(\vec θ)`. -/
noncomputable def mathcalT (N : ℕ) (Λ : ℝ) (n : Fin N → ℕ) (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.exp (-‖θ‖ ^ 2 / (2 * Λ ^ 2)) * ∏ i : Fin N, ((θ i / Λ) ^ n i / √((n i).factorial : ℝ))

/-- Definitional unfolding of `mathcalT`. -/
theorem mathcalT_def (N : ℕ) (Λ : ℝ) (n : Fin N → ℕ) (θ : EuclideanSpace ℝ (Fin N)) :
    mathcalT N Λ n θ = Real.exp (-‖θ‖ ^ 2 / (2 * Λ ^ 2)) *
      ∏ i : Fin N, ((θ i / Λ) ^ n i / √((n i).factorial : ℝ)) := rfl

/-- Product-factorial factorization of `mathcalT`. -/
lemma mathcalT_eq_inv_sqrt_prod_factorial_mul (N : ℕ) (Λ : ℝ) (n : Fin N → ℕ)
    (θ : EuclideanSpace ℝ (Fin N)) :
    mathcalT N Λ n θ = (√(∏ i : Fin N, ((n i).factorial : ℝ)))⁻¹ *
      (∏ i : Fin N, (θ i / Λ) ^ n i) * Real.exp (-‖θ‖ ^ 2 / (2 * Λ ^ 2)) := by
  have hsqrt : ∀ (M : ℕ) (m : Fin M → ℕ),
      √(∏ i : Fin M, ((m i).factorial : ℝ)) = ∏ i : Fin M, √((m i).factorial : ℝ) := by
    intro M; induction M with
    | zero => intro _; simp
    | succ M ih => intro m; rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
        Real.sqrt_mul (Nat.cast_nonneg _), ih]
  rw [mathcalT_def, hsqrt N n, Finset.prod_div_distrib, ← inv_mul_eq_div]; ring

private lemma mathcalT_mul_mathcalT (N : ℕ) (Λ : ℝ) (n : Fin N → ℕ)
    (θa θb : EuclideanSpace ℝ (Fin N)) :
    mathcalT N Λ n θa * mathcalT N Λ n θb =
      (Real.exp (-‖θa‖ ^ 2 / (2 * Λ ^ 2)) * Real.exp (-‖θb‖ ^ 2 / (2 * Λ ^ 2))) *
        ∏ i : Fin N, ((θa i * θb i / Λ ^ 2) ^ n i / ((n i).factorial : ℝ)) := by
  rw [mathcalT_def, mathcalT_def]
  have hprod : (∏ i : Fin N, (θa i / Λ) ^ n i / √((n i).factorial : ℝ)) *
      (∏ i : Fin N, (θb i / Λ) ^ n i / √((n i).factorial : ℝ)) =
      ∏ i : Fin N, (θa i * θb i / Λ ^ 2) ^ n i / ((n i).factorial : ℝ) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), ← mul_pow, div_mul_div_comm, sq]
  rw [← hprod]; ring

/-- Single-coordinate factor of the Appendix A basis function `φ_{\vec n}`. -/
noncomputable def phiBasisCoord (Λ : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  (2 * Real.pi * Λ ^ 2) ^ (-(1 : ℝ) / 4) * Real.exp (-u ^ 2 / (2 * Λ ^ 2)) *
    ((u / Λ) ^ m / √(m.factorial : ℝ))

/-- Definitional unfolding of `phiBasisCoord`. -/
theorem phiBasisCoord_def (Λ : ℝ) (m : ℕ) (u : ℝ) :
    phiBasisCoord Λ m u = (2 * Real.pi * Λ ^ 2) ^ (-(1 : ℝ) / 4) *
      Real.exp (-u ^ 2 / (2 * Λ ^ 2)) * ((u / Λ) ^ m / √(m.factorial : ℝ)) := rfl

/-- Normalized Appendix A polynomial basis function `φ_{\vec n}(\vec θ)`. -/
noncomputable def phiBasis (N : ℕ) (Λ : ℝ) (n : Fin N → ℕ) (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (2 * Real.pi * Λ ^ 2) ^ (-(N : ℝ) / 4) * mathcalT N Λ n θ

/-- Definitional unfolding of `phiBasis`. -/
theorem phiBasis_def (N : ℕ) (Λ : ℝ) (n : Fin N → ℕ) (θ : EuclideanSpace ℝ (Fin N)) :
    phiBasis N Λ n θ = (2 * Real.pi * Λ ^ 2) ^ (-(N : ℝ) / 4) * mathcalT N Λ n θ := rfl

/-- Coordinate product factorization of `phiBasis`. -/
lemma phiBasis_eq_prod_phiBasisCoord (N : ℕ) (Λ : ℝ) (n : Fin N → ℕ)
    (θ : EuclideanSpace ℝ (Fin N)) :
    phiBasis N Λ n θ = ∏ i : Fin N, phiBasisCoord Λ (n i) (θ i) := by
  rw [phiBasis_def, mathcalT_def]; simp_rw [phiBasisCoord_def, Finset.prod_mul_distrib]
  rw [show (2 * Real.pi * Λ ^ 2) ^ (-(N : ℝ) / 4) =
      ∏ _ : Fin N, (2 * Real.pi * Λ ^ 2) ^ (-(1 : ℝ) / 4) from by
      rw [Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast _ N,
        ← Real.rpow_mul (by positivity)]; congr 1; ring,
    show Real.exp (-‖θ‖ ^ 2 / (2 * Λ ^ 2)) =
        ∏ i : Fin N, Real.exp (-(θ i) ^ 2 / (2 * Λ ^ 2)) from by
      rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib,
        ← Finset.sum_div], ← mul_assoc]

/-- One-dimensional Gram integral entry `z_{m n}` from Appendix A. -/
noncomputable def gramZCoord (m n : ℕ) : ℝ :=
  if Even (m + n) then
    (√(2 * Real.pi))⁻¹ * (√((m.factorial * n.factorial : ℕ) : ℝ))⁻¹ *
      Real.Gamma (((m + n : ℕ) + 1 : ℝ) / 2)
  else 0

/-- Definitional unfolding of `gramZCoord`. -/
theorem gramZCoord_def (m n : ℕ) :
    gramZCoord m n = if Even (m + n) then
      (√(2 * Real.pi))⁻¹ * (√((m.factorial * n.factorial : ℕ) : ℝ))⁻¹ *
        Real.Gamma (((m + n : ℕ) + 1 : ℝ) / 2)
    else 0 := rfl

/-- Multi-dimensional Gram matrix `Z_{\vec m \vec n} = \prod_j z_{m_j n_j}` from Appendix A. -/
noncomputable def gramZ (N : ℕ) (m n : Fin N → ℕ) : ℝ := ∏ j : Fin N, gramZCoord (m j) (n j)

/-- Definitional unfolding of `gramZ`. -/
theorem gramZ_def (N : ℕ) (m n : Fin N → ℕ) :
    gramZ N m n = ∏ j : Fin N, gramZCoord (m j) (n j) := rfl

private lemma integral_pow_mul_exp_neg_sq (k : ℕ) :
    ∫ u : ℝ, u ^ (2 * k) * Real.exp (-u ^ 2) = Real.Gamma (((2 * k : ℕ) + 1 : ℝ) / 2) := by
  rw [show (fun u : ℝ ↦ u ^ (2 * k) * Real.exp (-u ^ 2)) =
        fun u : ℝ ↦ (fun y : ℝ ↦ y ^ ((2 * k : ℕ) : ℝ) * Real.exp (-y ^ 2)) |u| from
      funext fun u ↦ by simp only [Real.rpow_natCast, sq_abs]; rw [pow_mul, pow_mul, sq_abs],
    integral_comp_abs (f := fun y : ℝ ↦ y ^ ((2 * k : ℕ) : ℝ) * Real.exp (-y ^ 2)),
    show ∫ x : ℝ in Set.Ioi 0, x ^ ((2 * k : ℕ) : ℝ) * Real.exp (-x ^ 2) =
      (1 / 2) * Real.Gamma (((2 * k : ℕ) + 1 : ℝ) / 2) from by
      simpa [Real.rpow_two, one_rpow, one_mul] using integral_rpow_mul_exp_neg_mul_rpow (p := 2)
        (q := ((2 * k : ℕ) : ℝ)) (b := 1) two_pos (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])
        one_pos]; ring

/-- Evaluation of the 1D Appendix A Gram integral against `gramZCoord`. -/
theorem integral_appendix_gramZCoord {Λ : ℝ} (hΛ : 0 < Λ) (m n : ℕ) :
    ∫ θ : ℝ, Real.exp (-(θ / Λ) ^ 2) * (θ / Λ) ^ (m + n) /
        (√(2 * Real.pi * Λ ^ 2) * √((m.factorial * n.factorial : ℕ) : ℝ)) = gramZCoord m n := by
  let c : ℝ := (√(2 * Real.pi * Λ ^ 2) * √((m.factorial * n.factorial : ℕ) : ℝ))⁻¹
  rw [show (fun θ : ℝ ↦ Real.exp (-(θ / Λ) ^ 2) * (θ / Λ) ^ (m + n) /
      (√(2 * Real.pi * Λ ^ 2) * √((m.factorial * n.factorial : ℕ) : ℝ))) =
      fun θ ↦ c * (Real.exp (-(Λ⁻¹ * θ) ^ 2) * (Λ⁻¹ * θ) ^ (m + n)) from
    funext fun θ ↦ by simp [c, div_eq_inv_mul, mul_comm], integral_const_mul,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (-u ^ 2) * u ^ (m + n)) Λ⁻¹,
    smul_eq_mul, inv_inv, abs_of_pos hΛ, ← mul_assoc,
    show c * Λ = (√(2 * Real.pi))⁻¹ * (√((m.factorial * n.factorial : ℕ) : ℝ))⁻¹ from by
      dsimp [c]; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hΛ.le]
      field_simp [hΛ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']]
  rcases Nat.even_or_odd (m + n) with ⟨k, hk⟩ | hodd
  · rw [gramZCoord_def, show m + n = 2 * k by omega]; simp only [even_two_mul, ↓reduceIte]
    rw [show (fun u : ℝ ↦ Real.exp (-u ^ 2) * u ^ (2 * k)) =
        fun u : ℝ ↦ u ^ (2 * k) * Real.exp (-u ^ 2) from funext fun u ↦ mul_comm _ _,
      integral_pow_mul_exp_neg_sq k, mul_assoc]
  · simp only [gramZCoord_def, Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
    have hneg : (∫ u : ℝ, Real.exp (-u ^ 2) * u ^ (m + n)) =
        -(∫ u : ℝ, Real.exp (-u ^ 2) * u ^ (m + n)) :=
      calc ∫ u : ℝ, Real.exp (-u ^ 2) * u ^ (m + n)
          = ∫ u : ℝ, Real.exp (-(-u) ^ 2) * (-u) ^ (m + n) :=
            (integral_neg_eq_self (μ := volume) _).symm
        _ = ∫ u : ℝ, -(Real.exp (-u ^ 2) * u ^ (m + n)) :=
          integral_congr_ae (ae_of_all _ fun u ↦ by simp [hodd.neg_pow, mul_neg])
        _ = -(∫ u : ℝ, Real.exp (-u ^ 2) * u ^ (m + n)) := integral_neg _
    rw [show ∫ u : ℝ, Real.exp (-u ^ 2) * u ^ (m + n) = 0 by linarith, mul_zero]

/-- L² inner product of two 1D Appendix A basis functions equals `gramZCoord m n`. -/
theorem integral_phiBasisCoord_mul {Λ : ℝ} (hΛ : 0 < Λ) (m n : ℕ) :
    ∫ θ : ℝ, phiBasisCoord Λ m θ * phiBasisCoord Λ n θ = gramZCoord m n := by
  have hpos : 0 < 2 * Real.pi * Λ ^ 2 := by positivity
  rw [show (fun θ : ℝ ↦ phiBasisCoord Λ m θ * phiBasisCoord Λ n θ) = fun θ ↦
      Real.exp (-(θ / Λ) ^ 2) * (θ / Λ) ^ (m + n) /
        (√(2 * Real.pi * Λ ^ 2) * √((m.factorial * n.factorial : ℕ) : ℝ)) from funext fun θ ↦ by
      dsimp [phiBasisCoord]
      rw [show (2 * Real.pi * Λ ^ 2) ^ (-(1 : ℝ) / 4) * Real.exp (-θ ^ 2 / (2 * Λ ^ 2)) *
            ((θ / Λ) ^ m / √(m.factorial : ℝ)) * ((2 * Real.pi * Λ ^ 2) ^ (-(1 : ℝ) / 4) *
            Real.exp (-θ ^ 2 / (2 * Λ ^ 2)) * ((θ / Λ) ^ n / √(n.factorial : ℝ))) =
          ((2 * Real.pi * Λ ^ 2) ^ (-(1 : ℝ) / 4) * (2 * Real.pi * Λ ^ 2) ^ (-(1 : ℝ) / 4)) *
            (Real.exp (-θ ^ 2 / (2 * Λ ^ 2)) * Real.exp (-θ ^ 2 / (2 * Λ ^ 2))) *
            ((θ / Λ) ^ m / √(m.factorial : ℝ) * ((θ / Λ) ^ n / √(n.factorial : ℝ))) by ring,
        show (2 * Real.pi * Λ ^ 2) ^ (-(1 : ℝ) / 4) * (2 * Real.pi * Λ ^ 2) ^ (-(1 : ℝ) / 4) =
          (√(2 * Real.pi * Λ ^ 2))⁻¹ from by
          rw [← Real.rpow_add hpos, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]; congr 1; ring,
        show Real.exp (-θ ^ 2 / (2 * Λ ^ 2)) * Real.exp (-θ ^ 2 / (2 * Λ ^ 2)) =
          Real.exp (-(θ / Λ) ^ 2) from by rw [← Real.exp_add]; congr 1; field_simp [hΛ.ne']; ring,
        show (θ / Λ) ^ m / √(m.factorial : ℝ) * ((θ / Λ) ^ n / √(n.factorial : ℝ)) =
          (θ / Λ) ^ (m + n) / √((m.factorial * n.factorial : ℕ) : ℝ) from by
          rw [pow_add, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]; ring]; ring,
    integral_appendix_gramZCoord hΛ m n]

/-- L² inner product of multi-dimensional Appendix A basis functions equals `gramZ N m n`. -/
theorem integral_phiBasis_mul {N : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) (m n : Fin N → ℕ) :
    ∫ θ : EuclideanSpace ℝ (Fin N), phiBasis N Λ m θ * phiBasis N Λ n θ = gramZ N m n := by
  rw [show (fun θ : EuclideanSpace ℝ (Fin N) ↦ phiBasis N Λ m θ * phiBasis N Λ n θ) =
      fun θ ↦ ∏ j : Fin N, (phiBasisCoord Λ (m j) (θ j) * phiBasisCoord Λ (n j) (θ j)) from
    funext fun θ ↦ by rw [phiBasis_eq_prod_phiBasisCoord, phiBasis_eq_prod_phiBasisCoord,
      Finset.prod_mul_distrib],
    ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).symm.integral_comp']
  have hpi := MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun (j : Fin N) (u : ℝ) ↦ phiBasisCoord Λ (m j) u * phiBasisCoord Λ (n j) u)
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.toLp_apply, PiLp.toLp_apply] at hpi ⊢
  rw [hpi, gramZ_def]
  exact Finset.prod_congr rfl fun j _ ↦ integral_phiBasisCoord_mul hΛ (m j) (n j)

/-- Non-orthonormality witnesses for `gramZCoord` (Appendix A): `z_{0,0} = 1/√2 ≠ 1` and
`z_{0,2} = 1/(2√2) ≠ 0`. -/
theorem gramZCoord_zero_zero_ne_one : gramZCoord 0 0 ≠ 1 := by
  have hval : gramZCoord 0 0 = (√2)⁻¹ := by
    simp only [gramZCoord_def, (by decide : Even (0 + 0)), ↓reduceIte, Nat.factorial_zero,
      Nat.cast_zero, zero_add, Nat.cast_one, mul_one, Real.sqrt_one, inv_one,
      Real.Gamma_one_half_eq, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2), mul_inv_rev]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [hval]; intro h; have hsq := congrArg (· ^ 2) (by simpa using congrArg (·⁻¹) h : (√2 : ℝ) = 1)
  norm_num at hsq

/-- Off-diagonal non-orthogonality witness `gramZCoord 0 2 ≠ 0` (Appendix A). -/
theorem gramZCoord_zero_two_ne_zero : gramZCoord 0 2 ≠ 0 := by
  simp only [gramZCoord_def, (by decide : Even (0 + 2)), ↓reduceIte]
  have hΓ : Real.Gamma (((0 + 2 : ℕ) + 1 : ℝ) / 2) > 0 := Real.Gamma_pos_of_pos (by norm_num)
  positivity

/-- The Gaussian correlation kernel `C_0(θ_a, θ_b) = exp (-‖θ_a - θ_b‖² / (2 Λ²))`,
defined via the canonical `RadialBasis.gaussianKernel`. -/
noncomputable def gaussianKernel {N : ℕ} (Λ : ℝ) (θa θb : EuclideanSpace ℝ (Fin N)) : ℝ :=
  RadialBasis.gaussianKernel (2 * Λ ^ 2)⁻¹ θa θb

/-- Definitional identification of `gaussianKernel` with `RadialBasis.gaussianKernel`. -/
theorem gaussianKernel_eq_radialBasis {N : ℕ} (Λ : ℝ) (θa θb : EuclideanSpace ℝ (Fin N)) :
    gaussianKernel Λ θa θb = RadialBasis.gaussianKernel (2 * Λ ^ 2)⁻¹ θa θb := rfl

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def {N : ℕ} (Λ : ℝ) (θa θb : EuclideanSpace ℝ (Fin N)) :
    gaussianKernel Λ θa θb = Real.exp (-‖θa - θb‖ ^ 2 / (2 * Λ ^ 2)) := by
  rw [gaussianKernel, RadialBasis.gaussianKernel_def]; congr 1; ring

/-- Self-evaluation `gaussianKernel Λ θ θ = 1`. -/
@[simp, grind =] lemma gaussianKernel_self {N : ℕ} (Λ : ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    gaussianKernel Λ θ θ = 1 := by simp [gaussianKernel]

/-- Symmetry of `gaussianKernel`. -/
@[grind =] lemma gaussianKernel_symm {N : ℕ} (Λ : ℝ) (θa θb : EuclideanSpace ℝ (Fin N)) :
    gaussianKernel Λ θa θb = gaussianKernel Λ θb θa :=
  RadialBasis.gaussianKernel_symm _ _ _

/-- Strict positivity of `gaussianKernel`. -/
theorem gaussianKernel_pos {N : ℕ} (Λ : ℝ) (θa θb : EuclideanSpace ℝ (Fin N)) :
    0 < gaussianKernel Λ θa θb := by
  rw [gaussianKernel_def]; exact Real.exp_pos _

private lemma summable_pi_prod_of_summable_norm :
    ∀ (N : ℕ) (f : Fin N → ℕ → ℝ), (∀ i, Summable fun m ↦ ‖f i m‖) →
      Summable (fun n : Fin N → ℕ ↦ ∏ i : Fin N, f i (n i)) ∧
        ∑' n : Fin N → ℕ, (∏ i : Fin N, f i (n i)) = ∏ i : Fin N, ∑' m : ℕ, f i m
  | 0, f, _ => ⟨(hasSum_fintype _).summable, by simp [tsum_fintype]⟩
  | N + 1, f, hf => by
    have ih := summable_pi_prod_of_summable_norm N (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hnorm_tail : Summable (fun n : Fin N → ℕ ↦ ‖∏ i : Fin N, f i.succ (n i)‖) := by
      rw [show (fun n : Fin N → ℕ ↦ ‖∏ i : Fin N, f i.succ (n i)‖) =
          fun n ↦ ∏ i : Fin N, ‖f i.succ (n i)‖ from funext fun n ↦ by simp [Real.norm_eq_abs]]
      exact (summable_pi_prod_of_summable_norm N (fun i m ↦ ‖f i.succ m‖)
        (fun i ↦ by simpa using hf i.succ)).1
    let e : (ℕ × (Fin N → ℕ)) ≃ (Fin (N + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    have hcomp : (fun p : ℕ × (Fin N → ℕ) ↦ f 0 p.1 * ∏ i : Fin N, f i.succ (p.2 i)) =
        fun p ↦ ∏ i : Fin (N + 1), f i (e p i) := funext fun ⟨m, tail⟩ ↦ by
      simp [e, Fin.prod_univ_succ]
    have hprod := summable_mul_of_summable_norm (hf 0) hnorm_tail; rw [hcomp] at hprod
    refine ⟨(e.summable_iff (f := fun n : Fin (N + 1) → ℕ ↦ ∏ i : Fin (N + 1), f i (n i))).mp
      hprod, ?_⟩
    rw [← e.tsum_eq (fun n : Fin (N + 1) → ℕ ↦ ∏ i : Fin (N + 1), f i (n i)), ← hcomp,
      ← tsum_mul_tsum_of_summable_norm (hf 0) hnorm_tail, ih.2, Fin.prod_univ_succ]

private lemma mathcalT_mul_tsum_aux (N : ℕ) (Λ : ℝ) (θa θb : EuclideanSpace ℝ (Fin N)) :
    Summable (fun n : Fin N → ℕ ↦ mathcalT N Λ n θa * mathcalT N Λ n θb) ∧
      (∑' n : Fin N → ℕ, mathcalT N Λ n θa * mathcalT N Λ n θb) =
        (Real.exp (-‖θa‖ ^ 2 / (2 * Λ ^ 2)) * Real.exp (-‖θb‖ ^ 2 / (2 * Λ ^ 2))) *
          Real.exp (⟪θa, θb⟫_ℝ / Λ ^ 2) := by
  let f : Fin N → ℕ → ℝ := fun i m ↦ (θa i * θb i / Λ ^ 2) ^ m / (m.factorial : ℝ)
  have hpi := summable_pi_prod_of_summable_norm N f fun i ↦
    (real_hasSum_exp (|θa i * θb i / Λ ^ 2|)).summable.congr fun m ↦ by
      simp [f, Real.norm_eq_abs, abs_div, abs_pow]
  rw [show (fun n : Fin N → ℕ ↦ mathcalT N Λ n θa * mathcalT N Λ n θb) =
      fun n ↦ (Real.exp (-‖θa‖ ^ 2 / (2 * Λ ^ 2)) * Real.exp (-‖θb‖ ^ 2 / (2 * Λ ^ 2))) *
        ∏ i : Fin N, f i (n i) from funext fun n ↦ mathcalT_mul_mathcalT N Λ n θa θb]
  refine ⟨hpi.1.mul_left _, ?_⟩; rw [tsum_mul_left, hpi.2]; congr 1
  have heach : ∀ i : Fin N, (∑' m : ℕ, f i m) = Real.exp (θa i * θb i / Λ ^ 2) := fun i ↦
    (real_hasSum_exp (θa i * θb i / Λ ^ 2)).tsum_eq
  simp_rw [heach, ← Real.exp_sum, ← Finset.sum_div]
  congr 2; simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- Absolute summability of the Mercer-type product series `𝒯_n(θ_a) 𝒯_n(θ_b)`. -/
lemma summable_mathcalT_mul (N : ℕ) (Λ : ℝ) (θa θb : EuclideanSpace ℝ (Fin N)) :
    Summable fun n : Fin N → ℕ ↦ mathcalT N Λ n θa * mathcalT N Λ n θb :=
  (mathcalT_mul_tsum_aux N Λ θa θb).1

/-- Smeared completeness for `mathcalT`: `∑' n, 𝒯_n(θ_a) 𝒯_n(θ_b) = exp(-‖θ_a - θ_b‖²/(2Λ²))`. -/
theorem tsum_mathcalT_mul (N : ℕ) {Λ : ℝ} (hΛ : Λ ≠ 0) (θa θb : EuclideanSpace ℝ (Fin N)) :
    (∑' n : Fin N → ℕ, mathcalT N Λ n θa * mathcalT N Λ n θb) = gaussianKernel Λ θa θb := by
  rw [(mathcalT_mul_tsum_aux N Λ θa θb).2, ← Real.exp_add, ← Real.exp_add, gaussianKernel_def]
  congr 1; rw [norm_sub_sq_real]; field_simp [hΛ]; ring

/-- Appendix A smeared completeness identity for `phiBasis`:
`∑' n, φ_n(θ_a) φ_n(θ_b) = (2πΛ²)^(-N/2) exp(-‖θ_a - θ_b‖²/(2Λ²))`. -/
theorem tsum_phiBasis_mul (N : ℕ) {Λ : ℝ} (hΛ : Λ ≠ 0) (θa θb : EuclideanSpace ℝ (Fin N)) :
    (∑' n : Fin N → ℕ, phiBasis N Λ n θa * phiBasis N Λ n θb) =
      (2 * Real.pi * Λ ^ 2) ^ (-(N : ℝ) / 2) * gaussianKernel Λ θa θb := by
  have hpre : (2 * Real.pi * Λ ^ 2) ^ (-(N : ℝ) / 4) * (2 * Real.pi * Λ ^ 2) ^ (-(N : ℝ) / 4) =
      (2 * Real.pi * Λ ^ 2) ^ (-(N : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  rw [show (fun n : Fin N → ℕ ↦ phiBasis N Λ n θa * phiBasis N Λ n θb) =
      fun n ↦ (2 * Real.pi * Λ ^ 2) ^ (-(N : ℝ) / 2) *
        (mathcalT N Λ n θa * mathcalT N Λ n θb) from funext fun n ↦ by
      simp only [phiBasis_def]; rw [← hpre]; ring, tsum_mul_left, tsum_mathcalT_mul N hΛ θa θb]

/-- Multinomial expansion of `(θ_a · θ_b)^K` (`eq:C0default`). -/
theorem inner_pow_eq_sum_piAntidiag (N K : ℕ) (θa θb : EuclideanSpace ℝ (Fin N)) :
    (⟪θa, θb⟫_ℝ) ^ K = ∑ n ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
        (Nat.multinomial Finset.univ n : ℝ) * ∏ i : Fin N, (θa i * θb i) ^ n i := by
  rw [show ⟪θa, θb⟫_ℝ = ∑ i : Fin N, θa i * θb i from by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm], Finset.sum_pow_eq_sum_piAntidiag]

/-- Multinomial expansion of `(‖θ‖²)^K` (`eq:generalform`). -/
theorem norm_sq_pow_eq_sum_piAntidiag (N K : ℕ) (θ : EuclideanSpace ℝ (Fin N)) :
    (‖θ‖ ^ 2) ^ K = ∑ n ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
        (Nat.multinomial Finset.univ n : ℝ) * ∏ i : Fin N, (θ i ^ 2) ^ n i := by
  simpa [real_inner_self_eq_norm_sq, sq] using inner_pow_eq_sum_piAntidiag N K θ θ

private lemma inv_prod_factorial_eq {N K : ℕ} {n : Fin N → ℕ} (hsum : ∑ i : Fin N, n i = K) :
    (∏ i : Fin N, ((n i).factorial : ℝ))⁻¹ =
      (K.factorial : ℝ)⁻¹ * (Nat.multinomial Finset.univ n : ℝ) := by
  have hspecR : (∏ i : Fin N, ((n i).factorial : ℝ)) *
      (Nat.multinomial Finset.univ n : ℝ) = (K.factorial : ℝ) := by
    exact_mod_cast (by simpa [hsum] using Nat.multinomial_spec Finset.univ n)
  have hfac_ne : (∏ i : Fin N, ((n i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hKf : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  field_simp [hfac_ne, hKf]; linarith [hspecR]

private lemma sum_range_pow_eq_zero_of_pos :
    ∀ (d : ℕ) (c : ℕ → ℝ),
      (∀ x : ℝ, 0 < x → ∑ k ∈ Finset.range d, c k * x ^ k = 0) → ∀ k < d, c k = 0
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | d + 1, c, h, k, hk => by
    have hsplit : ∀ x : ℝ, 0 < x →
        c 0 + x * ∑ j ∈ Finset.range d, c (j + 1) * x ^ j = 0 := fun x hx ↦ by
      have hx0 := h x hx
      rw [Finset.sum_range_succ', pow_zero, mul_one,
        Finset.sum_congr rfl fun j _ ↦ show c (j + 1) * x ^ (j + 1) =
          x * (c (j + 1) * x ^ j) by rw [pow_succ]; ring, ← Finset.mul_sum] at hx0
      linarith
    let g : ℝ → ℝ := fun x ↦ c 0 + x * ∑ j ∈ Finset.range d, c (j + 1) * x ^ j
    have hg_cont : Continuous g := by fun_prop
    have hseq : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have htend1 : Tendsto (g ∘ fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (c 0)) := by
      rw [show c 0 = g 0 by simp [g]]
      exact hg_cont.continuousAt.tendsto.comp hseq
    have htend0 : Tendsto (g ∘ fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m ↦
        (hsplit (((m : ℝ) + 1)⁻¹) (by positivity)).symm)
    have hc0 : c 0 = 0 := tendsto_nhds_unique htend1 htend0
    cases k with
    | zero => exact hc0
    | succ j =>
      refine sum_range_pow_eq_zero_of_pos d (fun i ↦ c (i + 1)) (fun x hx ↦ ?_) j
        (Nat.lt_of_succ_lt_succ hk)
      have hx0 := hsplit x hx
      rw [hc0, zero_add] at hx0
      exact (mul_eq_zero.mp hx0).resolve_left hx.ne'

private lemma sum_prod_pow_eq_zero_of_pos :
    ∀ (N : ℕ) (s : Finset (Fin N → ℕ)) (δ : (Fin N → ℕ) → ℝ),
      (∀ u : Fin N → ℝ, (∀ i, 0 < u i) → ∑ n ∈ s, δ n * ∏ i : Fin N, u i ^ n i = 0) →
      ∀ n ∈ s, δ n = 0
  | 0, s, δ, h, n, hn => by
    have hs : s = {n} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hn, fun m _ ↦ Subsingleton.elim m n⟩
    have h0 := h Fin.elim0 (fun i ↦ i.elim0)
    rw [hs, Finset.sum_singleton, Fintype.prod_empty, mul_one] at h0
    exact h0
  | N + 1, s, δ, h, n, hn => by
    let D : ℕ := (s.sup fun m ↦ m 0) + 1
    have hmemD : ∀ m ∈ s, m 0 ∈ Finset.range D := fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.le_sup (f := fun m : Fin (N + 1) → ℕ ↦ m 0) hm))
    have hslice : ∀ u' : Fin N → ℝ, (∀ i, 0 < u' i) →
        ∑ m ∈ s.filter (fun m ↦ m 0 = n 0), δ m * ∏ i : Fin N, u' i ^ m i.succ = 0 := by
      intro u' hu'
      refine sum_range_pow_eq_zero_of_pos D
        (fun k ↦ ∑ m ∈ s.filter (fun m ↦ m 0 = k), δ m * ∏ i : Fin N, u' i ^ m i.succ)
        (fun x hx ↦ ?_) (n 0) (Finset.mem_range.mp (hmemD n hn))
      have hx_eval := h (Fin.cons x u') (Fin.cases hx hu')
      rw [← Finset.sum_fiberwise_of_maps_to hmemD] at hx_eval
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hx_eval
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Fin.prod_univ_succ, Fin.cons_zero, (Finset.mem_filter.mp hm).2]
      simp only [Fin.cons_succ]; ring
    let s' : Finset (Fin N → ℕ) := (s.filter (fun m ↦ m 0 = n 0)).image Fin.tail
    let δ' : (Fin N → ℕ) → ℝ := fun m' ↦ δ (Fin.cons (n 0) m')
    have hinj : Set.InjOn (Fin.tail : (Fin (N + 1) → ℕ) → (Fin N → ℕ))
        ↑(s.filter (fun m ↦ m 0 = n 0)) := fun m₁ hm₁ m₂ hm₂ htail ↦ by
      rw [← Fin.cons_self_tail m₁, ← Fin.cons_self_tail m₂,
        (Finset.mem_filter.mp hm₁).2, (Finset.mem_filter.mp hm₂).2, htail]
    have hIH := sum_prod_pow_eq_zero_of_pos N s' δ' (fun u' hu' ↦ by
      rw [Finset.sum_image hinj]
      refine Eq.trans (Finset.sum_congr rfl fun m hm ↦ ?_) (hslice u' hu')
      have hcons : Fin.cons (n 0) (Fin.tail m) = m := by
        rw [← (Finset.mem_filter.mp hm).2, Fin.cons_self_tail]
      dsimp only [δ']
      rw [hcons]
      rfl)
      (Fin.tail n) (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, rfl⟩, rfl⟩)
    simpa [δ', Fin.cons_self_tail] using hIH

/-- Uniqueness of multinomial weights: if a degree-`K` homogeneous polynomial in the squared
coordinates `θ_i²` equals `c (‖θ‖²)^K` for all `θ ∈ ℝ^N`, its weights on `piAntidiag K` equal
`c * Nat.multinomial univ n`. -/
theorem multinomial_weights_unique (N K : ℕ) {w : (Fin N → ℕ) → ℝ} {c : ℝ}
    (h : ∀ θ : EuclideanSpace ℝ (Fin N),
      ∑ n ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
        w n * ∏ i : Fin N, (θ i ^ 2) ^ n i = c * (‖θ‖ ^ 2) ^ K) :
    ∀ n ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
      w n = c * (Nat.multinomial Finset.univ n : ℝ) := by
  intro n hn
  refine sub_eq_zero.mp (sum_prod_pow_eq_zero_of_pos N
    ((Finset.univ : Finset (Fin N)).piAntidiag K)
    (fun m ↦ w m - c * (Nat.multinomial Finset.univ m : ℝ)) (fun u hu ↦ ?_) n hn)
  let θ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ √(u i))
  have hθ : ∀ i : Fin N, θ i ^ 2 = u i := fun i ↦ Real.sq_sqrt (hu i).le
  have hdiff : (∑ m ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
      w m * ∏ i : Fin N, (θ i ^ 2) ^ m i) -
      c * (∑ m ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
        (Nat.multinomial Finset.univ m : ℝ) * ∏ i : Fin N, (θ i ^ 2) ^ m i) = 0 := by
    rw [h θ, ← norm_sq_pow_eq_sum_piAntidiag N K θ, sub_self]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at hdiff
  refine Eq.trans (Finset.sum_congr rfl fun m _ ↦ ?_) hdiff
  simp_rw [hθ]; ring

/-- Uniqueness of multinomial weights from rotational invariance on a single sphere `‖θ‖² = r`
of positive squared radius `r > 0` in dimension `N ≥ 1`. -/
theorem multinomial_weights_unique_on_sphere {N : ℕ} (hN : 1 ≤ N) (K : ℕ) {r c : ℝ}
    (hr : 0 < r) {w : (Fin N → ℕ) → ℝ}
    (h : ∀ θ : EuclideanSpace ℝ (Fin N), ‖θ‖ ^ 2 = r →
      ∑ n ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
        w n * ∏ i : Fin N, (θ i ^ 2) ^ n i = c * (‖θ‖ ^ 2) ^ K) :
    ∀ n ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
      w n = c * (Nat.multinomial Finset.univ n : ℝ) := by
  refine multinomial_weights_unique N K fun θ ↦ ?_
  by_cases hnorm : ‖θ‖ = 0
  · rw [norm_eq_zero.mp hnorm]
    cases K with
    | zero =>
      let i₀ : Fin N := ⟨0, hN⟩
      let θ₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ if i = i₀ then √r else 0)
      have hθ₀ : ‖θ₀‖ ^ 2 = r := by
        rw [EuclideanSpace.real_norm_sq_eq]
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [θ₀, hi])
          (fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀)]
        simp [θ₀, Real.sq_sqrt hr.le]
      have hs0 := h θ₀ hθ₀
      have hprod : ∀ x : EuclideanSpace ℝ (Fin N),
          ∀ m ∈ (Finset.univ : Finset (Fin N)).piAntidiag 0,
            ∏ i : Fin N, (x i ^ 2) ^ m i = 1 := fun x m hm ↦
        Finset.prod_eq_one fun i _ ↦ by
          rw [Finset.sum_eq_zero_iff.mp (Finset.mem_piAntidiag.mp hm).1 i (Finset.mem_univ i),
            pow_zero]
      rw [Finset.sum_congr rfl fun m hm ↦ by rw [hprod 0 m hm, mul_one], pow_zero, mul_one]
      rw [Finset.sum_congr rfl fun m hm ↦ by rw [hprod θ₀ m hm, mul_one], pow_zero, mul_one] at hs0
      exact hs0
    | succ K' =>
      rw [norm_zero, sq, mul_zero, zero_pow (Nat.succ_ne_zero K'), mul_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hne : ∃ i ∈ (Finset.univ : Finset (Fin N)), m i ≠ 0 := by
        by_contra! hall
        have hsum := (Finset.mem_piAntidiag.mp hm).1
        rw [Finset.sum_eq_zero hall] at hsum
        exact Nat.succ_ne_zero K' hsum.symm
      obtain ⟨i, _, hmi⟩ := hne
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [zero_pow hmi]
  · have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hnorm)
    let t : ℝ := √r / ‖θ‖
    have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hr) hnorm_pos
    have hθ' : ‖t • θ‖ ^ 2 = r := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
        div_pow, Real.sq_sqrt hr.le, div_mul_cancel₀ _ (pow_ne_zero 2 hnorm)]
    have hs := h (t • θ) hθ'
    have hL : (∑ m ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
        w m * ∏ i : Fin N, ((t • θ) i ^ 2) ^ m i) =
        t ^ (2 * K) * ∑ m ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
          w m * ∏ i : Fin N, (θ i ^ 2) ^ m i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hprod : (∏ i : Fin N, ((t • θ) i ^ 2) ^ m i) =
          t ^ (2 * K) * ∏ i : Fin N, (θ i ^ 2) ^ m i := by
        simp_rw [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.mp hm).1, ← pow_mul]
      rw [hprod]; ring
    have hR : c * (‖t • θ‖ ^ 2) ^ K = t ^ (2 * K) * (c * (‖θ‖ ^ 2) ^ K) := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, mul_pow, ← pow_mul]; ring
    rw [hL, hR] at hs
    exact mul_left_cancel₀ (pow_ne_zero (2 * K) ht_pos.ne') hs

/-- Converse rotational-invariance characterization of inverse-factorial squared weights: if
`∑_{|n| = K} d_sq(n) ∏_i (θ_i²)^{n_i} = c (‖θ‖²)^K` holds on a sphere `‖θ‖² = r` (`r > 0`,
`N ≥ 1`), then `d_sq(n) = (c K!) (∏_i n_i!)⁻¹` for every `n` of total degree `K`. -/
theorem factorial_inv_weights_unique_on_sphere {N : ℕ} (hN : 1 ≤ N) (K : ℕ) {r c : ℝ}
    (hr : 0 < r) {d_sq : (Fin N → ℕ) → ℝ}
    (h : ∀ θ : EuclideanSpace ℝ (Fin N), ‖θ‖ ^ 2 = r →
      ∑ n ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
        d_sq n * ∏ i : Fin N, (θ i ^ 2) ^ n i = c * (‖θ‖ ^ 2) ^ K) :
    ∀ n ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
      d_sq n = (c * (K.factorial : ℝ)) * (∏ i : Fin N, ((n i).factorial : ℝ))⁻¹ := by
  intro n hn
  rw [multinomial_weights_unique_on_sphere hN K hr h n hn,
    inv_prod_factorial_eq (Finset.mem_piAntidiag.mp hn).1]
  have hKf : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  field_simp [hKf]

/-- Homogeneous degree-`K` slice of the `mathcalT` bilinear sum (`eq:EaEbgeneral`). -/
theorem sum_piAntidiag_mathcalT_mul (N K : ℕ) (Λ : ℝ) (θa θb : EuclideanSpace ℝ (Fin N)) :
    ∑ n ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
        mathcalT N Λ n θa * mathcalT N Λ n θb =
      Real.exp (-‖θa‖ ^ 2 / (2 * Λ ^ 2)) * Real.exp (-‖θb‖ ^ 2 / (2 * Λ ^ 2)) *
        ((⟪θa, θb⟫_ℝ / Λ ^ 2) ^ K / (K.factorial : ℝ)) := by
  rw [Finset.sum_congr rfl (fun n hn ↦ show mathcalT N Λ n θa * mathcalT N Λ n θb =
      Real.exp (-‖θa‖ ^ 2 / (2 * Λ ^ 2)) * Real.exp (-‖θb‖ ^ 2 / (2 * Λ ^ 2)) *
        ((K.factorial : ℝ)⁻¹ * (Nat.multinomial Finset.univ n : ℝ) *
          ∏ i : Fin N, (θa i * θb i / Λ ^ 2) ^ n i) from by
      rw [mathcalT_mul_mathcalT N Λ n θa θb]
      simp_rw [div_eq_inv_mul, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [inv_prod_factorial_eq (Finset.mem_piAntidiag.mp hn).1]), ← Finset.mul_sum]
  congr 1
  rw [show ⟪θa, θb⟫_ℝ / Λ ^ 2 = ∑ i : Fin N, θa i * θb i / Λ ^ 2 from by
      rw [← Finset.sum_div]; congr 1; simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm],
    div_eq_inv_mul, mul_comm, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Multi-index coordinate count `n_j = #{r : Fin K | idx r = j}` of `idx : Fin K → Fin N`. -/
def tensorCounts (N K : ℕ) (idx : Fin K → Fin N) : Fin N → ℕ :=
  fun j ↦ (Finset.univ.filter fun r : Fin K ↦ idx r = j).card

/-- Definitional unfolding of `tensorCounts`. -/
theorem tensorCounts_def (N K : ℕ) (idx : Fin K → Fin N) (j : Fin N) :
    tensorCounts N K idx j = (Finset.univ.filter fun r : Fin K ↦ idx r = j).card := rfl

/-- Membership of `tensorCounts N K idx` in `Finset.univ.piAntidiag K`. -/
lemma tensorCounts_mem_piAntidiag (N K : ℕ) (idx : Fin K → Fin N) :
    tensorCounts N K idx ∈ (Finset.univ : Finset (Fin N)).piAntidiag K := by
  rw [Finset.mem_piAntidiag]; refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
  have h := Finset.card_eq_sum_card_fiberwise (f := idx) (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin N))) (fun r _ ↦ Finset.mem_univ (idx r))
  simp only [Finset.card_fin] at h; exact h.symm

/-- Combinatorial identity from Appendix A (`eq:alternateform`): the number of ordered index
tuples `idx : Fin K → Fin N` with coordinate histogram `n` equals `Nat.multinomial univ n`. -/
theorem card_tensorCounts_fiber_eq_multinomial (N K : ℕ) {n : Fin N → ℕ}
    (hn : n ∈ (Finset.univ : Finset (Fin N)).piAntidiag K) :
    Fintype.card {idx : Fin K → Fin N // tensorCounts N K idx = n} =
      Nat.multinomial Finset.univ n := by
  let X : Fin N → MvPolynomial (Fin N) ℕ := fun i ↦ MvPolynomial.X i
  let toF : (Fin N → ℕ) → (Fin N →₀ ℕ) := (Finsupp.equivFunOnFinite).symm
  have hmon (idx : Fin K → Fin N) :
      ∏ r : Fin K, X (idx r) = MvPolynomial.monomial (toF (tensorCounts N K idx)) 1 := by
    rw [show ∏ r : Fin K, X (idx r) = ∏ j : Fin N, X j ^ tensorCounts N K idx j from by
        simpa [tensorCounts_def] using (Finset.prod_fiberwise_of_maps_to' (s := Finset.univ)
          (t := (Finset.univ : Finset (Fin N))) (g := idx) (fun _ _ ↦ Finset.mem_univ _) X).symm,
      MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]; rfl
  have h1' : (∑ i : Fin N, X i) ^ K = ∑ m ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
      (Fintype.card {idx : Fin K → Fin N // tensorCounts N K idx = m} : ℕ) •
        MvPolynomial.monomial (toF m) (1 : ℕ) := by
    rw [Finset.sum_pow', Fintype.piFinset_univ, ← Finset.sum_fiberwise_of_maps_to
      (g := tensorCounts N K) (fun idx _ ↦ tensorCounts_mem_piAntidiag N K idx)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_congr rfl (fun idx hidx ↦ by rw [hmon, (Finset.mem_filter.mp hidx).2]),
      Finset.sum_const, Fintype.card_subtype]
  have h2 : (∑ i : Fin N, X i) ^ K = ∑ m ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
      Nat.multinomial Finset.univ m • MvPolynomial.monomial (toF m) (1 : ℕ) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [nsmul_eq_mul, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]; rfl
  have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom (toF n)) (h1'.symm.trans h2)
  dsimp [toF] at hcoeff; simp only [map_sum, MvPolynomial.coeffAddMonoidHom_apply,
    MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, Equiv.apply_eq_iff_eq]
    at hcoeff
  rw [Finset.sum_eq_single n (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd hn h),
    Finset.sum_eq_single n (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd hn h)] at hcoeff
  simpa using hcoeff

/-- Equivalence of covariance weights between the redundant tensor expansion (`eq:alternateform`)
and the multi-index expansion (`eq:generalform`). -/
theorem sum_redundantTensor_eq_sum_piAntidiag (N K : ℕ) (Λ : ℝ)
    (θa θb : EuclideanSpace ℝ (Fin N)) :
    (∑ idx : Fin K → Fin N,
        (K.factorial : ℝ)⁻¹ * ∏ r : Fin K, (θa (idx r) * θb (idx r) / Λ ^ 2)) =
      ∑ n ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
        (∏ i : Fin N, ((n i).factorial : ℝ))⁻¹ * ∏ i : Fin N, (θa i * θb i / Λ ^ 2) ^ n i := by
  have hL : (∑ idx : Fin K → Fin N,
      (K.factorial : ℝ)⁻¹ * ∏ r : Fin K, (θa (idx r) * θb (idx r) / Λ ^ 2)) =
      (K.factorial : ℝ)⁻¹ * (∑ i : Fin N, θa i * θb i / Λ ^ 2) ^ K := by
    rw [← Finset.mul_sum, Finset.sum_pow', Fintype.piFinset_univ]
  have hR : (∑ n ∈ (Finset.univ : Finset (Fin N)).piAntidiag K,
      (∏ i : Fin N, ((n i).factorial : ℝ))⁻¹ * ∏ i : Fin N, (θa i * θb i / Λ ^ 2) ^ n i) =
      (K.factorial : ℝ)⁻¹ * (∑ i : Fin N, θa i * θb i / Λ ^ 2) ^ K := by
    rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← mul_assoc, inv_prod_factorial_eq (Finset.mem_piAntidiag.mp hn).1]
  rw [hL, hR]

end BasisAndCompleteness

/-! ### 3. Uniqueness of the Gaussian Envelope -/

section EnvelopeUniqueness

/-- General radial-envelope covariance kernel `K_f(θ_a, θ_b)` from `eq:EaEbgeneral`. -/
noncomputable def envelopeKernel (N : ℕ) (Λ : ℝ) (f : ℕ → ℝ → ℝ)
    (θa θb : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑' n : Fin N → ℕ, f (∑ i : Fin N, n i) (‖θa‖ ^ 2) * f (∑ i : Fin N, n i) (‖θb‖ ^ 2) *
    ∏ i : Fin N, ((θa i * θb i / Λ ^ 2) ^ n i / ((n i).factorial : ℝ))

/-- Definitional unfolding of `envelopeKernel`. -/
theorem envelopeKernel_def (N : ℕ) (Λ : ℝ) (f : ℕ → ℝ → ℝ) (θa θb : EuclideanSpace ℝ (Fin N)) :
    envelopeKernel N Λ f θa θb =
      ∑' n : Fin N → ℕ, f (∑ i : Fin N, n i) (‖θa‖ ^ 2) * f (∑ i : Fin N, n i) (‖θb‖ ^ 2) *
        ∏ i : Fin N, ((θa i * θb i / Λ ^ 2) ^ n i / ((n i).factorial : ℝ)) := rfl

/-- Evaluation of `envelopeKernel` for the Gaussian envelope recovers `gaussianKernel`. -/
theorem envelopeKernel_gaussian (N : ℕ) {Λ : ℝ} (hΛ : Λ ≠ 0) (θa θb : EuclideanSpace ℝ (Fin N)) :
    envelopeKernel N Λ (fun _ r ↦ Real.exp (-r / (2 * Λ ^ 2))) θa θb =
      gaussianKernel Λ θa θb := by
  rw [envelopeKernel_def, show (fun n : Fin N → ℕ ↦
      Real.exp (-‖θa‖ ^ 2 / (2 * Λ ^ 2)) * Real.exp (-‖θb‖ ^ 2 / (2 * Λ ^ 2)) *
        ∏ i : Fin N, ((θa i * θb i / Λ ^ 2) ^ n i / ((n i).factorial : ℝ))) =
      fun n : Fin N → ℕ ↦ mathcalT N Λ n θa * mathcalT N Λ n θb from
    funext fun n ↦ (mathcalT_mul_mathcalT N Λ n θa θb).symm, tsum_mathcalT_mul N hΛ θa θb]

/-- Unit envelope `f_K(r) = 1` yields the inner-product exponential kernel
`exp (⟨θ_a, θ_b⟩ / Λ²)` (`smooth_theory.tex:389`). -/
theorem envelopeKernel_one_eq_exp_inner (N : ℕ) (Λ : ℝ) (θa θb : EuclideanSpace ℝ (Fin N)) :
    envelopeKernel N Λ (fun _ _ ↦ 1) θa θb = Real.exp (⟪θa, θb⟫_ℝ / Λ ^ 2) := by
  let f : Fin N → ℕ → ℝ := fun i m ↦ (θa i * θb i / Λ ^ 2) ^ m / (m.factorial : ℝ)
  have hpi := summable_pi_prod_of_summable_norm N f fun i ↦
    (real_hasSum_exp (|θa i * θb i / Λ ^ 2|)).summable.congr fun m ↦ by
      simp [f, Real.norm_eq_abs, abs_div, abs_pow]
  rw [envelopeKernel_def, show (fun n : Fin N → ℕ ↦ (1 : ℝ) * 1 *
      ∏ i : Fin N, ((θa i * θb i / Λ ^ 2) ^ n i / ((n i).factorial : ℝ))) =
      fun n ↦ ∏ i : Fin N, f i (n i) from funext fun _ ↦ by simp [f], hpi.2]
  have heach : ∀ i : Fin N, (∑' m : ℕ, f i m) = Real.exp (θa i * θb i / Λ ^ 2) := fun i ↦
    (real_hasSum_exp (θa i * θb i / Λ ^ 2)).tsum_eq
  simp_rw [heach, ← Real.exp_sum, ← Finset.sum_div]
  congr 2; simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma tendsto_inv_add_one_Ici :
    Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[Set.Ici 0] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (by positivity))

private lemma cauchy_exp_of_continuousOn_nonneg {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Ici 0)) (h0 : F 0 = 1)
    (hmul : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → F (u + v) = F u * F v) :
    ∃ α : ℝ, ∀ u : ℝ, 0 ≤ u → F u = Real.exp (α * u) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ F x := fun x hx ↦ by
    have hh := hmul (x / 2) (x / 2) (by linarith) (by linarith)
    rw [add_halves] at hh; rw [hh]; exact mul_self_nonneg _
  have hpos1 : 0 < F 1 := lt_of_le_of_ne (hnonneg 1 zero_le_one) fun h1 ↦ by
    have hpow : ∀ k : ℕ, F ((2 : ℝ)⁻¹ ^ k) = 0 := fun k ↦ by
      induction k with
      | zero => simpa using h1.symm
      | succ k ih =>
        have hs := hmul ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ (k + 1)) (by positivity) (by positivity)
        rw [show (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k by rw [pow_succ]; ring,
          ih] at hs; exact mul_self_eq_zero.mp hs.symm
    have hlim := (hcont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
        (Eventually.of_forall fun k ↦ pow_nonneg (by norm_num) k))
    linarith [tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hpow k).symm)]
  refine ⟨Real.log (F 1), fun u hu ↦ ?_⟩
  have hnat : ∀ n : ℕ, F (n : ℝ) = (F 1) ^ n := fun n ↦ by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, hmul n 1 (Nat.cast_nonneg n) zero_le_one, ih, pow_succ]
  have hrat : ∀ p q : ℕ, 0 < q → F ((p : ℝ) / q) = Real.exp (Real.log (F 1) * ((p : ℝ) / q)) := by
    intro p q hq; have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hpow_lhs : ∀ k : ℕ, F (k * ((p : ℝ) / q)) = (F ((p : ℝ) / q)) ^ k := fun k ↦ by
      induction k with
      | zero => simpa using h0
      | succ k ih => rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          hmul _ _ (by positivity) (by positivity), ih, pow_succ]
    have hq_lhs := hpow_lhs q; rw [mul_div_cancel₀ _ hq_ne, hnat p] at hq_lhs
    have hexp_eq : (Real.exp (Real.log (F 1) * ((p : ℝ) / q))) ^ q = (F 1) ^ p := by
      rw [← Real.exp_nat_mul, show (q : ℝ) * (Real.log (F 1) * ((p : ℝ) / q)) =
        (p : ℝ) * Real.log (F 1) by field_simp [hq_ne], Real.exp_nat_mul, Real.exp_log hpos1]
    exact (pow_left_inj₀ (hnonneg _ (by positivity)) (Real.exp_pos _).le hq.ne').mp
      (hq_lhs.symm.trans hexp_eq.symm)
  let seq : ℕ → ℝ := fun n ↦ (Nat.floor (((n + 1 : ℕ) : ℝ) * u) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hseq : Tendsto seq atTop (𝓝 u) := by
    have h1 : Tendsto (fun n : ℕ ↦ u - 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 u) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n ↦ ?_) fun n ↦
      (div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mpr
        (by linarith [Nat.floor_le (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) * u)])
    have hpos_n : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [show u - 1 / ((n + 1 : ℕ) : ℝ) = (((n + 1 : ℕ) : ℝ) * u - 1) / ((n + 1 : ℕ) : ℝ) by
      field_simp [hpos_n.ne']]
    exact (div_le_div_iff_of_pos_right hpos_n).mpr (Nat.sub_one_lt_floor _).le
  exact tendsto_nhds_unique (((hcont u hu).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
      (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)))).congr
    fun n ↦ hrat _ (n + 1) (Nat.succ_pos n))
    ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hseq))

private lemma tsum_ofScalars_eq_imp_coeff_eq {c₁ c₂ : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hs₁ : ∀ t : ℝ, |t| < R → Summable fun K ↦ c₁ K * t ^ K)
    (hs₂ : ∀ t : ℝ, |t| < R → Summable fun K ↦ c₂ K * t ^ K)
    (heq : ∀ t : ℝ, |t| < R → (∑' K : ℕ, c₁ K * t ^ K) = ∑' K : ℕ, c₂ K * t ^ K) :
    c₁ = c₂ := by
  let p₁ := FormalMultilinearSeries.ofScalars ℝ c₁
  let p₂ := FormalMultilinearSeries.ofScalars ℝ c₂
  let F₁ : ℝ → ℝ := fun t ↦ ∑' K : ℕ, c₁ K * t ^ K
  let F₂ : ℝ → ℝ := fun t ↦ ∑' K : ℕ, c₂ K * t ^ K
  have hrad : ∀ {c : ℕ → ℝ}, (∀ t : ℝ, |t| < R → Summable fun K ↦ c K * t ^ K) →
      ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := fun {c} hsc ↦
    ENNReal.le_of_forall_nnreal_lt fun r hr ↦ by
      have hrR : (r : ℝ) < R := by
        rwa [ENNReal.ofReal_eq_coe_nnreal hR.le, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hr
      let t₀ : ℝ := ((r : ℝ) + R) / 2
      have ht₀ : 0 ≤ t₀ := by dsimp [t₀]; linarith [r.coe_nonneg]
      obtain ⟨C, hC⟩ := (hsc t₀ (by rw [abs_of_nonneg ht₀]; dsimp [t₀]; linarith))
        |>.tendsto_atTop_zero.cauchySeq.isBounded_range.exists_norm_le
      refine FormalMultilinearSeries.le_radius_of_bound _ C fun K ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
      calc |c K| * (r : ℝ) ^ K ≤ |c K| * t₀ ^ K := by
            gcongr; exact show (r : ℝ) ≤ t₀ by dsimp [t₀]; linarith
        _ = ‖c K * t₀ ^ K‖ := by rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht₀]
        _ ≤ C := hC _ ⟨K, rfl⟩
  have hr1 : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr hR
  have hp1 : HasFPowerSeriesOnBall F₁ p₁ 0 (ENNReal.ofReal R) :=
    ((FormalMultilinearSeries.hasFPowerSeriesOnBall p₁ (hr1.trans_le (hrad hs₁))).mono
      hr1 (hrad hs₁)).congr fun {t} _ ↦ by
      simp [F₁, p₁, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
  have hp2 : HasFPowerSeriesOnBall F₂ p₂ 0 (ENNReal.ofReal R) :=
    ((FormalMultilinearSeries.hasFPowerSeriesOnBall p₂ (hr1.trans_le (hrad hs₂))).mono
      hr1 (hrad hs₂)).congr fun {t} _ ↦ by
      simp [F₂, p₂, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
  have hp2' : HasFPowerSeriesOnBall F₁ p₂ 0 (ENNReal.ofReal R) :=
    hp2.congr fun {t} ht ↦ (heq t (by simpa [Metric.mem_eball, edist_zero_right,
      ENNReal.lt_ofReal_iff_toReal_lt, Real.norm_eq_abs] using ht)).symm
  exact FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (hp1.hasFPowerSeriesAt.eq_formalMultilinearSeries hp2'.hasFPowerSeriesAt)

/-- **Uniqueness of the Gaussian envelope (up to sign on `f_K(0)` for `K ≥ 2`)**: if `2 ≤ N`,
`Λ ≠ 0`, `f K` is continuous on `[0, ∞)` with `f 0 0 = 1` and `(f 1 0)^2 = 1`, and the resulting
covariance kernel depends only on `‖θ_a - θ_b‖²`, then `(f K 0)^2 = 1` and
`f K r = f K 0 * exp (-r / (2 Λ²))` for every `K` and `r ≥ 0`. -/
theorem gaussian_envelope_unique_of_continuousOn {N : ℕ} (hN : 2 ≤ N) {Λ : ℝ} (hΛ : Λ ≠ 0)
    {f : ℕ → ℝ → ℝ} (hf_cont : ∀ K : ℕ, ContinuousOn (f K) (Set.Ici 0))
    (hf0 : f 0 0 = 1) (hf1 : f 1 0 ^ 2 = 1)
    (hsum : ∀ θa θb : EuclideanSpace ℝ (Fin N), Summable fun n : Fin N → ℕ ↦
      f (∑ i : Fin N, n i) (‖θa‖ ^ 2) * f (∑ i : Fin N, n i) (‖θb‖ ^ 2) *
        ∏ i : Fin N, ((θa i * θb i / Λ ^ 2) ^ n i / ((n i).factorial : ℝ)))
    (hinv : ∃ g : ℝ → ℝ, ∀ θa θb : EuclideanSpace ℝ (Fin N),
      envelopeKernel N Λ f θa θb = g (‖θa - θb‖ ^ 2)) :
    ∀ (K : ℕ) (r : ℝ), 0 ≤ r →
      (f K 0) ^ 2 = 1 ∧ f K r = f K 0 * Real.exp (-r / (2 * Λ ^ 2)) := by
  obtain ⟨g, hg⟩ := hinv; let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let e0 : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i0 1
  let e1 : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i1 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by simp [e0, e1, PiLp.inner_apply, RCLike.inner_apply, hi01]
  have hnorm_e0 : ∀ {x : ℝ}, 0 ≤ x → ‖√x • e0‖ ^ 2 = x := fun {x} hx ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), he0, mul_one,
      Real.sq_sqrt hx]
  have hsingle : ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → f 0 u * f 0 v = g (u + v) := fun u v hu hv ↦ by
    let θa := √u • e0; let θb := √v • e1
    have hna : ‖θa‖ ^ 2 = u := hnorm_e0 hu
    have hnb : ‖θb‖ ^ 2 = v := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), he1, mul_one,
        Real.sq_sqrt hv]
    have hvan : ∀ n : Fin N → ℕ, n ≠ 0 →
        f (∑ i : Fin N, n i) (‖θa‖ ^ 2) * f (∑ i : Fin N, n i) (‖θb‖ ^ 2) *
          ∏ i : Fin N, ((θa i * θb i / Λ ^ 2) ^ n i / ((n i).factorial : ℝ)) = 0 := by
      intro n hn; obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := Function.ne_iff.mp hn
      have hzero : θa i * θb i = 0 := by
        dsimp [θa, θb, e0, e1]; by_cases h0 : i = i0
        · subst h0; simp [hi01]
        · simp [h0]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzero, zero_pow hi]), mul_zero]
    rw [← (by rw [envelopeKernel_def, tsum_eq_single (0 : Fin N → ℕ) hvan]; simp [hna, hnb] :
        envelopeKernel N Λ f θa θb = f 0 u * f 0 v), hg θa θb,
      show ‖θa - θb‖ ^ 2 = u + v by
        rw [norm_sub_sq_real, hna, hnb, inner_smul_left, inner_smul_right, he01]; ring]
  have hgf0 : ∀ u : ℝ, 0 ≤ u → g u = f 0 u := fun u hu ↦ by
    have h := hsingle u 0 hu le_rfl; rw [add_zero, hf0, mul_one] at h; exact h.symm
  obtain ⟨α, hα⟩ := cauchy_exp_of_continuousOn_nonneg (hf_cont 0) hf0
    fun u v hu hv ↦ by rw [← hgf0 (u + v) (add_nonneg hu hv), hsingle u v hu hv]
  have hpower : ∀ (u v : ℝ), 0 < u → 0 < v → ∀ K : ℕ,
      f K u * f K v = Real.exp (α * (u + v)) * (-2 * α * Λ ^ 2) ^ K := by
    intro u v hu hv K; let R : ℝ := √(u * v); have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos hu hv)
    let c₁ : ℕ → ℝ := fun K ↦ f K u * f K v / ((K.factorial : ℝ) * Λ ^ (2 * K))
    let c₂ : ℕ → ℝ := fun K ↦ Real.exp (α * (u + v)) * (-2 * α) ^ K / (K.factorial : ℝ)
    have hslice : ∀ {t : ℝ}, |t| < R →
        let θa := √u • e0; let θb := (t / √u) • e0 + √(v - t ^ 2 / u) • e1
        ‖θa‖ ^ 2 = u ∧ ‖θb‖ ^ 2 = v ∧ ⟪θa, θb⟫_ℝ = t ∧ 0 ≤ u + v - 2 * t ∧
          (∀ k : ℕ, c₁ k * t ^ k =
            f (∑ i : Fin N, Pi.single (M := fun _ ↦ ℕ) i0 k i) (‖θa‖ ^ 2) *
              f (∑ i : Fin N, Pi.single (M := fun _ ↦ ℕ) i0 k i) (‖θb‖ ^ 2) *
              ∏ i : Fin N, ((θa i * θb i / Λ ^ 2) ^ Pi.single (M := fun _ ↦ ℕ) i0 k i /
                ((Nat.factorial (Pi.single (M := fun _ ↦ ℕ) i0 k i) : ℝ)))) := by
      intro t ht θa θb
      have ht2 : t ^ 2 < u * v := by
        simpa [R, sq_abs, Real.sq_sqrt (mul_pos hu hv).le] using
          sq_lt_sq' (by linarith [abs_nonneg t]) ht
      have hrem : 0 ≤ v - t ^ 2 / u := sub_nonneg.mpr ((div_le_iff₀ hu).mpr (by linarith))
      have hna : ‖θa‖ ^ 2 = u := hnorm_e0 hu.le
      have hnb : ‖θb‖ ^ 2 = v := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he0, he1,
          mul_one, mul_one, sq_abs, sq_abs, div_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hrem,
          inner_smul_left, inner_smul_right, he01]; ring
      have hinner_ab : ⟪θa, θb⟫_ℝ = t := by
        rw [inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
          inner_smul_right, real_inner_self_eq_norm_sq, he0, he01]
        simp only [starRingEnd_apply, star_trivial, one_pow, mul_one, mul_zero, add_zero]
        field_simp [(Real.sqrt_pos.mpr hu).ne']
      have hdiff_nonneg : 0 ≤ u + v - 2 * t := by
        have hsq : 2 * √(u * v) ≤ u + v := by
          have := two_mul_le_add_sq (√u) (√v)
          rw [mul_assoc, ← Real.sqrt_mul hu.le, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le] at this
          linarith
        linarith [ht, le_abs_self t]
      refine ⟨hna, hnb, hinner_ab, hdiff_nonneg, fun k ↦ ?_⟩
      have hprod_single : ∏ i : Fin N, ((θa i * θb i / Λ ^ 2) ^
          Pi.single (M := fun _ ↦ ℕ) i0 k i /
          (Nat.factorial (Pi.single (M := fun _ ↦ ℕ) i0 k i) : ℝ)) =
          (t / Λ ^ 2) ^ k / (k.factorial : ℝ) := by
        rw [Finset.prod_eq_single i0]
        · rw [Pi.single_eq_same, show θa i0 = √u by simp [θa, e0],
            show θb i0 = t / √u by simp [θb, e0, e1, hi01.symm],
            mul_div_cancel₀ _ (Real.sqrt_pos.mpr hu).ne']
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hmem; exact absurd (Finset.mem_univ i0) hmem
      simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, hprod_single, hna, hnb]
      dsimp [c₁]; rw [div_pow, pow_mul]
      field_simp [hΛ, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    have hs₁ : ∀ t : ℝ, |t| < R → Summable fun K ↦ c₁ K * t ^ K := fun t ht ↦ by
      obtain ⟨_, _, _, _, hterm⟩ := hslice ht; simp_rw [hterm]
      exact (hsum _ _).comp_injective (Pi.single_injective (M := fun _ ↦ ℕ) i0)
    have hs₂ : ∀ t : ℝ, |t| < R → Summable fun K ↦ c₂ K * t ^ K := fun t _ ↦ by
      rw [show (fun K : ℕ ↦ c₂ K * t ^ K) =
          fun K ↦ Real.exp (α * (u + v)) * (((-2 * α * t) ^ K) / (K.factorial : ℝ)) from
        funext fun K ↦ by dsimp [c₂]; rw [mul_pow]; ring]
      exact (real_hasSum_exp (-2 * α * t)).summable.mul_left _
    have heq_sum : ∀ t : ℝ, |t| < R → (∑' K : ℕ, c₁ K * t ^ K) = ∑' K : ℕ, c₂ K * t ^ K := by
      intro t ht; obtain ⟨hna, hnb, hinner_ab, hdiff_nonneg, hterm⟩ := hslice ht
      let θa := √u • e0; let θb := (t / √u) • e0 + √(v - t ^ 2 / u) • e1
      have hsupp : Function.support (fun n : Fin N → ℕ ↦
          f (∑ i : Fin N, n i) (‖θa‖ ^ 2) * f (∑ i : Fin N, n i) (‖θb‖ ^ 2) *
            ∏ i : Fin N, ((θa i * θb i / Λ ^ 2) ^ n i / ((n i).factorial : ℝ))) ⊆
          Set.range (Pi.single (M := fun _ ↦ ℕ) i0) := by
        intro n hn_supp; by_contra hn
        have hex : ∃ j : Fin N, j ≠ i0 ∧ n j ≠ 0 := by
          by_contra! hall; refine hn ⟨n i0, funext fun j ↦ ?_⟩
          by_cases hj : j = i0
          · subst hj; simp
          · simp [Pi.single_eq_of_ne hj, hall j hj]
        obtain ⟨j, hj0, hnj⟩ := hex
        exact hn_supp (by dsimp only; rw [Finset.prod_eq_zero (Finset.mem_univ j)
          (by simp [show θa j = 0 by simp [θa, e0, hj0], zero_pow hnj]), mul_zero])
      rw [show (∑' K : ℕ, c₁ K * t ^ K) = envelopeKernel N Λ f θa θb from by
          simp_rw [hterm]; exact (Pi.single_injective (M := fun _ ↦ ℕ) i0).tsum_eq hsupp,
        show (∑' K : ℕ, c₂ K * t ^ K) = g (‖θa - θb‖ ^ 2) from by
          rw [show (fun K : ℕ ↦ c₂ K * t ^ K) =
              fun K ↦ Real.exp (α * (u + v)) * (((-2 * α * t) ^ K) / (K.factorial : ℝ)) from
            funext fun K ↦ by dsimp [c₂]; rw [mul_pow]; ring,
            tsum_mul_left, (real_hasSum_exp (-2 * α * t)).tsum_eq, ← Real.exp_add,
            norm_sub_sq_real, hna, hnb, hinner_ab,
            show u - 2 * t + v = u + v - 2 * t by ring, hgf0 _ hdiff_nonneg, hα _ hdiff_nonneg]
          congr 1; ring, hg θa θb]
    have hcK := congrFun (tsum_ofScalars_eq_imp_coeff_eq hR hs₁ hs₂ heq_sum) K
    dsimp [c₁, c₂] at hcK
    have hKf : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
    rw [div_eq_div_iff (mul_ne_zero hKf (pow_ne_zero (2 * K) hΛ)) hKf] at hcK
    have hmul : f K u * f K v * (K.factorial : ℝ) =
        Real.exp (α * (u + v)) * (-2 * α) ^ K * Λ ^ (2 * K) * (K.factorial : ℝ) := by linarith [hcK]
    calc f K u * f K v = Real.exp (α * (u + v)) * (-2 * α) ^ K * Λ ^ (2 * K) :=
          mul_right_cancel₀ hKf hmul
      _ = Real.exp (α * (u + v)) * (-2 * α * Λ ^ 2) ^ K := by
          rw [pow_mul Λ 2 K, mul_assoc (Real.exp _), ← mul_pow]
  let seq : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)⁻¹
  have hlim (K : ℕ) : Tendsto (fun m ↦ f K (seq m)) atTop (𝓝 (f K 0)) :=
    (hf_cont K 0 (Set.mem_Ici.mpr le_rfl)).tendsto.comp tendsto_inv_add_one_Ici
  have hzero_sq : ∀ K : ℕ, f K 0 ^ 2 = (-2 * α * Λ ^ 2) ^ K := fun K ↦ by
    have hs := tendsto_inv_add_one_Ici.mono_right nhdsWithin_le_nhds
    simpa [sq] using tendsto_nhds_unique ((((hlim K).mul (hlim K)).congr fun _ ↦ rfl).congr
      fun m ↦ hpower (seq m) (seq m) (by dsimp [seq]; positivity)
        (by dsimp [seq]; positivity) K)
      (((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (hs.add hs))).mul
        tendsto_const_nhds)
  have h1_val := hzero_sq 1; rw [hf1, pow_one] at h1_val
  have hα_val : α = -(2 * Λ ^ 2)⁻¹ := by field_simp [hΛ]; linarith [h1_val]
  intro K r hr; have hsq0 : f K 0 ^ 2 = 1 := by rw [hzero_sq K, ← h1_val, one_pow]
  refine ⟨hsq0, ?_⟩; rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · have heq_r0 := tendsto_nhds_unique (((tendsto_const_nhds.mul (hlim K)).congr fun _ ↦ rfl).congr
      fun m ↦ hpower r (seq m) hrpos (by dsimp [seq]; positivity) K)
      (((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul
        (tendsto_const_nhds.add (tendsto_inv_add_one_Ici.mono_right nhdsWithin_le_nhds)))).mul
          tendsto_const_nhds)
    rw [← h1_val, one_pow, mul_one, add_zero, hα_val] at heq_r0
    have hmul0 := congrArg (· * f K 0) heq_r0; rw [mul_assoc, ← sq, hsq0, mul_one] at hmul0
    rw [hmul0, mul_comm, div_eq_mul_inv]; congr 2; ring

/-- Normalized Gaussian envelope uniqueness (`δf_K(0) = 0`, i.e. `f_K(0) = 1`):
`f_K(r) = exp (-r / (2 Λ²))` for all `K` and `r ≥ 0`. -/
theorem gaussian_envelope_unique {N : ℕ} (hN : 2 ≤ N) {Λ : ℝ} (hΛ : Λ ≠ 0)
    {f : ℕ → ℝ → ℝ} (hf_cont : ∀ K : ℕ, ContinuousOn (f K) (Set.Ici 0))
    (hf_one : ∀ K : ℕ, f K 0 = 1)
    (hsum : ∀ θa θb : EuclideanSpace ℝ (Fin N), Summable fun n : Fin N → ℕ ↦
      f (∑ i : Fin N, n i) (‖θa‖ ^ 2) * f (∑ i : Fin N, n i) (‖θb‖ ^ 2) *
        ∏ i : Fin N, ((θa i * θb i / Λ ^ 2) ^ n i / ((n i).factorial : ℝ)))
    (hinv : ∃ g : ℝ → ℝ, ∀ θa θb : EuclideanSpace ℝ (Fin N),
      envelopeKernel N Λ f θa θb = g (‖θa - θb‖ ^ 2)) :
    ∀ (K : ℕ) (r : ℝ), 0 ≤ r → f K r = Real.exp (-r / (2 * Λ ^ 2)) := fun K r hr ↦ by
  simpa [hf_one K] using (gaussian_envelope_unique_of_continuousOn hN hΛ hf_cont (hf_one 0)
    (by simp [hf_one 1]) hsum hinv K r hr).2

end EnvelopeUniqueness

end Papers.arxiv_2610_29685
