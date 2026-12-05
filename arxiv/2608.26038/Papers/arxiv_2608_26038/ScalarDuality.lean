module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Feng, Dong Yao, "Rotated semicircle
   laws for permanental roots of Gaussian random matrices", arXiv:2608.26038,
   https://arxiv.org/abs/2608.26038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26038.PermanentAlgebra

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Scalar Duality Reductions for GUE and Beta–Gaussian Normalizing Constants

Formalizes the scalar Beta–Gaussian normalizing constants `Z_{α, N}` (`\label{lem:Z-alpha}`,
`\label{eq:Z-alpha-base}`, `\label{eq:Z-alpha-N-value}`), radial/spherical and orthogonal/sum-diff
integration helpers, and the GUE `2 × 2` Hermitian Gaussian integral reduction to `gammaPairLaw 2 N`
from Section 2 of `PermanentalRoots.tex` (`arXiv:2608.26038`)
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.26038».integrable_even_rpow_mul_exp_neg_mul_sq`,
  `Papers.«arxiv-2608.26038».integrable_exp_neg_mul_sq`,
  `Papers.«arxiv-2608.26038».integrable_exp_neg_mul_sum3_sq`: Gaussian integrability lemmas on
  `ℝ` and `ℝ × ℝ × ℝ`.
* `Papers.«arxiv-2608.26038».ZAlpha_eq`, `Papers.«arxiv-2608.26038».ZAlpha_two`,
  `Papers.«arxiv-2608.26038».ZAlpha_four`: closed-form evaluation of `Z_{α, N}`.
* `Papers.«arxiv-2608.26038».ZAlphaBase_eq`,
  `Papers.«arxiv-2608.26038».ZAlpha_eq_mul_ZAlphaBase`: base constant `Z_α^∘` and scaling.
* `Papers.«arxiv-2608.26038».isProbabilityMeasure_gammaPairLaw`: `gammaPairLaw α N` is a probability
  measure for `-1 < α` and `0 < N`.
* `Papers.«arxiv-2608.26038».integral_herm2Measure_per_diag_ix`: `2 × 2` auxiliary Hermitian
  Gaussian integral reduction to `gammaPairLaw 2 N`.

## Source correspondence

Corresponds to `PermanentalRoots.tex` (`arXiv:2608.26038`):
* Section 2 (`\label{lem:Z-alpha}`, lines 434–486): `ZAlpha_eq`, `ZAlpha_two`, `ZAlpha_four`.
* Section 2 (`\label{prop:scalar-permanent-duality}`, lines 488–584):
  `integral_herm2Measure_per_diag_ix`.
* Section 3 (`\label{eq:Z-alpha-base}`, `\label{eq:Z-alpha-N-value}`, lines 630–645):
  `ZAlphaBase_eq`, `ZAlpha_eq_mul_ZAlphaBase`.

-/

public section

noncomputable section

open Complex Matrix MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2608_26038

/-! ### 1D Gaussian–Gamma integrals and linear/radial changes of variables -/

/-- Moment-Gaussian integral `∫_ℝ |r|^α exp(-b r²) dr = b^{-(α+1)/2} Γ((α+1)/2)`. -/
theorem integral_even_rpow_mul_exp_neg_mul_sq {α b : ℝ} (hα : -1 < α) (hb : 0 < b) :
    ∫ r : ℝ, |r| ^ α * Real.exp (-b * r ^ 2) =
      b ^ (-(α + 1) / 2) * Real.Gamma ((α + 1) / 2) := by
  have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := α) (b := b) (by norm_num) hα hb
  have hIoi :
      ∫ r in Ioi (0 : ℝ), r ^ α * Real.exp (-b * r ^ 2) =
        b ^ (-(α + 1) / 2) * (1 / 2) * Real.Gamma ((α + 1) / 2) := by
    rw [← h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [Real.rpow_two]
  have hcomp := integral_comp_abs (f := fun r : ℝ ↦ r ^ α * Real.exp (-b * r ^ 2))
  have hcongr : (fun x : ℝ ↦ |x| ^ α * Real.exp (-b * x ^ 2)) =
      fun x : ℝ ↦ |x| ^ α * Real.exp (-b * |x| ^ 2) := by ext x; rw [sq_abs]
  rw [hcongr, hcomp, hIoi]; ring

/-- Integrability of `r ↦ |r|^α exp(-b r²)` on `ℝ` for `-1 < α` and `0 < b`. -/
theorem integrable_even_rpow_mul_exp_neg_mul_sq {α b : ℝ} (hα : -1 < α) (hb : 0 < b) :
    Integrable (fun r : ℝ ↦ |r| ^ α * Real.exp (-b * r ^ 2)) volume := by
  have hne : (∫ r : ℝ, |r| ^ α * Real.exp (-b * r ^ 2)) ≠ 0 := by
    rw [integral_even_rpow_mul_exp_neg_mul_sq hα hb]
    exact (mul_pos (Real.rpow_pos_of_pos hb _) (Real.Gamma_pos_of_pos (by linarith))).ne'
  by_contra hnot; rw [integral_undef hnot] at hne; exact hne rfl

/-- Integrability of `r ↦ exp(-b r²)` on `ℝ` for `0 < b`. -/
theorem integrable_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun r : ℝ ↦ Real.exp (-b * r ^ 2)) volume := by
  simpa using integrable_even_rpow_mul_exp_neg_mul_sq (by norm_num : (-1 : ℝ) < 0) hb

/-- Pointwise quadratic domination `‖(x - i a)(x - i b)‖ ≤ x² + (a² + b²) / 2`. -/
theorem norm_sub_I_mul_prod_le (x a b : ℝ) :
    ‖((x : ℂ) - Complex.I * a) * ((x : ℂ) - Complex.I * b)‖ ≤
      x ^ 2 + (a ^ 2 + b ^ 2) / 2 := by
  have hn1 : ‖(x : ℂ) - Complex.I * a‖ ^ 2 = x ^ 2 + a ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hn2 : ‖(x : ℂ) - Complex.I * b‖ ^ 2 = x ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h2 := two_mul_le_add_sq ‖(x : ℂ) - Complex.I * a‖ ‖(x : ℂ) - Complex.I * b‖
  rw [Complex.norm_mul]; linarith

/-- Exponential absorption bound for polynomial growth `(A + t)^N exp(-N c t)`. -/
theorem pow_add_mul_exp_neg_le {N : ℕ} (A t c : ℝ) (hA : 0 ≤ A) (ht : 0 ≤ t) (hc : 0 < c) :
    (A + t) ^ N * Real.exp (-(N : ℝ) * c * t) ≤
      ((A + 1) * (c⁻¹ * Real.exp c)) ^ N * Real.exp (-((N : ℝ) * c / 2) * t) := by
  have h1 : A + t ≤ (A + 1) * (1 + t) := by nlinarith
  have h2 : 1 + t ≤ (c⁻¹ * Real.exp c) * Real.exp ((c / 2) * t) := by
    have hle : (c / 2) * (1 + t) ≤ Real.exp ((c / 2) * (1 + t) - 1) := by
      have := Real.add_one_le_exp ((c / 2) * (1 + t) - 1)
      linarith
    have hexp1 : 2 * Real.exp (-1) ≤ 1 := by
      have h_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg]
      calc 2 * (Real.exp 1)⁻¹ ≤ Real.exp 1 * (Real.exp 1)⁻¹ :=
            mul_le_mul_of_nonneg_right h_e (inv_nonneg.mpr (Real.exp_nonneg _))
        _ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero _)
    have hexpc : Real.exp (c / 2) ≤ Real.exp c := Real.exp_le_exp.mpr (by linarith)
    have hmul :
        1 + t ≤ (2 * c⁻¹) * (Real.exp (-1) * Real.exp (c / 2) * Real.exp ((c / 2) * t)) := by
      have hle' := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * c⁻¹)
      have hlhs : 2 * c⁻¹ * ((c / 2) * (1 + t)) = 1 + t := by field_simp
      have hrhs : Real.exp ((c / 2) * (1 + t) - 1) =
          Real.exp (-1) * Real.exp (c / 2) * Real.exp ((c / 2) * t) := by
        rw [show (c / 2) * (1 + t) - 1 = (-1 + c / 2) + (c / 2) * t by ring,
          Real.exp_add, Real.exp_add]
      rwa [hlhs, hrhs] at hle'
    calc 1 + t
        ≤ (2 * c⁻¹) * (Real.exp (-1) * Real.exp (c / 2) * Real.exp ((c / 2) * t)) := hmul
      _ = c⁻¹ * (2 * Real.exp (-1)) * Real.exp (c / 2) * Real.exp ((c / 2) * t) := by ring
      _ ≤ c⁻¹ * 1 * Real.exp c * Real.exp ((c / 2) * t) := by gcongr
      _ = (c⁻¹ * Real.exp c) * Real.exp ((c / 2) * t) := by ring
  have h3 : (A + t) ^ N ≤
      ((A + 1) * (c⁻¹ * Real.exp c)) ^ N * Real.exp (((N : ℝ) * c / 2) * t) := by
    calc (A + t) ^ N ≤ ((A + 1) * ((c⁻¹ * Real.exp c) * Real.exp ((c / 2) * t))) ^ N :=
          pow_le_pow_left₀ (by positivity)
            (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) N
      _ = ((A + 1) * (c⁻¹ * Real.exp c)) ^ N * Real.exp (((N : ℝ) * c / 2) * t) := by
          rw [← mul_assoc (A + 1), mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
  calc (A + t) ^ N * Real.exp (-(N : ℝ) * c * t)
      ≤ (((A + 1) * (c⁻¹ * Real.exp c)) ^ N * Real.exp (((N : ℝ) * c / 2) * t)) *
          Real.exp (-(N : ℝ) * c * t) := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
    _ = ((A + 1) * (c⁻¹ * Real.exp c)) ^ N * Real.exp (-((N : ℝ) * c / 2) * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private def sumDiffHomeomorphAdd : (ℝ × ℝ) ≃ₜ+ (ℝ × ℝ) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun y := ((y.1 + y.2) / 2, (y.1 - y.2) / 2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv y := by ext <;> dsimp <;> ring
  map_add' p q := by ext <;> dsimp <;> ring
  continuous_toFun := (continuous_fst.add continuous_snd).prodMk (continuous_fst.sub continuous_snd)
  continuous_invFun :=
    ((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_fst.sub continuous_snd).div_const 2)

private def orth2HomeomorphAdd : (ℝ × ℝ) ≃ₜ+ (ℝ × ℝ) where
  toFun p := ((p.1 + p.2) / Real.sqrt 2, (p.1 - p.2) / Real.sqrt 2)
  invFun y := ((y.1 + y.2) / Real.sqrt 2, (y.1 - y.2) / Real.sqrt 2)
  left_inv p := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ext <;> dsimp <;> field_simp
    · calc p.1 + p.2 + (p.1 - p.2) = 2 * p.1 := by ring
        _ = p.1 * Real.sqrt 2 ^ 2 := by rw [hsq]; ring
    · calc p.1 + p.2 - (p.1 - p.2) = 2 * p.2 := by ring
        _ = p.2 * Real.sqrt 2 ^ 2 := by rw [hsq]; ring
  right_inv y := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ext <;> dsimp <;> field_simp
    · calc y.1 + y.2 + (y.1 - y.2) = 2 * y.1 := by ring
        _ = y.1 * Real.sqrt 2 ^ 2 := by rw [hsq]; ring
    · calc y.1 + y.2 - (y.1 - y.2) = 2 * y.2 := by ring
        _ = y.2 * Real.sqrt 2 ^ 2 := by rw [hsq]; ring
  map_add' p q := by ext <;> dsimp <;> ring
  continuous_toFun :=
    ((continuous_fst.add continuous_snd).div_const _).prodMk
      ((continuous_fst.sub continuous_snd).div_const _)
  continuous_invFun :=
    ((continuous_fst.add continuous_snd).div_const _).prodMk
      ((continuous_fst.sub continuous_snd).div_const _)

private lemma volume_map_homeomorphAdd (e : (ℝ × ℝ) ≃ₜ+ (ℝ × ℝ)) (c₀ : ℝ≥0)
    (hc0 : (∫ p : ℝ × ℝ, Real.exp (-((e p).1 ^ 2 + (e p).2 ^ 2))) = (c₀ : ℝ) * Real.pi) :
    (volume : Measure (ℝ × ℝ)).map e = c₀ • (volume : Measure (ℝ × ℝ)) := by
  have : Measure.IsAddHaarMeasure ((volume : Measure (ℝ × ℝ)).map e) :=
    Measure.isAddHaarMeasure_map volume e.toAddMonoidHom e.continuous e.surjective
      e.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  have hc := Measure.isAddLeftInvariant_eq_smul
    ((volume : Measure (ℝ × ℝ)).map e) (volume : Measure (ℝ × ℝ))
  have hcont_g : Continuous (fun y : ℝ × ℝ ↦ Real.exp (-(y.1 ^ 2 + y.2 ^ 2))) :=
    Real.continuous_exp.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)).neg
  have heval := congrArg (fun μ : Measure (ℝ × ℝ) ↦
    ∫ y : ℝ × ℝ, Real.exp (-(y.1 ^ 2 + y.2 ^ 2)) ∂μ) hc
  rw [integral_map (map_continuous e).aemeasurable hcont_g.aestronglyMeasurable, hc0,
    integral_smul_nnreal_measure] at heval
  have hpi : (∫ y : ℝ × ℝ, Real.exp (-(y.1 ^ 2 + y.2 ^ 2))) = Real.pi := by
    have hsimp : (fun y : ℝ × ℝ ↦ Real.exp (-(y.1 ^ 2 + y.2 ^ 2))) =
        fun y : ℝ × ℝ ↦ Real.exp (-1 * y.1 ^ 2) * Real.exp (-1 * y.2 ^ 2) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    rw [hsimp, Measure.volume_eq_prod,
      integral_prod_mul (fun x : ℝ ↦ Real.exp (-1 * x ^ 2)) (fun y : ℝ ↦ Real.exp (-1 * y ^ 2)),
      integral_gaussian (1 : ℝ), div_one, Real.mul_self_sqrt Real.pi_pos.le]
  rw [hpi, NNReal.smul_def, smul_eq_mul] at heval
  have hcc : Measure.addHaarScalarFactor ((volume : Measure (ℝ × ℝ)).map e) volume = c₀ :=
    Subtype.ext (mul_right_cancel₀ Real.pi_ne_zero heval.symm)
  rwa [hcc] at hc

private lemma volume_map_sumDiff :
    (volume : Measure (ℝ × ℝ)).map sumDiffHomeomorphAdd =
      ((1 / 2 : ℝ≥0) • (volume : Measure (ℝ × ℝ))) := by
  refine volume_map_homeomorphAdd sumDiffHomeomorphAdd (1 / 2) ?_
  have hsimp : (fun p : ℝ × ℝ ↦
      Real.exp (-((sumDiffHomeomorphAdd p).1 ^ 2 + (sumDiffHomeomorphAdd p).2 ^ 2))) =
      fun p : ℝ × ℝ ↦ Real.exp (-2 * p.1 ^ 2) * Real.exp (-2 * p.2 ^ 2) := by
    ext p; rw [← Real.exp_add]; congr 1; dsimp [sumDiffHomeomorphAdd]; ring
  rw [hsimp, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (-2 * x ^ 2)) (fun y : ℝ ↦ Real.exp (-2 * y ^ 2)),
    integral_gaussian (2 : ℝ), Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  push_cast; ring

private lemma volume_map_orth2 :
    (volume : Measure (ℝ × ℝ)).map orth2HomeomorphAdd = (volume : Measure (ℝ × ℝ)) := by
  have h := volume_map_homeomorphAdd orth2HomeomorphAdd 1 ?_
  · simpa using h
  · have hnorm : ∀ p : ℝ × ℝ,
        (orth2HomeomorphAdd p).1 ^ 2 + (orth2HomeomorphAdd p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      intro p
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      dsimp [orth2HomeomorphAdd]
      calc ((p.1 + p.2) / Real.sqrt 2) ^ 2 + ((p.1 - p.2) / Real.sqrt 2) ^ 2
          = 2 * (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt 2 ^ 2 := by ring
        _ = p.1 ^ 2 + p.2 ^ 2 := by rw [hsq]; ring
    simp_rw [hnorm]
    have hsimp : (fun y : ℝ × ℝ ↦ Real.exp (-(y.1 ^ 2 + y.2 ^ 2))) =
        fun y : ℝ × ℝ ↦ Real.exp (-1 * y.1 ^ 2) * Real.exp (-1 * y.2 ^ 2) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    rw [hsimp, Measure.volume_eq_prod,
      integral_prod_mul (fun x : ℝ ↦ Real.exp (-1 * x ^ 2)) (fun y : ℝ ↦ Real.exp (-1 * y ^ 2)),
      integral_gaussian (1 : ℝ), div_one, Real.mul_self_sqrt Real.pi_pos.le]; simp

/-- Linear change of variables `(y₁, y₂) = (p₁ + p₂, p₁ - p₂)` on `ℝ × ℝ`. -/
theorem integral_prod_sum_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) :
    ∫ y : ℝ × ℝ, f y = (2 : ℝ) • ∫ p : ℝ × ℝ, f (p.1 + p.2, p.1 - p.2) := by
  have h1 := integral_map_equiv (μ := (volume : Measure (ℝ × ℝ)))
    sumDiffHomeomorphAdd.toHomeomorph.toMeasurableEquiv f
  change ∫ y : ℝ × ℝ, f y ∂((volume : Measure (ℝ × ℝ)).map sumDiffHomeomorphAdd) = _ at h1
  rw [volume_map_sumDiff, integral_smul_nnreal_measure] at h1
  have h2 := congrArg (fun v : E ↦ (2 : ℝ) • v) h1
  rw [NNReal.smul_def, smul_smul] at h2; norm_num at h2; exact h2

/-- Orthogonal 45-degree change of variables `((u₁ + u₂)/√2, (u₁ - u₂)/√2)` on `ℝ × ℝ`. -/
theorem integral_prod_orth2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) :
    ∫ b : ℝ × ℝ, f b =
      ∫ u : ℝ × ℝ, f ((u.1 + u.2) / Real.sqrt 2, (u.1 - u.2) / Real.sqrt 2) := by
  have h1 := integral_map_equiv (μ := (volume : Measure (ℝ × ℝ)))
    orth2HomeomorphAdd.toHomeomorph.toMeasurableEquiv f
  change ∫ y : ℝ × ℝ, f y ∂((volume : Measure (ℝ × ℝ)).map orth2HomeomorphAdd) = _ at h1
  rw [volume_map_orth2] at h1; exact h1

/-! ### Beta–Gaussian normalizing constants `Z_{α, N}` and `Z_α^∘` -/

/-- Closed-form evaluation of `Z_{α, N}` (`\label{lem:Z-alpha}`). -/
theorem ZAlpha_eq {α : ℝ} (hα : -1 < α) {N : ℕ} (hN : 0 < N) :
    ZAlpha α N =
      2 ^ (α + 1) * Real.sqrt Real.pi * Real.Gamma ((α + 1) / 2) *
        (N : ℝ) ^ (-(α + 2) / 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [ZAlpha_def, integral_prod_sum_diff]
  have hsimp :
      (fun p : ℝ × ℝ ↦ gammaKernelWeight α N (p.1 + p.2, p.1 - p.2)) =
        fun p : ℝ × ℝ ↦
          (2 ^ α * Real.exp (-(N : ℝ) * p.1 ^ 2)) *
            (|p.2| ^ α * Real.exp (-(N : ℝ) * p.2 ^ 2)) := by
    ext p; rw [gammaKernelWeight_apply]
    have hsub : |(p.1 + p.2) - (p.1 - p.2)| = 2 * |p.2| := by
      have : (p.1 + p.2) - (p.1 - p.2) = 2 * p.2 := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hquad : -((N : ℝ) / 2) * ((p.1 + p.2) ^ 2 + (p.1 - p.2) ^ 2) =
        -(N : ℝ) * p.1 ^ 2 + -(N : ℝ) * p.2 ^ 2 := by ring
    rw [hsub, Real.mul_rpow (by norm_num) (abs_nonneg _), hquad, Real.exp_add]; ring
  rw [hsimp, smul_eq_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ ↦ 2 ^ α * Real.exp (-(N : ℝ) * x ^ 2))
      (fun y : ℝ ↦ |y| ^ α * Real.exp (-(N : ℝ) * y ^ 2)),
    integral_const_mul, integral_gaussian (N : ℝ),
    integral_even_rpow_mul_exp_neg_mul_sq hα hNpos]
  have hsqrt : Real.sqrt (Real.pi / (N : ℝ)) =
      Real.sqrt Real.pi * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv, Real.sqrt_eq_rpow (N : ℝ),
      ← Real.rpow_neg hNpos.le]
    congr 2; ring
  have hpow2 : (2 : ℝ) * (2 : ℝ) ^ α = (2 : ℝ) ^ (α + 1) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
  have hpowN :
      (N : ℝ) ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ (-(α + 1) / 2) = (N : ℝ) ^ (-(α + 2) / 2) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  rw [hsqrt]; calc 2 * (2 ^ α * (Real.sqrt Real.pi * (N : ℝ) ^ (-(1 : ℝ) / 2)) *
        ((N : ℝ) ^ (-(α + 1) / 2) * Real.Gamma ((α + 1) / 2)))
      = (2 * 2 ^ α) * Real.sqrt Real.pi * Real.Gamma ((α + 1) / 2) *
          ((N : ℝ) ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ (-(α + 1) / 2)) := by ring
    _ = 2 ^ (α + 1) * Real.sqrt Real.pi * Real.Gamma ((α + 1) / 2) *
          (N : ℝ) ^ (-(α + 2) / 2) := by rw [hpow2, hpowN]

/-- `Z_{α, N}` is strictly positive for `-1 < α` and `0 < N`. -/
theorem ZAlpha_pos {α : ℝ} (hα : -1 < α) {N : ℕ} (hN : 0 < N) : 0 < ZAlpha α N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [ZAlpha_eq hα hN]
  exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.sqrt_pos.mpr Real.pi_pos)) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.rpow_pos_of_pos hNpos _)

/-- Special case `Z_{2, N} = 4π / N^2` (`\label{lem:Z-alpha}`). -/
theorem ZAlpha_two {N : ℕ} (hN : 0 < N) : ZAlpha 2 N = 4 * Real.pi / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [ZAlpha_eq (by norm_num : (-1 : ℝ) < 2) hN]
  have hgamma : Real.Gamma ((2 + 1) / 2) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (2 + 1 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hpow2 : (2 : ℝ) ^ ((2 : ℝ) + 1) = 8 := by
    rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hpowN : (N : ℝ) ^ (-((2 : ℝ) + 2) / 2) = ((N : ℝ) ^ 2)⁻¹ := by
    rw [show -((2 : ℝ) + 2) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNpos.le,
      Real.rpow_natCast]
  rw [hgamma, hpow2, hpowN, div_eq_mul_inv]
  calc 8 * Real.sqrt Real.pi * (1 / 2 * Real.sqrt Real.pi) * ((N : ℝ) ^ 2)⁻¹
      = 4 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * ((N : ℝ) ^ 2)⁻¹ := by ring
    _ = 4 * Real.pi * ((N : ℝ) ^ 2)⁻¹ := by rw [Real.mul_self_sqrt Real.pi_pos.le]

/-- Special case `Z_{4, N} = 24π / N^3` (`\label{lem:Z-alpha}`). -/
theorem ZAlpha_four {N : ℕ} (hN : 0 < N) : ZAlpha 4 N = 24 * Real.pi / (N : ℝ) ^ 3 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [ZAlpha_eq (by norm_num : (-1 : ℝ) < 4) hN]
  have hgamma : Real.Gamma ((4 + 1) / 2) = 3 / 4 * Real.sqrt Real.pi := by
    rw [show (4 + 1 : ℝ) / 2 = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hpow2 : (2 : ℝ) ^ ((4 : ℝ) + 1) = 32 := by
    rw [show (4 : ℝ) + 1 = (5 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hpowN : (N : ℝ) ^ (-((4 : ℝ) + 2) / 2) = ((N : ℝ) ^ 3)⁻¹ := by
    rw [show -((4 : ℝ) + 2) / 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNpos.le,
      Real.rpow_natCast]
  rw [hgamma, hpow2, hpowN, div_eq_mul_inv]
  calc 32 * Real.sqrt Real.pi * (3 / 4 * Real.sqrt Real.pi) * ((N : ℝ) ^ 3)⁻¹
      = 24 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * ((N : ℝ) ^ 3)⁻¹ := by ring
    _ = 24 * Real.pi * ((N : ℝ) ^ 3)⁻¹ := by rw [Real.mul_self_sqrt Real.pi_pos.le]

/-- Closed-form evaluation of `Z_α^∘ = Z_{α, 2}` (`\label{eq:Z-alpha-base}`). -/
theorem ZAlphaBase_eq {α : ℝ} (hα : -1 < α) :
    ZAlphaBase α = 2 ^ (α / 2) * Real.sqrt Real.pi * Real.Gamma ((α + 1) / 2) := by
  rw [ZAlphaBase_def, ZAlpha_eq hα (by norm_num : 0 < 2)]
  have hpow : (2 : ℝ) ^ (α + 1) * ((2 : ℕ) : ℝ) ^ (-(α + 2) / 2) = (2 : ℝ) ^ (α / 2) := by
    norm_num; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  calc 2 ^ (α + 1) * Real.sqrt Real.pi * Real.Gamma ((α + 1) / 2) * ((2 : ℕ) : ℝ) ^ (-(α + 2) / 2)
      = (2 ^ (α + 1) * ((2 : ℕ) : ℝ) ^ (-(α + 2) / 2)) *
          Real.sqrt Real.pi * Real.Gamma ((α + 1) / 2) := by ring
    _ = 2 ^ (α / 2) * Real.sqrt Real.pi * Real.Gamma ((α + 1) / 2) := by rw [hpow]

/-- `Z_α^∘` is strictly positive for `-1 < α`. -/
theorem ZAlphaBase_pos {α : ℝ} (hα : -1 < α) : 0 < ZAlphaBase α := by
  rw [ZAlphaBase_def]; exact ZAlpha_pos hα (by norm_num)

/-- Scaling relation `Z_{α, N} = (2 / N)^{1 + α / 2} Z_α^∘` (`\label{eq:Z-alpha-N-value}`). -/
theorem ZAlpha_eq_mul_ZAlphaBase {α : ℝ} (hα : -1 < α) {N : ℕ} (hN : 0 < N) :
    ZAlpha α N = (2 / (N : ℝ)) ^ (1 + α / 2) * ZAlphaBase α := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [ZAlpha_eq hα hN, ZAlphaBase_eq hα, Real.div_rpow (by norm_num) hNpos.le]
  have hpow2 : (2 : ℝ) ^ (1 + α / 2) * (2 : ℝ) ^ (α / 2) = (2 : ℝ) ^ (α + 1) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hpowN : ((N : ℝ) ^ (1 + α / 2))⁻¹ = (N : ℝ) ^ (-(α + 2) / 2) := by
    rw [← Real.rpow_neg hNpos.le]; congr 1; ring
  rw [div_eq_mul_inv, ← hpow2, ← hpowN]; ring

/-- `gammaPairLaw α N` is a probability measure for `-1 < α` and `0 < N`. -/
theorem isProbabilityMeasure_gammaPairLaw {α : ℝ} (hα : -1 < α) {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (gammaPairLaw α N) := by
  refine ⟨?_⟩
  rw [gammaPairLaw_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hZpos : 0 < ZAlpha α N := ZAlpha_pos hα hN
  have hnonneg : ∀ y : ℝ × ℝ, 0 ≤ (ZAlpha α N)⁻¹ * gammaKernelWeight α N y := fun y ↦ by
    rw [gammaKernelWeight_apply]; positivity
  have hint : Integrable (fun y : ℝ × ℝ ↦ (ZAlpha α N)⁻¹ * gammaKernelWeight α N y) volume := by
    have hne : (∫ y : ℝ × ℝ, (ZAlpha α N)⁻¹ * gammaKernelWeight α N y) ≠ 0 := by
      rw [integral_const_mul, ← ZAlpha_def, inv_mul_cancel₀ hZpos.ne']; exact one_ne_zero
    by_contra hnot; rw [integral_undef hnot] at hne; exact hne rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg),
    integral_const_mul, ← ZAlpha_def, inv_mul_cancel₀ hZpos.ne', ENNReal.ofReal_one]

/-! ### Spherical and half-plane reduction for `2 × 2` auxiliary measures -/

private lemma lintegral_Ioi_mul_le_prod {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (r ^ 2)) ≤
      ∫⁻ p : ℝ × ℝ, g (p.1 ^ 2 + p.2 ^ 2) := by
  have h1 := lintegral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ g (p.1 ^ 2 + p.2 ^ 2))
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hfun : ∀ p : ℝ × ℝ,
      ENNReal.ofReal p.1 • g ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) =
        ENNReal.ofReal p.1 * g (p.1 ^ 2) := fun p ↦ by
    simp only [polarCoord_symm_apply, smul_eq_mul]
    rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
        p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one]
  have hm : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g (p.1 ^ 2)) :=
    (Measurable.ennreal_ofReal continuous_fst.measurable).mul
      (hg.comp (continuous_fst.pow 2).measurable)
  rw [htarget, setLIntegral_congr_fun (isOpen_Ioi.prod isOpen_Ioo).measurableSet (fun p _ ↦ hfun p),
    Measure.volume_eq_prod, setLIntegral_prod _ hm.aemeasurable] at h1
  have hinner : ∀ r : ℝ,
      (∫⁻ _ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * g (r ^ 2)) =
        ENNReal.ofReal r * g (r ^ 2) * ENNReal.ofReal (2 * Real.pi) := fun r ↦ by
    rw [setLIntegral_const, Real.volume_Ioo]; congr 2; ring
  simp_rw [hinner] at h1
  have hle1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * Real.pi) :=
    ENNReal.one_le_ofReal.mpr (by linarith [Real.two_le_pi])
  calc (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (r ^ 2))
      = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (r ^ 2) * 1 := by simp
    _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (r ^ 2) * ENNReal.ofReal (2 * Real.pi) :=
        setLIntegral_mono' measurableSet_Ioi fun r _ ↦ by gcongr
    _ = ∫⁻ p : ℝ × ℝ, g (p.1 ^ 2 + p.2 ^ 2) := h1

private lemma integral_prod_radial_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf_cont : Continuous f)
    (hf : Integrable (fun p : ℝ × ℝ ↦ f (p.1 ^ 2 + p.2 ^ 2)) volume) :
    (∫ p : ℝ × ℝ, f (p.1 ^ 2 + p.2 ^ 2)) =
      (2 * Real.pi) • ∫ r in Ioi (0 : ℝ), r • f (r ^ 2) := by
  rw [← integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hfun : ∀ p : ℝ × ℝ, p.1 • f ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) =
      p.1 • f (p.1 ^ 2) := fun p ↦ by
    simp only [polarCoord_symm_apply]
    rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
        p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one]
  have hint_pol : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f (p.1 ^ 2))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    refine ⟨(continuous_fst.smul (hf_cont.comp (continuous_fst.pow 2))).aestronglyMeasurable, ?_⟩
    have hm : Measurable (fun p : ℝ × ℝ ↦ ‖p.1 • f (p.1 ^ 2)‖ₑ) :=
      (Continuous.eNorm (continuous_fst.smul (hf_cont.comp (continuous_fst.pow 2)))).measurable
    rw [hasFiniteIntegral_iff_eNorm, setLIntegral_prod _ hm.aemeasurable]
    have hfin : (∫⁻ p : ℝ × ℝ, ‖f (p.1 ^ 2 + p.2 ^ 2)‖ₑ) < ∞ :=
      hasFiniteIntegral_iff_eNorm.mp hf.hasFiniteIntegral
    have hinner : ∀ r : ℝ, r ∈ Ioi (0 : ℝ) →
        (∫⁻ _ in Ioo (-Real.pi) Real.pi, ‖r • f (r ^ 2)‖ₑ) =
          ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal r * ‖f (r ^ 2)‖ₑ) := fun r hr ↦ by
      rw [setLIntegral_const, Real.volume_Ioo, eNorm_smul, Real.eNorm_of_nonneg hr.le, mul_comm]
      congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt
      (lintegral_Ioi_mul_le_prod (Continuous.eNorm hf_cont).measurable) hfin)
  rw [htarget, setIntegral_congr_fun (isOpen_Ioi.prod isOpen_Ioo).measurableSet (fun p _ ↦ hfun p),
    Measure.volume_eq_prod, setIntegral_prod _ hint_pol]
  have hconst : (fun r : ℝ ↦ ∫ _ in Ioo (-Real.pi) Real.pi, r • f (r ^ 2)) =
      fun r : ℝ ↦ (2 * Real.pi) • (r • f (r ^ 2)) := funext fun r ↦ by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_neg_eq_add, two_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hconst, integral_smul]

private lemma integral_Ioi_prod_Ioi_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → E) :
    (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g p.1 p.2) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2),
        p.1 • g (p.1 * Real.cos p.2) (p.1 * Real.sin p.2) := by
  rw [← integral_indicator (isOpen_Ioi.prod isOpen_Ioi).measurableSet,
    ← integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, ← integral_indicator (isOpen_Ioi.prod isOpen_Ioo).measurableSet,
    ← integral_indicator (isOpen_Ioi.prod isOpen_Ioo).measurableSet]
  congr 1; ext ⟨r, θ⟩
  by_cases hr : 0 < r
  · by_cases hθ1 : 0 < θ ∧ θ < Real.pi / 2
    · have hθ2 : -Real.pi < θ ∧ θ < Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hcos : 0 < r * Real.cos θ :=
        mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1.2⟩)
      have hsin : 0 < r * Real.sin θ :=
        mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ1.1 (by linarith [Real.pi_pos]))
      simp [hr, hθ1, hθ2, hcos, hsin]
    · by_cases hθ2 : -Real.pi < θ ∧ θ < Real.pi
      · have hnot : ¬ (0 < r * Real.cos θ ∧ 0 < r * Real.sin θ) := by
          rintro ⟨hcos, hsin⟩
          have hcos' : 0 < Real.cos θ := pos_of_mul_pos_right hcos hr.le
          have hsin' : 0 < Real.sin θ := pos_of_mul_pos_right hsin hr.le
          have hθ_pos : 0 < θ := by
            by_contra hle
            exact not_lt.mpr (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle) hθ2.1.le) hsin'
          have hθ_lt : θ < Real.pi / 2 := by
            by_contra hge
            exact not_lt.mpr
              (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hge) (by linarith [Real.pi_pos]))
              hcos'
          exact hθ1 ⟨hθ_pos, hθ_lt⟩
        simp only [mem_prod, mem_Ioi, mem_Ioo, indicator, polarCoord_symm_apply, hr, true_and,
          hθ1, hθ2, hnot, ↓reduceIte, smul_zero]
      · simp [hr, hθ1, hθ2]
  · simp [hr]

private lemma integral_Ioi_prod_Ioi_pow_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m : ℕ) {f : ℝ → E} (hf_cont : Continuous f)
    (hint_Ioi : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 ^ m * p.2) • f (p.1 ^ 2 + p.2 ^ 2))
      (Ioi 0 ×ˢ Ioi 0) (volume.prod volume)) :
    (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), (p.1 ^ m * p.2) • f (p.1 ^ 2 + p.2 ^ 2)) =
      (((m + 1 : ℝ))⁻¹) • ∫ r in Ioi (0 : ℝ), r ^ (m + 2) • f (r ^ 2) := by
  have hsq : ∀ r θ : ℝ, (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := fun r θ ↦ by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hcont_pol : Continuous (fun p : ℝ × ℝ ↦
      p.1 • (((p.1 * Real.cos p.2) ^ m * (p.1 * Real.sin p.2)) •
        f ((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2))) :=
    continuous_fst.smul ((((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).pow m).mul
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).smul (hf_cont.comp
        (((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).pow 2).add
          ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).pow 2))))
  have hm_pol : Measurable (fun p : ℝ × ℝ ↦
      ‖p.1 • (((p.1 * Real.cos p.2) ^ m * (p.1 * Real.sin p.2)) •
        f ((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2))‖ₑ) :=
    (Continuous.eNorm hcont_pol).measurable
  have hm_cart : Measurable (fun p : ℝ × ℝ ↦
      ‖(p.1 ^ m * p.2) • f (p.1 ^ 2 + p.2 ^ 2)‖ₑ) :=
    (Continuous.eNorm (((continuous_fst.pow m).mul continuous_snd).smul
      (hf_cont.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))))).measurable
  have hint_pol : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 • (((p.1 * Real.cos p.2) ^ m * (p.1 * Real.sin p.2)) •
        f ((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2)))
      (Ioi 0 ×ˢ Ioo 0 (Real.pi / 2)) (volume.prod volume) := by
    refine ⟨hcont_pol.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, setLIntegral_prod _ hm_pol.aemeasurable]
    have hfin := hasFiniteIntegral_iff_eNorm.mp hint_Ioi.integrable.hasFiniteIntegral
    rw [setLIntegral_prod _ hm_cart.aemeasurable] at hfin
    have hcomp := lintegral_comp_polarCoord_symm
      ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
        fun q : ℝ × ℝ ↦ ‖(q.1 ^ m * q.2) • f (q.1 ^ 2 + q.2 ^ 2)‖ₑ)
    rw [lintegral_indicator (isOpen_Ioi.prod isOpen_Ioi).measurableSet,
      Measure.volume_eq_prod, setLIntegral_prod _ hm_cart.aemeasurable] at hcomp
    have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
    have hm_ind : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
          (fun q : ℝ × ℝ ↦ ‖(q.1 ^ m * q.2) • f (q.1 ^ 2 + q.2 ^ 2)‖ₑ))
          (polarCoord.symm p)) :=
      (Measurable.ennreal_ofReal continuous_fst.measurable).smul
        ((hm_cart.indicator (isOpen_Ioi.prod isOpen_Ioi).measurableSet).comp
          continuous_polarCoord_symm.measurable)
    rw [htarget, setLIntegral_prod _ hm_ind.aemeasurable] at hcomp
    have hle : (∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo 0 (Real.pi / 2),
        ‖r • (((r * Real.cos θ) ^ m * (r * Real.sin θ)) •
          f ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2))‖ₑ) ≤
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r • ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
            (fun q : ℝ × ℝ ↦ ‖(q.1 ^ m * q.2) • f (q.1 ^ 2 + q.2 ^ 2)‖ₑ))
            (polarCoord.symm (r, θ)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun θ ↦ ?_
      by_cases hθ1 : 0 < θ ∧ θ < Real.pi / 2
      · have hθ2 : -Real.pi < θ ∧ θ < Real.pi :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hcos : 0 < r * Real.cos θ :=
          mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1.2⟩)
        have hsin : 0 < r * Real.sin θ :=
          mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ1.1 (by linarith [Real.pi_pos]))
        simp [hθ1, hθ2, hcos, hsin, eNorm_smul, Real.eNorm_of_nonneg (le_of_lt hr)]
      · simp [hθ1]
    exact lt_of_le_of_lt hle (hcomp.symm ▸ hfin)
  change ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), (p.1 ^ m * p.2) • f (p.1 ^ 2 + p.2 ^ 2) = _
  rw [integral_Ioi_prod_Ioi_radial (fun v ρ ↦ (v ^ m * ρ) • f (v ^ 2 + ρ ^ 2)),
    Measure.volume_eq_prod, setIntegral_prod _ hint_pol, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hcongr : EqOn
      (fun θ : ℝ ↦ r • (((r * Real.cos θ) ^ m * (r * Real.sin θ)) •
        f ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)))
      (fun θ : ℝ ↦ (Real.cos θ ^ m * Real.sin θ) • (r ^ (m + 2) • f (r ^ 2)))
      (Ioo 0 (Real.pi / 2)) := by
    intro θ _; dsimp only; rw [hsq r θ, smul_smul, smul_smul]; congr 1
    rw [mul_pow, pow_add, pow_two]; ring
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ -(Real.cos t ^ (m + 1) / (m + 1 : ℝ)))
        (Real.cos θ ^ m * Real.sin θ) θ := fun θ _ ↦ by
    have hd := ((Real.hasDerivAt_cos θ).pow (m + 1)).div_const (m + 1 : ℝ) |>.neg
    convert hd using 1
    push_cast; field_simp
  have hint_θ : (∫ θ in Ioo (0 : ℝ) (Real.pi / 2), Real.cos θ ^ m * Real.sin θ) =
      ((m + 1 : ℝ))⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((Real.continuous_cos.pow m).mul Real.continuous_sin).intervalIntegrable _ _)]
    simp [Real.cos_pi_div_two, Real.cos_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_smul_const, hint_θ]

private lemma integral_spherical_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf_cont : Continuous f)
    (hf : Integrable (fun w : ℝ × ℝ × ℝ ↦ f (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2)) volume) :
    (∫ w : ℝ × ℝ × ℝ, f (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2)) =
      (4 * Real.pi) • ∫ r in Ioi (0 : ℝ), r ^ 2 • f (r ^ 2) := by
  have hf_prod : Integrable (fun w : ℝ × ℝ × ℝ ↦ f (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2))
      (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, integral_prod _ hf_prod]
  have hae_v : ∀ᵐ v : ℝ, Integrable (fun p : ℝ × ℝ ↦ f (v ^ 2 + p.1 ^ 2 + p.2 ^ 2)) volume :=
    hf_prod.prod_right_ae
  have hinner_ae :
      (fun v : ℝ ↦ ∫ p : ℝ × ℝ, f (v ^ 2 + p.1 ^ 2 + p.2 ^ 2)) =ᵐ[volume]
        fun v : ℝ ↦ (2 * Real.pi) • ∫ ρ in Ioi (0 : ℝ), ρ • f (v ^ 2 + ρ ^ 2) := by
    filter_upwards [hae_v] with v hv
    have h2 := integral_prod_radial_two (f := fun t : ℝ ↦ f (v ^ 2 + t))
      (hf_cont.comp (continuous_const.add continuous_id))
      (by simpa only [add_assoc] using hv)
    simpa only [add_assoc] using h2
  rw [integral_congr_ae hinner_ae, integral_smul]
  have hint_v : Integrable (fun v : ℝ ↦ ∫ ρ in Ioi (0 : ℝ), ρ • f (v ^ 2 + ρ ^ 2)) volume := by
    have h1 := hf_prod.integral_prod_left.congr hinner_ae
    have h2 := h1.smul ((2 * Real.pi)⁻¹)
    convert h2 using 1; ext v
    rw [Pi.smul_apply, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero),
      one_smul]
  have heven : ∫ v : ℝ, ∫ ρ in Ioi (0 : ℝ), ρ • f (v ^ 2 + ρ ^ 2) =
      (2 : ℝ) • ∫ v in Ioi (0 : ℝ), ∫ ρ in Ioi (0 : ℝ), ρ • f (v ^ 2 + ρ ^ 2) := by
    have hind : (fun v : ℝ ↦ (Ici (0 : ℝ)).indicator
        (fun t ↦ ∫ ρ in Ioi (0 : ℝ), ρ • f (t ^ 2 + ρ ^ 2)) (-v)) =
        (Iic (0 : ℝ)).indicator (fun t ↦ ∫ ρ in Ioi (0 : ℝ), ρ • f (t ^ 2 + ρ ^ 2)) := by
      ext v; by_cases hv : v ≤ 0
      · simp [hv, neg_nonneg.mpr hv]
      · simp [hv, not_le.mpr (neg_neg_of_pos (not_le.mp hv))]
    have hIic : ∫ v in Iic (0 : ℝ), (∫ ρ in Ioi (0 : ℝ), ρ • f (v ^ 2 + ρ ^ 2)) =
        ∫ v in Ioi (0 : ℝ), (∫ ρ in Ioi (0 : ℝ), ρ • f (v ^ 2 + ρ ^ 2)) := by
      rw [← integral_indicator measurableSet_Iic, ← hind, integral_neg_eq_self,
        integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    rw [← integral_add_compl measurableSet_Iic hint_v, compl_Iic, hIic, two_smul]
  have hm_cart : Measurable (fun p : ℝ × ℝ ↦ ‖(p.1 ^ 0 * p.2) • f (p.1 ^ 2 + p.2 ^ 2)‖ₑ) :=
    (Continuous.eNorm (((continuous_fst.pow 0).mul continuous_snd).smul
      (hf_cont.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))))).measurable
  have hm_w : Measurable (fun w : ℝ × ℝ × ℝ ↦ ‖f (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2)‖ₑ) :=
    (Continuous.eNorm (hf_cont.comp
      (((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).add
        ((continuous_snd.comp continuous_snd).pow 2)))).measurable
  have hint_Ioi : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 ^ 0 * p.2) • f (p.1 ^ 2 + p.2 ^ 2))
      (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
    refine ⟨(((continuous_fst.pow 0).mul continuous_snd).smul
      (hf_cont.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, setLIntegral_prod _ hm_cart.aemeasurable]
    have hfin : (∫⁻ w : ℝ × ℝ × ℝ, ‖f (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2)‖ₑ) < ∞ :=
      hasFiniteIntegral_iff_eNorm.mp hf.hasFiniteIntegral
    rw [Measure.volume_eq_prod, lintegral_prod _ hm_w.aemeasurable] at hfin
    calc ∫⁻ v in Ioi (0 : ℝ), ∫⁻ ρ in Ioi (0 : ℝ), ‖(v ^ 0 * ρ) • f (v ^ 2 + ρ ^ 2)‖ₑ
        ≤ ∫⁻ v in Ioi (0 : ℝ), ∫⁻ p : ℝ × ℝ, ‖f (v ^ 2 + p.1 ^ 2 + p.2 ^ 2)‖ₑ := by
          refine setLIntegral_mono' measurableSet_Ioi fun v _ ↦ ?_
          have heq : EqOn (fun ρ : ℝ ↦ ‖(v ^ 0 * ρ) • f (v ^ 2 + ρ ^ 2)‖ₑ)
              (fun ρ : ℝ ↦ ENNReal.ofReal ρ * ‖f (v ^ 2 + ρ ^ 2)‖ₑ) (Ioi 0) := fun ρ hρ ↦ by
            dsimp; rw [pow_zero, one_mul, eNorm_smul, Real.eNorm_of_nonneg (le_of_lt hρ)]
          rw [setLIntegral_congr_fun measurableSet_Ioi heq]
          have hmg : Measurable (fun s : ℝ ↦ ‖f (v ^ 2 + s)‖ₑ) :=
            (Continuous.eNorm (hf_cont.comp (continuous_const.add continuous_id))).measurable
          simpa only [add_assoc] using lintegral_Ioi_mul_le_prod hmg
      _ ≤ ∫⁻ v : ℝ, ∫⁻ p : ℝ × ℝ, ‖f (v ^ 2 + p.1 ^ 2 + p.2 ^ 2)‖ₑ :=
          setLIntegral_le_lintegral _ _
      _ < ∞ := hfin
  have hprod0 : (∫ v in Ioi (0 : ℝ), ∫ ρ in Ioi (0 : ℝ), ρ • f (v ^ 2 + ρ ^ 2)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), (p.1 ^ 0 * p.2) • f (p.1 ^ 2 + p.2 ^ 2) := by
    rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ hint_Ioi]; simp
  rw [heven, hprod0, integral_Ioi_prod_Ioi_pow_mul 0 hf_cont hint_Ioi, smul_smul]
  norm_num; congr 1; ring

/-- Integrability of `x ↦ exp(-a (x₁² + x₂² + x₃²))` on `ℝ × ℝ × ℝ` for `0 < a`. -/
theorem integrable_exp_neg_mul_sum3_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ × ℝ × ℝ ↦ Real.exp (-a * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2))) volume := by
  have h1 : (fun x : ℝ × ℝ × ℝ ↦ Real.exp (-a * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2))) =
      fun x : ℝ × ℝ × ℝ ↦
        Real.exp (-a * x.1 ^ 2) * (Real.exp (-a * x.2.1 ^ 2) * Real.exp (-a * x.2.2 ^ 2)) := by
    ext x; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h23 : Integrable (fun y : ℝ × ℝ ↦ Real.exp (-a * y.1 ^ 2) * Real.exp (-a * y.2 ^ 2))
      (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)
  rw [h1, Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  exact (integrable_exp_neg_mul_sq ha).mul_prod h23

/-- 5D spherical integration `∫_{(ℝ×ℝ×ℝ)×(ℝ×ℝ)} f(‖w‖²) = (8π²/3) ∫_{(0,∞)} r⁴ f(r²) dr`. -/
theorem integral_spherical_five {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf_cont : Continuous f)
    (hbound : ∃ C a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (-a * t)) :
    (∫ w : (ℝ × ℝ × ℝ) × (ℝ × ℝ),
      f (w.1.1 ^ 2 + w.1.2.1 ^ 2 + w.1.2.2 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2)) =
      (8 * Real.pi ^ 2 / 3) • ∫ r in Ioi (0 : ℝ), r ^ 4 • f (r ^ 2) := by
  obtain ⟨C, a, ha, hCb⟩ := hbound
  have hC0 : 0 ≤ C := by
    have h0 := hCb 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (norm_nonneg _) h0
  have hcont_x : Continuous (fun x : ℝ × ℝ × ℝ ↦ x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) :=
    ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).add
      ((continuous_snd.comp continuous_snd).pow 2)
  have hf_prod : Integrable (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦
      f (w.1.1 ^ 2 + w.1.2.1 ^ 2 + w.1.2.2 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2))
      (volume.prod volume) := by
    refine Integrable.mono'
      (((integrable_exp_neg_mul_sum3_sq ha).const_mul C).mul_prod
        ((integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)))
      (hf_cont.comp (((hcont_x.comp continuous_fst).add
        ((continuous_fst.comp continuous_snd).pow 2)).add
        ((continuous_snd.comp continuous_snd).pow 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ ?_)
    have hnn : 0 ≤ w.1.1 ^ 2 + w.1.2.1 ^ 2 + w.1.2.2 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 := by positivity
    refine (hCb _ hnn).trans_eq ?_
    rw [show -a * (w.1.1 ^ 2 + w.1.2.1 ^ 2 + w.1.2.2 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) =
        -a * (w.1.1 ^ 2 + w.1.2.1 ^ 2 + w.1.2.2 ^ 2) +
          (-a * w.2.1 ^ 2 + -a * w.2.2 ^ 2) by ring, Real.exp_add, Real.exp_add]; ring
  rw [Measure.volume_eq_prod, integral_prod _ hf_prod]
  have hae_x : ∀ᵐ x : ℝ × ℝ × ℝ,
      Integrable (fun y : ℝ × ℝ ↦ f (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 + y.1 ^ 2 + y.2 ^ 2))
        volume := hf_prod.prod_right_ae
  have hinner : (fun x : ℝ × ℝ × ℝ ↦ ∫ y : ℝ × ℝ,
      f (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 + y.1 ^ 2 + y.2 ^ 2)) =ᵐ[volume]
      fun x : ℝ × ℝ × ℝ ↦ (2 * Real.pi) • ∫ ρ in Ioi (0 : ℝ),
        ρ • f (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 + ρ ^ 2) := by
    filter_upwards [hae_x] with x hx
    have h := integral_prod_radial_two
      (f := fun t : ℝ ↦ f (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 + t))
      (hf_cont.comp (continuous_const.add continuous_id))
      (by simpa only [add_assoc] using hx)
    simpa only [add_assoc] using h
  rw [integral_congr_ae hinner, integral_smul]
  have hint_prod : Integrable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
      p.2 • f (p.1.1 ^ 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2 + p.2 ^ 2))
      (volume.prod (volume.restrict (Ioi 0))) := by
    refine Integrable.mono'
      (((integrable_exp_neg_mul_sum3_sq ha).const_mul C).mul_prod
        ((integrable_even_rpow_mul_exp_neg_mul_sq (by norm_num : (-1 : ℝ) < 1) ha).restrict))
      (continuous_snd.smul
        (hf_cont.comp
          ((hcont_x.comp continuous_fst).add (continuous_snd.pow 2)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, Real.rpow_one]
    have hnn : 0 ≤ p.1.1 ^ 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2 + p.2 ^ 2 := by positivity
    calc |p.2| * ‖f (p.1.1 ^ 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2 + p.2 ^ 2)‖
        ≤ |p.2| * (C * Real.exp (-a * (p.1.1 ^ 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2 + p.2 ^ 2))) :=
          mul_le_mul_of_nonneg_left (hCb _ hnn) (abs_nonneg _)
      _ = C * Real.exp (-a * (p.1.1 ^ 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2)) *
            (|p.2| * Real.exp (-a * p.2 ^ 2)) := by
          rw [show -a * (p.1.1 ^ 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2 + p.2 ^ 2) =
              -a * (p.1.1 ^ 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2) + -a * p.2 ^ 2 by ring, Real.exp_add]
          ring
  rw [← integral_prod
    (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.2 • f (p.1.1 ^ 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2 + p.2 ^ 2))
    hint_prod, integral_prod_symm _ hint_prod]
  have hinner_3 : (fun ρ : ℝ ↦ ∫ x : ℝ × ℝ × ℝ,
      ρ • f (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 + ρ ^ 2)) =
      fun ρ : ℝ ↦ (4 * Real.pi) • ∫ s in Ioi (0 : ℝ), (s ^ 2 * ρ) • f (s ^ 2 + ρ ^ 2) := by
    ext ρ
    have hint_ρ : Integrable (fun x : ℝ × ℝ × ℝ ↦
        ρ • f (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 + ρ ^ 2)) volume := by
      refine Integrable.mono' ((integrable_exp_neg_mul_sum3_sq ha).const_mul (|ρ| * C))
        (continuous_const.smul (hf_cont.comp (hcont_x.add continuous_const))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have hnn : 0 ≤ x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 + ρ ^ 2 := by positivity
      calc |ρ| * ‖f (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 + ρ ^ 2)‖
          ≤ |ρ| * (C * Real.exp (-a * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 + ρ ^ 2))) :=
            mul_le_mul_of_nonneg_left (hCb _ hnn) (abs_nonneg _)
        _ ≤ |ρ| * C * Real.exp (-a * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
            nlinarith [sq_nonneg ρ]
    have h3 := integral_spherical_three (f := fun t : ℝ ↦ ρ • f (t + ρ ^ 2))
      (continuous_const.smul (hf_cont.comp (continuous_id.add continuous_const)))
      (by simpa only [add_assoc] using hint_ρ)
    rw [h3]
    refine congrArg ((4 * Real.pi) • ·) (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_)
    rw [smul_smul]
  rw [hinner_3, integral_smul]
  have hint_rs : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 ^ 2 * p.2) • f (p.1 ^ 2 + p.2 ^ 2))
      (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
    refine Integrable.mono'
      (((integrable_even_rpow_mul_exp_neg_mul_sq (by norm_num : (-1 : ℝ) < 2) ha).const_mul
        C).mul_prod
        (integrable_even_rpow_mul_exp_neg_mul_sq (by norm_num : (-1 : ℝ) < 1) ha)).integrableOn
      (((continuous_fst.pow 2).mul continuous_snd).smul
        (hf_cont.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg p.1),
      Real.rpow_one, Real.rpow_two, sq_abs]
    have hnn : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
    calc p.1 ^ 2 * |p.2| * ‖f (p.1 ^ 2 + p.2 ^ 2)‖
        ≤ p.1 ^ 2 * |p.2| * (C * Real.exp (-a * (p.1 ^ 2 + p.2 ^ 2))) :=
          mul_le_mul_of_nonneg_left (hCb _ hnn) (by positivity)
      _ = C * (p.1 ^ 2 * Real.exp (-a * p.1 ^ 2)) * (|p.2| * Real.exp (-a * p.2 ^ 2)) := by
          rw [show -a * (p.1 ^ 2 + p.2 ^ 2) = -a * p.1 ^ 2 + -a * p.2 ^ 2 by ring, Real.exp_add]
          ring
  have hswap_rs :
      (∫ ρ in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), (s ^ 2 * ρ) • f (s ^ 2 + ρ ^ 2)) =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), (p.1 ^ 2 * p.2) • f (p.1 ^ 2 + p.2 ^ 2) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
      integral_prod_symm _ (by rwa [Measure.prod_restrict])]
  rw [hswap_rs, integral_Ioi_prod_Ioi_pow_mul 2 hf_cont hint_rs, smul_smul, smul_smul]
  norm_num; congr 1; ring

/-- Exponentially damped polynomial bound for `exp(-N t) ((x - i s)^2 + t)^N` on `t ≥ 0`. -/
theorem exists_exp_bound_gauss_poly {N : ℕ} (hN : 0 < N) (x s : ℝ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖Real.exp (-(N : ℝ) * t) • (((x : ℂ) - Complex.I * s) ^ 2 + (t : ℂ)) ^ N‖ ≤
        C * Real.exp (-((N : ℝ) / 2) * t) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let A : ℝ := ‖(x : ℂ) - Complex.I * s‖ ^ 2
  refine ⟨((A + 1) * (2 * Real.exp (1 / 2))) ^ N, fun t ht ↦ ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_pow, mul_comm]
  have h1 : ‖((x : ℂ) - Complex.I * s) ^ 2 + (t : ℂ)‖ ≤ A + t :=
    (norm_add_le _ _).trans (by rw [Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg ht])
  have h2 : A + t ≤ (A + 1) * (1 + t) := by
    have : 0 ≤ A := sq_nonneg _; nlinarith
  have h3 : 1 + t ≤ (2 * Real.exp (1 / 2)) * Real.exp ((1 / 2) * t) := by
    have hle := Real.le_inv_mul_exp (1 + t) (by positivity : (0 : ℝ) < 1 / 2)
    norm_num at hle
    calc 1 + t ≤ 2 * Real.exp ((1 / 2) * (1 + t)) := hle
      _ = (2 * Real.exp (1 / 2)) * Real.exp ((1 / 2) * t) := by
          rw [show (1 / 2 : ℝ) * (1 + t) = 1 / 2 + (1 / 2) * t by ring, Real.exp_add]; ring
  have h4 : ‖((x : ℂ) - Complex.I * s) ^ 2 + (t : ℂ)‖ ^ N ≤
      ((A + 1) * (2 * Real.exp (1 / 2))) ^ N * Real.exp (((N : ℝ) / 2) * t) := by
    calc ‖((x : ℂ) - Complex.I * s) ^ 2 + (t : ℂ)‖ ^ N
        ≤ ((A + 1) * ((2 * Real.exp (1 / 2)) * Real.exp ((1 / 2) * t))) ^ N :=
          pow_le_pow_left₀ (norm_nonneg _) (h1.trans (h2.trans
            (mul_le_mul_of_nonneg_left h3 (by positivity)))) N
      _ = ((A + 1) * (2 * Real.exp (1 / 2))) ^ N * Real.exp (((N : ℝ) / 2) * t) := by
          rw [← mul_assoc (A + 1), mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
  calc ‖((x : ℂ) - Complex.I * s) ^ 2 + (t : ℂ)‖ ^ N * Real.exp (-(N : ℝ) * t)
      ≤ (((A + 1) * (2 * Real.exp (1 / 2))) ^ N * Real.exp (((N : ℝ) / 2) * t)) *
          Real.exp (-(N : ℝ) * t) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
    _ = ((A + 1) * (2 * Real.exp (1 / 2))) ^ N * Real.exp (-((N : ℝ) / 2) * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Reduction of the half-plane `(s, r) ∈ ℝ × (0, ∞)` integral with weight `r^k exp(-N(s²+r²))`
to `gammaPairLaw k N`. -/
theorem integral_sr_Ioi_eq_gammaPairLaw (k : ℕ) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    (∫ s : ℝ, ∫ r in Ioi (0 : ℝ),
      (r ^ k * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) •
        (((x : ℂ) - Complex.I * (s + r)) ^ N * ((x : ℂ) - Complex.I * (s - r)) ^ N)) =
      ((2 : ℝ) ^ (-(k : ℤ) - 2) * ZAlpha (k : ℝ) N) •
        ∫ y : ℝ × ℝ, ((x : ℂ) - Complex.I * y.1) ^ N * ((x : ℂ) - Complex.I * y.2) ^ N
          ∂(gammaPairLaw (k : ℝ) N) := by
  have hkα : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hZpos : 0 < ZAlpha (k : ℝ) N := ZAlpha_pos hkα hN
  let Φ : ℝ × ℝ → ℂ := fun y ↦ ((x : ℂ) - Complex.I * y.1) ^ N * ((x : ℂ) - Complex.I * y.2) ^ N
  have hcont_g : Continuous (gammaKernelWeight (k : ℝ) N) := by
    have hfun : gammaKernelWeight (k : ℝ) N = fun y : ℝ × ℝ ↦
        |y.1 - y.2| ^ (k : ℝ) * Real.exp (-((N : ℝ) / 2) * (y.1 ^ 2 + y.2 ^ 2)) :=
      funext (gammaKernelWeight_apply _ _)
    rw [hfun]
    exact ((continuous_fst.sub continuous_snd).abs.rpow_const
      (fun _ ↦ Or.inr (Nat.cast_nonneg k))).mul
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_fst.pow 2).add (continuous_snd.pow 2))))
  have hdens : (∫ y : ℝ × ℝ, Φ y ∂(gammaPairLaw (k : ℝ) N)) =
      (ZAlpha (k : ℝ) N)⁻¹ • ∫ y : ℝ × ℝ, gammaKernelWeight (k : ℝ) N y • Φ y := by
    rw [gammaPairLaw_def, integral_withDensity_eq_integral_toReal_smul
      (f := fun y : ℝ × ℝ ↦ ENNReal.ofReal ((ZAlpha (k : ℝ) N)⁻¹ * gammaKernelWeight (k : ℝ) N y))
      (Measurable.ennreal_ofReal (continuous_const.mul hcont_g).measurable)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ (ZAlpha (k : ℝ) N)⁻¹ * gammaKernelWeight (k : ℝ) N y := by
      rw [gammaKernelWeight_apply]; positivity
    dsimp only; rw [ENNReal.toReal_ofReal hnn, smul_smul]
  rw [hdens, smul_smul, mul_assoc, mul_inv_cancel₀ hZpos.ne', mul_one, integral_prod_sum_diff]
  have hsimp : (fun p : ℝ × ℝ ↦ gammaKernelWeight (k : ℝ) N (p.1 + p.2, p.1 - p.2) •
      Φ (p.1 + p.2, p.1 - p.2)) =
      fun p : ℝ × ℝ ↦ (2 ^ k : ℝ) •
        ((|p.2| ^ k * Real.exp (-(N : ℝ) * (p.1 ^ 2 + p.2 ^ 2))) • Φ (p.1 + p.2, p.1 - p.2)) := by
    ext p; rw [smul_smul]; congr 1
    rw [gammaKernelWeight_apply]
    have hsub : |(p.1 + p.2) - (p.1 - p.2)| = 2 * |p.2| := by
      have : (p.1 + p.2) - (p.1 - p.2) = 2 * p.2 := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hquad : -((N : ℝ) / 2) * ((p.1 + p.2) ^ 2 + (p.1 - p.2) ^ 2) =
        -(N : ℝ) * (p.1 ^ 2 + p.2 ^ 2) := by ring
    rw [hsub, Real.rpow_natCast, mul_pow, hquad]; ring
  rw [hsimp, integral_smul, smul_smul, smul_smul]
  have hc : (2 : ℝ) ^ (-(k : ℤ) - 2) * 2 * (2 : ℝ) ^ k = 1 / 2 := by
    have h2ne : (2 : ℝ) ≠ 0 := two_ne_zero
    calc (2 : ℝ) ^ (-(k : ℤ) - 2) * 2 * (2 : ℝ) ^ k
        = (2 : ℝ) ^ (-(k : ℤ) - 2) * (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (k : ℤ) := by
          rw [zpow_one, zpow_natCast]
      _ = (2 : ℝ) ^ ((-(k : ℤ) - 2) + 1 + (k : ℤ)) := by rw [← zpow_add₀ h2ne, ← zpow_add₀ h2ne]
      _ = 1 / 2 := by rw [show (-(k : ℤ) - 2) + 1 + (k : ℤ) = -1 by ring]; norm_num
  rw [hc]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let C₀ : ℝ := ((x ^ 2 + 1) * Real.exp 1) ^ N
  have hbound_sr : ∀ s r : ℝ,
      ‖(|r| ^ k * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) • Φ (s + r, s - r)‖ ≤
        C₀ * Real.exp (-((N : ℝ) / 2) * s ^ 2) * (|r| ^ k * Real.exp (-((N : ℝ) / 2) * r ^ 2)) := by
    intro s r
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    dsimp only [Φ]
    rw [← mul_pow, norm_pow]
    have hprod : ‖((x : ℂ) - Complex.I * ((s + r : ℝ) : ℂ)) *
        ((x : ℂ) - Complex.I * ((s - r : ℝ) : ℂ))‖ ^ N *
        Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2)) ≤
        C₀ * Real.exp (-((N : ℝ) / 2) * (s ^ 2 + r ^ 2)) := by
      have h0 := norm_sub_I_mul_prod_le x (s + r) (s - r)
      rw [show ((s + r) ^ 2 + (s - r) ^ 2) / 2 = s ^ 2 + r ^ 2 by ring] at h0
      have h1 := pow_le_pow_left₀ (norm_nonneg _) h0 N
      have h2 := pow_add_mul_exp_neg_le (N := N) (x ^ 2) (s ^ 2 + r ^ 2) 1
        (sq_nonneg _) (by positivity) zero_lt_one
      simp only [inv_one, one_mul, mul_one] at h2
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans h2
    calc |r| ^ k * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2)) *
          ‖((x : ℂ) - Complex.I * ((s + r : ℝ) : ℂ)) *
            ((x : ℂ) - Complex.I * ((s - r : ℝ) : ℂ))‖ ^ N
        = |r| ^ k * (‖((x : ℂ) - Complex.I * ((s + r : ℝ) : ℂ)) *
            ((x : ℂ) - Complex.I * ((s - r : ℝ) : ℂ))‖ ^ N *
            Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) := by ring
      _ ≤ |r| ^ k * (C₀ * Real.exp (-((N : ℝ) / 2) * (s ^ 2 + r ^ 2))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = C₀ * Real.exp (-((N : ℝ) / 2) * s ^ 2) *
            (|r| ^ k * Real.exp (-((N : ℝ) / 2) * r ^ 2)) := by
          rw [show -((N : ℝ) / 2) * (s ^ 2 + r ^ 2) =
              -((N : ℝ) / 2) * s ^ 2 + -((N : ℝ) / 2) * r ^ 2 by ring, Real.exp_add]; ring
  have hcontΦ_p : Continuous (fun p : ℝ × ℝ ↦ Φ (p.1 + p.2, p.1 - p.2)) :=
    ((continuous_const.sub (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_fst.add continuous_snd)))).pow N).mul
      ((continuous_const.sub (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_snd)))).pow N)
  have hint_p : Integrable (fun p : ℝ × ℝ ↦
      (|p.2| ^ k * Real.exp (-(N : ℝ) * (p.1 ^ 2 + p.2 ^ 2))) • Φ (p.1 + p.2, p.1 - p.2))
      (volume.prod volume) :=
    Integrable.mono'
      (((integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2)).const_mul C₀).mul_prod
        (integrable_even_rpow_mul_exp_neg_mul_sq hkα (by positivity : 0 < (N : ℝ) / 2)))
      (((continuous_snd.abs.pow k).mul (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2))))).smul
        hcontΦ_p).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦
        by simpa only [Real.rpow_natCast] using hbound_sr p.1 p.2)
  rw [Measure.volume_eq_prod, integral_prod _ hint_p]
  have hinner_s : ∀ s : ℝ,
      (∫ r : ℝ, (|r| ^ k * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) • Φ (s + r, s - r)) =
        (2 : ℝ) • ∫ r in Ioi (0 : ℝ),
          (r ^ k * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) • Φ (s + r, s - r) := by
    intro s
    have hcontΦ_r : Continuous (fun r : ℝ ↦ Φ (s + r, s - r)) :=
      ((continuous_const.sub (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)))).pow N).mul
        ((continuous_const.sub (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).pow N)
    have hint_r : Integrable (fun r : ℝ ↦
        (|r| ^ k * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) • Φ (s + r, s - r)) volume :=
      Integrable.mono'
        ((integrable_even_rpow_mul_exp_neg_mul_sq hkα (by positivity : 0 < (N : ℝ) / 2)).const_mul
          (C₀ * Real.exp (-((N : ℝ) / 2) * s ^ 2)))
        (((continuous_id.abs.pow k).mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.add (continuous_id.pow 2))))).smul
          hcontΦ_r).aestronglyMeasurable
        (Filter.Eventually.of_forall fun r ↦
          by simpa only [Real.rpow_natCast] using hbound_sr s r)
    have hind : (fun r : ℝ ↦ (Ici (0 : ℝ)).indicator
        (fun t ↦ (|t| ^ k * Real.exp (-(N : ℝ) * (s ^ 2 + t ^ 2))) • Φ (s + t, s - t)) (-r)) =
        (Iic (0 : ℝ)).indicator
          (fun t ↦ (|t| ^ k * Real.exp (-(N : ℝ) * (s ^ 2 + t ^ 2))) • Φ (s + t, s - t)) := by
      ext r; by_cases hr : r ≤ 0
      · simp only [indicator, mem_Ici, Left.nonneg_neg_iff, hr, ↓reduceIte, mem_Iic, abs_neg,
          neg_sq, sub_neg_eq_add, ← sub_eq_add_neg]
        congr 1; dsimp [Φ]; ring
      · simp [hr, not_le.mpr (neg_neg_of_pos (not_le.mp hr))]
    have hIic : ∫ r in Iic (0 : ℝ),
        (|r| ^ k * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) • Φ (s + r, s - r) =
        ∫ r in Ioi (0 : ℝ),
          (r ^ k * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) • Φ (s + r, s - r) := by
      rw [← integral_indicator measurableSet_Iic, ← hind, integral_neg_eq_self,
        integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
      exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [abs_of_pos hr]
    rw [← integral_add_compl measurableSet_Iic hint_r, compl_Iic, hIic, two_smul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [abs_of_pos hr]
  simp_rw [hinner_s, integral_smul, smul_smul]; dsimp only [Φ]; norm_num

private lemma continuous_per_diag_sub (x : ℝ) (N : ℕ) :
    Continuous (fun q : Matrix (Fin 2) (Fin 2) ℂ ↦
      (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] - q)) ^ N) := by
  simp_rw [permanent_fin_two]
  have hent : ∀ i j : Fin 2, Continuous (fun q : Matrix (Fin 2) (Fin 2) ℂ ↦ q i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  exact (((continuous_const.sub (hent 0 0)).mul (continuous_const.sub (hent 1 1))).add
    ((continuous_const.sub (hent 0 1)).mul (continuous_const.sub (hent 1 0)))).pow N

/-- Integrals against `herm2Measure N` written in real Gaussian coordinates `(p₁, p₂, p₃, p₄)`. -/
theorem herm2Measure_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopologyEither (Matrix (Fin 2) (Fin 2) ℂ) E]
    {N : ℕ} (hN : 0 < N) {g : Matrix (Fin 2) (Fin 2) ℂ → E} (hg : Continuous g) :
    (∫ q : Matrix (Fin 2) (Fin 2) ℂ, g q ∂(herm2Measure N)) =
      ∫ p : ℝ × ℝ × ℝ × ℝ,
        (((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) *
          Real.exp (-((N : ℝ) / 2) * (p.1 ^ 2 + p.2.1 ^ 2) -
            (N : ℝ) * (p.2.2.1 ^ 2 + p.2.2.2 ^ 2))) •
          g (herm2OfCoords (-p.1, p.2.1, p.2.2.1, p.2.2.2))
        ∂(volume.prod (volume.prod (volume.prod volume))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let vDiag : ℝ≥0 := NNReal.mk (N : ℝ)⁻¹ (by positivity)
  let vOff : ℝ≥0 := NNReal.mk (2 * (N : ℝ))⁻¹ (by positivity)
  have hvDiag : vDiag ≠ 0 := NNReal.coe_ne_zero.mp (inv_ne_zero hNpos.ne')
  have hvOff : vOff ≠ 0 := NNReal.coe_ne_zero.mp (inv_ne_zero (mul_ne_zero two_ne_zero hNpos.ne'))
  rw [herm2Measure_def]; dsimp only
  rw [integral_map measurable_herm2OfCoords.aemeasurable hg.aestronglyMeasurable,
    gaussianReal_of_var_ne_zero _ hvDiag, gaussianReal_of_var_ne_zero _ hvOff,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    prod_withDensity (measurable_gaussianPDF _ _) (by fun_prop),
    prod_withDensity (measurable_gaussianPDF _ _) (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun p ↦ ENNReal.mul_lt_top gaussianPDF_lt_top
        (ENNReal.mul_lt_top gaussianPDF_lt_top
          (ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top)))]
  have htoReal : ∀ p : ℝ × ℝ × ℝ × ℝ,
      (gaussianPDF 0 vDiag p.1 * (gaussianPDF 0 vDiag p.2.1 *
        (gaussianPDF 0 vOff p.2.2.1 * gaussianPDF 0 vOff p.2.2.2))).toReal =
      ((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) *
        Real.exp (-((N : ℝ) / 2) * (p.1 ^ 2 + p.2.1 ^ 2) -
          (N : ℝ) * (p.2.2.1 ^ 2 + p.2.2.2 ^ 2)) := by
    intro p
    simp only [gaussianPDF_def, ENNReal.toReal_mul,
      gaussianPDFReal_def, sub_zero, vDiag, vOff, NNReal.coe_mk]
    repeat rw [ENNReal.toReal_ofReal (by positivity)]
    have hsq1 : Real.sqrt (2 * Real.pi * (N : ℝ)⁻¹) * Real.sqrt (2 * Real.pi * (N : ℝ)⁻¹) =
        2 * Real.pi * (N : ℝ)⁻¹ := Real.mul_self_sqrt (by positivity)
    have hsq2 : Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹) *
        Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹) = Real.pi * (N : ℝ)⁻¹ := by
      rw [Real.mul_self_sqrt (by positivity)]; field_simp
    calc (Real.sqrt (2 * Real.pi * (N : ℝ)⁻¹))⁻¹ * Real.exp (-p.1 ^ 2 / (2 * (N : ℝ)⁻¹)) *
          ((Real.sqrt (2 * Real.pi * (N : ℝ)⁻¹))⁻¹ * Real.exp (-p.2.1 ^ 2 / (2 * (N : ℝ)⁻¹)) *
            ((Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹))⁻¹ *
                Real.exp (-p.2.2.1 ^ 2 / (2 * (2 * (N : ℝ))⁻¹)) *
              ((Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹))⁻¹ *
                Real.exp (-p.2.2.2 ^ 2 / (2 * (2 * (N : ℝ))⁻¹)))))
        = (Real.sqrt (2 * Real.pi * (N : ℝ)⁻¹) * Real.sqrt (2 * Real.pi * (N : ℝ)⁻¹))⁻¹ *
            (Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹) *
              Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹))⁻¹ *
            (Real.exp (-p.1 ^ 2 / (2 * (N : ℝ)⁻¹)) * Real.exp (-p.2.1 ^ 2 / (2 * (N : ℝ)⁻¹)) *
              (Real.exp (-p.2.2.1 ^ 2 / (2 * (2 * (N : ℝ))⁻¹)) *
                Real.exp (-p.2.2.2 ^ 2 / (2 * (2 * (N : ℝ))⁻¹)))) := by ring
      _ = ((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) *
            Real.exp (-((N : ℝ) / 2) * (p.1 ^ 2 + p.2.1 ^ 2) -
              (N : ℝ) * (p.2.2.1 ^ 2 + p.2.2.2 ^ 2)) := by
          rw [hsq1, hsq2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          have hpref : (2 * Real.pi * (N : ℝ)⁻¹)⁻¹ * (Real.pi * (N : ℝ)⁻¹)⁻¹ =
              (N : ℝ) ^ 2 / (2 * Real.pi ^ 2) := by field_simp
          rw [hpref]; congr 2; field_simp; ring
  simp_rw [htoReal]
  have hneg : (volume : Measure ℝ).map Neg.neg = volume :=
    Measure.map_neg_eq_self volume
  have hmap : Measure.map (fun p : ℝ × ℝ × ℝ × ℝ ↦ (-p.1, p.2))
      (volume.prod (volume.prod (volume.prod volume))) =
      volume.prod (volume.prod (volume.prod volume)) := by
    have hmp := Measure.map_prod_map (volume : Measure ℝ)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
      measurable_neg measurable_id
    rw [hneg, Measure.map_id] at hmp
    exact hmp.symm
  conv_lhs => rw [← hmap]
  have hcont_rhs : Continuous (fun x : ℝ × ℝ × ℝ × ℝ ↦
      (((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) *
        Real.exp (-((N : ℝ) / 2) * (x.1 ^ 2 + x.2.1 ^ 2) -
          (N : ℝ) * (x.2.2.1 ^ 2 + x.2.2.2 ^ 2))) • g (herm2OfCoords x)) := by fun_prop
  rw [integral_map (by fun_prop) hcont_rhs.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp; rw [neg_sq]

/-- `2 × 2` Hermitian Gaussian integral reduction for the GUE
(`\label{prop:scalar-permanent-duality}`). -/
theorem integral_herm2Measure_per_diag_ix {N : ℕ} (hN : 0 < N) (x : ℝ) :
    (∫ q : Matrix (Fin 2) (Fin 2) ℂ,
      (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] - q)) ^ N
        ∂(herm2Measure N)) =
      ∫ y : ℝ × ℝ, ((x : ℂ) - Complex.I * y.1) ^ N * ((x : ℂ) - Complex.I * y.2) ^ N
        ∂(gammaPairLaw 2 N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [herm2Measure_integral_eq hN (continuous_per_diag_sub x N)]
  let eAssoc : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ := MeasurableEquiv.prodAssoc
  have heAssoc : Measure.map eAssoc ((volume.prod volume).prod (volume.prod volume)) =
      volume.prod (volume.prod (volume.prod volume)) := Measure.prodAssoc_prod
  rw [← heAssoc, integral_map_equiv eAssoc]
  let C₀ : ℝ := ((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) * ((x ^ 2 + 1) * Real.exp 1) ^ N
  have hint_4 : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) *
        Real.exp (-((N : ℝ) / 2) * (z.1.1 ^ 2 + z.1.2 ^ 2) -
          (N : ℝ) * (z.2.1 ^ 2 + z.2.2 ^ 2))) •
        (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] -
          herm2OfCoords (-z.1.1, z.1.2, z.2.1, z.2.2))) ^ N)
      ((volume.prod volume).prod (volume.prod volume)) := by
    refine Integrable.mono'
      ((((integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 4)).const_mul C₀).mul_prod
        (integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 4))).mul_prod
        ((integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2)).mul_prod
          (integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2))))
      ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hcont4 : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
          (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] -
            herm2OfCoords (-z.1.1, z.1.2, z.2.1, z.2.2))) ^ N) := by
        simp_rw [per_diag_sub_herm2OfCoords]
        exact (((continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst.fst.neg)).mul
          (continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst.snd))).add
          (Complex.continuous_ofReal.comp
            ((continuous_snd.fst.pow 2).add (continuous_snd.snd.pow 2)))).pow N
      exact ((continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul ((continuous_fst.fst.pow 2).add (continuous_fst.snd.pow 2))).sub
          (continuous_const.mul ((continuous_snd.fst.pow 2).add (continuous_snd.snd.pow 2)))))).smul
        hcont4).aestronglyMeasurable
    · rw [per_diag_ix_sub_reflected_gue x (z.1.1, z.1.2, z.2.1, z.2.2), norm_smul,
        Real.norm_of_nonneg (by positivity), norm_pow]
      set s := (z.1.1 + z.1.2) / 2
      set v := (z.1.1 - z.1.2) / 2
      set r := Real.sqrt (v ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2)
      have hr2 : r ^ 2 = v ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 := Real.sq_sqrt (by positivity)
      have hsr : s ^ 2 + r ^ 2 = (z.1.1 ^ 2 + z.1.2 ^ 2) / 2 + z.2.1 ^ 2 + z.2.2 ^ 2 := by
        rw [hr2]; dsimp [s, v]; ring
      have hexp_eq : -((N : ℝ) / 2) * (z.1.1 ^ 2 + z.1.2 ^ 2) -
          (N : ℝ) * (z.2.1 ^ 2 + z.2.2 ^ 2) = -(N : ℝ) * (s ^ 2 + r ^ 2) := by
        rw [hsr]; ring
      have h0 := norm_sub_I_mul_prod_le x (s + r) (s - r)
      push_cast at h0
      rw [show ((s + r) ^ 2 + (s - r) ^ 2) / 2 = s ^ 2 + r ^ 2 by ring] at h0
      have h1 := pow_le_pow_left₀ (norm_nonneg _) h0 N
      have h2 := pow_add_mul_exp_neg_le (N := N) (x ^ 2) (s ^ 2 + r ^ 2) 1
        (sq_nonneg _) (by positivity) zero_lt_one
      simp only [inv_one, one_mul, mul_one] at h2
      rw [hexp_eq]
      calc (N : ℝ) ^ 2 / (2 * Real.pi ^ 2) * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2)) *
            ‖((x : ℂ) - Complex.I * ((s : ℂ) + (r : ℂ))) *
              ((x : ℂ) - Complex.I * ((s : ℂ) - (r : ℂ)))‖ ^ N
          ≤ (N : ℝ) ^ 2 / (2 * Real.pi ^ 2) *
              ((x ^ 2 + (s ^ 2 + r ^ 2)) ^ N * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) := by
            have h1' := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(N : ℝ) * (s ^ 2 + r ^ 2)))
            calc _ = (N : ℝ) ^ 2 / (2 * Real.pi ^ 2) *
                    (‖((x : ℂ) - Complex.I * ((s : ℂ) + (r : ℂ))) *
                      ((x : ℂ) - Complex.I * ((s : ℂ) - (r : ℂ)))‖ ^ N *
                      Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h1' (by positivity)
        _ ≤ (N : ℝ) ^ 2 / (2 * Real.pi ^ 2) *
              (((x ^ 2 + 1) * Real.exp 1) ^ N *
                Real.exp (-((N : ℝ) / 2) * (s ^ 2 + r ^ 2))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = C₀ * Real.exp (-((N : ℝ) / 4) * z.1.1 ^ 2) * Real.exp (-((N : ℝ) / 4) * z.1.2 ^ 2) *
              (Real.exp (-((N : ℝ) / 2) * z.2.1 ^ 2) * Real.exp (-((N : ℝ) / 2) * z.2.2 ^ 2)) := by
            rw [hsr, show -((N : ℝ) / 2) * ((z.1.1 ^ 2 + z.1.2 ^ 2) / 2 + z.2.1 ^ 2 + z.2.2 ^ 2) =
                -((N : ℝ) / 4) * z.1.1 ^ 2 + -((N : ℝ) / 4) * z.1.2 ^ 2 +
                  (-((N : ℝ) / 2) * z.2.1 ^ 2 + -((N : ℝ) / 2) * z.2.2 ^ 2) by ring,
              Real.exp_add, Real.exp_add, Real.exp_add]
            dsimp [C₀]; ring
  have heAssoc_apply : ∀ z : (ℝ × ℝ) × (ℝ × ℝ),
      eAssoc z = (z.1.1, z.1.2, z.2.1, z.2.2) := fun _ ↦ rfl
  simp_rw [heAssoc_apply]
  rw [integral_prod _ hint_4, integral_integral_swap hint_4]
  dsimp only
  have hsub_sv : ∀ w : ℝ × ℝ,
      (∫ q : ℝ × ℝ,
        (((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) *
          Real.exp (-((N : ℝ) / 2) * (q.1 ^ 2 + q.2 ^ 2) - (N : ℝ) * (w.1 ^ 2 + w.2 ^ 2))) •
          (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] -
            herm2OfCoords (-q.1, q.2, w.1, w.2))) ^ N) =
      ∫ p : ℝ × ℝ,
        (((N : ℝ) ^ 2 / Real.pi ^ 2) *
          Real.exp (-(N : ℝ) * (p.1 ^ 2 + p.2 ^ 2 + w.1 ^ 2 + w.2 ^ 2))) •
          (((x : ℂ) - Complex.I * (p.1 + Real.sqrt (p.2 ^ 2 + w.1 ^ 2 + w.2 ^ 2))) ^ N *
            ((x : ℂ) - Complex.I * (p.1 - Real.sqrt (p.2 ^ 2 + w.1 ^ 2 + w.2 ^ 2))) ^ N) := by
    intro w
    rw [integral_prod_sum_diff, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    have hper := per_diag_ix_sub_reflected_gue x (p.1 + p.2, p.1 - p.2, w.1, w.2)
    dsimp only at hper
    have hs1 : (p.1 + p.2 + (p.1 - p.2)) / 2 = p.1 := by ring
    have hv1 : (p.1 + p.2 - (p.1 - p.2)) / 2 = p.2 := by ring
    rw [hs1, hv1] at hper
    rw [hper, mul_pow, smul_smul]; congr 1
    have hq : -((N : ℝ) / 2) * ((p.1 + p.2) ^ 2 + (p.1 - p.2) ^ 2) -
        (N : ℝ) * (w.1 ^ 2 + w.2 ^ 2) =
        -(N : ℝ) * (p.1 ^ 2 + p.2 ^ 2 + w.1 ^ 2 + w.2 ^ 2) := by ring
    rw [hq]; ring
  simp_rw [← Measure.volume_eq_prod ℝ ℝ, hsub_sv]
  let e3 : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × ℝ × ℝ) :=
    (MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc
  have he3 : Measure.map e3 ((volume.prod volume).prod (volume.prod volume)) =
      volume.prod volume := by
    dsimp only [e3]
    rw [MeasurableEquiv.coe_trans, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
      MeasurableEquiv.prodComm.measurable,
      show (⇑MeasurableEquiv.prodComm : (ℝ × ℝ) × (ℝ × ℝ) → _) = Prod.swap from rfl,
      (Measure.measurePreserving_swap).map_eq, Measure.prodAssoc_prod]
    simp only [← Measure.volume_eq_prod]
  let g3 : ℝ × (ℝ × ℝ × ℝ) → ℂ := fun u ↦
    (((N : ℝ) ^ 2 / Real.pi ^ 2) *
      Real.exp (-(N : ℝ) * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2.1 ^ 2 + u.2.2.2 ^ 2))) •
      (((x : ℂ) - Complex.I * (u.1 + Real.sqrt (u.2.1 ^ 2 + u.2.2.1 ^ 2 + u.2.2.2 ^ 2))) ^ N *
        ((x : ℂ) - Complex.I * (u.1 - Real.sqrt (u.2.1 ^ 2 + u.2.2.1 ^ 2 + u.2.2.2 ^ 2))) ^ N)
  have hcont_g3 : Continuous g3 := by dsimp only [g3]; fun_prop
  have hint_g3_comp : Integrable (g3 ∘ e3) ((volume.prod volume).prod (volume.prod volume)) := by
    refine Integrable.mono'
      ((((integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2)).const_mul
        (((N : ℝ) ^ 2 / Real.pi ^ 2) * ((x ^ 2 + 1) * Real.exp 1) ^ N)).mul_prod
        (integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2))).mul_prod
        ((integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2)).mul_prod
          (integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2))))
      (hcont_g3.measurable.comp e3.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    change ‖(((N : ℝ) ^ 2 / Real.pi ^ 2) *
        Real.exp (-(N : ℝ) * (z.2.1 ^ 2 + z.2.2 ^ 2 + z.1.1 ^ 2 + z.1.2 ^ 2))) •
        (((x : ℂ) - Complex.I * (z.2.1 + Real.sqrt (z.2.2 ^ 2 + z.1.1 ^ 2 + z.1.2 ^ 2))) ^ N *
          ((x : ℂ) - Complex.I * (z.2.1 - Real.sqrt (z.2.2 ^ 2 + z.1.1 ^ 2 + z.1.2 ^ 2))) ^ N)‖ ≤ _
    set r := Real.sqrt (z.2.2 ^ 2 + z.1.1 ^ 2 + z.1.2 ^ 2)
    have hr2 : r ^ 2 = z.2.2 ^ 2 + z.1.1 ^ 2 + z.1.2 ^ 2 := Real.sq_sqrt (by positivity)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_pow, norm_pow]
    have h0 := norm_sub_I_mul_prod_le x (z.2.1 + r) (z.2.1 - r)
    push_cast at h0
    rw [show ((z.2.1 + r) ^ 2 + (z.2.1 - r) ^ 2) / 2 = z.2.1 ^ 2 + r ^ 2 by ring] at h0
    have h1 := pow_le_pow_left₀ (norm_nonneg _) h0 N
    have h2 := pow_add_mul_exp_neg_le (N := N) (x ^ 2) (z.2.1 ^ 2 + r ^ 2) 1
      (sq_nonneg _) (by positivity) zero_lt_one
    simp only [inv_one, one_mul, mul_one] at h2
    have heq : z.2.1 ^ 2 + z.2.2 ^ 2 + z.1.1 ^ 2 + z.1.2 ^ 2 = z.2.1 ^ 2 + r ^ 2 := by
      rw [hr2]; ring
    rw [heq]
    calc (N : ℝ) ^ 2 / Real.pi ^ 2 * Real.exp (-(N : ℝ) * (z.2.1 ^ 2 + r ^ 2)) *
          ‖((x : ℂ) - Complex.I * ((z.2.1 : ℂ) + (r : ℂ))) *
            ((x : ℂ) - Complex.I * ((z.2.1 : ℂ) - (r : ℂ)))‖ ^ N
        ≤ (N : ℝ) ^ 2 / Real.pi ^ 2 *
            ((x ^ 2 + (z.2.1 ^ 2 + r ^ 2)) ^ N * Real.exp (-(N : ℝ) * (z.2.1 ^ 2 + r ^ 2))) := by
          have h1' :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(N : ℝ) * (z.2.1 ^ 2 + r ^ 2)))
          calc _ = (N : ℝ) ^ 2 / Real.pi ^ 2 *
                  (‖((x : ℂ) - Complex.I * ((z.2.1 : ℂ) + (r : ℂ))) *
                    ((x : ℂ) - Complex.I * ((z.2.1 : ℂ) - (r : ℂ)))‖ ^ N *
                    Real.exp (-(N : ℝ) * (z.2.1 ^ 2 + r ^ 2))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h1' (by positivity)
      _ ≤ (N : ℝ) ^ 2 / Real.pi ^ 2 *
            (((x ^ 2 + 1) * Real.exp 1) ^ N *
              Real.exp (-((N : ℝ) / 2) * (z.2.1 ^ 2 + r ^ 2))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((N : ℝ) ^ 2 / Real.pi ^ 2) * ((x ^ 2 + 1) * Real.exp 1) ^ N *
            Real.exp (-((N : ℝ) / 2) * z.1.1 ^ 2) *
            Real.exp (-((N : ℝ) / 2) * z.1.2 ^ 2) *
            (Real.exp (-((N : ℝ) / 2) * z.2.1 ^ 2) *
              Real.exp (-((N : ℝ) / 2) * z.2.2 ^ 2)) := by
          rw [← heq,
            show -((N : ℝ) / 2) * (z.2.1 ^ 2 + z.2.2 ^ 2 + z.1.1 ^ 2 + z.1.2 ^ 2) =
              -((N : ℝ) / 2) * z.1.1 ^ 2 + -((N : ℝ) / 2) * z.1.2 ^ 2 +
                (-((N : ℝ) / 2) * z.2.1 ^ 2 + -((N : ℝ) / 2) * z.2.2 ^ 2) by ring,
            Real.exp_add, Real.exp_add, Real.exp_add]; ring
  have hint_g3 : Integrable g3 (volume.prod volume) := by
    rw [← he3, integrable_map_measure hcont_g3.aestronglyMeasurable e3.measurable.aemeasurable]
    exact hint_g3_comp
  have hswap3 :
      (∫ w : ℝ × ℝ, ∫ p : ℝ × ℝ,
        (((N : ℝ) ^ 2 / Real.pi ^ 2) *
          Real.exp (-(N : ℝ) * (p.1 ^ 2 + p.2 ^ 2 + w.1 ^ 2 + w.2 ^ 2))) •
          (((x : ℂ) - Complex.I * (p.1 + Real.sqrt (p.2 ^ 2 + w.1 ^ 2 + w.2 ^ 2))) ^ N *
            ((x : ℂ) - Complex.I * (p.1 - Real.sqrt (p.2 ^ 2 + w.1 ^ 2 + w.2 ^ 2))) ^ N)) =
      ∫ s : ℝ, ∫ u : ℝ × ℝ × ℝ, g3 (s, u) := by
    rw [← integral_prod _ hint_g3, ← he3, integral_map_equiv e3,
      integral_prod (fun x ↦ g3 (e3 x)) hint_g3_comp]
    simp_rw [← Measure.volume_eq_prod ℝ ℝ]
    rfl
  rw [hswap3]
  have hinner_3 : ∀ s : ℝ,
      (∫ u : ℝ × ℝ × ℝ, g3 (s, u)) =
        ((4 * (N : ℝ) ^ 2 / Real.pi)) • ∫ r in Ioi (0 : ℝ),
          (r ^ 2 * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) •
            (((x : ℂ) - Complex.I * (s + r)) ^ N * ((x : ℂ) - Complex.I * (s - r)) ^ N) := by
    intro s
    let f : ℝ → ℂ := fun t ↦
      (((N : ℝ) ^ 2 / Real.pi ^ 2) * Real.exp (-(N : ℝ) * (s ^ 2 + t))) •
        (((x : ℂ) - Complex.I * (s + Real.sqrt t)) ^ N *
          ((x : ℂ) - Complex.I * (s - Real.sqrt t)) ^ N)
    have hf_cont : Continuous f := by dsimp only [f]; fun_prop
    have hf_int : Integrable (fun u : ℝ × ℝ × ℝ ↦ f (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)) volume := by
      obtain ⟨C, hCb⟩ := exists_exp_bound_gauss_poly hN x s
      refine Integrable.mono'
        ((integrable_exp_neg_mul_sum3_sq (by positivity : 0 < (N : ℝ) / 2)).const_mul
          (((N : ℝ) ^ 2 / Real.pi ^ 2) * Real.exp (-(N : ℝ) * s ^ 2) * C))
        (by fun_prop)
        (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [f]
      have hnn : 0 ≤ u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 := by positivity
      have hfac : (((x : ℂ) - Complex.I * (s + Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2))) ^ N *
          ((x : ℂ) - Complex.I * (s - Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2))) ^ N) =
          (((x : ℂ) - Complex.I * s) ^ 2 + ((u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 : ℝ) : ℂ)) ^ N := by
        rw [← mul_pow]; congr 1
        have hsq : (Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) : ℂ) ^ 2 =
            ((u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 : ℝ) : ℂ) := by
          exact_mod_cast Real.sq_sqrt hnn
        calc ((x : ℂ) - Complex.I * (s + Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2))) *
              ((x : ℂ) - Complex.I * (s - Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)))
            = ((x : ℂ) - Complex.I * s) ^ 2 -
                Complex.I ^ 2 * (Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) : ℂ) ^ 2 := by ring
          _ = ((x : ℂ) - Complex.I * s) ^ 2 + ((u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 : ℝ) : ℂ) := by
              rw [Complex.I_sq, hsq]; ring
      rw [hfac, show -(N : ℝ) * (s ^ 2 + (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)) =
          -(N : ℝ) * s ^ 2 + -(N : ℝ) * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) by ring, Real.exp_add]
      have hsm : ((N : ℝ) ^ 2 / Real.pi ^ 2 * (Real.exp (-(N : ℝ) * s ^ 2) *
          Real.exp (-(N : ℝ) * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)))) •
          (((x : ℂ) - Complex.I * s) ^ 2 + ((u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 : ℝ) : ℂ)) ^ N =
          ((N : ℝ) ^ 2 / Real.pi ^ 2 * Real.exp (-(N : ℝ) * s ^ 2)) •
            (Real.exp (-(N : ℝ) * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)) •
              (((x : ℂ) - Complex.I * s) ^ 2 +
                ((u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 : ℝ) : ℂ)) ^ N) := by
        rw [smul_smul]; congr 1; ring
      rw [hsm, norm_smul, Real.norm_of_nonneg (by positivity),
        mul_assoc ((N : ℝ) ^ 2 / Real.pi ^ 2 * Real.exp (-(N : ℝ) * s ^ 2)) C]
      exact mul_le_mul_of_nonneg_left (hCb _ hnn)
        (by positivity : 0 ≤ (N : ℝ) ^ 2 / Real.pi ^ 2 * Real.exp (-(N : ℝ) * s ^ 2))
    have h3 := integral_spherical_three hf_cont hf_int
    have hg3_eq : (fun u : ℝ × ℝ × ℝ ↦ g3 (s, u)) =
        fun u ↦ f (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) := by
      ext u; dsimp only [g3, f]; simp only [add_assoc]
    rw [hg3_eq, h3, ← integral_smul, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    dsimp only [f]
    rw [Real.sqrt_sq hr.le]
    simp only [smul_smul]
    congr 1; field_simp [Real.pi_ne_zero]
  simp_rw [hinner_3, integral_smul, integral_sr_Ioi_eq_gammaPairLaw 2 hN x, smul_smul]
  have hZ2 := ZAlpha_two hN
  have hconst :
      (4 * (N : ℝ) ^ 2 / Real.pi) * ((2 : ℝ) ^ (-((2 : ℕ) : ℤ) - 2) * ZAlpha ((2 : ℕ) : ℝ) N) =
        1 := by
    push_cast; rw [hZ2]; norm_num; field_simp; ring
  rw [hconst, one_smul]; norm_num

end Papers.arxiv_2608_26038
