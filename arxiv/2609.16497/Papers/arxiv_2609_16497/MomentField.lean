module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henock Mwanza Lubukayi, Mechack Kabanga
   Ntolo, "Locally calibrated and mesh-free inference for spatial point distributions:
   closed-form null, contamination law, and detectability threshold", arXiv:2609.16497 (v1),
   https://arxiv.org/abs/2609.16497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16497.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Exact Moment Field and First-Order Tweedie–Miyasawa Identity

This module formalizes the foundational properties of the local Gaussian moment field and the
first-order Tweedie–Miyasawa identity of Lubukayi and Ntolo (`arXiv:2609.16497v1`, Section 2):
symmetry and positive semidefiniteness of the locally weighted covariance matrix, non-negativity of
the dimensionless normalized covariance spectrum, strict positivity of the chi-squared truncation
correction factor, and the first-order gradient formula `μ_σ(x) - x = σ^2 ∇ log L(x, σ)`.
Second-order moment identities and potential convexity are formalized in `SecondOrderMoment.lean`.

## Main declarations

- `localCov_isSymm`, `localCov_isHermitian`, `localCov_posSemidef`: symmetry and positive
  semidefiniteness of `localCov K lam x`.
- `normalizedSpectrum_nonneg`, `normalizedSpectrumInc_nonneg`: non-negativity of normalized
  covariance eigenvalues.
- `truncFactor_pos`: strict positivity of the chi-squared truncation factor `C_d(τ)` for
  `1 ≤ d` and `0 < τ`.
- `hasGradientAt_smoothedIntensity`, `hasGradientAt_log_smoothedIntensity`,
  `localMean_sub_eq_smul_gradient_log_smoothedIntensity`: first-order Tweedie–Miyasawa identity
  `μ_σ(x) - x = σ^2 ∇ log L(x, σ)`.

## Source correspondence

- Section 2 (`main.tex:84-97`): `localCov_isSymm`, `localCov_isHermitian`, `localCov_posSemidef`.
- Section 2.1, Proposition 2.1 (`main.tex:100-110`): `hasGradientAt_smoothedIntensity`,
  `hasGradientAt_log_smoothedIntensity`, `localMean_sub_eq_smul_gradient_log_smoothedIntensity`.
- Section 2.2 (`main.tex:147-164`): `normalizedSpectrum_nonneg`, `normalizedSpectrumInc_nonneg`,
  `truncFactor_pos`.
-/

public section

noncomputable section

open Finset MeasureTheory Real Set
open scoped BigOperators ENNReal Gradient Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_16497

/-! ### 1. Symmetry, Positive Semidefiniteness, Spectrum, and Truncation Factor -/

section BasicProperties

variable {d : ℕ}

/-- The locally weighted covariance matrix `localCov K lam x` is symmetric. -/
theorem localCov_isSymm (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    (localCov K lam x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, localCov_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  ring

/-- The locally weighted covariance matrix `localCov K lam x` is Hermitian over `ℝ`. -/
theorem localCov_isHermitian (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    (localCov K lam x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (localCov_isSymm K lam x)

/-- When the kernel `K` is non-negative, `smoothedIntensity K lam x` is positive, and centered
coordinate second moments are integrable with respect to `lam`, the locally weighted covariance
matrix `localCov K lam x` is positive semidefinite. -/
theorem localCov_posSemidef {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hK : ∀ u, 0 ≤ K u) (hL : 0 < smoothedIntensity K lam x)
    (hint : ∀ i j : Fin d, Integrable
      (fun y ↦ K (x - y) * (y i - localMean K lam x i) * (y j - localMean K lam x j)) lam) :
    (localCov K lam x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨localCov_isHermitian K lam x, fun v ↦ ?_⟩
  set μ := localMean K lam x
  have hdot : star v ⬝ᵥ (localCov K lam x *ᵥ v) =
      (smoothedIntensity K lam x)⁻¹ *
        ∑ i : Fin d, ∑ j : Fin d,
          v i * v j * ∫ y, K (x - y) * (y i - μ i) * (y j - μ j) ∂lam := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, localCov_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdot]
  apply mul_nonneg (inv_nonneg.mpr hL.le)
  have hsum : (∑ i : Fin d, ∑ j : Fin d,
        v i * v j * ∫ y, K (x - y) * (y i - μ i) * (y j - μ j) ∂lam) =
      ∫ y, K (x - y) * (∑ i : Fin d, v i * (y i - μ i)) ^ 2 ∂lam := by
    have h1 : ∀ i : Fin d,
        (∑ j : Fin d, v i * v j * ∫ y, K (x - y) * (y i - μ i) * (y j - μ j) ∂lam) =
        ∫ y, ∑ j : Fin d, v i * v j * (K (x - y) * (y i - μ i) * (y j - μ j)) ∂lam := by
      intro i
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (v i * v j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
    simp_rw [h1]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (v i * v j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  exact integral_nonneg fun y ↦ mul_nonneg (hK (x - y)) (sq_nonneg _)

/-- Every dimensionless normalized covariance eigenvalue `s_i = λ_i(Σ) / σ^2` of a positive
semidefinite matrix is non-negative (Section 2.2). -/
theorem normalizedSpectrum_nonneg {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hPSD : Sigma.PosSemidef) {σ : ℝ} (hσ : 0 < σ) (i : Fin d) :
    0 ≤ normalizedSpectrum hPSD.1 σ i := by
  rw [normalizedSpectrum_def]
  exact div_nonneg (hPSD.eigenvalues_nonneg i) (by positivity)

/-- Every ascendingly ordered normalized covariance eigenvalue `s_{(k)} = λ_{(k)}(Σ) / σ^2`
of a positive semidefinite matrix is non-negative (Section 2.2). -/
theorem normalizedSpectrumInc_nonneg {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hPSD : Sigma.PosSemidef) {σ : ℝ} (hσ : 0 < σ) (k : Fin (Fintype.card (Fin d))) :
    0 ≤ normalizedSpectrumInc hPSD.1 σ k := by
  rw [normalizedSpectrumInc_def]
  exact div_nonneg (hPSD.eigenvaluesInc_nonneg k) (by positivity)

/-- For dimension `1 ≤ d` and truncation threshold `0 < τ`, the chi-squared truncation
correction factor `C_d(τ)` is strictly positive (Equation (3)). -/
theorem truncFactor_pos {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    0 < truncFactor d τ := by
  rw [truncFactor_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hnum : (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) + 2)).real (Set.Iic (τ ^ 2)) =
      TauCeti.regularizedGamma (((d : ℝ) + 2) / 2) ((1 / 2) * τ ^ 2) := by
    rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hd2_pos,
      TauCeti.Probability.measureReal_Iic_gammaMeasure (by positivity) (by positivity)]
  have hden : (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).real (Set.Iic (τ ^ 2)) =
      TauCeti.regularizedGamma ((d : ℝ) / 2) ((1 / 2) * τ ^ 2) := by
    rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hd_pos,
      TauCeti.Probability.measureReal_Iic_gammaMeasure (by positivity) (by positivity)]
  rw [hnum, hden]
  exact div_pos (TauCeti.regularizedGamma_pos (by positivity) (by positivity))
    (TauCeti.regularizedGamma_pos (by positivity) (by positivity))

end BasicProperties

/-! ### 2. First-Order Tweedie–Miyasawa Identity (Proposition 2.1, Equation (1)) -/

section FirstOrderTweedieMiyasawa

variable {d : ℕ}

private lemma pow_norm_mul_gaussianKernel_le_const {σ : ℝ} (hσ : 0 < σ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ k * gaussianKernel σ u ≤
      (2 * σ) ^ k * k.factorial * Real.exp 1 := by
  have hsigma2 : 0 < 2 * σ := by positivity
  set t := ‖u‖ / (2 * σ)
  have ht : 0 ≤ t := by positivity
  have hpow : ‖u‖ ^ k = (2 * σ) ^ k * t ^ k := by
    have hu : ‖u‖ = (2 * σ) * t := by dsimp [t]; field_simp
    rw [hu, mul_pow]
  have hfac : t ^ k ≤ (k.factorial : ℝ) * Real.exp t := by
    have h1 := Real.pow_div_factorial_le_exp t ht k
    have hfp : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rwa [div_le_iff₀ hfp, mul_comm] at h1
  have hexp_t : Real.exp t * gaussianKernel σ u ≤ Real.exp 1 := by
    rw [gaussianKernel_def, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg (t - 1)
    have ht2 : -‖u‖ ^ 2 / (2 * σ ^ 2) = -2 * t ^ 2 := by
      dsimp [t]; field_simp
    nlinarith [sq_nonneg t]
  calc ‖u‖ ^ k * gaussianKernel σ u
      = (2 * σ) ^ k * t ^ k * gaussianKernel σ u := by rw [hpow]
    _ ≤ (2 * σ) ^ k * ((k.factorial : ℝ) * Real.exp t) * gaussianKernel σ u := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hfac (by positivity)
        · exact (gaussianKernel_pos σ u).le
    _ = ((2 * σ) ^ k * k.factorial) * (Real.exp t * gaussianKernel σ u) := by ring
    _ ≤ ((2 * σ) ^ k * k.factorial) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hexp_t (by positivity)
    _ = (2 * σ) ^ k * k.factorial * Real.exp 1 := by ring

private lemma gaussianKernel_ball_le_two_mul {σ : ℝ} (hσ : 0 < σ) (k : ℕ)
    {x₀ z y : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.ball x₀ 1) :
    ‖z - y‖ ^ k * gaussianKernel σ (z - y) ≤
      ((4 * σ) ^ k * k.factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))) *
        gaussianKernel (2 * σ) (x₀ - y) := by
  have hzx : ‖x₀ - z‖ ≤ 1 := by
    rw [norm_sub_rev]
    exact (by simpa [dist_eq_norm] using hz : ‖z - x₀‖ < 1).le
  have hpow : ‖z - y‖ ^ k * gaussianKernel (√2 * σ) (z - y) ≤
      (4 * σ) ^ k * k.factorial * Real.exp 1 := by
    have hsqrt : 0 < √2 * σ := by positivity
    have hp := pow_norm_mul_gaussianKernel_le_const hsqrt k (z - y)
    have h4 : (2 * (√2 * σ)) ^ k ≤ (4 * σ) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      have hrt : √2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
      nlinarith
    exact hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity))
  have hsplit : gaussianKernel σ (z - y) =
      gaussianKernel (√2 * σ) (z - y) * Real.exp (-‖z - y‖ ^ 2 / (4 * σ ^ 2)) := by
    rw [gaussianKernel_def, gaussianKernel_def, ← Real.exp_add]
    congr 1
    have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    field_simp
    rw [hs2]
    ring
  have hsub : Real.exp (-‖z - y‖ ^ 2 / (4 * σ ^ 2)) ≤
      Real.exp (1 / (4 * σ ^ 2)) * gaussianKernel (2 * σ) (x₀ - y) := by
    rw [gaussianKernel_def, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hnorm : ‖x₀ - y‖ ^ 2 ≤ 2 * ‖z - y‖ ^ 2 + 2 * ‖x₀ - z‖ ^ 2 := by
      have htri : ‖x₀ - y‖ ≤ ‖z - y‖ + ‖x₀ - z‖ := by
        have heq : x₀ - y = (z - y) + (x₀ - z) := by abel
        rw [heq]
        exact norm_add_le _ _
      nlinarith [sq_nonneg (‖z - y‖ - ‖x₀ - z‖), norm_nonneg (x₀ - y)]
    have hxz2 : ‖x₀ - z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x₀ - z)]
    have hden : 0 < 8 * σ ^ 2 := by positivity
    have hmul : (-‖z - y‖ ^ 2 / (4 * σ ^ 2)) * (8 * σ ^ 2) ≤
        (1 / (4 * σ ^ 2) + -‖x₀ - y‖ ^ 2 / (2 * (2 * σ) ^ 2)) * (8 * σ ^ 2) := by
      have hl : (-‖z - y‖ ^ 2 / (4 * σ ^ 2)) * (8 * σ ^ 2) = -2 * ‖z - y‖ ^ 2 := by
        field_simp; ring
      have hr : (1 / (4 * σ ^ 2) + -‖x₀ - y‖ ^ 2 / (2 * (2 * σ) ^ 2)) * (8 * σ ^ 2) =
          2 - ‖x₀ - y‖ ^ 2 := by field_simp; ring
      rw [hl, hr]; linarith
    exact le_of_mul_le_mul_right hmul hden
  calc ‖z - y‖ ^ k * gaussianKernel σ (z - y)
      = (‖z - y‖ ^ k * gaussianKernel (√2 * σ) (z - y)) *
          Real.exp (-‖z - y‖ ^ 2 / (4 * σ ^ 2)) := by rw [hsplit]; ring
    _ ≤ ((4 * σ) ^ k * k.factorial * Real.exp 1) *
          (Real.exp (1 / (4 * σ ^ 2)) * gaussianKernel (2 * σ) (x₀ - y)) :=
        mul_le_mul hpow hsub (Real.exp_pos _).le (by positivity)
    _ = ((4 * σ) ^ k * k.factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))) *
          gaussianKernel (2 * σ) (x₀ - y) := by ring

private lemma hasGradientAt_gaussianKernel_sub {σ : ℝ} (hσ : 0 < σ)
    (y z : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun w ↦ gaussianKernel σ (w - y))
      ((σ ^ 2)⁻¹ • (gaussianKernel σ (z - y) • (y - z))) z := by
  have h1 : HasGradientAt (fun w ↦ ‖w - y‖ ^ 2) ((2 : ℝ) • (z - y)) z :=
    TauCeti.hasGradientAt_norm_sq_sub y z
  have h2 : HasGradientAt (fun w ↦ -‖w - y‖ ^ 2 / (2 * σ ^ 2)) ((σ ^ 2)⁻¹ • (y - z)) z := by
    have h2' : HasGradientAt (fun w ↦ -(2 * σ ^ 2)⁻¹ * ‖w - y‖ ^ 2)
        ((-(2 * σ ^ 2)⁻¹) • ((2 : ℝ) • (z - y))) z := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact h1.hasFDerivAt.const_smul (-(2 * σ ^ 2)⁻¹)
    have hfun : (fun w ↦ -‖w - y‖ ^ 2 / (2 * σ ^ 2)) =
        (fun w ↦ -(2 * σ ^ 2)⁻¹ * ‖w - y‖ ^ 2) := by
      ext w; ring
    have hvec : (-(2 * σ ^ 2)⁻¹) • ((2 : ℝ) • (z - y)) = (σ ^ 2)⁻¹ • (y - z) := by
      have hneg : y - z = (-1 : ℝ) • (z - y) := by
        rw [neg_one_smul, neg_sub]
      rw [hneg, smul_smul, smul_smul]
      congr 1
      have hσ2 : σ ^ 2 ≠ 0 := by positivity
      field_simp
    rwa [hfun, ← hvec]
  have h3 := (Real.hasDerivAt_exp (-‖z - y‖ ^ 2 / (2 * σ ^ 2))).comp_hasGradientAt
    (g := fun w ↦ -‖w - y‖ ^ 2 / (2 * σ ^ 2)) h2
  have hfun3 : (Real.exp ∘ fun w ↦ -‖w - y‖ ^ 2 / (2 * σ ^ 2)) =
      (fun w ↦ gaussianKernel σ (w - y)) := by
    ext w
    simp [gaussianKernel_def]
  have hvec3 : Real.exp (-‖z - y‖ ^ 2 / (2 * σ ^ 2)) • ((σ ^ 2)⁻¹ • (y - z)) =
      (σ ^ 2)⁻¹ • (gaussianKernel σ (z - y) • (y - z)) := by
    rw [← gaussianKernel_def, smul_comm]
  rwa [hfun3, hvec3] at h3

private lemma integrable_gaussianKernel_sub_of_mem_ball {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x₀ z : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x₀ - y)) lam)
    (hz : z ∈ Metric.ball x₀ 1) :
    Integrable (fun y ↦ gaussianKernel σ (z - y)) lam := by
  set C₀ : ℝ := (4 * σ) ^ 0 * (0 : ℕ).factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))
  refine (hint.const_mul C₀).mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by
      simp only [gaussianKernel_def]
      fun_prop))
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_of_nonneg (gaussianKernel_pos σ (z - y)).le]
    simpa [C₀] using gaussianKernel_ball_le_two_mul hσ 0 hz

private lemma integrable_gaussianKernel_sub_smul_sub_of_mem_ball {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x₀ z : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x₀ - y)) lam)
    (hz : z ∈ Metric.ball x₀ 1) :
    Integrable (fun y ↦ gaussianKernel σ (z - y) • (y - z)) lam := by
  set C₁ : ℝ := (4 * σ) ^ 1 * (1 : ℕ).factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))
  refine (hint.const_mul C₁).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    simp only [gaussianKernel_def]
    fun_prop
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_pos σ (z - y)).le,
      norm_sub_rev, mul_comm]
    simpa [C₁] using gaussianKernel_ball_le_two_mul hσ 1 hz

private lemma integrable_gaussianKernel_sub_smul_of_mem_ball {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x₀ z : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x₀ - y)) lam)
    (hz : z ∈ Metric.ball x₀ 1) :
    Integrable (fun y ↦ gaussianKernel σ (z - y) • y) lam := by
  have h1 := integrable_gaussianKernel_sub_smul_sub_of_mem_ball hσ hint hz
  have h2 := (integrable_gaussianKernel_sub_of_mem_ball hσ hint hz).smul_const z
  have heq : (fun y ↦ gaussianKernel σ (z - y) • y) =
      fun y ↦ gaussianKernel σ (z - y) • (y - z) + gaussianKernel σ (z - y) • z := by
    ext y
    rw [← smul_add, sub_add_cancel]
  rw [heq]
  exact h1.add h2

private lemma hasGradientAt_smoothedIntensity_of_mem_ball {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x₀ z : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x₀ - y)) lam)
    (hz : z ∈ Metric.ball x₀ 1) :
    HasGradientAt (smoothedIntensity (gaussianKernel σ) lam)
      ((σ ^ 2)⁻¹ • ∫ y, gaussianKernel σ (z - y) • (y - z) ∂lam) z := by
  set C₁ : ℝ := (4 * σ) ^ 1 * (1 : ℕ).factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w y ↦ gaussianKernel σ (w - y)
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun w y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
      ((σ ^ 2)⁻¹ • (gaussianKernel σ (w - y) • (y - w)))
  have hF_meas : ∀ᶠ w in nhds z, AEStronglyMeasurable (F w) lam := by
    refine Filter.Eventually.of_forall fun w ↦ Continuous.aestronglyMeasurable ?_
    simp only [F, gaussianKernel_def]
    fun_prop
  have hF_int : Integrable (F z) lam :=
    integrable_gaussianKernel_sub_of_mem_ball hσ hint hz
  have hF'_meas : AEStronglyMeasurable (F' z) lam := by
    refine Continuous.aestronglyMeasurable ?_
    simp only [F', gaussianKernel_def]
    fun_prop
  have h_bound : ∀ᵐ y ∂lam, ∀ w ∈ Metric.ball x₀ 1,
      ‖F' w y‖ ≤ (σ ^ 2)⁻¹ * C₁ * gaussianKernel (2 * σ) (x₀ - y) := by
    refine Filter.Eventually.of_forall fun y w hw ↦ ?_
    simp only [F', LinearIsometryEquiv.norm_map, norm_smul, norm_inv, Real.norm_of_nonneg
      (sq_nonneg σ), Real.norm_of_nonneg (gaussianKernel_pos σ (w - y)).le]
    have hb := gaussianKernel_ball_le_two_mul hσ 1 hw (y := y)
    dsimp only [C₁]
    simp only [pow_one] at hb ⊢
    calc (σ ^ 2)⁻¹ * (gaussianKernel σ (w - y) * ‖y - w‖)
        = (σ ^ 2)⁻¹ * (‖w - y‖ * gaussianKernel σ (w - y)) := by rw [norm_sub_rev]; ring
      _ ≤ (σ ^ 2)⁻¹ * ((4 * σ * (1 : ℕ).factorial * Real.exp 1 *
            Real.exp (1 / (4 * σ ^ 2))) * gaussianKernel (2 * σ) (x₀ - y)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (σ ^ 2)⁻¹ * (4 * σ * (1 : ℕ).factorial * Real.exp 1 *
            Real.exp (1 / (4 * σ ^ 2))) * gaussianKernel (2 * σ) (x₀ - y) := by ring
  have h_diff : ∀ᵐ y ∂lam, ∀ w ∈ Metric.ball x₀ 1, HasFDerivAt (F · y) (F' w y) w :=
    Filter.Eventually.of_forall fun y w _ ↦ (hasGradientAt_gaussianKernel_sub hσ y w).hasFDerivAt
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.isOpen_ball.mem_nhds hz) hF_meas hF_int hF'_meas h_bound
    (hint.const_mul ((σ ^ 2)⁻¹ * C₁)) h_diff
  have hcomm : (∫ y, F' z y ∂lam) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        ((σ ^ 2)⁻¹ • ∫ y, gaussianKernel σ (z - y) • (y - z) ∂lam) := by
    have h1 := ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv).integral_comp_comm (μ := lam)
        (fun y ↦ (σ ^ 2)⁻¹ • (gaussianKernel σ (z - y) • (y - z)))
    rw [integral_smul] at h1
    exact h1
  have hfun : (fun w ↦ ∫ y, F w y ∂lam) = smoothedIntensity (gaussianKernel σ) lam := by
    ext w
    rw [smoothedIntensity_def]
  rw [hfun, hcomm] at hfderiv
  exact hasGradientAt_iff_hasFDerivAt.mpr hfderiv

/-- First-order gradient of the Gaussian-smoothed intensity `L(x, σ)`
(Proposition 2.1). -/
theorem hasGradientAt_smoothedIntensity {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam) :
    HasGradientAt (smoothedIntensity (gaussianKernel σ) lam)
      ((σ ^ 2)⁻¹ • ∫ y, gaussianKernel σ (x - y) • (y - x) ∂lam) x :=
  hasGradientAt_smoothedIntensity_of_mem_ball hσ hint (Metric.mem_ball_self zero_lt_one)

private lemma hasGradientAt_log_smoothedIntensity_of_mem_ball {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x₀ z : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x₀ - y)) lam)
    (hz : z ∈ Metric.ball x₀ 1)
    (hLz : 0 < smoothedIntensity (gaussianKernel σ) lam z) :
    HasGradientAt (fun w ↦ Real.log (smoothedIntensity (gaussianKernel σ) lam w))
      ((σ ^ 2)⁻¹ • (localMean (gaussianKernel σ) lam z - z)) z := by
  have hL_grad := hasGradientAt_smoothedIntensity_of_mem_ball hσ hint hz
  have hlog := (Real.hasDerivAt_log hLz.ne').comp_hasGradientAt hL_grad
  have hfun : (Real.log ∘ smoothedIntensity (gaussianKernel σ) lam) =
      fun w ↦ Real.log (smoothedIntensity (gaussianKernel σ) lam w) := rfl
  rw [hfun] at hlog
  have h1 := integrable_gaussianKernel_sub_smul_of_mem_ball hσ hint hz
  have h2 := (integrable_gaussianKernel_sub_of_mem_ball hσ hint hz).smul_const z
  have hsplit : (∫ y, gaussianKernel σ (z - y) • (y - z) ∂lam) =
      (∫ y, gaussianKernel σ (z - y) • y ∂lam) -
        smoothedIntensity (gaussianKernel σ) lam z • z := by
    have heq : (fun y ↦ gaussianKernel σ (z - y) • (y - z)) =
        fun y ↦ gaussianKernel σ (z - y) • y - gaussianKernel σ (z - y) • z := by
      ext y; rw [smul_sub]
    rw [heq, integral_sub h1 h2, integral_smul_const, smoothedIntensity_def]
  have hvec : (smoothedIntensity (gaussianKernel σ) lam z)⁻¹ •
        ((σ ^ 2)⁻¹ • ∫ y, gaussianKernel σ (z - y) • (y - z) ∂lam) =
      (σ ^ 2)⁻¹ • (localMean (gaussianKernel σ) lam z - z) := by
    rw [hsplit, smul_comm, smul_sub, localMean_def, smul_smul,
      inv_mul_cancel₀ hLz.ne', one_smul]
  rwa [hvec] at hlog

/-- Gradient of the log smoothed intensity `log L(x, σ)` (Proposition 2.1). -/
theorem hasGradientAt_log_smoothedIntensity {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam)
    (hL : 0 < smoothedIntensity (gaussianKernel σ) lam x) :
    HasGradientAt (fun z ↦ Real.log (smoothedIntensity (gaussianKernel σ) lam z))
      ((σ ^ 2)⁻¹ • (localMean (gaussianKernel σ) lam x - x)) x :=
  hasGradientAt_log_smoothedIntensity_of_mem_ball hσ hint (Metric.mem_ball_self zero_lt_one) hL

/-- First-order Tweedie–Miyasawa identity `μ_σ(x) - x = σ^2 ∇ log L(x, σ)`
(Equation (1), Proposition 2.1). -/
theorem localMean_sub_eq_smul_gradient_log_smoothedIntensity {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam)
    (hL : 0 < smoothedIntensity (gaussianKernel σ) lam x) :
    localMean (gaussianKernel σ) lam x - x =
      σ ^ 2 • gradient (fun z ↦ Real.log (smoothedIntensity (gaussianKernel σ) lam z)) x := by
  rw [(hasGradientAt_log_smoothedIntensity hσ hint hL).gradient, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

end FirstOrderTweedieMiyasawa

end Papers.arxiv_2609_16497
