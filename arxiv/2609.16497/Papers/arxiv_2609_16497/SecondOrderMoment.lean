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

public import Papers.arxiv_2609_16497.MomentField
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Second-Order Tweedie–Miyasawa Identity and Potential Convexity

This module formalizes the second-order Tweedie–Miyasawa (Gribonval) identity, spatial Hessian
lower bound, empirical-Bayes potential convexity, and mean-shift monotonicity of Lubukayi and
Ntolo (`arXiv:2609.16497v1`, Section 2.1, Proposition 2.1).

## Main declarations

- `spatialHessian`, `tweediePotential`: spatial Hessian matrix `H(f)(x)` and empirical-Bayes
  potential `Φ_σ(x) = (1 / 2) * ‖x‖^2 + σ^2 * log L(x, σ)`.
- `localCov_eq_smul_one_add_smul_spatialHessian`: second-order Tweedie–Miyasawa (Gribonval)
  identity `Σ_σ(x) = σ^2 I + σ^4 H(log L)(x, σ)` (Equation (2)).
- `neg_inv_sq_smul_one_le_spatialHessian_log_smoothedIntensity`: Hessian lower bound
  `-σ⁻² I ≤ H(log L)(x, σ)` in `MatrixOrder`.
- `hasGradientAt_tweediePotential`, `gradient_tweediePotential`, `convexOn_tweediePotential`,
  `localMean_monotone`: potential gradient `∇ Φ_σ = μ_σ`, convexity of `Φ_σ`, and monotonicity of
  the mean-shift map `μ_σ`.

## Source correspondence

- Section 2.1, Proposition 2.1 (`main.tex:100-120`): `spatialHessian`, `tweediePotential`,
  `localCov_eq_smul_one_add_smul_spatialHessian`,
  `neg_inv_sq_smul_one_le_spatialHessian_log_smoothedIntensity`,
  `hasGradientAt_tweediePotential`, `gradient_tweediePotential`, `convexOn_tweediePotential`,
  `localMean_monotone`.
-/

public section

noncomputable section

open Finset MeasureTheory Real Set
open scoped BigOperators ENNReal Gradient Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_16497

/-! ### 1. Spatial Hessian, Empirical-Bayes Potential, and Second-Order Identities -/

section SecondOrderTweedieMiyasawa

variable {d : ℕ}

/-- Spatial Hessian matrix `(H(f)(x))_{ij} = ∂_j ∂_i f(x)` on `EuclideanSpace ℝ (Fin d)`
(Proposition 2.1). -/
def spatialHessian (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)

/-- Definitional unfolding of `spatialHessian`. -/
lemma spatialHessian_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialHessian f x = Matrix.of fun i j ↦
      fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := by
  unfold spatialHessian; rfl

@[simp]
lemma spatialHessian_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    spatialHessian f x i j =
      fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := by
  unfold spatialHessian; rfl

/-- Empirical-Bayes / mean-shift potential
`Φ_σ(x) = (1 / 2) * ‖x‖^2 + σ^2 * log L(x, σ)` (Proposition 2.1). -/
def tweediePotential (lam : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ‖x‖ ^ 2 + σ ^ 2 * Real.log (smoothedIntensity (gaussianKernel σ) lam x)

/-- Definitional unfolding of `tweediePotential`. -/
lemma tweediePotential_def (lam : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tweediePotential lam σ x =
      (1 / 2) * ‖x‖ ^ 2 + σ ^ 2 * Real.log (smoothedIntensity (gaussianKernel σ) lam x) := by
  unfold tweediePotential; rfl

private lemma pow_norm_mul_gaussianKernel_le_const {σ : ℝ} (hσ : 0 < σ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ k * gaussianKernel σ u ≤ (2 * σ) ^ k * k.factorial * Real.exp 1 := by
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
    have ht2 : -‖u‖ ^ 2 / (2 * σ ^ 2) = -2 * t ^ 2 := by dsimp [t]; field_simp
    nlinarith [sq_nonneg t]
  calc ‖u‖ ^ k * gaussianKernel σ u
      = ((2 * σ) ^ k * t ^ k) * gaussianKernel σ u := by rw [hpow]
    _ ≤ ((2 * σ) ^ k * ((k.factorial : ℝ) * Real.exp t)) * gaussianKernel σ u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity))
          (gaussianKernel_pos σ u).le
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
    rw [norm_sub_rev]; exact (by simpa [dist_eq_norm] using hz : ‖z - x₀‖ < 1).le
  have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hpow : ‖z - y‖ ^ k * gaussianKernel (√2 * σ) (z - y) ≤
      (4 * σ) ^ k * k.factorial * Real.exp 1 := by
    have h4 : (2 * (√2 * σ)) ^ k ≤ (4 * σ) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      have hrt : √2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
      nlinarith
    exact (pow_norm_mul_gaussianKernel_le_const (by positivity) k (z - y)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity))
  have hsplit : gaussianKernel σ (z - y) =
      gaussianKernel (√2 * σ) (z - y) * Real.exp (-‖z - y‖ ^ 2 / (4 * σ ^ 2)) := by
    rw [gaussianKernel_def, gaussianKernel_def, ← Real.exp_add]; congr 1
    field_simp; rw [hs2]; ring
  have hsub : Real.exp (-‖z - y‖ ^ 2 / (4 * σ ^ 2)) ≤
      Real.exp (1 / (4 * σ ^ 2)) * gaussianKernel (2 * σ) (x₀ - y) := by
    rw [gaussianKernel_def, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have htri : ‖x₀ - y‖ ≤ ‖z - y‖ + ‖x₀ - z‖ := by
      rw [add_comm]
      simpa [sub_add_sub_cancel'] using norm_add_le (x₀ - z) (z - y)
    have hnorm : ‖x₀ - y‖ ^ 2 ≤ 2 * ‖z - y‖ ^ 2 + 2 := by
      nlinarith [sq_nonneg (‖z - y‖ - ‖x₀ - z‖), norm_nonneg (x₀ - y), norm_nonneg (x₀ - z)]
    have hmul : (-‖z - y‖ ^ 2 / (4 * σ ^ 2)) * (8 * σ ^ 2) ≤
        (1 / (4 * σ ^ 2) + -‖x₀ - y‖ ^ 2 / (2 * (2 * σ) ^ 2)) * (8 * σ ^ 2) := by
      have hl : (-‖z - y‖ ^ 2 / (4 * σ ^ 2)) * (8 * σ ^ 2) = -2 * ‖z - y‖ ^ 2 := by
        field_simp; ring
      have hr : (1 / (4 * σ ^ 2) + -‖x₀ - y‖ ^ 2 / (2 * (2 * σ) ^ 2)) * (8 * σ ^ 2) =
          2 - ‖x₀ - y‖ ^ 2 := by field_simp; ring
      rw [hl, hr]; linarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  calc ‖z - y‖ ^ k * gaussianKernel σ (z - y)
      = (‖z - y‖ ^ k * gaussianKernel (√2 * σ) (z - y)) *
          Real.exp (-‖z - y‖ ^ 2 / (4 * σ ^ 2)) := by rw [hsplit]; ring
    _ ≤ ((4 * σ) ^ k * k.factorial * Real.exp 1) *
          (Real.exp (1 / (4 * σ ^ 2)) * gaussianKernel (2 * σ) (x₀ - y)) :=
        mul_le_mul hpow hsub (Real.exp_pos _).le (by positivity)
    _ = ((4 * σ) ^ k * k.factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))) *
          gaussianKernel (2 * σ) (x₀ - y) := by ring

private lemma integrable_gaussianKernel_of_mem_ball {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x₀ z : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x₀ - y)) lam)
    (hz : z ∈ Metric.ball x₀ 1) :
    Integrable (fun y ↦ gaussianKernel σ (z - y)) lam := by
  set C₀ : ℝ := (4 * σ) ^ 0 * (0 : ℕ).factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))
  refine (hint.const_mul C₀).mono'
    (Continuous.aestronglyMeasurable (by simp only [gaussianKernel_def]; fun_prop))
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianKernel_pos σ (z - y)).le]
  simpa [C₀] using gaussianKernel_ball_le_two_mul hσ 0 hz

private lemma integrable_gaussianKernel_mul_coord_sub_of_mem_ball {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x₀ z : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x₀ - y)) lam)
    (hz : z ∈ Metric.ball x₀ 1) (i : Fin d) :
    Integrable (fun y ↦ gaussianKernel σ (z - y) * (y i - z i)) lam := by
  set C₁ : ℝ := (4 * σ) ^ 1 * (1 : ℕ).factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))
  refine (hint.const_mul C₁).mono'
    (Continuous.aestronglyMeasurable (by simp only [gaussianKernel_def]; fun_prop))
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have hi : |y i - z i| ≤ ‖z - y‖ := by
    rw [norm_sub_rev]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) i
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_pos σ (z - y)).le, mul_comm]
  exact (mul_le_mul_of_nonneg_right hi (gaussianKernel_pos σ (z - y)).le).trans
    (by simpa [C₁] using gaussianKernel_ball_le_two_mul hσ 1 hz)

private lemma integrable_gaussianKernel_mul_sub_sq {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam) (i j : Fin d) :
    Integrable (fun y ↦ gaussianKernel σ (x - y) * (y i - x i) * (y j - x j)) lam := by
  set C₂ : ℝ := (4 * σ) ^ 2 * (2 : ℕ).factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))
  refine (hint.const_mul C₂).mono'
    (Continuous.aestronglyMeasurable (by simp only [gaussianKernel_def]; fun_prop))
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have hi : |y i - x i| ≤ ‖x - y‖ := by
    rw [norm_sub_rev]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
  have hj : |y j - x j| ≤ ‖x - y‖ := by
    rw [norm_sub_rev]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) j
  have hkpos : 0 ≤ gaussianKernel σ (x - y) := (gaussianKernel_pos σ (x - y)).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hkpos]
  calc gaussianKernel σ (x - y) * |y i - x i| * |y j - x j|
      ≤ gaussianKernel σ (x - y) * ‖x - y‖ * ‖x - y‖ := by gcongr
    _ = ‖x - y‖ ^ 2 * gaussianKernel σ (x - y) := by ring
    _ ≤ C₂ * gaussianKernel (2 * σ) (x - y) :=
        gaussianKernel_ball_le_two_mul hσ 2 (Metric.mem_ball_self zero_lt_one)

private lemma integrable_centered_second_moment {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam) (i j : Fin d) :
    Integrable
      (fun y ↦ gaussianKernel σ (x - y) *
        (y i - localMean (gaussianKernel σ) lam x i) *
        (y j - localMean (gaussianKernel σ) lam x j)) lam := by
  set cᵢ : ℝ := localMean (gaussianKernel σ) lam x i - x i
  set cⱼ : ℝ := localMean (gaussianKernel σ) lam x j - x j
  have h0 := integrable_gaussianKernel_of_mem_ball hσ hint (Metric.mem_ball_self zero_lt_one)
  have h1 := integrable_gaussianKernel_mul_coord_sub_of_mem_ball hσ hint
    (Metric.mem_ball_self zero_lt_one) i
  have h2 := integrable_gaussianKernel_mul_coord_sub_of_mem_ball hσ hint
    (Metric.mem_ball_self zero_lt_one) j
  have h12 := integrable_gaussianKernel_mul_sub_sq hσ hint i j
  have heq : (fun y ↦ gaussianKernel σ (x - y) *
        (y i - localMean (gaussianKernel σ) lam x i) *
        (y j - localMean (gaussianKernel σ) lam x j)) =
      fun y ↦ (gaussianKernel σ (x - y) * (y i - x i) * (y j - x j) -
        cⱼ * (gaussianKernel σ (x - y) * (y i - x i))) -
        (cᵢ * (gaussianKernel σ (x - y) * (y j - x j)) -
        (cᵢ * cⱼ) * gaussianKernel σ (x - y)) := by
    ext y; dsimp only [cᵢ, cⱼ]; ring
  rw [heq]
  exact (h12.sub (h1.const_mul cⱼ)).sub ((h2.const_mul cᵢ).sub (h0.const_mul (cᵢ * cⱼ)))

private lemma hasGradientAt_gaussianKernel_sub {σ : ℝ} (hσ : 0 < σ)
    (y z : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun w ↦ gaussianKernel σ (w - y))
      ((σ ^ 2)⁻¹ • (gaussianKernel σ (z - y) • (y - z))) z := by
  have h1 := TauCeti.hasGradientAt_norm_sq_sub y z
  have h2 : HasGradientAt (fun w ↦ -‖w - y‖ ^ 2 / (2 * σ ^ 2)) ((σ ^ 2)⁻¹ • (y - z)) z := by
    have h2' : HasGradientAt (fun w ↦ -(2 * σ ^ 2)⁻¹ * ‖w - y‖ ^ 2)
        ((-(2 * σ ^ 2)⁻¹) • ((2 : ℝ) • (z - y))) z := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact h1.hasFDerivAt.const_smul (-(2 * σ ^ 2)⁻¹)
    have hvec : (-(2 * σ ^ 2)⁻¹) • ((2 : ℝ) • (z - y)) = (σ ^ 2)⁻¹ • (y - z) := by
      rw [show y - z = (-1 : ℝ) • (z - y) by rw [neg_one_smul, neg_sub], smul_smul, smul_smul]
      congr 1; have hσ2 : σ ^ 2 ≠ 0 := by positivity
      field_simp
    rwa [show (fun w ↦ -‖w - y‖ ^ 2 / (2 * σ ^ 2)) =
      (fun w ↦ -(2 * σ ^ 2)⁻¹ * ‖w - y‖ ^ 2) by ext w; ring, ← hvec]
  have h3 := (Real.hasDerivAt_exp (-‖z - y‖ ^ 2 / (2 * σ ^ 2))).comp_hasGradientAt
    (g := fun w ↦ -‖w - y‖ ^ 2 / (2 * σ ^ 2)) h2
  have hvec3 : Real.exp (-‖z - y‖ ^ 2 / (2 * σ ^ 2)) • ((σ ^ 2)⁻¹ • (y - z)) =
      (σ ^ 2)⁻¹ • (gaussianKernel σ (z - y) • (y - z)) := by rw [← gaussianKernel_def, smul_comm]
  rwa [show (Real.exp ∘ fun w ↦ -‖w - y‖ ^ 2 / (2 * σ ^ 2)) =
    (fun w ↦ gaussianKernel σ (w - y)) by ext w; simp [gaussianKernel_def], hvec3] at h3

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
  have h_bound : ∀ᵐ y ∂lam, ∀ w ∈ Metric.ball x₀ 1,
      ‖F' w y‖ ≤ (σ ^ 2)⁻¹ * C₁ * gaussianKernel (2 * σ) (x₀ - y) := by
    refine Filter.Eventually.of_forall fun y w hw ↦ ?_
    simp only [F', LinearIsometryEquiv.norm_map, norm_smul, norm_inv, Real.norm_of_nonneg
      (sq_nonneg σ), Real.norm_of_nonneg (gaussianKernel_pos σ (w - y)).le]
    have hb := gaussianKernel_ball_le_two_mul hσ 1 hw (y := y)
    dsimp only [C₁]; simp only [pow_one] at hb ⊢
    calc (σ ^ 2)⁻¹ * (gaussianKernel σ (w - y) * ‖y - w‖)
        = (σ ^ 2)⁻¹ * (‖w - y‖ * gaussianKernel σ (w - y)) := by rw [norm_sub_rev]; ring
      _ ≤ (σ ^ 2)⁻¹ * ((4 * σ * (1 : ℕ).factorial * Real.exp 1 *
            Real.exp (1 / (4 * σ ^ 2))) * gaussianKernel (2 * σ) (x₀ - y)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (σ ^ 2)⁻¹ * (4 * σ * (1 : ℕ).factorial * Real.exp 1 *
            Real.exp (1 / (4 * σ ^ 2))) * gaussianKernel (2 * σ) (x₀ - y) := by ring
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.isOpen_ball.mem_nhds hz)
    (Filter.Eventually.of_forall fun w ↦
      Continuous.aestronglyMeasurable (by simp only [gaussianKernel_def]; fun_prop))
    (integrable_gaussianKernel_of_mem_ball hσ hint hz)
    (Continuous.aestronglyMeasurable (by simp only [F', gaussianKernel_def]; fun_prop))
    h_bound (hint.const_mul ((σ ^ 2)⁻¹ * C₁))
    (Filter.Eventually.of_forall fun y w _ ↦ (hasGradientAt_gaussianKernel_sub hσ y w).hasFDerivAt)
  have hcomm : (∫ y, F' z y ∂lam) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        ((σ ^ 2)⁻¹ • ∫ y, gaussianKernel σ (z - y) • (y - z) ∂lam) := by
    have h1 := ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv).integral_comp_comm (μ := lam)
        (fun y ↦ (σ ^ 2)⁻¹ • (gaussianKernel σ (z - y) • (y - z)))
    rwa [integral_smul] at h1
  have hfun : (fun w ↦ ∫ y, F w y ∂lam) = smoothedIntensity (gaussianKernel σ) lam := by
    ext w; rw [smoothedIntensity_def]
  rw [hfun, hcomm] at hfderiv
  exact hasGradientAt_iff_hasFDerivAt.mpr hfderiv

private lemma localMean_coord_sub_eq_of_mem_ball {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x₀ z : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x₀ - y)) lam)
    (hz : z ∈ Metric.ball x₀ 1)
    (hLz : 0 < smoothedIntensity (gaussianKernel σ) lam z) (i : Fin d) :
    localMean (gaussianKernel σ) lam z i - z i =
      (smoothedIntensity (gaussianKernel σ) lam z)⁻¹ *
        ∫ y, gaussianKernel σ (z - y) * (y i - z i) ∂lam := by
  rw [localMean_def, PiLp.smul_apply, smul_eq_mul]
  have hint_smul : Integrable (fun y ↦ gaussianKernel σ (z - y) • y) lam := by
    have h1 : Integrable (fun y ↦ gaussianKernel σ (z - y) • (y - z)) lam := by
      set C₁ : ℝ := (4 * σ) ^ 1 * (1 : ℕ).factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))
      refine (hint.const_mul C₁).mono'
        (Continuous.aestronglyMeasurable (by simp only [gaussianKernel_def]; fun_prop))
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_pos σ (z - y)).le, norm_sub_rev, mul_comm]
      simpa [C₁] using gaussianKernel_ball_le_two_mul hσ 1 hz
    refine (h1.add ((integrable_gaussianKernel_of_mem_ball hσ hint hz).smul_const z)).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [smul_sub]
  have hcomm : (∫ y, gaussianKernel σ (z - y) • y ∂lam) i =
      ∫ y, gaussianKernel σ (z - y) * y i ∂lam := by
    simpa using ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
      hint_smul).symm
  have h1 : Integrable (fun y ↦ gaussianKernel σ (z - y) * y i) lam := by
    simpa using (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hint_smul
  have h2 : Integrable (fun y ↦ gaussianKernel σ (z - y) * z i) lam :=
    (integrable_gaussianKernel_of_mem_ball hσ hint hz).mul_const (z i)
  have hconst : smoothedIntensity (gaussianKernel σ) lam z * z i =
      ∫ y, gaussianKernel σ (z - y) * z i ∂lam := by
    rw [smoothedIntensity_def, ← integral_mul_const]
  have hzi : z i = (smoothedIntensity (gaussianKernel σ) lam z)⁻¹ *
      ∫ y, gaussianKernel σ (z - y) * z i ∂lam := by
    rw [← hconst, ← mul_assoc, inv_mul_cancel₀ hLz.ne', one_mul]
  conv_lhs => rw [hcomm, hzi]
  rw [← mul_sub, ← integral_sub (f := fun y ↦ gaussianKernel σ (z - y) * y i)
    (g := fun y ↦ gaussianKernel σ (z - y) * z i) h1 h2]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); ring

private lemma fderiv_log_smoothedIntensity_single_of_mem_ball {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x₀ z : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x₀ - y)) lam)
    (hz : z ∈ Metric.ball x₀ 1)
    (hLz : 0 < smoothedIntensity (gaussianKernel σ) lam z) (i : Fin d) :
    fderiv ℝ (fun w ↦ Real.log (smoothedIntensity (gaussianKernel σ) lam w)) z
        (EuclideanSpace.single i 1) =
      (σ ^ 2)⁻¹ * ((smoothedIntensity (gaussianKernel σ) lam z)⁻¹ *
        ∫ y, gaussianKernel σ (z - y) * (y i - z i) ∂lam) := by
  have hL_grad := hasGradientAt_smoothedIntensity_of_mem_ball hσ hint hz
  have hlog := (Real.hasDerivAt_log hLz.ne').comp_hasGradientAt hL_grad
  change fderiv ℝ (Real.log ∘ smoothedIntensity (gaussianKernel σ) lam) z
      (EuclideanSpace.single i 1) = _
  rw [hlog.hasFDerivAt.fderiv]
  change inner ℝ ((smoothedIntensity (gaussianKernel σ) lam z)⁻¹ •
      ((σ ^ 2)⁻¹ • ∫ y, gaussianKernel σ (z - y) • (y - z) ∂lam))
    (EuclideanSpace.single i 1) = _
  rw [EuclideanSpace.inner_single_right]
  simp only [starRingEnd_apply, star_trivial, one_mul, PiLp.smul_apply, smul_eq_mul]
  have hint_smul : Integrable (fun y ↦ gaussianKernel σ (z - y) • (y - z)) lam := by
    set C₁ : ℝ := (4 * σ) ^ 1 * (1 : ℕ).factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))
    refine (hint.const_mul C₁).mono'
      (Continuous.aestronglyMeasurable (by simp only [gaussianKernel_def]; fun_prop))
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_pos σ (z - y)).le, norm_sub_rev, mul_comm]
    simpa [C₁] using gaussianKernel_ball_le_two_mul hσ 1 hz
  have hcomm : (∫ y, gaussianKernel σ (z - y) • (y - z) ∂lam) i =
      ∫ y, gaussianKernel σ (z - y) * (y i - z i) ∂lam := by
    simpa using ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
      hint_smul).symm
  rw [hcomm]; ring

private lemma hasFDerivAt_integral_kernel_mul_sub {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam) (i : Fin d) :
    ∃ dI : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      HasFDerivAt (fun w ↦ ∫ y, gaussianKernel σ (w - y) * (y i - w i) ∂lam) dI x ∧
      ∀ j : Fin d, dI (EuclideanSpace.single j 1) =
        (σ ^ 2)⁻¹ * ∫ y, gaussianKernel σ (x - y) * (y i - x i) * (y j - x j) ∂lam -
          (1 : Matrix (Fin d) (Fin d) ℝ) i j * smoothedIntensity (gaussianKernel σ) lam x := by
  set C₀ : ℝ := (4 * σ) ^ 0 * (0 : ℕ).factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))
  set C₂ : ℝ := (4 * σ) ^ 2 * (2 : ℕ).factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w y ↦ gaussianKernel σ (w - y) * (y i - w i)
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun w y ↦
      (y i - w i) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((σ ^ 2)⁻¹ • (gaussianKernel σ (w - y) • (y - w)))) -
      gaussianKernel σ (w - y) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hF'_meas : AEStronglyMeasurable (F' x) lam :=
    Continuous.aestronglyMeasurable (by simp only [F', gaussianKernel_def]; fun_prop)
  have hproj_norm : ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simpa [one_mul] using PiLp.norm_apply_le v i
  have h_bound : ∀ᵐ y ∂lam, ∀ w ∈ Metric.ball x 1,
      ‖F' w y‖ ≤ ((σ ^ 2)⁻¹ * C₂ + C₀) * gaussianKernel (2 * σ) (x - y) := by
    refine Filter.Eventually.of_forall fun y w hw ↦ ?_
    have h1 : ‖(y i - w i) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          ((σ ^ 2)⁻¹ • (gaussianKernel σ (w - y) • (y - w))))‖ ≤
        (σ ^ 2)⁻¹ * (‖w - y‖ ^ 2 * gaussianKernel σ (w - y)) := by
      rw [norm_smul, LinearIsometryEquiv.norm_map, norm_smul, norm_smul,
        Real.norm_eq_abs, norm_inv, Real.norm_of_nonneg (sq_nonneg σ),
        Real.norm_of_nonneg (gaussianKernel_pos σ (w - y)).le]
      have hcoord : |y i - w i| ≤ ‖w - y‖ := by
        simpa [Real.norm_eq_abs, norm_sub_rev] using PiLp.norm_apply_le (y - w) i
      rw [norm_sub_rev]
      have hkpos : 0 ≤ (σ ^ 2)⁻¹ * (gaussianKernel σ (w - y) * ‖w - y‖) :=
        mul_nonneg (by positivity)
          (mul_nonneg (gaussianKernel_pos σ (w - y)).le (norm_nonneg _))
      calc |y i - w i| * ((σ ^ 2)⁻¹ * (gaussianKernel σ (w - y) * ‖w - y‖))
          ≤ ‖w - y‖ * ((σ ^ 2)⁻¹ * (gaussianKernel σ (w - y) * ‖w - y‖)) :=
            mul_le_mul_of_nonneg_right hcoord hkpos
        _ = (σ ^ 2)⁻¹ * (‖w - y‖ ^ 2 * gaussianKernel σ (w - y)) := by ring
    have h2 : ‖gaussianKernel σ (w - y) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤
        ‖w - y‖ ^ 0 * gaussianKernel σ (w - y) := by
      rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_pos σ (w - y)).le, pow_zero, one_mul]
      exact mul_le_of_le_one_right (gaussianKernel_pos σ (w - y)).le hproj_norm
    have hb2 := gaussianKernel_ball_le_two_mul hσ 2 hw (y := y)
    have hb0 := gaussianKernel_ball_le_two_mul hσ 0 hw (y := y)
    calc ‖F' w y‖
        ≤ ‖(y i - w i) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
              ((σ ^ 2)⁻¹ • (gaussianKernel σ (w - y) • (y - w))))‖ +
            ‖gaussianKernel σ (w - y) •
              (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ :=
          norm_sub_le _ _
      _ ≤ (σ ^ 2)⁻¹ * (‖w - y‖ ^ 2 * gaussianKernel σ (w - y)) +
            ‖w - y‖ ^ 0 * gaussianKernel σ (w - y) := add_le_add h1 h2
      _ ≤ (σ ^ 2)⁻¹ * (C₂ * gaussianKernel (2 * σ) (x - y)) +
            C₀ * gaussianKernel (2 * σ) (x - y) := by gcongr
      _ = ((σ ^ 2)⁻¹ * C₂ + C₀) * gaussianKernel (2 * σ) (x - y) := by ring
  have h_diff : ∀ᵐ y ∂lam, ∀ w ∈ Metric.ball x 1, HasFDerivAt (F · y) (F' w y) w := by
    refine Filter.Eventually.of_forall fun y w _ ↦ ?_
    have hk := (hasGradientAt_gaussianKernel_sub hσ y w).hasFDerivAt
    have hc : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ y i - z i)
        (-(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) w := by
      refine (HasFDerivAt.sub (hasFDerivAt_const (y i) w)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_
      ext v; simp
    refine (hk.mul hc).congr_fderiv ?_
    ext v; dsimp only [F']
    rw [add_apply, sub_apply, smul_apply, smul_apply, smul_apply, neg_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    (Filter.Eventually.of_forall fun w ↦
      Continuous.aestronglyMeasurable (by simp only [F, gaussianKernel_def]; fun_prop))
    (integrable_gaussianKernel_mul_coord_sub_of_mem_ball hσ hint
      (Metric.mem_ball_self zero_lt_one) i)
    hF'_meas h_bound (hint.const_mul ((σ ^ 2)⁻¹ * C₂ + C₀)) h_diff
  have hF'_int : Integrable (F' x) lam := by
    refine (hint.const_mul ((σ ^ 2)⁻¹ * C₂ + C₀)).mono' hF'_meas ?_
    filter_upwards [h_bound] with y hy; exact hy x (Metric.mem_ball_self zero_lt_one)
  refine ⟨∫ y, F' x y ∂lam, hfderiv, fun j ↦ ?_⟩
  rw [ContinuousLinearMap.integral_apply hF'_int]
  have h1 := (integrable_gaussianKernel_mul_sub_sq hσ hint i j).const_mul (σ ^ 2)⁻¹
  have h2 := (integrable_gaussianKernel_of_mem_ball hσ hint
    (Metric.mem_ball_self zero_lt_one)).const_mul ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
  have heval : (fun y ↦ F' x y (EuclideanSpace.single j 1)) =
      fun y ↦ (σ ^ 2)⁻¹ * (gaussianKernel σ (x - y) * (y i - x i) * (y j - x j)) -
        (1 : Matrix (Fin d) (Fin d) ℝ) i j * gaussianKernel σ (x - y) := by
    ext y; dsimp only [F']
    rw [sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    change (y i - x i) * inner ℝ ((σ ^ 2)⁻¹ • (gaussianKernel σ (x - y) • (y - x)))
        (EuclideanSpace.single j 1) -
      gaussianKernel σ (x - y) * ((EuclideanSpace.single j 1).ofLp i) = _
    rw [EuclideanSpace.inner_single_right]
    simp only [starRingEnd_apply, star_trivial, one_mul, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]; ring
  rw [heval, integral_sub h1 h2, integral_const_mul, integral_const_mul, smoothedIntensity_def]

private lemma hasFDerivAt_fderiv_log_smoothedIntensity_single {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam)
    (hL : 0 < smoothedIntensity (gaussianKernel σ) lam x) (i : Fin d) :
    ∃ dφ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      HasFDerivAt
        (fun z ↦ fderiv ℝ (fun w ↦ Real.log (smoothedIntensity (gaussianKernel σ) lam w)) z
          (EuclideanSpace.single i 1)) dφ x ∧
      ∀ j : Fin d, σ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j +
          σ ^ 4 * dφ (EuclideanSpace.single j 1) =
        localCov (gaussianKernel σ) lam x i j := by
  have hL_fderiv : HasFDerivAt (smoothedIntensity (gaussianKernel σ) lam)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((σ ^ 2)⁻¹ • ∫ y, gaussianKernel σ (x - y) • (y - x) ∂lam)) x :=
    (hasGradientAt_smoothedIntensity hσ hint).hasFDerivAt
  obtain ⟨dI, hI_fderiv, hdI⟩ := hasFDerivAt_integral_kernel_mul_sub hσ hint i
  have hinv_fderiv : HasFDerivAt (fun z ↦ (smoothedIntensity (gaussianKernel σ) lam z)⁻¹)
      ((-(smoothedIntensity (gaussianKernel σ) lam x ^ 2)⁻¹) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          ((σ ^ 2)⁻¹ • ∫ y, gaussianKernel σ (x - y) • (y - x) ∂lam))) x :=
    (hasDerivAt_inv hL.ne').comp_hasFDerivAt x hL_fderiv
  have hprod_fderiv := (hinv_fderiv.mul hI_fderiv).const_smul (σ ^ 2)⁻¹
  have hev : (fun z ↦ fderiv ℝ (fun w ↦ Real.log (smoothedIntensity (gaussianKernel σ) lam w)) z
        (EuclideanSpace.single i 1)) =ᶠ[nhds x]
      fun z ↦ (σ ^ 2)⁻¹ * ((smoothedIntensity (gaussianKernel σ) lam z)⁻¹ *
        ∫ y, gaussianKernel σ (z - y) * (y i - z i) ∂lam) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one),
      hL_fderiv.continuousAt (Ioi_mem_nhds hL)] with z hz hLz
    exact fderiv_log_smoothedIntensity_single_of_mem_ball hσ hint hz hLz i
  refine ⟨_, hprod_fderiv.congr_of_eventuallyEq hev, fun j ↦ ?_⟩
  set Lx := smoothedIntensity (gaussianKernel σ) lam x
  set Ii := ∫ y, gaussianKernel σ (x - y) * (y i - x i) ∂lam
  set Ij := ∫ y, gaussianKernel σ (x - y) * (y j - x j) ∂lam
  set Sij := ∫ y, gaussianKernel σ (x - y) * (y i - x i) * (y j - x j) ∂lam
  have hIj_eq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((σ ^ 2)⁻¹ • ∫ y, gaussianKernel σ (x - y) • (y - x) ∂lam))
      (EuclideanSpace.single j 1) = (σ ^ 2)⁻¹ * Ij := by
    change inner ℝ ((σ ^ 2)⁻¹ • ∫ y, gaussianKernel σ (x - y) • (y - x) ∂lam)
      (EuclideanSpace.single j 1) = _
    rw [EuclideanSpace.inner_single_right]
    simp only [starRingEnd_apply, star_trivial, one_mul, PiLp.smul_apply, smul_eq_mul]
    congr 1
    have hint_smul : Integrable (fun y ↦ gaussianKernel σ (x - y) • (y - x)) lam := by
      set C₁ : ℝ := (4 * σ) ^ 1 * (1 : ℕ).factorial * Real.exp 1 * Real.exp (1 / (4 * σ ^ 2))
      refine (hint.const_mul C₁).mono'
        (Continuous.aestronglyMeasurable (by simp only [gaussianKernel_def]; fun_prop))
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_pos σ (x - y)).le, norm_sub_rev, mul_comm]
      simpa [C₁] using gaussianKernel_ball_le_two_mul hσ 1 (Metric.mem_ball_self zero_lt_one)
    simpa [Ij] using
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
        hint_smul).symm
  have hdφ_j : (((σ ^ 2)⁻¹ •
        ((Lx)⁻¹ • dI + Ii • (-(Lx ^ 2)⁻¹ •
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            ((σ ^ 2)⁻¹ • ∫ y, gaussianKernel σ (x - y) • (y - x) ∂lam))))))
      (EuclideanSpace.single j 1) =
      (σ ^ 2)⁻¹ * (Lx⁻¹ * ((σ ^ 2)⁻¹ * Sij - (1 : Matrix (Fin d) (Fin d) ℝ) i j * Lx) +
        Ii * (-(Lx ^ 2)⁻¹ * ((σ ^ 2)⁻¹ * Ij))) := by
    simp only [smul_apply, add_apply, smul_eq_mul, hdI j, hIj_eq]; rfl
  rw [hdφ_j]
  have hμi := localMean_coord_sub_eq_of_mem_ball hσ hint (Metric.mem_ball_self zero_lt_one) hL i
  have hμj := localMean_coord_sub_eq_of_mem_ball hσ hint (Metric.mem_ball_self zero_lt_one) hL j
  have hcov : localCov (gaussianKernel σ) lam x i j =
      Lx⁻¹ * Sij - (Lx⁻¹ * Ii) * (Lx⁻¹ * Ij) := by
    rw [localCov_apply]
    set cᵢ := localMean (gaussianKernel σ) lam x i - x i
    set cⱼ := localMean (gaussianKernel σ) lam x j - x j
    have h0 := integrable_gaussianKernel_of_mem_ball hσ hint (Metric.mem_ball_self zero_lt_one)
    have h1 := integrable_gaussianKernel_mul_coord_sub_of_mem_ball hσ hint
      (Metric.mem_ball_self zero_lt_one) i
    have h2 := integrable_gaussianKernel_mul_coord_sub_of_mem_ball hσ hint
      (Metric.mem_ball_self zero_lt_one) j
    have h12 := integrable_gaussianKernel_mul_sub_sq hσ hint i j
    have hexp : (fun y ↦ gaussianKernel σ (x - y) *
          (y i - localMean (gaussianKernel σ) lam x i) *
          (y j - localMean (gaussianKernel σ) lam x j)) =
        fun y ↦ (gaussianKernel σ (x - y) * (y i - x i) * (y j - x j) -
          cⱼ * (gaussianKernel σ (x - y) * (y i - x i))) -
          (cᵢ * (gaussianKernel σ (x - y) * (y j - x j)) -
          (cᵢ * cⱼ) * gaussianKernel σ (x - y)) := by
      ext y; dsimp only [cᵢ, cⱼ]; ring
    have hA : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        gaussianKernel σ (x - y) * (y i - x i) * (y j - x j) -
          cⱼ * (gaussianKernel σ (x - y) * (y i - x i))) lam :=
      h12.sub (h1.const_mul cⱼ)
    have hB : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        cᵢ * (gaussianKernel σ (x - y) * (y j - x j)) -
          (cᵢ * cⱼ) * gaussianKernel σ (x - y)) lam :=
      (h2.const_mul cᵢ).sub (h0.const_mul (cᵢ * cⱼ))
    rw [hexp, integral_sub hA hB, integral_sub h12 (h1.const_mul cⱼ),
      integral_sub (h2.const_mul cᵢ) (h0.const_mul (cᵢ * cⱼ)),
      integral_const_mul, integral_const_mul, integral_const_mul, ← smoothedIntensity_def]
    have hc_i : cᵢ = Lx⁻¹ * Ii := hμi
    have hc_j : cⱼ = Lx⁻¹ * Ij := hμj
    change Lx⁻¹ * ((Sij - cⱼ * Ii) - (cᵢ * Ij - cᵢ * cⱼ * Lx)) = _
    rw [hc_i, hc_j]
    have hLx : Lx ≠ 0 := hL.ne'
    field_simp; ring
  rw [hcov]
  have hσne : σ ≠ 0 := hσ.ne'
  have hLx : Lx ≠ 0 := hL.ne'
  field_simp; ring

/-- Second-order Tweedie–Miyasawa (Gribonval) identity
`Σ_σ(x) = σ^2 I + σ^4 H(log L)(x, σ)` (Equation (2), Proposition 2.1). -/
theorem localCov_eq_smul_one_add_smul_spatialHessian {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam)
    (hL : 0 < smoothedIntensity (gaussianKernel σ) lam x) :
    localCov (gaussianKernel σ) lam x =
      σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) +
        σ ^ 4 • spatialHessian
          (fun z ↦ Real.log (smoothedIntensity (gaussianKernel σ) lam z)) x := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, spatialHessian_apply]
  obtain ⟨dφ, hdφ_fderiv, hdφ_eval⟩ := hasFDerivAt_fderiv_log_smoothedIntensity_single hσ hint hL i
  rw [hdφ_fderiv.fderiv, hdφ_eval j]

/-- Spatial Hessian lower bound `-(σ^2)⁻¹ I ≤ H(log L)(x, σ)` in `MatrixOrder`
(Proposition 2.1). -/
theorem neg_inv_sq_smul_one_le_spatialHessian_log_smoothedIntensity {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam)
    (hL : 0 < smoothedIntensity (gaussianKernel σ) lam x) :
    -(σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      spatialHessian (fun z ↦ Real.log (smoothedIntensity (gaussianKernel σ) lam z)) x := by
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef]
  have hsmul : ((σ ^ 4)⁻¹ • localCov (gaussianKernel σ) lam x).PosSemidef :=
    (localCov_posSemidef (fun u ↦ (gaussianKernel_pos σ u).le) hL
      (integrable_centered_second_moment hσ hint)).smul (by positivity)
  have heq : spatialHessian (fun z ↦ Real.log (smoothedIntensity (gaussianKernel σ) lam z)) x -
      -(σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (σ ^ 4)⁻¹ • localCov (gaussianKernel σ) lam x := by
    rw [localCov_eq_smul_one_add_smul_spatialHessian hσ hint hL, smul_add, smul_smul, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hσne : σ ≠ 0 := hσ.ne'
    field_simp; ring
  rwa [heq]

/-- Gradient of the empirical-Bayes potential `Φ_σ(x) = (1/2) ‖x‖^2 + σ^2 log L(x, σ)` at `x`
is `localMean (gaussianKernel σ) lam x` (Proposition 2.1). -/
theorem hasGradientAt_tweediePotential {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam)
    (hL : 0 < smoothedIntensity (gaussianKernel σ) lam x) :
    HasGradientAt (tweediePotential lam σ) (localMean (gaussianKernel σ) lam x) x := by
  have h1 := TauCeti.hasGradientAt_mul_norm_sq_add 1 0 x
  have h2 : HasGradientAt
      (fun z ↦ σ ^ 2 * Real.log (smoothedIntensity (gaussianKernel σ) lam z))
      (σ ^ 2 • ((σ ^ 2)⁻¹ • (localMean (gaussianKernel σ) lam x - x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_log_smoothedIntensity hσ hint hL).hasFDerivAt.const_smul (σ ^ 2)
  have hsum : HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0 +
        σ ^ 2 * Real.log (smoothedIntensity (gaussianKernel σ) lam z))
      ((1 : ℝ) • x + σ ^ 2 • ((σ ^ 2)⁻¹ • (localMean (gaussianKernel σ) lam x - x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact h1.hasFDerivAt.add h2.hasFDerivAt
  have hvec : (1 : ℝ) • x + σ ^ 2 • ((σ ^ 2)⁻¹ • (localMean (gaussianKernel σ) lam x - x)) =
      localMean (gaussianKernel σ) lam x := by
    rw [one_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul, add_sub_cancel]
  rwa [show (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0 +
      σ ^ 2 * Real.log (smoothedIntensity (gaussianKernel σ) lam z)) =
    tweediePotential lam σ by ext z; simp [tweediePotential_def], hvec] at hsum

/-- Gradient formula `∇ Φ_σ(x) = μ_σ(x)` (Proposition 2.1). -/
theorem gradient_tweediePotential {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam)
    (hL : 0 < smoothedIntensity (gaussianKernel σ) lam x) :
    gradient (tweediePotential lam σ) x = localMean (gaussianKernel σ) lam x :=
  (hasGradientAt_tweediePotential hσ hint hL).gradient

private noncomputable def matrixToEuclideanCLM (M : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (M *ᵥ v.ofLp)
      map_add' := fun u v ↦ by
        ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c v ↦ by
        ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] }

private lemma matrixToEuclideanCLM_apply (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matrixToEuclideanCLM M v = WithLp.toLp 2 (M *ᵥ v.ofLp) :=
  rfl

private lemma hasFDerivAt_localMean_gaussian {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam)
    (hL : 0 < smoothedIntensity (gaussianKernel σ) lam x) :
    HasFDerivAt (localMean (gaussianKernel σ) lam)
      (matrixToEuclideanCLM ((σ ^ 2)⁻¹ • localCov (gaussianKernel σ) lam x)) x := by
  have hcoord : ∀ i : Fin d,
      HasFDerivAt (fun z ↦ localMean (gaussianKernel σ) lam z i)
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp
          (matrixToEuclideanCLM ((σ ^ 2)⁻¹ • localCov (gaussianKernel σ) lam x))) x := by
    intro i
    obtain ⟨dφ, hdφ_fderiv, hdφ_eval⟩ :=
      hasFDerivAt_fderiv_log_smoothedIntensity_single hσ hint hL i
    have hid : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
    have hev : (fun z ↦ localMean (gaussianKernel σ) lam z i) =ᶠ[nhds x]
        fun z ↦ z i + σ ^ 2 *
          fderiv ℝ (fun w ↦ Real.log (smoothedIntensity (gaussianKernel σ) lam w)) z
            (EuclideanSpace.single i 1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one),
        (hasGradientAt_smoothedIntensity hσ hint).hasFDerivAt.continuousAt
          (Ioi_mem_nhds hL)] with z hz hLz
      have hμi := localMean_coord_sub_eq_of_mem_ball hσ hint hz hLz i
      rw [fderiv_log_smoothedIntensity_single_of_mem_ball hσ hint hz hLz i, ← hμi]
      have hσne : σ ≠ 0 := hσ.ne'
      field_simp; ring
    have hlin : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) + σ ^ 2 • dφ =
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp
          (matrixToEuclideanCLM ((σ ^ 2)⁻¹ • localCov (gaussianKernel σ) lam x)) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j 1 := by
        ext k; simp [Pi.single_apply, Finset.sum_apply]
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      simp only [map_sum, map_smul, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hentry : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
          (matrixToEuclideanCLM ((σ ^ 2)⁻¹ • localCov (gaussianKernel σ) lam x)
            (EuclideanSpace.single j 1)) =
          (σ ^ 2)⁻¹ * localCov (gaussianKernel σ) lam x i j := by
        simp [matrixToEuclideanCLM_apply]
      rw [hentry, ← hdφ_eval j]
      have hproj_single : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
          (EuclideanSpace.single j 1) = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
        simp [Matrix.one_apply]
      rw [hproj_single]
      have hσne : σ ≠ 0 := hσ.ne'
      field_simp
    rw [← hlin]
    exact (hid.add (hdφ_fderiv.const_smul (σ ^ 2))).congr_of_eventuallyEq hev
  refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr hcoord)).congr_fderiv ?_
  ext v i; simp

/-- Convexity of the empirical-Bayes potential `Φ_σ` on `ℝ^d` (Proposition 2.1). -/
theorem convexOn_tweediePotential {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))}
    (hint : ∀ x, Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam)
    (hL : ∀ x, 0 < smoothedIntensity (gaussianKernel σ) lam x) :
    ConvexOn ℝ Set.univ (tweediePotential lam σ) := by
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (H := fun x ↦ matrixToEuclideanCLM ((σ ^ 2)⁻¹ • localCov (gaussianKernel σ) lam x))
    (fun x _ ↦ (hasGradientAt_tweediePotential hσ (hint x) (hL x)).differentiableAt)
    (fun x _ ↦ ?_) (fun x _ v ↦ ?_)
  · have hgrad_eq : gradient (tweediePotential lam σ) = localMean (gaussianKernel σ) lam := by
      funext z; exact gradient_tweediePotential hσ (hint z) (hL z)
    rw [hgrad_eq]
    exact hasFDerivAt_localMean_gaussian hσ (hint x) (hL x)
  · have hcov : (localCov (gaussianKernel σ) lam x).PosSemidef :=
      localCov_posSemidef (fun u ↦ (gaussianKernel_pos σ u).le) (hL x)
        (integrable_centered_second_moment hσ (hint x))
    have hpsd : ((σ ^ 2)⁻¹ • localCov (gaussianKernel σ) lam x).PosSemidef :=
      hcov.smul (by positivity)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    have hinner : inner ℝ
        (matrixToEuclideanCLM ((σ ^ 2)⁻¹ • localCov (gaussianKernel σ) lam x) v) v =
        star v.ofLp ⬝ᵥ (((σ ^ 2)⁻¹ • localCov (gaussianKernel σ) lam x) *ᵥ v.ofLp) := by
      simp [PiLp.inner_apply, matrixToEuclideanCLM_apply, dotProduct, mul_comm]
    rw [hinner]
    exact hpsd.2 v.ofLp

/-- Monotonicity of the locally weighted mean map `x ↦ μ_σ(x)` (Proposition 2.1). -/
theorem localMean_monotone {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))}
    (hint : ∀ x, Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam)
    (hL : ∀ x, 0 < smoothedIntensity (gaussianKernel σ) lam x)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ inner ℝ (localMean (gaussianKernel σ) lam x - localMean (gaussianKernel σ) lam y)
      (x - y) :=
  (PaperLib.Optimization.FirstOrder.convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_tweediePotential hσ (hint z) (hL z))).mp
    (convexOn_tweediePotential hσ hint hL) y (Set.mem_univ y) x (Set.mem_univ x)

end SecondOrderTweedieMiyasawa

end Papers.arxiv_2609_16497
