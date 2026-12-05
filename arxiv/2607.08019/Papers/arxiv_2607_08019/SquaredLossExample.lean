module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremie Houssineau, Badr-Eddine
   Chérief-Abdellatif, "From Bayes' Rule to Bayes Rules: Optimal Information Processing and
   Axiomatic Foundations Beyond Probability", arXiv:2607.08019,
   https://arxiv.org/abs/2607.08019. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Possibility.Distribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared-Loss Regression Under Misspecification: Generalised vs. Possibilistic Bayes

This module formalizes linear regression through the origin under quadratic mean misspecification
from Houssineau and Chérief-Abdellatif (arXiv:2607.08019), comparing integral-normalised
generalised Bayes against supremum-normalised possibilistic Bayes on canonical Gaussian measures
and real possibility distributions:

1. **Misspecified quadratic DGP, squared loss, and design-weighted `L²` target**:
   `misspecifiedQuadraticMean`, `linearWorkingModel`, `squaredLoss`, `squaredLossGibbsEvidence`,
   `sqLossOLS`, and `sqLossMisspecTarget` (`θ* = β + γ (∑ᵢ xᵢ³) / (∑ᵢ xᵢ²)`), with expectation and
   sampling-variance identities under zero-mean Gaussian noise.
2. **Generalised Bayes posterior (integral normalisation)**:
   `sqLossPosteriorPrecision`, `sqLossPosteriorVar`, `sqLossPosteriorMean`, `sqLossQuadraticObj`,
   `sqLossCurvature` (`a_w = (1/2) Q_w''(θ)`), completion of the square, partition function
   `sqLossPartitionFun`, Gaussian conjugacy `sqLossGeneralisedPosterior_eq_gaussianReal`, and
   `m_w → sqLossOLS` as `w → ∞`.
3. **Possibilistic Bayes posterior (supremum normalisation), interval `α`-cuts, and `w`**:
   `sqLossPriorPossibility`, `sqLossPossibilisticConsistency`, `sqLossPossibilisticPosterior`,
   `IsRealPossibilityDist`, unique mode coincidence with `m_w`, exact closed-interval `α`-cuts for
   `α ∈ (0, 1]`, contraction in `w`, and monotone decrease of consistency in `w ≥ 0`.

## Main declarations

* `misspecifiedQuadraticMean`, `linearWorkingModel`, `squaredLoss`, `squaredLossGibbsEvidence`,
  `sqLossOLS`, `sqLossMisspecTarget`.
* `sqLossPosteriorPrecision`, `sqLossPosteriorVar`, `sqLossPosteriorMean`, `sqLossQuadraticObj`,
  `sqLossCurvature`, `sqLossQuadraticObj_eq_min_add_curvature_mul_sq`,
  `deriv_deriv_sqLossQuadraticObj`, `sqLossPartitionFun`, `sqLossGeneralisedPosterior`,
  `sqLossGeneralisedPosterior_eq_gaussianReal`.
* `sqLossPriorPossibility`, `sqLossPossibilisticConsistency`, `sqLossPossibilisticPosterior`,
  `sInf_range_sqLossQuadraticObj`, `sqLossPossibilisticConsistency_eq_exp_neg_min`,
  `sqLossPossibilisticPosterior_eq_exp_curvature`,
  `isRealPossibilityDist_sqLossPossibilisticPosterior`,
  `sqLossPossibilisticPosterior_alphaCut_eq_Icc`, `sqLossAlphaCutRadius_anti`,
  `sqLossAlphaCutRadius_strictAnti`, `sqLossPossibilisticConsistency_anti`.

## Source correspondence

Reference: `main.tex`, Appendix B (`\label{sec:sq-loss-misspec}`,
lines 499–551): lines 502–510 & 525 (Section 1 & Gaussian DGP); lines 512–525, 533 & 542
(Section 2); lines 527–550 (Section 3).

-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_08019

/-! ### 1. Misspecified quadratic regression setup, squared loss, and OLS projection -/

section Setup
variable {n : ℕ}

/-- True quadratic regression mean `f₀(x) = β * x + γ * x ^ 2` under quadratic misspecification. -/
def misspecifiedQuadraticMean (β γ x : ℝ) : ℝ := β * x + γ * x ^ 2
/-- Function-level unfolding of `misspecifiedQuadraticMean`. -/
theorem misspecifiedQuadraticMean_def (β γ : ℝ) :
    misspecifiedQuadraticMean β γ = fun x ↦ β * x + γ * x ^ 2 := rfl
/-- Pointwise evaluation of `misspecifiedQuadraticMean`. -/
@[simp, grind =] theorem misspecifiedQuadraticMean_apply (β γ x : ℝ) :
    misspecifiedQuadraticMean β γ x = β * x + γ * x ^ 2 := rfl
/-- Linear working model `m_θ(x) = θ * x` through the origin. -/
def linearWorkingModel (θ x : ℝ) : ℝ := θ * x
/-- Function-level unfolding of `linearWorkingModel`. -/
theorem linearWorkingModel_def (θ : ℝ) : linearWorkingModel θ = fun x ↦ θ * x := rfl
/-- Pointwise evaluation of `linearWorkingModel`. -/
@[simp, grind =] theorem linearWorkingModel_apply (θ x : ℝ) : linearWorkingModel θ x = θ * x := rfl

/-- Empirical squared-error loss `ℓ_n(θ) = ∑ i, (y i - θ * x i) ^ 2` on `n` observations. -/
def squaredLoss (x y : Fin n → ℝ) (θ : ℝ) : ℝ := ∑ i : Fin n, (y i - θ * x i) ^ 2
/-- Function-level unfolding of `squaredLoss`. -/
theorem squaredLoss_def (x y : Fin n → ℝ) :
    squaredLoss x y = fun θ ↦ ∑ i : Fin n, (y i - θ * x i) ^ 2 := rfl
/-- Pointwise evaluation of `squaredLoss`. -/
@[simp, grind =] theorem squaredLoss_apply (x y : Fin n → ℝ) (θ : ℝ) :
    squaredLoss x y θ = ∑ i : Fin n, (y i - θ * x i) ^ 2 := rfl
/-- Expression of `squaredLoss` in terms of `linearWorkingModel`. -/
theorem squaredLoss_eq_sum_linearWorkingModel (x y : Fin n → ℝ) (θ : ℝ) :
    squaredLoss x y θ = ∑ i : Fin n, (y i - linearWorkingModel θ (x i)) ^ 2 := rfl
/-- Empirical squared loss `squaredLoss x y θ` is nonnegative for every `θ : ℝ`. -/
theorem squaredLoss_nonneg (x y : Fin n → ℝ) (θ : ℝ) : 0 ≤ squaredLoss x y θ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- The range of `squaredLoss x y` is bounded below on `ℝ`. -/
theorem bddBelow_range_squaredLoss (x y : Fin n → ℝ) : BddBelow (Set.range (squaredLoss x y)) :=
  ⟨0, by rintro _ ⟨θ, rfl⟩; exact squaredLoss_nonneg x y θ⟩
/-- Polynomial expansion of `squaredLoss x y θ` in powers of `θ`. -/
theorem squaredLoss_expand (x y : Fin n → ℝ) (θ : ℝ) :
    squaredLoss x y θ = (∑ i : Fin n, y i ^ 2) - 2 * θ * (∑ i : Fin n, x i * y i) +
      θ ^ 2 * (∑ i : Fin n, x i ^ 2) := by
  have hp : ∀ i : Fin n,
      (y i - θ * x i) ^ 2 = y i ^ 2 - 2 * θ * (x i * y i) + θ ^ 2 * x i ^ 2 := fun _ ↦ by ring
  simp_rw [squaredLoss_apply, hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Gibbs exponentiated-loss evidence `L_w(θ | D_n) = exp(-w * squaredLoss x y θ)`. -/
noncomputable def squaredLossGibbsEvidence (x y : Fin n → ℝ) (w θ : ℝ) : ℝ :=
  Real.exp (-w * squaredLoss x y θ)
/-- Function-level unfolding of `squaredLossGibbsEvidence`. -/
theorem squaredLossGibbsEvidence_def (x y : Fin n → ℝ) (w : ℝ) :
    squaredLossGibbsEvidence x y w = fun θ ↦ Real.exp (-w * squaredLoss x y θ) := rfl
/-- Pointwise evaluation of `squaredLossGibbsEvidence`. -/
@[simp, grind =] theorem squaredLossGibbsEvidence_apply (x y : Fin n → ℝ) (w θ : ℝ) :
    squaredLossGibbsEvidence x y w θ = Real.exp (-w * squaredLoss x y θ) := rfl
/-- `squaredLossGibbsEvidence` is strictly positive everywhere. -/
theorem squaredLossGibbsEvidence_pos (x y : Fin n → ℝ) (w θ : ℝ) :
    0 < squaredLossGibbsEvidence x y w θ := Real.exp_pos _
/-- For `0 ≤ w`, `squaredLossGibbsEvidence x y w θ` is bounded above by `1`. -/
theorem squaredLossGibbsEvidence_le_one (x y : Fin n → ℝ) {w : ℝ} (hw : 0 ≤ w) (θ : ℝ) :
    squaredLossGibbsEvidence x y w θ ≤ 1 := by
  rw [squaredLossGibbsEvidence_apply, Real.exp_le_one_iff]; nlinarith [squaredLoss_nonneg x y θ]

/-- Ordinary least-squares slope `(∑ i, x i * y i) / (∑ i, x i ^ 2)` through the origin. -/
noncomputable def sqLossOLS (x y : Fin n → ℝ) : ℝ := (∑ i : Fin n, x i * y i) / ∑ i : Fin n, x i ^ 2
/-- Definitional unfolding of `sqLossOLS`. -/
theorem sqLossOLS_def (x y : Fin n → ℝ) :
    sqLossOLS x y = (∑ i : Fin n, x i * y i) / ∑ i : Fin n, x i ^ 2 := rfl
/-- Orthogonal decomposition of `squaredLoss` around `sqLossOLS` when `∑ i, x i ^ 2 ≠ 0`. -/
theorem squaredLoss_eq_ols_add_sq {x : Fin n → ℝ} (hx : ∑ i : Fin n, x i ^ 2 ≠ 0)
    (y : Fin n → ℝ) (θ : ℝ) :
    squaredLoss x y θ =
      squaredLoss x y (sqLossOLS x y) + (∑ i : Fin n, x i ^ 2) * (θ - sqLossOLS x y) ^ 2 := by
  rw [squaredLoss_expand x y θ, squaredLoss_expand x y (sqLossOLS x y), sqLossOLS_def]
  field_simp [hx]; ring

/-- Design-weighted `L²` projection parameter of `misspecifiedQuadraticMean β γ` onto `{θ x}`. -/
noncomputable def sqLossMisspecTarget (x : Fin n → ℝ) (β γ : ℝ) : ℝ :=
  (∑ i : Fin n, x i * misspecifiedQuadraticMean β γ (x i)) / ∑ i : Fin n, x i ^ 2
/-- Definitional unfolding of `sqLossMisspecTarget`. -/
theorem sqLossMisspecTarget_def (x : Fin n → ℝ) (β γ : ℝ) :
    sqLossMisspecTarget x β γ =
      (∑ i : Fin n, x i * misspecifiedQuadraticMean β γ (x i)) / ∑ i : Fin n, x i ^ 2 := rfl
/-- Bias formula `sqLossMisspecTarget x β γ = β + γ * (∑ i, x i ^ 3) / (∑ i, x i ^ 2)`. -/
theorem sqLossMisspecTarget_eq {x : Fin n → ℝ} (hx : ∑ i : Fin n, x i ^ 2 ≠ 0) (β γ : ℝ) :
    sqLossMisspecTarget x β γ = β + γ * (∑ i : Fin n, x i ^ 3) / ∑ i : Fin n, x i ^ 2 := by
  have hnum : (∑ i : Fin n, x i * misspecifiedQuadraticMean β γ (x i)) =
      β * (∑ i : Fin n, x i ^ 2) + γ * (∑ i : Fin n, x i ^ 3) := by
    have hp : ∀ i : Fin n, x i * misspecifiedQuadraticMean β γ (x i) =
        β * x i ^ 2 + γ * x i ^ 3 := fun i ↦ by rw [misspecifiedQuadraticMean_apply]; ring
    simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sqLossMisspecTarget_def, hnum]; field_simp [hx]
/-- Design-weighted `L²` Pythagoras identity around `sqLossMisspecTarget x β γ`. -/
theorem designWeightedSqError_misspecifiedQuadraticMean_eq {x : Fin n → ℝ}
    (hx : ∑ i : Fin n, x i ^ 2 ≠ 0) (β γ θ : ℝ) :
    (∑ i : Fin n, (misspecifiedQuadraticMean β γ (x i) - linearWorkingModel θ (x i)) ^ 2) =
      (∑ i : Fin n, (misspecifiedQuadraticMean β γ (x i) -
          linearWorkingModel (sqLossMisspecTarget x β γ) (x i)) ^ 2) +
        (∑ i : Fin n, x i ^ 2) * (θ - sqLossMisspecTarget x β γ) ^ 2 := by
  simpa [squaredLoss_eq_sum_linearWorkingModel, sqLossOLS_def, sqLossMisspecTarget_def] using
    squaredLoss_eq_ols_add_sq hx (fun i ↦ misspecifiedQuadraticMean β γ (x i)) θ
/-- Strict global optimality of `sqLossMisspecTarget x β γ` in design-weighted `L²` error. -/
theorem designWeightedSqError_gt_of_ne {x : Fin n → ℝ} (hx : 0 < ∑ i : Fin n, x i ^ 2)
    (β γ : ℝ) {θ : ℝ} (hθ : θ ≠ sqLossMisspecTarget x β γ) :
    (∑ i : Fin n, (misspecifiedQuadraticMean β γ (x i) -
        linearWorkingModel (sqLossMisspecTarget x β γ) (x i)) ^ 2) <
      ∑ i : Fin n, (misspecifiedQuadraticMean β γ (x i) - linearWorkingModel θ (x i)) ^ 2 := by
  rw [designWeightedSqError_misspecifiedQuadraticMean_eq hx.ne' β γ θ]
  linarith [mul_pos hx (sq_pos_of_ne_zero (sub_ne_zero.mpr hθ))]
end Setup

/-! ### 2. Generalised Bayes posterior, completion of the square, and Gaussian conjugacy -/

section GeneralisedBayes
variable {n : ℕ}

/-- Generalised Bayes posterior precision `Λ_w = 1 / τ ^ 2 + 2 * w * ∑ i, x i ^ 2`. -/
noncomputable def sqLossPosteriorPrecision (x : Fin n → ℝ) (τ w : ℝ) : ℝ :=
  1 / τ ^ 2 + 2 * w * ∑ i : Fin n, x i ^ 2
/-- Definitional unfolding of `sqLossPosteriorPrecision`. -/
theorem sqLossPosteriorPrecision_def (x : Fin n → ℝ) (τ w : ℝ) :
    sqLossPosteriorPrecision x τ w = 1 / τ ^ 2 + 2 * w * ∑ i : Fin n, x i ^ 2 := rfl
/-- Generalised Bayes posterior variance `v_w = (sqLossPosteriorPrecision x τ w)⁻¹`. -/
noncomputable def sqLossPosteriorVar (x : Fin n → ℝ) (τ w : ℝ) : ℝ :=
  (sqLossPosteriorPrecision x τ w)⁻¹
/-- Definitional unfolding of `sqLossPosteriorVar`. -/
theorem sqLossPosteriorVar_def (x : Fin n → ℝ) (τ w : ℝ) :
    sqLossPosteriorVar x τ w = (sqLossPosteriorPrecision x τ w)⁻¹ := rfl
/-- Generalised Bayes posterior mean `m_w = v_w * (μ₀ / τ ^ 2 + 2 * w * ∑ i, x i * y i)`. -/
noncomputable def sqLossPosteriorMean (x y : Fin n → ℝ) (μ₀ τ w : ℝ) : ℝ :=
  sqLossPosteriorVar x τ w * (μ₀ / τ ^ 2 + 2 * w * ∑ i : Fin n, x i * y i)
/-- Definitional unfolding of `sqLossPosteriorMean`. -/
theorem sqLossPosteriorMean_def (x y : Fin n → ℝ) (μ₀ τ w : ℝ) :
    sqLossPosteriorMean x y μ₀ τ w =
      sqLossPosteriorVar x τ w * (μ₀ / τ ^ 2 + 2 * w * ∑ i : Fin n, x i * y i) := rfl
/-- Penalised quadratic objective `Q_w(θ) = (θ - μ₀) ^ 2 / (2 * τ ^ 2) + w * squaredLoss x y θ`. -/
noncomputable def sqLossQuadraticObj (x y : Fin n → ℝ) (μ₀ τ w θ : ℝ) : ℝ :=
  (θ - μ₀) ^ 2 / (2 * τ ^ 2) + w * squaredLoss x y θ
/-- Function-level unfolding of `sqLossQuadraticObj`. -/
theorem sqLossQuadraticObj_def (x y : Fin n → ℝ) (μ₀ τ w : ℝ) :
    sqLossQuadraticObj x y μ₀ τ w =
      fun θ ↦ (θ - μ₀) ^ 2 / (2 * τ ^ 2) + w * squaredLoss x y θ := rfl
/-- Pointwise evaluation of `sqLossQuadraticObj`. -/
@[simp, grind =] theorem sqLossQuadraticObj_apply (x y : Fin n → ℝ) (μ₀ τ w θ : ℝ) :
    sqLossQuadraticObj x y μ₀ τ w θ = (θ - μ₀) ^ 2 / (2 * τ ^ 2) + w * squaredLoss x y θ := rfl
/-- Half-second-derivative curvature `a_w = 1 / (2 * τ ^ 2) + w * ∑ i, x i ^ 2`. -/
noncomputable def sqLossCurvature (x : Fin n → ℝ) (τ w : ℝ) : ℝ :=
  1 / (2 * τ ^ 2) + w * ∑ i : Fin n, x i ^ 2
/-- Definitional unfolding of `sqLossCurvature`. -/
theorem sqLossCurvature_def (x : Fin n → ℝ) (τ w : ℝ) :
    sqLossCurvature x τ w = 1 / (2 * τ ^ 2) + w * ∑ i : Fin n, x i ^ 2 := rfl
/-- Identity `sqLossPosteriorPrecision x τ w = 2 * sqLossCurvature x τ w`. -/
theorem sqLossPosteriorPrecision_eq_two_mul_sqLossCurvature (x : Fin n → ℝ) (τ w : ℝ) :
    sqLossPosteriorPrecision x τ w = 2 * sqLossCurvature x τ w := by
  rw [sqLossPosteriorPrecision_def, sqLossCurvature_def]
  by_cases hτ : τ = 0; · simp [hτ]; ring
  · field_simp [hτ]
private lemma sum_sq_nonneg (x : Fin n → ℝ) : 0 ≤ ∑ i : Fin n, x i ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Strict positivity of `sqLossCurvature x τ w` for `τ ≠ 0` and `0 ≤ w`. -/
theorem sqLossCurvature_pos (x : Fin n → ℝ) {τ w : ℝ} (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    0 < sqLossCurvature x τ w := by
  rw [sqLossCurvature_def]
  have h1 : 0 < 1 / (2 * τ ^ 2) := by positivity
  linarith [mul_nonneg hw (sum_sq_nonneg x)]
/-- Strict positivity of `sqLossPosteriorPrecision x τ w` for `τ ≠ 0` and `0 ≤ w`. -/
theorem sqLossPosteriorPrecision_pos (x : Fin n → ℝ) {τ w : ℝ} (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    0 < sqLossPosteriorPrecision x τ w := by
  rw [sqLossPosteriorPrecision_eq_two_mul_sqLossCurvature]; linarith [sqLossCurvature_pos x hτ hw]
/-- Strict positivity of `sqLossPosteriorVar x τ w` for `τ ≠ 0` and `0 ≤ w`. -/
theorem sqLossPosteriorVar_pos (x : Fin n → ℝ) {τ w : ℝ} (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    0 < sqLossPosteriorVar x τ w := inv_pos.mpr (sqLossPosteriorPrecision_pos x hτ hw)
/-- Nonnegativity of `sqLossPosteriorVar x τ w` for `τ ≠ 0` and `0 ≤ w`. -/
theorem sqLossPosteriorVar_nonneg (x : Fin n → ℝ) {τ w : ℝ} (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    0 ≤ sqLossPosteriorVar x τ w := (sqLossPosteriorVar_pos x hτ hw).le
/-- Nonnegativity of `sqLossQuadraticObj x y μ₀ τ w θ` when `0 ≤ w`. -/
theorem sqLossQuadraticObj_nonneg (x y : Fin n → ℝ) (μ₀ τ : ℝ) {w : ℝ} (hw : 0 ≤ w) (θ : ℝ) :
    0 ≤ sqLossQuadraticObj x y μ₀ τ w θ := by
  rw [sqLossQuadraticObj_apply]
  have h1 : 0 ≤ (θ - μ₀) ^ 2 / (2 * τ ^ 2) := by positivity
  linarith [mul_nonneg hw (squaredLoss_nonneg x y θ)]
private lemma sqLossQuadraticObj_expand (x y : Fin n → ℝ) (μ₀ τ w θ : ℝ) :
    sqLossQuadraticObj x y μ₀ τ w θ = sqLossCurvature x τ w * θ ^ 2 -
      (μ₀ / τ ^ 2 + 2 * w * ∑ i : Fin n, x i * y i) * θ +
      (μ₀ ^ 2 / (2 * τ ^ 2) + w * ∑ i : Fin n, y i ^ 2) := by
  rw [sqLossQuadraticObj_apply, squaredLoss_expand, sqLossCurvature_def]
  by_cases hτ : τ = 0; · simp [hτ]; ring
  · field_simp [hτ]; ring

/-- Exact completion of the square for `sqLossQuadraticObj` around `sqLossPosteriorMean`. -/
theorem sqLossQuadraticObj_eq_min_add_curvature_mul_sq (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) (θ : ℝ) :
    sqLossQuadraticObj x y μ₀ τ w θ =
      sqLossQuadraticObj x y μ₀ τ w (sqLossPosteriorMean x y μ₀ τ w) +
        sqLossCurvature x τ w * (θ - sqLossPosteriorMean x y μ₀ τ w) ^ 2 := by
  set m := sqLossPosteriorMean x y μ₀ τ w; set B := μ₀ / τ ^ 2 + 2 * w * ∑ i : Fin n, x i * y i
  have hprec : sqLossPosteriorPrecision x τ w ≠ 0 := (sqLossPosteriorPrecision_pos x hτ hw).ne'
  have hBm : B = 2 * sqLossCurvature x τ w * m := by
    have hmul : sqLossPosteriorPrecision x τ w * m = B := by
      simp [m, B, sqLossPosteriorMean_def, sqLossPosteriorVar_def, hprec]
    exact (sqLossPosteriorPrecision_eq_two_mul_sqLossCurvature x τ w ▸ hmul).symm
  rw [sqLossQuadraticObj_expand x y μ₀ τ w θ, sqLossQuadraticObj_expand x y μ₀ τ w m]
  change sqLossCurvature x τ w * θ ^ 2 - B * θ + _ =
    (sqLossCurvature x τ w * m ^ 2 - B * m + _) + sqLossCurvature x τ w * (θ - m) ^ 2
  rw [hBm]; ring
/-- Variance-form completion of the square for `sqLossQuadraticObj` around `sqLossPosteriorMean`. -/
theorem sqLossQuadraticObj_eq_min_add_div_posteriorVar (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) (θ : ℝ) :
    sqLossQuadraticObj x y μ₀ τ w θ =
      sqLossQuadraticObj x y μ₀ τ w (sqLossPosteriorMean x y μ₀ τ w) +
        (θ - sqLossPosteriorMean x y μ₀ τ w) ^ 2 / (2 * sqLossPosteriorVar x τ w) := by
  rw [sqLossQuadraticObj_eq_min_add_curvature_mul_sq x y μ₀ hτ hw θ, sqLossPosteriorVar_def,
    sqLossPosteriorPrecision_eq_two_mul_sqLossCurvature]
  field_simp [(sqLossCurvature_pos x hτ hw).ne']
/-- First derivative of `sqLossQuadraticObj x y μ₀ τ w` at `θ`. -/
theorem hasDerivAt_sqLossQuadraticObj (x y : Fin n → ℝ) (μ₀ τ w θ : ℝ) :
    HasDerivAt (sqLossQuadraticObj x y μ₀ τ w)
      (2 * sqLossCurvature x τ w * θ - (μ₀ / τ ^ 2 + 2 * w * ∑ i : Fin n, x i * y i)) θ := by
  rw [funext (sqLossQuadraticObj_expand x y μ₀ τ w)]
  have hd1 : HasDerivAt (fun t : ℝ ↦ sqLossCurvature x τ w * t ^ 2)
      (sqLossCurvature x τ w * (2 * θ ^ (2 - 1))) θ :=
    (hasDerivAt_pow 2 θ).const_mul (sqLossCurvature x τ w)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (μ₀ / τ ^ 2 + 2 * w * ∑ i : Fin n, x i * y i) * t)
      ((μ₀ / τ ^ 2 + 2 * w * ∑ i : Fin n, x i * y i) * 1) θ := (hasDerivAt_id' θ).const_mul _
  convert (hd1.sub hd2).add_const (μ₀ ^ 2 / (2 * τ ^ 2) + w * ∑ i : Fin n, y i ^ 2) using 1; ring
/-- Pointwise first derivative formula for `sqLossQuadraticObj x y μ₀ τ w`. -/
theorem deriv_sqLossQuadraticObj (x y : Fin n → ℝ) (μ₀ τ w θ : ℝ) :
    deriv (sqLossQuadraticObj x y μ₀ τ w) θ =
      2 * sqLossCurvature x τ w * θ - (μ₀ / τ ^ 2 + 2 * w * ∑ i : Fin n, x i * y i) :=
  (hasDerivAt_sqLossQuadraticObj x y μ₀ τ w θ).deriv
/-- Second derivative of `sqLossQuadraticObj x y μ₀ τ w`, equal to `2 * sqLossCurvature x τ w`. -/
theorem deriv_deriv_sqLossQuadraticObj (x y : Fin n → ℝ) (μ₀ τ w θ : ℝ) :
    deriv (deriv (sqLossQuadraticObj x y μ₀ τ w)) θ = 2 * sqLossCurvature x τ w := by
  rw [funext (deriv_sqLossQuadraticObj x y μ₀ τ w)]
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * sqLossCurvature x τ w * t -
      (μ₀ / τ ^ 2 + 2 * w * ∑ i : Fin n, x i * y i)) (2 * sqLossCurvature x τ w * 1) θ :=
    ((hasDerivAt_id' θ).const_mul (2 * sqLossCurvature x τ w)).sub_const _
  rw [mul_one] at hlin; exact hlin.deriv
/-- Half-second-derivative identity `(1 / 2) * deriv (deriv Q_w) θ = sqLossCurvature x τ w`. -/
theorem half_mul_deriv_deriv_sqLossQuadraticObj (x y : Fin n → ℝ) (μ₀ τ w θ : ℝ) :
    (1 / 2 : ℝ) * deriv (deriv (sqLossQuadraticObj x y μ₀ τ w)) θ = sqLossCurvature x τ w := by
  rw [deriv_deriv_sqLossQuadraticObj]; ring

/-- Partition function normalising the generalised Bayes posterior. -/
noncomputable def sqLossPartitionFun (x y : Fin n → ℝ) (μ₀ τ w : ℝ) : ℝ :=
  ∫ θ, squaredLossGibbsEvidence x y w θ ∂(gaussianReal μ₀ (.mk (τ ^ 2) (sq_nonneg τ)))
/-- Definitional unfolding of `sqLossPartitionFun`. -/
theorem sqLossPartitionFun_def (x y : Fin n → ℝ) (μ₀ τ w : ℝ) :
    sqLossPartitionFun x y μ₀ τ w =
      ∫ θ, squaredLossGibbsEvidence x y w θ ∂(gaussianReal μ₀ (.mk (τ ^ 2) (sq_nonneg τ))) := rfl
private lemma nnreal_sq_ne_zero {τ : ℝ} (hτ : τ ≠ 0) : NNReal.mk (τ ^ 2) (sq_nonneg τ) ≠ 0 :=
  fun h ↦ hτ (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
private lemma nnreal_posteriorVar_ne_zero (x : Fin n → ℝ) {τ w : ℝ} (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    NNReal.mk (sqLossPosteriorVar x τ w) (sqLossPosteriorVar_nonneg x hτ hw) ≠ 0 :=
  fun h ↦ (sqLossPosteriorVar_pos x hτ hw).ne' (congrArg NNReal.toReal h)
/-- Pointwise factorization of the unnormalised Lebesgue posterior density. -/
theorem gaussianPDFReal_mul_gibbsEvidence_eq (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) (θ : ℝ) :
    gaussianPDFReal μ₀ (.mk (τ ^ 2) (sq_nonneg τ)) θ * squaredLossGibbsEvidence x y w θ =
      ((Real.sqrt (sqLossPosteriorVar x τ w) / |τ|) *
          Real.exp (-sqLossQuadraticObj x y μ₀ τ w (sqLossPosteriorMean x y μ₀ τ w))) *
        gaussianPDFReal (sqLossPosteriorMean x y μ₀ τ w)
          (.mk (sqLossPosteriorVar x τ w) (sqLossPosteriorVar_nonneg x hτ hw)) θ := by
  set v_w := sqLossPosteriorVar x τ w; set m_w := sqLossPosteriorMean x y μ₀ τ w
  set Q_min := sqLossQuadraticObj x y μ₀ τ w m_w
  have hv_pos : 0 < v_w := sqLossPosteriorVar_pos x hτ hw
  have hpi_pos : 0 < 2 * π := by positivity
  have hexp : Real.exp (-(θ - μ₀) ^ 2 / (2 * τ ^ 2)) * Real.exp (-w * squaredLoss x y θ) =
      Real.exp (-Q_min) * Real.exp (-(θ - m_w) ^ 2 / (2 * v_w)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hq := sqLossQuadraticObj_eq_min_add_div_posteriorVar x y μ₀ hτ hw θ
    change (θ - μ₀) ^ 2 / (2 * τ ^ 2) + w * squaredLoss x y θ =
      Q_min + (θ - m_w) ^ 2 / (2 * v_w) at hq
    rw [neg_div, neg_div]; linarith
  simp only [gaussianPDFReal_def, squaredLossGibbsEvidence_apply]
  change (Real.sqrt (2 * π * τ ^ 2))⁻¹ * Real.exp (-(θ - μ₀) ^ 2 / (2 * τ ^ 2)) *
      Real.exp (-w * squaredLoss x y θ) = (Real.sqrt v_w / |τ| * Real.exp (-Q_min)) *
      ((Real.sqrt (2 * π * v_w))⁻¹ * Real.exp (-(θ - m_w) ^ 2 / (2 * v_w)))
  rw [mul_assoc, hexp, Real.sqrt_mul hpi_pos.le (τ ^ 2), Real.sqrt_sq_eq_abs,
    Real.sqrt_mul hpi_pos.le v_w]
  field_simp [(Real.sqrt_pos.mpr hpi_pos).ne', (Real.sqrt_pos.mpr hv_pos).ne', abs_ne_zero.mpr hτ]
/-- Closed-form identity for the generalised Bayes partition function `sqLossPartitionFun`. -/
theorem sqLossPartitionFun_eq (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ} (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    sqLossPartitionFun x y μ₀ τ w = (Real.sqrt (sqLossPosteriorVar x τ w) / |τ|) *
      Real.exp (-sqLossQuadraticObj x y μ₀ τ w (sqLossPosteriorMean x y μ₀ τ w)) := by
  rw [sqLossPartitionFun_def, integral_gaussianReal_eq_integral_smul (nnreal_sq_ne_zero hτ)]
  simp_rw [smul_eq_mul, gaussianPDFReal_mul_gibbsEvidence_eq x y μ₀ hτ hw]
  rw [integral_const_mul,
    integral_gaussianPDFReal_eq_one _ (nnreal_posteriorVar_ne_zero x hτ hw), mul_one]
/-- Lebesgue-integral representation of `sqLossPartitionFun` for `τ ≠ 0`. -/
theorem sqLossPartitionFun_eq_integral_volume (x y : Fin n → ℝ) (μ₀ : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (w : ℝ) : sqLossPartitionFun x y μ₀ τ w =
      ∫ θ, gaussianPDFReal μ₀ (.mk (τ ^ 2) (sq_nonneg τ)) θ * squaredLossGibbsEvidence x y w θ := by
  rw [sqLossPartitionFun_def, integral_gaussianReal_eq_integral_smul (nnreal_sq_ne_zero hτ)]
  simp [smul_eq_mul]
/-- Strict positivity of `sqLossPartitionFun` for `τ ≠ 0` and `0 ≤ w`. -/
theorem sqLossPartitionFun_pos (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ} (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    0 < sqLossPartitionFun x y μ₀ τ w := by
  rw [sqLossPartitionFun_eq x y μ₀ hτ hw]
  have hv := Real.sqrt_pos.mpr (sqLossPosteriorVar_pos x hτ hw)
  have hτabs := abs_pos.mpr hτ; positivity

/-- Unnormalised generalised Bayes posterior measure against the Gaussian prior. -/
noncomputable def sqLossUnnormPosteriorMeasure (x y : Fin n → ℝ) (μ₀ τ w : ℝ) : Measure ℝ :=
  (gaussianReal μ₀ (.mk (τ ^ 2) (sq_nonneg τ))).withDensity
    (fun θ ↦ ENNReal.ofReal (squaredLossGibbsEvidence x y w θ))
/-- Definitional unfolding of `sqLossUnnormPosteriorMeasure`. -/
theorem sqLossUnnormPosteriorMeasure_def (x y : Fin n → ℝ) (μ₀ τ w : ℝ) :
    sqLossUnnormPosteriorMeasure x y μ₀ τ w =
      (gaussianReal μ₀ (.mk (τ ^ 2) (sq_nonneg τ))).withDensity
        (fun θ ↦ ENNReal.ofReal (squaredLossGibbsEvidence x y w θ)) := rfl
private lemma measurable_gibbsEvidence (x y : Fin n → ℝ) (w : ℝ) :
    Measurable (squaredLossGibbsEvidence x y w) := by
  have hm : Measurable (squaredLoss x y) := by unfold squaredLoss; fun_prop
  unfold squaredLossGibbsEvidence; fun_prop
/-- Lebesgue `withDensity` representation of `sqLossUnnormPosteriorMeasure`. -/
theorem sqLossUnnormPosteriorMeasure_eq_withDensity_volume (x y : Fin n → ℝ) (μ₀ : ℝ) {τ : ℝ}
    (hτ : τ ≠ 0) (w : ℝ) :
    sqLossUnnormPosteriorMeasure x y μ₀ τ w = volume.withDensity (fun θ ↦ ENNReal.ofReal
      (gaussianPDFReal μ₀ (.mk (τ ^ 2) (sq_nonneg τ)) θ * squaredLossGibbsEvidence x y w θ)) := by
  rw [sqLossUnnormPosteriorMeasure_def, gaussianReal_of_var_ne_zero μ₀ (nnreal_sq_ne_zero hτ),
    ← withDensity_mul volume (measurable_gaussianPDF _ _)
      (measurable_gibbsEvidence x y w).ennreal_ofReal]
  congr 1 with θ
  rw [Pi.mul_apply, gaussianPDF_def,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg μ₀ (.mk (τ ^ 2) (sq_nonneg τ)) θ)]
/-- Total mass of `sqLossUnnormPosteriorMeasure` equals `ofReal (sqLossPartitionFun ...)`. -/
theorem sqLossUnnormPosteriorMeasure_univ (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    sqLossUnnormPosteriorMeasure x y μ₀ τ w Set.univ =
      ENNReal.ofReal (sqLossPartitionFun x y μ₀ τ w) := by
  rw [sqLossUnnormPosteriorMeasure_eq_withDensity_volume x y μ₀ hτ w,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    sqLossPartitionFun_eq_integral_volume x y μ₀ hτ w, ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [gaussianPDFReal_mul_gibbsEvidence_eq x y μ₀ hτ hw]
    exact (integrable_gaussianPDFReal _ _).const_mul _
  · exact ae_of_all _ fun θ ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ θ)
      (squaredLossGibbsEvidence_pos x y w θ).le

/-- Normalised generalised Bayes posterior measure on `ℝ`. -/
noncomputable def sqLossGeneralisedPosterior (x y : Fin n → ℝ) (μ₀ τ w : ℝ) : Measure ℝ :=
  (sqLossUnnormPosteriorMeasure x y μ₀ τ w Set.univ)⁻¹ • sqLossUnnormPosteriorMeasure x y μ₀ τ w
/-- Definitional unfolding of `sqLossGeneralisedPosterior`. -/
theorem sqLossGeneralisedPosterior_def (x y : Fin n → ℝ) (μ₀ τ w : ℝ) :
    sqLossGeneralisedPosterior x y μ₀ τ w =
      (sqLossUnnormPosteriorMeasure x y μ₀ τ w Set.univ)⁻¹ •
        sqLossUnnormPosteriorMeasure x y μ₀ τ w := rfl
/-- Normalised Lebesgue-density representation of `sqLossGeneralisedPosterior`. -/
theorem sqLossGeneralisedPosterior_eq_withDensity_volume (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    sqLossGeneralisedPosterior x y μ₀ τ w = volume.withDensity (fun θ ↦ ENNReal.ofReal
      ((gaussianPDFReal μ₀ (.mk (τ ^ 2) (sq_nonneg τ)) θ * squaredLossGibbsEvidence x y w θ) /
        sqLossPartitionFun x y μ₀ τ w)) := by
  have hZpos : 0 < sqLossPartitionFun x y μ₀ τ w := sqLossPartitionFun_pos x y μ₀ hτ hw
  have hZinv : (ENNReal.ofReal (sqLossPartitionFun x y μ₀ τ w))⁻¹ ≠ ⊤ := by
    simp [ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le.mpr hZpos]
  rw [sqLossGeneralisedPosterior_def, sqLossUnnormPosteriorMeasure_univ x y μ₀ hτ hw,
    sqLossUnnormPosteriorMeasure_eq_withDensity_volume x y μ₀ hτ w, ← withDensity_smul' _ _ hZinv]
  congr 1 with θ
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hZpos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le), inv_mul_eq_div]
/-- Measure-theoretic Gaussian conjugacy for the generalised Bayes posterior under squared loss. -/
theorem sqLossGeneralisedPosterior_eq_gaussianReal (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    sqLossGeneralisedPosterior x y μ₀ τ w = gaussianReal (sqLossPosteriorMean x y μ₀ τ w)
      (.mk (sqLossPosteriorVar x τ w) (sqLossPosteriorVar_nonneg x hτ hw)) := by
  have hZne : sqLossPartitionFun x y μ₀ τ w ≠ 0 := (sqLossPartitionFun_pos x y μ₀ hτ hw).ne'
  rw [sqLossGeneralisedPosterior_eq_withDensity_volume x y μ₀ hτ hw,
    gaussianReal_of_var_ne_zero _ (nnreal_posteriorVar_ne_zero x hτ hw)]
  congr 1 with θ
  rw [gaussianPDF_def, gaussianPDFReal_mul_gibbsEvidence_eq x y μ₀ hτ hw θ,
    ← sqLossPartitionFun_eq x y μ₀ hτ hw, mul_div_cancel_left₀ _ hZne]
/-- Posterior expectation of `θ` under `sqLossGeneralisedPosterior` equals `sqLossPosteriorMean`. -/
theorem integral_id_sqLossGeneralisedPosterior (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    ∫ θ, θ ∂(sqLossGeneralisedPosterior x y μ₀ τ w) = sqLossPosteriorMean x y μ₀ τ w := by
  rw [sqLossGeneralisedPosterior_eq_gaussianReal x y μ₀ hτ hw, integral_id_gaussianReal]

/-! #### Asymptotic targeting and Gaussian DGP behaviour of `sqLossPosteriorMean` -/

/-- Exact finite-`w` shrinkage formula relating `sqLossPosteriorMean` and `sqLossOLS`. -/
theorem sqLossPosteriorMean_sub_ols {x : Fin n → ℝ} (hx : ∑ i : Fin n, x i ^ 2 ≠ 0)
    (y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ} (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    sqLossPosteriorMean x y μ₀ τ w - sqLossOLS x y =
      sqLossPosteriorVar x τ w * ((μ₀ - sqLossOLS x y) / τ ^ 2) := by
  have hprec : sqLossPosteriorPrecision x τ w ≠ 0 := (sqLossPosteriorPrecision_pos x hτ hw).ne'
  rw [sqLossPosteriorMean_def, sqLossPosteriorVar_def, sqLossPosteriorPrecision_def, sqLossOLS_def]
  field_simp [hx, hτ, hprec]; ring
/-- As `w → ∞`, `sqLossPosteriorVar x τ w` converges to `0` whenever `0 < ∑ i, x i ^ 2`. -/
theorem tendsto_sqLossPosteriorVar_atTop {x : Fin n → ℝ} (hx : 0 < ∑ i : Fin n, x i ^ 2) (τ : ℝ) :
    Tendsto (sqLossPosteriorVar x τ) atTop (nhds 0) := by
  have hpos : 0 < 2 * ∑ i : Fin n, x i ^ 2 := by positivity
  have hlin : Tendsto (fun w : ℝ ↦ 1 / τ ^ 2 + w * (2 * ∑ i : Fin n, x i ^ 2)) atTop atTop :=
    tendsto_const_nhds.add_atTop (Tendsto.atTop_mul_const hpos tendsto_id)
  have heq : sqLossPosteriorPrecision x τ = fun w ↦ 1 / τ ^ 2 + w * (2 * ∑ i : Fin n, x i ^ 2) := by
    ext w; rw [sqLossPosteriorPrecision_def]; ring
  rw [show sqLossPosteriorVar x τ = fun w ↦ (sqLossPosteriorPrecision x τ w)⁻¹ from rfl, heq]
  exact tendsto_inv_atTop_zero.comp hlin
/-- As `w → ∞`, `sqLossPosteriorMean x y μ₀ τ w` converges to `sqLossOLS x y`. -/
theorem tendsto_sqLossPosteriorMean_atTop {x : Fin n → ℝ} (hx : 0 < ∑ i : Fin n, x i ^ 2)
    (y : Fin n → ℝ) (μ₀ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto (sqLossPosteriorMean x y μ₀ τ) atTop (nhds (sqLossOLS x y)) := by
  have hlim : Tendsto
      (fun w : ℝ ↦ sqLossOLS x y + sqLossPosteriorVar x τ w * ((μ₀ - sqLossOLS x y) / τ ^ 2))
      atTop (nhds (sqLossOLS x y + 0 * ((μ₀ - sqLossOLS x y) / τ ^ 2))) :=
    tendsto_const_nhds.add
      ((tendsto_sqLossPosteriorVar_atTop hx τ).mul_const ((μ₀ - sqLossOLS x y) / τ ^ 2))
  simp only [zero_mul, add_zero] at hlim
  refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop (0 : ℝ)] with w hw
  linarith [sqLossPosteriorMean_sub_ols hx.ne' y μ₀ hτ hw]

private lemma integral_const_add_linear_gaussianDGP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℝ) (a : Fin n → ℝ) (σ : ℝ) {ε : Fin n → Ω → ℝ}
    (hε : ∀ i : Fin n, HasLaw (ε i) (gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) P) :
    (∫ ω, c + ∑ i : Fin n, a i * ε i ω ∂P) = c := by
  have hint : ∀ i : Fin n, Integrable (fun ω ↦ a i * ε i ω) P := fun i ↦
    ((hε i).integrable (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))).const_mul (a i)
  rw [integral_add (integrable_const c) (integrable_finsetSum Finset.univ fun i _ ↦ hint i),
    integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hz : (∑ i : Fin n, ∫ ω, a i * ε i ω ∂P) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul, (hε i).integral_eq, integral_id_gaussianReal, mul_zero]
  rw [hz, add_zero]

/-- Under zero-mean Gaussian noise, `sqLossOLS` has exact expectation
`sqLossMisspecTarget x β γ`. -/
theorem integral_sqLossOLS_gaussianDGP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Fin n → ℝ} (hx : ∑ i : Fin n, x i ^ 2 ≠ 0) (β γ σ : ℝ)
    {ε : Fin n → Ω → ℝ}
    (hε : ∀ i : Fin n, HasLaw (ε i) (gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) P) :
    (∫ ω, sqLossOLS x (fun i ↦ misspecifiedQuadraticMean β γ (x i) + ε i ω) ∂P) =
      sqLossMisspecTarget x β γ ∧
      sqLossMisspecTarget x β γ = β + γ * (∑ i : Fin n, x i ^ 3) / ∑ i : Fin n, x i ^ 2 := by
  refine ⟨?_, sqLossMisspecTarget_eq hx β γ⟩
  have hpt : (fun ω ↦ sqLossOLS x (fun i ↦ misspecifiedQuadraticMean β γ (x i) + ε i ω)) =
      fun ω ↦ sqLossMisspecTarget x β γ + ∑ i : Fin n, (x i / ∑ j : Fin n, x j ^ 2) * ε i ω := by
    ext ω; simp only [sqLossOLS_def, sqLossMisspecTarget_def]
    simp_rw [mul_add, Finset.sum_add_distrib, add_div, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpt, integral_const_add_linear_gaussianDGP _ _ σ hε]
/-- Expected `sqLossPosteriorMean` under the misspecified Gaussian DGP and its `w → ∞` limit. -/
theorem integral_sqLossPosteriorMean_gaussianDGP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Fin n → ℝ} (hx : 0 < ∑ i : Fin n, x i ^ 2) (β γ σ μ₀ : ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) {ε : Fin n → Ω → ℝ}
    (hε : ∀ i : Fin n, HasLaw (ε i) (gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) P) :
    (∀ w : ℝ, (∫ ω, sqLossPosteriorMean x
        (fun i ↦ misspecifiedQuadraticMean β γ (x i) + ε i ω) μ₀ τ w ∂P) =
      sqLossPosteriorMean x (fun i ↦ misspecifiedQuadraticMean β γ (x i)) μ₀ τ w) ∧
      Tendsto (fun w ↦ ∫ ω, sqLossPosteriorMean x
        (fun i ↦ misspecifiedQuadraticMean β γ (x i) + ε i ω) μ₀ τ w ∂P)
        atTop (nhds (sqLossMisspecTarget x β γ)) := by
  have hexp : ∀ w : ℝ, (∫ ω, sqLossPosteriorMean x
        (fun i ↦ misspecifiedQuadraticMean β γ (x i) + ε i ω) μ₀ τ w ∂P) =
      sqLossPosteriorMean x (fun i ↦ misspecifiedQuadraticMean β γ (x i)) μ₀ τ w := fun w ↦ by
    have hpt : (fun ω ↦ sqLossPosteriorMean x
          (fun i ↦ misspecifiedQuadraticMean β γ (x i) + ε i ω) μ₀ τ w) =
        fun ω ↦ sqLossPosteriorMean x (fun i ↦ misspecifiedQuadraticMean β γ (x i)) μ₀ τ w +
          ∑ i : Fin n, (2 * w * sqLossPosteriorVar x τ w * x i) * ε i ω := by
      ext ω; simp only [sqLossPosteriorMean_def]
      simp_rw [mul_add, Finset.sum_add_distrib, mul_add, ← add_assoc]
      congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpt, integral_const_add_linear_gaussianDGP _ _ σ hε]
  refine ⟨hexp, ?_⟩; simp_rw [hexp]
  simpa [sqLossOLS_def, sqLossMisspecTarget_def] using
    tendsto_sqLossPosteriorMean_atTop hx (fun i ↦ misspecifiedQuadraticMean β γ (x i)) μ₀ hτ
/-- Under independent zero-mean Gaussian noise, `Var(sqLossOLS) = σ ^ 2 / (∑ i, x i ^ 2)`. -/
theorem variance_sqLossOLS_gaussianDGP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Fin n → ℝ} (hx : ∑ i : Fin n, x i ^ 2 ≠ 0) (β γ σ : ℝ)
    {ε : Fin n → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i : Fin n, HasLaw (ε i) (gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) P) :
    Var[fun ω ↦ sqLossOLS x (fun i ↦ misspecifiedQuadraticMean β γ (x i) + ε i ω); P] =
      σ ^ 2 / ∑ i : Fin n, x i ^ 2 := by
  set S := ∑ i : Fin n, x i ^ 2
  have hmem : ∀ i : Fin n, MemLp (fun ω ↦ (x i / S) * ε i ω) 2 P := fun i ↦
    ((hε i).memLp (memLp_id_gaussianReal 2)).const_mul (x i / S)
  have hpt : (fun ω ↦ sqLossOLS x (fun i ↦ misspecifiedQuadraticMean β γ (x i) + ε i ω)) =
      fun ω ↦ sqLossMisspecTarget x β γ +
        (∑ i ∈ (Finset.univ : Finset (Fin n)), fun ω' ↦ (x i / S) * ε i ω') ω := by
    ext ω; simp only [sqLossOLS_def, sqLossMisspecTarget_def, S, Finset.sum_apply]
    simp_rw [mul_add, Finset.sum_add_distrib, add_div, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin n)))
      fun i j ↦ (fun ω ↦ (x i / S) * ε i ω) ⟂ᵢ[P] (fun ω ↦ (x j / S) * ε j ω) := fun i _ j _ hij ↦
    (hindep.indepFun hij).comp (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)
  rw [hpt, variance_const_add (memLp_finsetSum' Finset.univ fun i _ ↦ hmem i).aestronglyMeasurable,
    IndepFun.variance_sum (fun i _ ↦ hmem i) hpair]
  have hterm : ∀ i : Fin n, Var[fun ω ↦ (x i / S) * ε i ω; P] = (x i / S) ^ 2 * σ ^ 2 := fun i ↦ by
    rw [show (fun ω ↦ (x i / S) * ε i ω) = (x i / S) • ε i from rfl,
      variance_smul, (hε i).variance_eq, variance_id_gaussianReal]; rfl
  simp_rw [hterm]
  have hp : ∀ i : Fin n, (x i / S) ^ 2 * σ ^ 2 = x i ^ 2 * (σ ^ 2 / S ^ 2) := fun _ ↦ by ring
  simp_rw [hp, ← Finset.sum_mul]
  rw [show S * (σ ^ 2 / S ^ 2) = (S / S) * (σ ^ 2 / S) by ring, div_self hx, one_mul]
/-- Canonical product Gaussian probability space witnessing the Gaussian DGP hypotheses. -/
theorem exists_gaussianDGP_witness (n : ℕ) (σ : ℝ) :
    let P : Measure (Fin n → ℝ) :=
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))
    let ε : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧ iIndepFun ε P ∧
      ∀ i : Fin n, HasLaw (ε i) (gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) P :=
  ⟨inferInstance, iIndepFun_pi fun _ ↦ aemeasurable_id, fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) i).hasLaw⟩
end GeneralisedBayes

/-! ### 3. Possibilistic Bayes posterior, interval `α`-cuts, and non-identifiability of `w` -/

section PossibilisticBayes
variable {n : ℕ}

/-- Gaussian-shaped prior possibility profile `π₀(θ) = exp(-((θ - μ₀) ^ 2 / (2 * τ ^ 2)))`. -/
noncomputable def sqLossPriorPossibility (μ₀ τ θ : ℝ) : ℝ :=
  Real.exp (-((θ - μ₀) ^ 2 / (2 * τ ^ 2)))
/-- Function-level unfolding of `sqLossPriorPossibility`. -/
theorem sqLossPriorPossibility_def (μ₀ τ : ℝ) :
    sqLossPriorPossibility μ₀ τ = fun θ ↦ Real.exp (-((θ - μ₀) ^ 2 / (2 * τ ^ 2))) := rfl
/-- Pointwise evaluation of `sqLossPriorPossibility`. -/
@[simp, grind =] theorem sqLossPriorPossibility_apply (μ₀ τ θ : ℝ) :
    sqLossPriorPossibility μ₀ τ θ = Real.exp (-((θ - μ₀) ^ 2 / (2 * τ ^ 2))) := rfl
/-- At `θ = μ₀`, `sqLossPriorPossibility μ₀ τ μ₀ = 1`. -/
theorem sqLossPriorPossibility_self (μ₀ τ : ℝ) : sqLossPriorPossibility μ₀ τ μ₀ = 1 := by
  simp [sqLossPriorPossibility_apply]
/-- `sqLossPriorPossibility` is strictly positive everywhere. -/
theorem sqLossPriorPossibility_pos (μ₀ τ θ : ℝ) : 0 < sqLossPriorPossibility μ₀ τ θ :=
  Real.exp_pos _
/-- `sqLossPriorPossibility` is bounded above by `1` everywhere. -/
theorem sqLossPriorPossibility_le_one (μ₀ τ θ : ℝ) : sqLossPriorPossibility μ₀ τ θ ≤ 1 := by
  rw [sqLossPriorPossibility_apply, Real.exp_le_one_iff]
  have h : 0 ≤ (θ - μ₀) ^ 2 / (2 * τ ^ 2) := by positivity
  linarith
/-- `sqLossPriorPossibility μ₀ τ` satisfies `ProbabilityTheory.IsRealPossibilityDist`. -/
theorem isRealPossibilityDist_sqLossPriorPossibility (μ₀ τ : ℝ) :
    IsRealPossibilityDist (sqLossPriorPossibility μ₀ τ) := by
  have hbdd : BddAbove (Set.range (sqLossPriorPossibility μ₀ τ)) :=
    ⟨1, by rintro _ ⟨θ, rfl⟩; exact sqLossPriorPossibility_le_one μ₀ τ θ⟩
  refine ⟨fun θ ↦ (sqLossPriorPossibility_pos μ₀ τ θ).le, hbdd, le_antisymm ?_ ?_⟩
  · exact csSup_le ⟨_, ⟨μ₀, rfl⟩⟩ (by rintro _ ⟨θ, rfl⟩; exact sqLossPriorPossibility_le_one μ₀ τ θ)
  · exact (sqLossPriorPossibility_self μ₀ τ).symm.trans_le (le_csSup hbdd (Set.mem_range_self μ₀))
/-- For `τ ≠ 0`, `sqLossPriorPossibility μ₀ τ` attains its unit mode uniquely at `θ = μ₀`. -/
theorem sqLossPriorPossibility_eq_one_iff {μ₀ τ θ : ℝ} (hτ : τ ≠ 0) :
    sqLossPriorPossibility μ₀ τ θ = 1 ↔ θ = μ₀ := by
  rw [sqLossPriorPossibility_apply, Real.exp_eq_one_iff, neg_eq_zero, div_eq_zero_iff]
  have h2τ : 2 * τ ^ 2 ≠ 0 := by positivity
  simp [h2τ, sub_eq_zero]

/-- Normalising possibilistic consistency `c_w(D_n) = sup_ϑ π₀(ϑ) exp(-w ℓ_n(ϑ))`. -/
noncomputable def sqLossPossibilisticConsistency (x y : Fin n → ℝ) (μ₀ τ w : ℝ) : ℝ :=
  sSup (Set.range fun ϑ ↦ sqLossPriorPossibility μ₀ τ ϑ * Real.exp (-w * squaredLoss x y ϑ))
/-- Definitional unfolding of `sqLossPossibilisticConsistency`. -/
theorem sqLossPossibilisticConsistency_def (x y : Fin n → ℝ) (μ₀ τ w : ℝ) :
    sqLossPossibilisticConsistency x y μ₀ τ w =
      sSup (Set.range fun ϑ ↦ sqLossPriorPossibility μ₀ τ ϑ * Real.exp (-w * squaredLoss x y ϑ)) :=
  rfl
/-- Possibilistic Bayes posterior `π_w(θ | D_n)` obtained by supremum normalisation. -/
noncomputable def sqLossPossibilisticPosterior (x y : Fin n → ℝ) (μ₀ τ w θ : ℝ) : ℝ :=
  (sqLossPriorPossibility μ₀ τ θ * Real.exp (-w * squaredLoss x y θ)) /
    sSup (Set.range fun ϑ ↦ sqLossPriorPossibility μ₀ τ ϑ * Real.exp (-w * squaredLoss x y ϑ))
/-- Function-level unfolding of `sqLossPossibilisticPosterior`. -/
theorem sqLossPossibilisticPosterior_def (x y : Fin n → ℝ) (μ₀ τ w : ℝ) :
    sqLossPossibilisticPosterior x y μ₀ τ w =
      fun θ ↦ (sqLossPriorPossibility μ₀ τ θ * Real.exp (-w * squaredLoss x y θ)) /
        sSup (Set.range fun ϑ ↦
          sqLossPriorPossibility μ₀ τ ϑ * Real.exp (-w * squaredLoss x y ϑ)) := rfl
/-- Pointwise evaluation of `sqLossPossibilisticPosterior`. -/
@[simp, grind =] theorem sqLossPossibilisticPosterior_apply (x y : Fin n → ℝ) (μ₀ τ w θ : ℝ) :
    sqLossPossibilisticPosterior x y μ₀ τ w θ =
      (sqLossPriorPossibility μ₀ τ θ * Real.exp (-w * squaredLoss x y θ)) /
        sSup (Set.range fun ϑ ↦
          sqLossPriorPossibility μ₀ τ ϑ * Real.exp (-w * squaredLoss x y ϑ)) := rfl
/-- Ratio expression of `sqLossPossibilisticPosterior` over `sqLossPossibilisticConsistency`. -/
theorem sqLossPossibilisticPosterior_eq_div_consistency (x y : Fin n → ℝ) (μ₀ τ w θ : ℝ) :
    sqLossPossibilisticPosterior x y μ₀ τ w θ =
      (sqLossPriorPossibility μ₀ τ θ * Real.exp (-w * squaredLoss x y θ)) /
        sqLossPossibilisticConsistency x y μ₀ τ w := rfl
/-- Unnormalised joint possibility equals `exp(-sqLossQuadraticObj x y μ₀ τ w θ)`. -/
theorem sqLossPriorPossibility_mul_exp_eq (x y : Fin n → ℝ) (μ₀ τ w θ : ℝ) :
    sqLossPriorPossibility μ₀ τ θ * Real.exp (-w * squaredLoss x y θ) =
      Real.exp (-sqLossQuadraticObj x y μ₀ τ w θ) := by
  rw [sqLossPriorPossibility_apply, ← Real.exp_add, sqLossQuadraticObj_apply]; congr 1; ring

/-- Global optimality lower bound: `sqLossPosteriorMean` minimizes `sqLossQuadraticObj`. -/
theorem sqLossQuadraticObj_posteriorMean_le (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) (θ : ℝ) :
    sqLossQuadraticObj x y μ₀ τ w (sqLossPosteriorMean x y μ₀ τ w) ≤
      sqLossQuadraticObj x y μ₀ τ w θ := by
  rw [sqLossQuadraticObj_eq_min_add_curvature_mul_sq x y μ₀ hτ hw θ]
  linarith [mul_nonneg (sqLossCurvature_pos x hτ hw).le
    (sq_nonneg (θ - sqLossPosteriorMean x y μ₀ τ w))]
/-- Unique global minimiser characterization of `sqLossQuadraticObj` for `τ ≠ 0` and `0 ≤ w`. -/
theorem sqLossQuadraticObj_eq_posteriorMean_iff (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) (θ : ℝ) :
    sqLossQuadraticObj x y μ₀ τ w θ =
        sqLossQuadraticObj x y μ₀ τ w (sqLossPosteriorMean x y μ₀ τ w) ↔
      θ = sqLossPosteriorMean x y μ₀ τ w := by
  rw [sqLossQuadraticObj_eq_min_add_curvature_mul_sq x y μ₀ hτ hw θ]
  have hcurv : sqLossCurvature x τ w ≠ 0 := (sqLossCurvature_pos x hτ hw).ne'
  refine ⟨fun h ↦ ?_, by rintro rfl; ring⟩
  have h0 : sqLossCurvature x τ w * (θ - sqLossPosteriorMean x y μ₀ τ w) ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hcurv))
/-- `θ` globally minimizes `sqLossQuadraticObj` iff `θ = sqLossPosteriorMean`. -/
theorem forall_sqLossQuadraticObj_le_iff (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) (θ : ℝ) :
    (∀ ϑ : ℝ, sqLossQuadraticObj x y μ₀ τ w θ ≤ sqLossQuadraticObj x y μ₀ τ w ϑ) ↔
      θ = sqLossPosteriorMean x y μ₀ τ w :=
  ⟨fun h ↦ (sqLossQuadraticObj_eq_posteriorMean_iff x y μ₀ hτ hw θ).mp
      (le_antisymm (h _) (sqLossQuadraticObj_posteriorMean_le x y μ₀ hτ hw θ)),
    by rintro rfl; exact sqLossQuadraticObj_posteriorMean_le x y μ₀ hτ hw⟩
/-- Infimum identity `sInf (Set.range (sqLossQuadraticObj ...)) = Q_w(m_w)`. -/
theorem sInf_range_sqLossQuadraticObj (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    sInf (Set.range (sqLossQuadraticObj x y μ₀ τ w)) =
      sqLossQuadraticObj x y μ₀ τ w (sqLossPosteriorMean x y μ₀ τ w) := by
  set m := sqLossPosteriorMean x y μ₀ τ w
  have hbdd : BddBelow (Set.range (sqLossQuadraticObj x y μ₀ τ w)) :=
    ⟨_, by rintro _ ⟨θ, rfl⟩; exact sqLossQuadraticObj_posteriorMean_le x y μ₀ hτ hw θ⟩
  refine le_antisymm (csInf_le hbdd (Set.mem_range_self m)) (le_csInf ⟨_, ⟨m, rfl⟩⟩ ?_)
  rintro _ ⟨θ, rfl⟩; exact sqLossQuadraticObj_posteriorMean_le x y μ₀ hτ hw θ
/-- Closed-form identity `sqLossPossibilisticConsistency = exp(-Q_w(m_w))`. -/
theorem sqLossPossibilisticConsistency_eq_exp_neg_min (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    sqLossPossibilisticConsistency x y μ₀ τ w =
      Real.exp (-sqLossQuadraticObj x y μ₀ τ w (sqLossPosteriorMean x y μ₀ τ w)) := by
  set m := sqLossPosteriorMean x y μ₀ τ w
  rw [sqLossPossibilisticConsistency_def]; simp_rw [sqLossPriorPossibility_mul_exp_eq]
  have hle : ∀ ϑ : ℝ, Real.exp (-sqLossQuadraticObj x y μ₀ τ w ϑ) ≤
      Real.exp (-sqLossQuadraticObj x y μ₀ τ w m) := fun ϑ ↦
    Real.exp_le_exp.mpr (neg_le_neg (sqLossQuadraticObj_posteriorMean_le x y μ₀ hτ hw ϑ))
  exact le_antisymm (csSup_le ⟨_, ⟨m, rfl⟩⟩ (by rintro _ ⟨ϑ, rfl⟩; exact hle ϑ))
    (le_csSup ⟨_, by rintro _ ⟨ϑ, rfl⟩; exact hle ϑ⟩ (Set.mem_range_self m))
/-- Variational representation `sqLossPossibilisticConsistency = exp(-inf_θ Q_w(θ))`. -/
theorem sqLossPossibilisticConsistency_eq_exp_neg_sInf (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    sqLossPossibilisticConsistency x y μ₀ τ w =
      Real.exp (-sInf (Set.range (sqLossQuadraticObj x y μ₀ τ w))) := by
  rw [sInf_range_sqLossQuadraticObj x y μ₀ hτ hw,
    sqLossPossibilisticConsistency_eq_exp_neg_min x y μ₀ hτ hw]
/-- Strict positivity of `sqLossPossibilisticConsistency` for `τ ≠ 0` and `0 ≤ w`. -/
theorem sqLossPossibilisticConsistency_pos (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) : 0 < sqLossPossibilisticConsistency x y μ₀ τ w := by
  rw [sqLossPossibilisticConsistency_eq_exp_neg_min x y μ₀ hτ hw]; exact Real.exp_pos _
/-- Objective-excess formula `π_w(θ | D_n) = exp(-(Q_w(θ) - Q_w(m_w)))`. -/
theorem sqLossPossibilisticPosterior_eq_exp_sub (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) (θ : ℝ) :
    sqLossPossibilisticPosterior x y μ₀ τ w θ = Real.exp (-(sqLossQuadraticObj x y μ₀ τ w θ -
      sqLossQuadraticObj x y μ₀ τ w (sqLossPosteriorMean x y μ₀ τ w))) := by
  rw [sqLossPossibilisticPosterior_eq_div_consistency, sqLossPriorPossibility_mul_exp_eq,
    sqLossPossibilisticConsistency_eq_exp_neg_min x y μ₀ hτ hw, ← Real.exp_sub]
  congr 1; ring
/-- Log-quadratic form `π_w(θ | D_n) = exp(-sqLossCurvature x τ w * (θ - m_w) ^ 2)`. -/
theorem sqLossPossibilisticPosterior_eq_exp_curvature (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) (θ : ℝ) :
    sqLossPossibilisticPosterior x y μ₀ τ w θ =
      Real.exp (-sqLossCurvature x τ w * (θ - sqLossPosteriorMean x y μ₀ τ w) ^ 2) := by
  rw [sqLossPossibilisticPosterior_eq_exp_sub x y μ₀ hτ hw θ,
    sqLossQuadraticObj_eq_min_add_curvature_mul_sq x y μ₀ hτ hw θ]
  congr 1; ring
/-- At `θ = sqLossPosteriorMean x y μ₀ τ w`, the possibilistic posterior equals `1`. -/
theorem sqLossPossibilisticPosterior_posteriorMean (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    sqLossPossibilisticPosterior x y μ₀ τ w (sqLossPosteriorMean x y μ₀ τ w) = 1 := by
  rw [sqLossPossibilisticPosterior_eq_exp_curvature x y μ₀ hτ hw]; simp
/-- `sqLossPossibilisticPosterior` satisfies `ProbabilityTheory.IsRealPossibilityDist`. -/
theorem isRealPossibilityDist_sqLossPossibilisticPosterior (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    IsRealPossibilityDist (sqLossPossibilisticPosterior x y μ₀ τ w) := by
  set m := sqLossPosteriorMean x y μ₀ τ w
  have hcurv : 0 ≤ sqLossCurvature x τ w := (sqLossCurvature_pos x hτ hw).le
  have hle1 : ∀ θ : ℝ, sqLossPossibilisticPosterior x y μ₀ τ w θ ≤ 1 := fun θ ↦ by
    rw [sqLossPossibilisticPosterior_eq_exp_curvature x y μ₀ hτ hw θ, Real.exp_le_one_iff]
    nlinarith [sq_nonneg (θ - m)]
  have h0 : ∀ θ : ℝ, 0 ≤ sqLossPossibilisticPosterior x y μ₀ τ w θ := fun θ ↦ by
    rw [sqLossPossibilisticPosterior_eq_exp_curvature x y μ₀ hτ hw θ]; exact (Real.exp_pos _).le
  have hbdd : BddAbove (Set.range (sqLossPossibilisticPosterior x y μ₀ τ w)) :=
    ⟨1, by rintro _ ⟨θ, rfl⟩; exact hle1 θ⟩
  exact ⟨h0, hbdd, le_antisymm (csSup_le ⟨_, ⟨m, rfl⟩⟩ (by rintro _ ⟨θ, rfl⟩; exact hle1 θ))
    ((sqLossPossibilisticPosterior_posteriorMean x y μ₀ hτ hw).symm.trans_le
      (le_csSup hbdd (Set.mem_range_self m)))⟩
/-- Unique mode coincidence: `π_w(θ | D_n) = 1 ↔ θ = sqLossPosteriorMean x y μ₀ τ w`. -/
theorem sqLossPossibilisticPosterior_eq_one_iff (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) (θ : ℝ) :
    sqLossPossibilisticPosterior x y μ₀ τ w θ = 1 ↔ θ = sqLossPosteriorMean x y μ₀ τ w := by
  rw [sqLossPossibilisticPosterior_eq_exp_sub x y μ₀ hτ hw θ, Real.exp_eq_one_iff,
    neg_eq_zero, sub_eq_zero]
  exact sqLossQuadraticObj_eq_posteriorMean_iff x y μ₀ hτ hw θ

/-! #### Exact interval `α`-cuts, concentration, and non-identifiability in `w` -/

/-- Radius `√(-log α / sqLossCurvature x τ w)` of the possibilistic `α`-cut. -/
noncomputable def sqLossAlphaCutRadius (x : Fin n → ℝ) (τ w α : ℝ) : ℝ :=
  Real.sqrt (-Real.log α / sqLossCurvature x τ w)
/-- Definitional unfolding of `sqLossAlphaCutRadius`. -/
theorem sqLossAlphaCutRadius_def (x : Fin n → ℝ) (τ w α : ℝ) :
    sqLossAlphaCutRadius x τ w α = Real.sqrt (-Real.log α / sqLossCurvature x τ w) := rfl
/-- Pointwise evaluation of `sqLossAlphaCutRadius`. -/
@[simp, grind =] theorem sqLossAlphaCutRadius_apply (x : Fin n → ℝ) (τ w α : ℝ) :
    sqLossAlphaCutRadius x τ w α = Real.sqrt (-Real.log α / sqLossCurvature x τ w) := rfl
/-- Sublevel-set identity `{θ | α ≤ π_w(θ | D_n)} = {θ | Q_w(θ) ≤ Q_w(m_w) - log α}` for `0 < α`.
-/
theorem sqLossPossibilisticPosterior_alphaCut_eq_sublevel (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w α : ℝ}
    (hα : 0 < α) (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    {θ : ℝ | α ≤ sqLossPossibilisticPosterior x y μ₀ τ w θ} =
      {θ : ℝ | sqLossQuadraticObj x y μ₀ τ w θ ≤
        sqLossQuadraticObj x y μ₀ τ w (sqLossPosteriorMean x y μ₀ τ w) - Real.log α} := by
  ext θ; simp only [Set.mem_ofPred_eq, sqLossPossibilisticPosterior_eq_exp_sub x y μ₀ hτ hw θ,
    ← Real.log_le_iff_le_exp hα]
  constructor <;> intro h <;> linarith
/-- Exact closed-interval `α`-cut identity for every `α ∈ Set.Ioc 0 1`, `τ ≠ 0`, and `0 ≤ w`. -/
theorem sqLossPossibilisticPosterior_alphaCut_eq_Icc (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hτ : τ ≠ 0) (hw : 0 ≤ w) :
    {θ : ℝ | α ≤ sqLossPossibilisticPosterior x y μ₀ τ w θ} =
        {θ : ℝ | sqLossQuadraticObj x y μ₀ τ w θ ≤
          sqLossQuadraticObj x y μ₀ τ w (sqLossPosteriorMean x y μ₀ τ w) - Real.log α} ∧
      {θ : ℝ | α ≤ sqLossPossibilisticPosterior x y μ₀ τ w θ} =
        Set.Icc (sqLossPosteriorMean x y μ₀ τ w - Real.sqrt (-Real.log α / sqLossCurvature x τ w))
          (sqLossPosteriorMean x y μ₀ τ w + Real.sqrt (-Real.log α / sqLossCurvature x τ w)) := by
  have hsub := sqLossPossibilisticPosterior_alphaCut_eq_sublevel x y μ₀ hα.1 hτ hw
  refine ⟨hsub, hsub.trans ?_⟩
  set m := sqLossPosteriorMean x y μ₀ τ w; set a := sqLossCurvature x τ w
  have ha : 0 < a := sqLossCurvature_pos x hτ hw
  have hrad_sq : 0 ≤ -Real.log α / a :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hα.1.le hα.2)) ha.le
  ext θ; simp only [Set.mem_ofPred_eq, Set.mem_Icc,
    sqLossQuadraticObj_eq_min_add_curvature_mul_sq x y μ₀ hτ hw θ]
  change sqLossQuadraticObj x y μ₀ τ w m + a * (θ - m) ^ 2 ≤
      sqLossQuadraticObj x y μ₀ τ w m - Real.log α ↔
    m - Real.sqrt (-Real.log α / a) ≤ θ ∧ θ ≤ m + Real.sqrt (-Real.log α / a)
  have hstep1 : (sqLossQuadraticObj x y μ₀ τ w m + a * (θ - m) ^ 2 ≤
      sqLossQuadraticObj x y μ₀ τ w m - Real.log α) ↔ a * (θ - m) ^ 2 ≤ -Real.log α :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hstep2 : ((θ - m) ^ 2 ≤ -Real.log α / a) ↔ |θ - m| ≤ Real.sqrt (-Real.log α / a) :=
    ⟨fun h ↦ Real.sqrt_sq_eq_abs (θ - m) ▸ Real.sqrt_le_sqrt h, fun h ↦ by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2; rwa [sq_abs, Real.sq_sqrt hrad_sq] at hsq⟩
  rw [hstep1, ← le_div_iff₀' ha, hstep2, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- `sqLossCurvature x τ w` is non-decreasing in `w`. -/
theorem sqLossCurvature_mono (x : Fin n → ℝ) (τ : ℝ) {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) :
    sqLossCurvature x τ w₁ ≤ sqLossCurvature x τ w₂ := by
  rw [sqLossCurvature_def, sqLossCurvature_def]
  linarith [mul_le_mul_of_nonneg_right hw (sum_sq_nonneg x)]
/-- `sqLossCurvature x τ w` is strictly increasing in `w` when `0 < ∑ i, x i ^ 2`. -/
theorem sqLossCurvature_strictMono {x : Fin n → ℝ} (hx : 0 < ∑ i : Fin n, x i ^ 2)
    (τ : ℝ) {w₁ w₂ : ℝ} (hw : w₁ < w₂) : sqLossCurvature x τ w₁ < sqLossCurvature x τ w₂ := by
  rw [sqLossCurvature_def, sqLossCurvature_def]; linarith [mul_lt_mul_of_pos_right hw hx]
/-- Generalised Bayes posterior variance `sqLossPosteriorVar x τ w` is non-increasing in `w ≥ 0`. -/
theorem sqLossPosteriorVar_anti (x : Fin n → ℝ) {τ w₁ w₂ : ℝ}
    (hτ : τ ≠ 0) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    sqLossPosteriorVar x τ w₂ ≤ sqLossPosteriorVar x τ w₁ := by
  rw [sqLossPosteriorVar_def, sqLossPosteriorVar_def,
    sqLossPosteriorPrecision_eq_two_mul_sqLossCurvature,
    sqLossPosteriorPrecision_eq_two_mul_sqLossCurvature]
  exact inv_anti₀ (by linarith [sqLossCurvature_pos x hτ hw₁])
    (by linarith [sqLossCurvature_mono x τ hw])
/-- Generalised Bayes posterior variance is strictly decreasing when `0 < ∑ i, x i ^ 2`. -/
theorem sqLossPosteriorVar_strictAnti {x : Fin n → ℝ} (hx : 0 < ∑ i : Fin n, x i ^ 2)
    {τ w₁ w₂ : ℝ} (hτ : τ ≠ 0) (hw₁ : 0 ≤ w₁) (hw : w₁ < w₂) :
    sqLossPosteriorVar x τ w₂ < sqLossPosteriorVar x τ w₁ := by
  rw [sqLossPosteriorVar_def, sqLossPosteriorVar_def,
    sqLossPosteriorPrecision_eq_two_mul_sqLossCurvature,
    sqLossPosteriorPrecision_eq_two_mul_sqLossCurvature]
  exact inv_strictAnti₀ (by linarith [sqLossCurvature_pos x hτ hw₁])
    (by linarith [sqLossCurvature_strictMono hx τ hw])
/-- Possibilistic `α`-cut radius is non-increasing in `w ≥ 0` for `α ∈ Set.Ioc 0 1`. -/
theorem sqLossAlphaCutRadius_anti (x : Fin n → ℝ) {τ w₁ w₂ α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hτ : τ ≠ 0) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    Real.sqrt (-Real.log α / sqLossCurvature x τ w₂) ≤
      Real.sqrt (-Real.log α / sqLossCurvature x τ w₁) :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
    (neg_nonneg.mpr (Real.log_nonpos hα.1.le hα.2)) (sqLossCurvature_pos x hτ hw₁)
    (sqLossCurvature_mono x τ hw))
/-- Possibilistic `α`-cut radius is strictly decreasing in `w ≥ 0` on `α ∈ Set.Ioo 0 1`. -/
theorem sqLossAlphaCutRadius_strictAnti {x : Fin n → ℝ} (hx : 0 < ∑ i : Fin n, x i ^ 2)
    {τ w₁ w₂ α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hτ : τ ≠ 0) (hw₁ : 0 ≤ w₁) (hw : w₁ < w₂) :
    Real.sqrt (-Real.log α / sqLossCurvature x τ w₂) <
      Real.sqrt (-Real.log α / sqLossCurvature x τ w₁) := by
  have hc₁ : 0 < sqLossCurvature x τ w₁ := sqLossCurvature_pos x hτ hw₁
  have hc₂ : 0 < sqLossCurvature x τ w₂ := sqLossCurvature_pos x hτ (hw₁.trans hw.le)
  have hlog : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα.1 hα.2)
  exact Real.sqrt_lt_sqrt (div_nonneg hlog.le hc₂.le)
    (div_lt_div_of_pos_left hlog hc₁ (sqLossCurvature_strictMono hx τ hw))
/-- At `w = 0`, `sqLossPossibilisticConsistency x y μ₀ τ 0 = 1`. -/
theorem sqLossPossibilisticConsistency_zero (x y : Fin n → ℝ) (μ₀ τ : ℝ) :
    sqLossPossibilisticConsistency x y μ₀ τ 0 = 1 := by
  rw [sqLossPossibilisticConsistency_def]; simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  exact (isRealPossibilityDist_sqLossPriorPossibility μ₀ τ).sSup_range
/-- `sqLossPossibilisticConsistency` is monotone non-increasing on `0 ≤ w₁ ≤ w₂`. -/
theorem sqLossPossibilisticConsistency_anti (x y : Fin n → ℝ) (μ₀ : ℝ)
    {τ w₁ w₂ : ℝ} (hτ : τ ≠ 0) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    sqLossPossibilisticConsistency x y μ₀ τ w₂ ≤ sqLossPossibilisticConsistency x y μ₀ τ w₁ := by
  have hw₂ : 0 ≤ w₂ := hw₁.trans hw
  set m₁ := sqLossPosteriorMean x y μ₀ τ w₁; set m₂ := sqLossPosteriorMean x y μ₀ τ w₂
  rw [sqLossPossibilisticConsistency_eq_exp_neg_min x y μ₀ hτ hw₂,
    sqLossPossibilisticConsistency_eq_exp_neg_min x y μ₀ hτ hw₁, Real.exp_le_exp, neg_le_neg_iff]
  calc sqLossQuadraticObj x y μ₀ τ w₁ m₁
    _ ≤ sqLossQuadraticObj x y μ₀ τ w₁ m₂ := sqLossQuadraticObj_posteriorMean_le x y μ₀ hτ hw₁ m₂
    _ ≤ sqLossQuadraticObj x y μ₀ τ w₂ m₂ := by
      rw [sqLossQuadraticObj_apply, sqLossQuadraticObj_apply]
      linarith [mul_le_mul_of_nonneg_right hw (squaredLoss_nonneg x y m₂)]
/-- Upper bound `sqLossPossibilisticConsistency x y μ₀ τ w ≤ 1` for `τ ≠ 0` and `0 ≤ w`. -/
theorem sqLossPossibilisticConsistency_le_one (x y : Fin n → ℝ) (μ₀ : ℝ) {τ w : ℝ}
    (hτ : τ ≠ 0) (hw : 0 ≤ w) : sqLossPossibilisticConsistency x y μ₀ τ w ≤ 1 :=
  (sqLossPossibilisticConsistency_anti x y μ₀ hτ le_rfl hw).trans_eq
    (sqLossPossibilisticConsistency_zero x y μ₀ τ)
/-- Strict decrease of `sqLossPossibilisticConsistency` when `∀ θ, 0 < squaredLoss x y θ`. -/
theorem sqLossPossibilisticConsistency_strictAnti_of_pos (x y : Fin n → ℝ) (μ₀ : ℝ)
    (hloss : ∀ θ : ℝ, 0 < squaredLoss x y θ) {τ w₁ w₂ : ℝ} (hτ : τ ≠ 0) (hw₁ : 0 ≤ w₁)
    (hw : w₁ < w₂) :
    sqLossPossibilisticConsistency x y μ₀ τ w₂ < sqLossPossibilisticConsistency x y μ₀ τ w₁ := by
  have hw₂ : 0 ≤ w₂ := hw₁.trans hw.le
  set m₁ := sqLossPosteriorMean x y μ₀ τ w₁; set m₂ := sqLossPosteriorMean x y μ₀ τ w₂
  rw [sqLossPossibilisticConsistency_eq_exp_neg_min x y μ₀ hτ hw₂,
    sqLossPossibilisticConsistency_eq_exp_neg_min x y μ₀ hτ hw₁, Real.exp_lt_exp, neg_lt_neg_iff]
  calc sqLossQuadraticObj x y μ₀ τ w₁ m₁
    _ ≤ sqLossQuadraticObj x y μ₀ τ w₁ m₂ := sqLossQuadraticObj_posteriorMean_le x y μ₀ hτ hw₁ m₂
    _ < sqLossQuadraticObj x y μ₀ τ w₂ m₂ := by
      rw [sqLossQuadraticObj_apply, sqLossQuadraticObj_apply]
      linarith [mul_lt_mul_of_pos_right hw (hloss m₂)]
/-- Genuine quadratic misspecification (`γ ≠ 0`) on two distinct nonzero design points produces
`0 < squaredLoss x y θ` for every linear parameter `θ : ℝ`. -/
theorem squaredLoss_pos_of_misspecifiedQuadraticMean {x : Fin n → ℝ} {i j : Fin n}
    (hi : x i ≠ 0) (hj : x j ≠ 0) (hij : x i ≠ x j) (β : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (θ : ℝ) :
    0 < squaredLoss x (fun k ↦ misspecifiedQuadraticMean β γ (x k)) θ := by
  by_contra hle
  have hzero : squaredLoss x (fun k ↦ misspecifiedQuadraticMean β γ (x k)) θ = 0 :=
    le_antisymm (not_lt.mp hle) (squaredLoss_nonneg _ _ θ)
  have hterm : ∀ k : Fin n, (misspecifiedQuadraticMean β γ (x k) - θ * x k) ^ 2 = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg _).mp hzero k (Finset.mem_univ k)
  have hki : β * x i + γ * x i ^ 2 - θ * x i = 0 := sq_eq_zero_iff.mp (hterm i)
  have hkj : β * x j + γ * x j ^ 2 - θ * x j = 0 := sq_eq_zero_iff.mp (hterm j)
  have h1 : β + γ * x i - θ = 0 :=
    (mul_eq_zero.mp (by linarith : x i * (β + γ * x i - θ) = 0)).resolve_left hi
  have h2 : β + γ * x j - θ = 0 :=
    (mul_eq_zero.mp (by linarith : x j * (β + γ * x j - θ) = 0)).resolve_left hj
  exact sub_ne_zero.mpr hij ((mul_eq_zero.mp (by linarith : γ * (x i - x j) = 0)).resolve_left hγ)
end PossibilisticBayes
end Papers.arxiv_2607_08019
