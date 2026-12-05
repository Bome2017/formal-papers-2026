module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McBride, Pratik Khandagale, Cristina
   Garcia-Cardona, Yen Ting Lin, "Wasserstein Gradient Flows and Forward-Only Diffusion Are Not
   Enough for Multimodal Sampling", arXiv:2610.02081 (v1), https://arxiv.org/abs/2610.02081v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2610_02081.FokkerPlanckSpectral
public import Papers.arxiv_2610_02081.MeanFirstPassageTime
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Concentration.Poincare.Constant

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Moments.Variance

/-!
# Multimodal Gaussian Mixtures, Dimensionality Bridges, and Poincaré Barriers

Multi-dimensional bimodal Gaussian mixture framework of `arXiv:2610.02081v1` under standard Lean
axioms on `EuclideanSpace ℝ (Fin D)`:

1. **$D$-dimensional isotropic Gaussians and bimodal Gaussian mixtures**:
   `isotropicGaussianDensity`, `bimodalGaussianMixture`, product factorization in $D + 1$
   dimensions, marginal integration reduction to `bimodalGaussian1D`, and `populationLeftModeMass`
   (`erfc` formulas and $d \to \infty$ asymptotics).
2. **One-dimensional (`Fin 1`) bridges and marginal Fokker--Planck reduction**:
   identifications between `scoreField`, `fodpGenerator`, and `fokkerPlanckOp` on
   `EuclideanSpace ℝ (Fin 1)` and `backwardGenerator1D`, plus separation-axis decoupling for
   `bimodalGaussianMixture (D + 1)` in score, generator, Fokker--Planck product evolutions, and
   first-coordinate marginals.
3. **Exponential Poincaré constant growth in all dimensions $D \ge 1$**:
   exponential lower bounds on `PoincareInequality` and `poincareConstant` via
   `Real.smoothTransition` barrier tests along the separation axis.

## Main declarations

* `Papers.arxiv_2610_02081.firstCoordUnit`, `Papers.arxiv_2610_02081.isotropicGaussianDensity`,
  `Papers.arxiv_2610_02081.bimodalGaussianMixture`,
  `Papers.arxiv_2610_02081.bimodalGaussianMixture_succ_eq_prod`,
  `Papers.arxiv_2610_02081.populationLeftModeMass`, `Papers.arxiv_2610_02081.finOneEquivReal`,
  `Papers.arxiv_2610_02081.scoreField_finOne`, `Papers.arxiv_2610_02081.fodpGenerator_finOne`,
  `Papers.arxiv_2610_02081.fokkerPlanckOp_finOne`,
  `Papers.arxiv_2610_02081.scoreField_bimodalGaussianMixture_zero`,
  `Papers.arxiv_2610_02081.scoreField_bimodalGaussianMixture_succ`,
  `Papers.arxiv_2610_02081.fodpGenerator_bimodalGaussianMixture_comp_zero`,
  `Papers.arxiv_2610_02081.fokkerPlanckOp_bimodalGaussianMixture_prod`,
  `Papers.arxiv_2610_02081.poincareConstant_bimodalGaussianMixture_ge`,
  `Papers.arxiv_2610_02081.poincareConstant_bimodalGaussianMixture_ge_sharp`.

## Source correspondence

* Section 2, Section 3.1--3.2, and Appendix D of `arXiv:2610.02081v1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology Real
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_2610_02081

/-! ### 1. Multi-Dimensional Isotropic Gaussians and Bimodal Gaussian Mixtures -/

section BimodalGaussianMixture

/-- Canonical first-coordinate unit vector $e_1 \in \mathbb{R}^D$. -/
def firstCoordUnit (D : ℕ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun i : Fin D ↦ if i.1 = 0 then (1 : ℝ) else 0

/-- Definitional unfolding of `firstCoordUnit`. -/
theorem firstCoordUnit_def (D : ℕ) :
    firstCoordUnit D = WithLp.toLp 2 fun i : Fin D ↦ if i.1 = 0 then (1 : ℝ) else 0 := rfl

/-- Coordinate evaluation of `firstCoordUnit`. -/
@[simp, grind =]
theorem firstCoordUnit_apply (D : ℕ) (i : Fin D) :
    firstCoordUnit D i = if i.1 = 0 then (1 : ℝ) else 0 := rfl

/-- Identification `firstCoordUnit D = EuclideanSpace.single 0 1` when `NeZero D`. -/
theorem firstCoordUnit_eq_single (D : ℕ) [NeZero D] :
    firstCoordUnit D = EuclideanSpace.single 0 1 := by
  ext i; rw [firstCoordUnit_apply, PiLp.single_apply]
  by_cases hi : i = 0
  · subst hi; simp
  · have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hi, hne]

/-- Euclidean norm `‖firstCoordUnit D‖ = 1` for `NeZero D`. -/
theorem norm_firstCoordUnit (D : ℕ) [NeZero D] : ‖firstCoordUnit D‖ = 1 := by
  rw [firstCoordUnit_eq_single D, PiLp.norm_single, norm_one]

/-- Isotropic $D$-dimensional Gaussian density $\mathcal{N}(x; \mu, \sigma^2 I_D)$. -/
def isotropicGaussianDensity (D : ℕ) (μ : EuclideanSpace ℝ (Fin D)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (√(2 * π) * σ) ^ (-(D : ℤ)) * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `isotropicGaussianDensity`. -/
theorem isotropicGaussianDensity_def (D : ℕ) (μ : EuclideanSpace ℝ (Fin D)) (σ : ℝ) :
    isotropicGaussianDensity D μ σ =
      fun x ↦ (√(2 * π) * σ) ^ (-(D : ℤ)) * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Pointwise evaluation of `isotropicGaussianDensity`. -/
@[simp, grind =]
theorem isotropicGaussianDensity_apply (D : ℕ) (μ : EuclideanSpace ℝ (Fin D)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    isotropicGaussianDensity D μ σ x =
      (√(2 * π) * σ) ^ (-(D : ℤ)) * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)) := rfl

private def varNN (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

private lemma gaussianPDFReal_sq_eq' (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      (√(2 * π) * σ)⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hdef := congrFun (ProbabilityTheory.gaussianPDFReal_def μ v) x
  have hv : (v : ℝ) = σ ^ 2 := rfl
  rw [hv, Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_sq hσ.le] at hdef
  exact hdef

private lemma var_ne_zero_mm {σ : ℝ} (hσ : 0 < σ) : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
  fun h ↦ (pow_ne_zero 2 hσ.ne') (congrArg NNReal.toReal h)

/-- Product factorization of `isotropicGaussianDensity` into 1D Gaussian densities (`σ > 0`). -/
theorem isotropicGaussianDensity_eq_prod {D : ℕ} (μ : EuclideanSpace ℝ (Fin D)) {σ : ℝ}
    (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin D)) :
    isotropicGaussianDensity D μ σ x =
      ∏ i : Fin D, ProbabilityTheory.gaussianPDFReal (μ i) ⟨σ ^ 2, sq_nonneg σ⟩ (x i) := by
  have hnorm : ‖x - μ‖ ^ 2 = ∑ i : Fin D, (x i - μ i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hpref : (√(2 * π) * σ) ^ (-(D : ℤ)) = ∏ _i : Fin D, (√(2 * π) * σ)⁻¹ := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hexp : Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)) =
      ∏ i : Fin D, Real.exp (-(x i - μ i) ^ 2 / (2 * σ ^ 2)) := by
    rw [hnorm, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  rw [isotropicGaussianDensity_apply, hpref, hexp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (gaussianPDFReal_sq_eq' (μ i) hσ (x i)).symm

/-- Smoothness ($C^\infty$) of `isotropicGaussianDensity`. -/
theorem contDiff_isotropicGaussianDensity (D : ℕ) (μ : EuclideanSpace ℝ (Fin D)) (σ : ℝ) :
    ContDiff ℝ ∞ (isotropicGaussianDensity D μ σ) := by
  rw [isotropicGaussianDensity_def]
  exact contDiff_const.mul
    ((((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div_const (2 * σ ^ 2)).exp)

/-- Continuity of `isotropicGaussianDensity`. -/
theorem continuous_isotropicGaussianDensity (D : ℕ) (μ : EuclideanSpace ℝ (Fin D)) (σ : ℝ) :
    Continuous (isotropicGaussianDensity D μ σ) :=
  (contDiff_isotropicGaussianDensity D μ σ).continuous

/-- Strict positivity of `isotropicGaussianDensity` for `σ > 0`. -/
theorem isotropicGaussianDensity_pos (D : ℕ) (μ : EuclideanSpace ℝ (Fin D)) {σ : ℝ}
    (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin D)) :
    0 < isotropicGaussianDensity D μ σ x := by
  rw [isotropicGaussianDensity_apply]
  exact mul_pos (zpow_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ) _) (Real.exp_pos _)

/-- Lebesgue integrability of `isotropicGaussianDensity` for `σ > 0`. -/
theorem integrable_isotropicGaussianDensity (D : ℕ) (μ : EuclideanSpace ℝ (Fin D)) {σ : ℝ}
    (hσ : 0 < σ) : Integrable (isotropicGaussianDensity D μ σ) volume := by
  rw [show isotropicGaussianDensity D μ σ = fun x ↦ ∏ i : Fin D,
      ProbabilityTheory.gaussianPDFReal (μ i) ⟨σ ^ 2, sq_nonneg σ⟩ (x i) from
    funext (isotropicGaussianDensity_eq_prod μ hσ),
    ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin D)).symm.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin D → ℝ)).measurableEmbedding]
  exact Integrable.fintype_prod fun i ↦ ProbabilityTheory.integrable_gaussianPDFReal (μ i) _

/-- Normalization $\int_{\mathbb{R}^D} \mathcal{N}(x; \mu, \sigma^2 I_D)\,\mathrm{d}x = 1$. -/
theorem integral_isotropicGaussianDensity (D : ℕ) (μ : EuclideanSpace ℝ (Fin D)) {σ : ℝ}
    (hσ : 0 < σ) : ∫ x, isotropicGaussianDensity D μ σ x = 1 := by
  simp_rw [isotropicGaussianDensity_eq_prod μ hσ]
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin D)).symm.integral_comp']
  change ∫ x : Fin D → ℝ, (∏ i : Fin D,
    ProbabilityTheory.gaussianPDFReal (μ i) ⟨σ ^ 2, sq_nonneg σ⟩ (x i)) = 1
  rw [integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_eq_one fun i _ ↦
    ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ i) (var_ne_zero_mm hσ)

/-- `isotropicGaussianDensity D μ σ` is a Lebesgue probability density for `σ > 0`. -/
theorem isProbDensity_isotropicGaussianDensity (D : ℕ) (μ : EuclideanSpace ℝ (Fin D)) {σ : ℝ}
    (hσ : 0 < σ) : InformationTheory.IsProbDensity volume (isotropicGaussianDensity D μ σ) := by
  rw [InformationTheory.isProbDensity_iff]
  exact ⟨(continuous_isotropicGaussianDensity D μ σ).aemeasurable,
    ae_of_all _ fun x ↦ (isotropicGaussianDensity_pos D μ hσ x).le,
    integrable_isotropicGaussianDensity D μ hσ, integral_isotropicGaussianDensity D μ hσ⟩

/-- $D$-dimensional bimodal Gaussian mixture target density
$\nu(x) = w_1 \mathcal{N}(x; d e_1, \sigma^2 I_D) + w_2 \mathcal{N}(x; -d e_1, \sigma^2 I_D)$. -/
def bimodalGaussianMixture (D : ℕ) (w₁ w₂ d σ : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  w₁ * isotropicGaussianDensity D (d • firstCoordUnit D) σ x +
    w₂ * isotropicGaussianDensity D ((-d) • firstCoordUnit D) σ x

/-- Definitional unfolding of `bimodalGaussianMixture`. -/
theorem bimodalGaussianMixture_def (D : ℕ) (w₁ w₂ d σ : ℝ) :
    bimodalGaussianMixture D w₁ w₂ d σ =
      fun x ↦
        w₁ * isotropicGaussianDensity D (d • firstCoordUnit D) σ x +
          w₂ * isotropicGaussianDensity D ((-d) • firstCoordUnit D) σ x := rfl

/-- Pointwise evaluation of `bimodalGaussianMixture`. -/
@[simp, grind =]
theorem bimodalGaussianMixture_apply (D : ℕ) (w₁ w₂ d σ : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    bimodalGaussianMixture D w₁ w₂ d σ x =
      w₁ * isotropicGaussianDensity D (d • firstCoordUnit D) σ x +
        w₂ * isotropicGaussianDensity D ((-d) • firstCoordUnit D) σ x := rfl

/-- Evaluation of `bimodalGaussianMixture` via `EuclideanSpace.single 0 1` for `NeZero D`. -/
theorem bimodalGaussianMixture_eq_single (D : ℕ) [NeZero D] (w₁ w₂ d σ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    bimodalGaussianMixture D w₁ w₂ d σ x =
      w₁ * isotropicGaussianDensity D (d • EuclideanSpace.single 0 1) σ x +
        w₂ * isotropicGaussianDensity D ((-d) • EuclideanSpace.single 0 1) σ x := by
  rw [bimodalGaussianMixture_apply, firstCoordUnit_eq_single D]

/-- Product factorization in $D + 1$ dimensions into `bimodalGaussian1D` and transverse
Gaussians. -/
theorem bimodalGaussianMixture_succ_eq_prod {D : ℕ} (w₁ w₂ d : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin (D + 1))) :
    bimodalGaussianMixture (D + 1) w₁ w₂ d σ x =
      bimodalGaussian1D w₁ w₂ d σ (x 0) *
        ∏ i : Fin D, ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (x i.succ) := by
  have hcomp : ∀ (c : ℝ) (j : Fin (D + 1)),
      (c • firstCoordUnit (D + 1)) j = if j = 0 then c else 0 := fun c j ↦ by
    rw [PiLp.smul_apply, firstCoordUnit_apply, smul_eq_mul]
    by_cases hj : j = 0
    · subst hj; simp
    · have hne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj, hne]
  have hfac : ∀ c : ℝ,
      isotropicGaussianDensity (D + 1) (c • firstCoordUnit (D + 1)) σ x =
        ProbabilityTheory.gaussianPDFReal c ⟨σ ^ 2, sq_nonneg σ⟩ (x 0) *
          ∏ i : Fin D, ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (x i.succ) := by
    intro c; rw [isotropicGaussianDensity_eq_prod _ hσ, Fin.prod_univ_succ]
    simp only [hcomp, ↓reduceIte, Fin.succ_ne_zero]
  rw [bimodalGaussianMixture_apply, hfac d, hfac (-d), bimodalGaussian1D_apply]; ring

/-- Smoothness ($C^\infty$) of `bimodalGaussianMixture`. -/
theorem contDiff_bimodalGaussianMixture (D : ℕ) (w₁ w₂ d σ : ℝ) :
    ContDiff ℝ ∞ (bimodalGaussianMixture D w₁ w₂ d σ) := by
  rw [bimodalGaussianMixture_def]
  exact (contDiff_const.mul (contDiff_isotropicGaussianDensity D _ σ)).add
    (contDiff_const.mul (contDiff_isotropicGaussianDensity D _ σ))

/-- Continuity of `bimodalGaussianMixture`. -/
theorem continuous_bimodalGaussianMixture (D : ℕ) (w₁ w₂ d σ : ℝ) :
    Continuous (bimodalGaussianMixture D w₁ w₂ d σ) :=
  (contDiff_bimodalGaussianMixture D w₁ w₂ d σ).continuous

/-- Strict positivity of `bimodalGaussianMixture` when `0 ≤ w₁, 0 ≤ w₂`, `w₁ + w₂ = 1`, `0 < σ`. -/
theorem bimodalGaussianMixture_pos (D : ℕ) {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ} (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin D)) :
    0 < bimodalGaussianMixture D w₁ w₂ d σ x := by
  have hg₁ := isotropicGaussianDensity_pos D (d • firstCoordUnit D) hσ x
  have hg₂ := isotropicGaussianDensity_pos D ((-d) • firstCoordUnit D) hσ x
  rw [bimodalGaussianMixture_apply]
  rcases hw₁.eq_or_lt with rfl | hw₁_pos
  · rw [show w₂ = 1 by linarith]; positivity
  · linarith [mul_pos hw₁_pos hg₁, mul_nonneg hw₂ hg₂.le]

/-- Lebesgue integrability of `bimodalGaussianMixture` for `σ > 0`. -/
theorem integrable_bimodalGaussianMixture (D : ℕ) (w₁ w₂ d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (bimodalGaussianMixture D w₁ w₂ d σ) volume := by
  rw [bimodalGaussianMixture_def]
  exact ((integrable_isotropicGaussianDensity D _ hσ).const_mul w₁).add
    ((integrable_isotropicGaussianDensity D _ hσ).const_mul w₂)

/-- Normalization $\int_{\mathbb{R}^D} \nu(x)\,\mathrm{d}x = 1$ of `bimodalGaussianMixture`. -/
theorem integral_bimodalGaussianMixture (D : ℕ) {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ} (hw : w₁ + w₂ = 1)
    (hσ : 0 < σ) : ∫ x, bimodalGaussianMixture D w₁ w₂ d σ x = 1 := by
  rw [bimodalGaussianMixture_def,
    integral_add ((integrable_isotropicGaussianDensity D _ hσ).const_mul w₁)
      ((integrable_isotropicGaussianDensity D _ hσ).const_mul w₂),
    integral_const_mul, integral_const_mul, integral_isotropicGaussianDensity D _ hσ,
    integral_isotropicGaussianDensity D _ hσ]
  linarith

/-- `bimodalGaussianMixture D w₁ w₂ d σ` is a Lebesgue probability density. -/
theorem isProbDensity_bimodalGaussianMixture (D : ℕ) {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) :
    InformationTheory.IsProbDensity volume (bimodalGaussianMixture D w₁ w₂ d σ) := by
  rw [InformationTheory.isProbDensity_iff]
  exact ⟨(continuous_bimodalGaussianMixture D w₁ w₂ d σ).aemeasurable,
    ae_of_all _ fun x ↦ (bimodalGaussianMixture_pos D d hw₁ hw₂ hw hσ x).le,
    integrable_bimodalGaussianMixture D w₁ w₂ d hσ, integral_bimodalGaussianMixture D d hw hσ⟩

/-- **First-coordinate integral reduction** to 1D integration against `bimodalGaussian1D`. -/
theorem integral_comp_zero_mul_bimodalGaussianMixture {D : ℕ} (w₁ w₂ d : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (h : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin (D + 1)),
        h (x 0) * bimodalGaussianMixture (D + 1) w₁ w₂ d σ x) =
      ∫ t : ℝ, h t * bimodalGaussian1D w₁ w₂ d σ t := by
  let g₁ : ℝ → ℝ := fun t ↦ h t * bimodalGaussian1D w₁ w₂ d σ t
  let g₂ : (Fin D → ℝ) → ℝ :=
    fun y ↦ ∏ i : Fin D, ProbabilityTheory.gaussianPDFReal 0 (varNN σ) (y i)
  have hrew : (fun x : EuclideanSpace ℝ (Fin (D + 1)) ↦
        h (x 0) * bimodalGaussianMixture (D + 1) w₁ w₂ d σ x) =
      fun x ↦ g₁ (x 0) * g₂ (fun i : Fin D ↦ x i.succ) := by
    ext x; rw [bimodalGaussianMixture_succ_eq_prod w₁ w₂ d hσ x]
    change h (x 0) * (bimodalGaussian1D w₁ w₂ d σ (x 0) * g₂ fun i ↦ x i.succ) = _
    ring
  rw [hrew, ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin (D + 1))).symm.integral_comp']
  change ∫ z : Fin (D + 1) → ℝ, g₁ (z 0) * g₂ (fun i : Fin D ↦ z i.succ) = _
  rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (D + 1) ↦ ℝ) 0).symm.integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
  change (∫ p : ℝ × (Fin D → ℝ), g₁ p.1 * g₂ p.2) = _
  rw [Measure.volume_eq_prod, integral_prod_mul g₁ g₂]
  have hg₂_int : ∫ y : Fin D → ℝ, g₂ y = 1 := by
    rw [integral_fintype_prod_volume_eq_prod]
    exact Finset.prod_eq_one fun i _ ↦
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (var_ne_zero_mm hσ)
  rw [hg₂_int, mul_one]

/-- **First-coordinate set-integral reduction** on slabs `{z | z 0 ∈ s}`. -/
theorem setIntegral_preimage_zero_bimodalGaussianMixture {D : ℕ} (w₁ w₂ d : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {s : Set ℝ} (hs : MeasurableSet s) (h : ℝ → ℝ) :
    (∫ x in {z : EuclideanSpace ℝ (Fin (D + 1)) | z 0 ∈ s},
        h (x 0) * bimodalGaussianMixture (D + 1) w₁ w₂ d σ x) =
      ∫ t in s, h t * bimodalGaussian1D w₁ w₂ d σ t := by
  have hs_pre : MeasurableSet {z : EuclideanSpace ℝ (Fin (D + 1)) | z 0 ∈ s} :=
    hs.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D + 1))).continuous.measurable
  rw [← integral_indicator hs_pre, ← integral_indicator hs]
  have h1 :
      {z : EuclideanSpace ℝ (Fin (D + 1)) | z 0 ∈ s}.indicator
          (fun x ↦ h (x 0) * bimodalGaussianMixture (D + 1) w₁ w₂ d σ x) =
        fun x ↦ s.indicator h (x 0) * bimodalGaussianMixture (D + 1) w₁ w₂ d σ x := by
    ext x; by_cases hx : x 0 ∈ s <;> simp [hx]
  have h2 :
      (fun t : ℝ ↦ s.indicator (fun t ↦ h t * bimodalGaussian1D w₁ w₂ d σ t) t) =
        fun t ↦ s.indicator h t * bimodalGaussian1D w₁ w₂ d σ t := by
    ext t; by_cases ht : t ∈ s <;> simp [ht]
  rw [h1, integral_comp_zero_mul_bimodalGaussianMixture w₁ w₂ d hσ (s.indicator h), h2]

/-- Population left-mode probability mass
$\mathbb{P}_\nu(x_1 < 0) = \int_{\{x_1 < 0\}} \nu(x)\,\mathrm{d}x$. -/
def populationLeftModeMass (D : ℕ) [NeZero D] (w₁ w₂ d σ : ℝ) : ℝ :=
  ∫ x in {z : EuclideanSpace ℝ (Fin D) | z 0 < 0}, bimodalGaussianMixture D w₁ w₂ d σ x

/-- Definitional unfolding of `populationLeftModeMass`. -/
theorem populationLeftModeMass_def (D : ℕ) [NeZero D] (w₁ w₂ d σ : ℝ) :
    populationLeftModeMass D w₁ w₂ d σ =
      ∫ x in {z : EuclideanSpace ℝ (Fin D) | z 0 < 0},
        bimodalGaussianMixture D w₁ w₂ d σ x := rfl

/-- Evaluation formula for `populationLeftModeMass`. -/
@[simp, grind =]
theorem populationLeftModeMass_apply (D : ℕ) [NeZero D] (w₁ w₂ d σ : ℝ) :
    populationLeftModeMass D w₁ w₂ d σ =
      ∫ x in {z : EuclideanSpace ℝ (Fin D) | z 0 < 0},
        bimodalGaussianMixture D w₁ w₂ d σ x := rfl

/-- Exact reduction of `populationLeftModeMass` in all $D \ge 1$ to `densityCDF` at $0$. -/
theorem populationLeftModeMass_eq_densityCDF_zero (D : ℕ) [NeZero D] (w₁ w₂ d : ℝ) {σ : ℝ}
    (hσ : 0 < σ) :
    populationLeftModeMass D w₁ w₂ d σ = densityCDF (bimodalGaussian1D w₁ w₂ d σ) 0 := by
  obtain ⟨D', hD'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne D)
  subst hD'
  have h1 : populationLeftModeMass (D' + 1) w₁ w₂ d σ =
      ∫ x in {z : EuclideanSpace ℝ (Fin (D' + 1)) | z 0 ∈ Iio (0 : ℝ)},
        (1 : ℝ) * bimodalGaussianMixture (D' + 1) w₁ w₂ d σ x := by
    simp only [populationLeftModeMass_apply, mem_Iio, one_mul]
  rw [h1, setIntegral_preimage_zero_bimodalGaussianMixture (D := D') w₁ w₂ d hσ
    measurableSet_Iio (fun _ ↦ 1)]
  simp only [one_mul, densityCDF_apply]
  exact setIntegral_congr_set Iio_ae_eq_Iic

/-- Closed-form `TauCeti.Real.erfc` evaluation of `populationLeftModeMass`. -/
theorem populationLeftModeMass_eq_erfc (D : ℕ) [NeZero D] {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw : w₁ + w₂ = 1) (hσ : 0 < σ) :
    populationLeftModeMass D w₁ w₂ d σ =
      w₂ + ((w₁ - w₂) / 2) * TauCeti.Real.erfc (d / (√2 * σ)) := by
  rw [populationLeftModeMass_eq_densityCDF_zero D w₁ w₂ d hσ]
  have h1 := one_sub_densityCDF_bimodalGaussian1D (w₁ := w₁) (w₂ := w₂) d hw hσ 0
  rw [zero_sub, neg_div, TauCeti.Real.erfc_neg, zero_add] at h1
  linarith

/-- At $d = 0$, `populationLeftModeMass` equals `1 / 2` in every dimension $D \ge 1$. -/
theorem populationLeftModeMass_zero (D : ℕ) [NeZero D] {w₁ w₂ : ℝ} {σ : ℝ}
    (hw : w₁ + w₂ = 1) (hσ : 0 < σ) :
    populationLeftModeMass D w₁ w₂ 0 σ = 1 / 2 := by
  rw [populationLeftModeMass_eq_erfc D 0 hw hσ, zero_div, TauCeti.Real.erfc_zero]; linarith

/-- Asymptotic convergence $\lim_{d \to +\infty} \mathbb{P}_\nu(x_1 < 0) = w_2$ in all $D \ge 1$. -/
theorem tendsto_populationLeftModeMass_atTop (D : ℕ) [NeZero D] {w₁ w₂ : ℝ} {σ : ℝ}
    (hw : w₁ + w₂ = 1) (hσ : 0 < σ) :
    Tendsto (fun d ↦ populationLeftModeMass D w₁ w₂ d σ) atTop (𝓝 w₂) := by
  rw [show (fun d ↦ populationLeftModeMass D w₁ w₂ d σ) =
      fun d ↦ w₂ + ((w₁ - w₂) / 2) * TauCeti.Real.erfc (d / (√2 * σ)) from
    funext fun d ↦ populationLeftModeMass_eq_erfc D d hw hσ]
  have hlin : Tendsto (fun d : ℝ ↦ d / (√2 * σ)) atTop atTop := by
    simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (by positivity : 0 < (√2 * σ)⁻¹)
  simpa using (tendsto_const_nhds (x := w₂)).add
    ((TauCeti.Real.tendsto_erfc_atTop.comp hlin).const_mul ((w₁ - w₂) / 2))

end BimodalGaussianMixture

/-! ### 2. One-Dimensional (`Fin 1`) Bridges and Marginal Fokker--Planck Reduction -/

section BridgesAndReduction

/-- Canonical linear isometric equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
def finOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 fun _ : Fin 1 ↦ t
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change |x 0| = ‖x‖
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- `finOneEquivReal` preserves Lebesgue measure. -/
theorem measurePreserving_finOneEquivReal : MeasurePreserving finOneEquivReal volume volume :=
  finOneEquivReal.measurePreserving

/-- `finOneEquivReal.symm` preserves Lebesgue measure. -/
theorem measurePreserving_finOneEquivReal_symm :
    MeasurePreserving finOneEquivReal.symm volume volume :=
  finOneEquivReal.symm.measurePreserving

/-- Exact identification of `bimodalGaussianMixture 1` with `bimodalGaussian1D`. -/
theorem bimodalGaussianMixture_finOne (w₁ w₂ d : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    bimodalGaussianMixture 1 w₁ w₂ d σ x = bimodalGaussian1D w₁ w₂ d σ (x 0) := by
  rw [bimodalGaussianMixture_succ_eq_prod w₁ w₂ d hσ x, Fin.prod_univ_zero, mul_one]

private lemma differentiableAt_comp_proj_zero_iff {D : ℕ} (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (D + 1))) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦ g (y 0)) x ↔
      DifferentiableAt ℝ g (x 0) := by
  constructor
  · intro h
    let q : ℝ → EuclideanSpace ℝ (Fin (D + 1)) :=
      fun s ↦ x + (s - x 0) • EuclideanSpace.single 0 1
    have hq_diff : DifferentiableAt ℝ q (x 0) :=
      (differentiableAt_const x).add ((differentiableAt_id.sub_const (x 0)).smul_const _)
    have hq0 : q (x 0) = x := by simp [q]
    have hcomp_eq : (fun s ↦ (fun y ↦ g (y 0)) (q s)) = g := by ext s; simp [q]
    rw [← hcomp_eq]
    exact DifferentiableAt.comp (g := fun y ↦ g (y 0)) (x 0) (by rwa [hq0]) hq_diff
  · exact fun hg ↦ hg.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D + 1))).differentiableAt

private lemma fderiv_comp_proj_zero_single {D : ℕ} (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (D + 1))) (i : Fin (D + 1)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦ g (y 0)) x
        (EuclideanSpace.single i 1) =
      if i = 0 then deriv g (x 0) else 0 := by
  by_cases hg : DifferentiableAt ℝ g (x 0)
  · have hcomp := hg.hasDerivAt.hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D + 1))).hasFDerivAt
    change fderiv ℝ (g ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D + 1))) x
      (EuclideanSpace.single i 1) = _
    rw [hcomp.fderiv]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  · have hnd : ¬ DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦ g (y 0)) x :=
      mt (differentiableAt_comp_proj_zero_iff g x).mp hg
    rw [fderiv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hg, zero_apply]
    simp

/-- Partial derivative along coordinate `0` of `y ↦ g (y 0)`. -/
theorem eucPartial_zero_comp_zero {D : ℕ} (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (D + 1))) :
    ProbabilityTheory.eucPartial 0 (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦ g (y 0)) x =
      deriv g (x 0) := by
  rw [ProbabilityTheory.eucPartial_apply, fderiv_comp_proj_zero_single]; simp

/-- Vanishing of transverse partial derivatives `j.succ` of `y ↦ g (y 0)`. -/
theorem eucPartial_succ_comp_zero {D : ℕ} (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (D + 1)))
    (j : Fin D) :
    ProbabilityTheory.eucPartial j.succ (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦ g (y 0)) x =
      0 := by
  rw [ProbabilityTheory.eucPartial_apply, fderiv_comp_proj_zero_single]
  simp [Fin.succ_ne_zero]

/-- Gradient of `y ↦ g (y 0)` on `EuclideanSpace ℝ (Fin (D + 1))`. -/
theorem eucGrad_comp_zero {D : ℕ} (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (D + 1))) :
    ProbabilityTheory.eucGrad (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦ g (y 0)) x =
      deriv g (x 0) • EuclideanSpace.single 0 1 := by
  ext i
  rw [ProbabilityTheory.eucGrad_coord, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [eucPartial_zero_comp_zero]; simp
  · rw [eucPartial_succ_comp_zero]; simp [Fin.succ_ne_zero]

/-- Laplacian of `y ↦ g (y 0)` on `EuclideanSpace ℝ (Fin (D + 1))`. -/
theorem eucLaplacian_comp_zero {D : ℕ} (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (D + 1))) :
    ProbabilityTheory.eucLaplacian (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦ g (y 0)) x =
      deriv (deriv g) (x 0) := by
  rw [ProbabilityTheory.eucLaplacian_apply, Fin.sum_univ_succ]
  have h0 : ProbabilityTheory.eucHessian (0 : Fin (D + 1)) 0
      (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦ g (y 0)) x = deriv (deriv g) (x 0) := by
    rw [ProbabilityTheory.eucHessian_apply,
      show ProbabilityTheory.eucPartial 0 (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦ g (y 0)) =
        fun y ↦ deriv g (y 0) from funext (eucPartial_zero_comp_zero g),
      eucPartial_zero_comp_zero]
  have hrest : ∀ j : Fin D, ProbabilityTheory.eucHessian j.succ j.succ
      (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦ g (y 0)) x = 0 := fun j ↦ by
    rw [ProbabilityTheory.eucHessian_apply,
      show ProbabilityTheory.eucPartial j.succ
        (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦ g (y 0)) = fun _ ↦ 0 from
          funext fun y ↦ eucPartial_succ_comp_zero g y j]
    simp [ProbabilityTheory.eucPartial_apply]
  rw [h0, Finset.sum_eq_zero fun j _ ↦ hrest j, add_zero]

/-- Exact `Fin 1` score bridge to 1D logarithmic derivative. -/
theorem scoreField_finOne (ν : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    scoreField (fun y : EuclideanSpace ℝ (Fin 1) ↦ ν (y 0)) x 0 =
      deriv (fun t ↦ Real.log (ν t)) (x 0) := by
  rw [scoreField_apply, ProbabilityTheory.eucGrad_coord,
    eucPartial_zero_comp_zero (fun t ↦ Real.log (ν t)) x]

/-- Exact `Fin 1` backward-generator bridge to `backwardGenerator1D`. -/
theorem fodpGenerator_finOne (ν T : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fodpGenerator (fun y : EuclideanSpace ℝ (Fin 1) ↦ ν (y 0))
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ T (y 0)) x =
      backwardGenerator1D ν T (x 0) := by
  rw [fodpGenerator_apply, backwardGenerator1D_apply, PiLp.inner_apply, Fin.sum_univ_one,
    scoreField_finOne, ProbabilityTheory.eucGrad_coord, eucPartial_zero_comp_zero T x,
    eucLaplacian_comp_zero T x]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Exact `Fin 1` forward Fokker--Planck bridge on `EuclideanSpace ℝ (Fin 1)`. -/
theorem fokkerPlanckOp_finOne (ν ρ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fokkerPlanckOp (fun y : EuclideanSpace ℝ (Fin 1) ↦ ν (y 0))
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ ρ (y 0)) x =
      -deriv (fun t ↦ ρ t * deriv (fun s ↦ Real.log (ν s)) t) (x 0) +
        deriv (deriv ρ) (x 0) := by
  rw [fokkerPlanckOp_apply, ProbabilityTheory.eucDiv_apply, Fin.sum_univ_one,
    eucLaplacian_comp_zero ρ x]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (ρ (y 0) • scoreField (fun z ↦ ν (z 0)) y) 0) =
      fun y ↦ (fun t ↦ ρ t * deriv (fun s ↦ Real.log (ν s)) t) (y 0) := by
    ext y; rw [PiLp.smul_apply, smul_eq_mul, scoreField_finOne]
  rw [hfun, eucPartial_zero_comp_zero (fun t ↦ ρ t * deriv (fun s ↦ Real.log (ν s)) t) x]

/-- Sturm--Liouville divergence form of `fokkerPlanckOp_finOne`. -/
theorem fokkerPlanckOp_finOne_eq_deriv {ν ρ : ℝ → ℝ}
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ t, 0 < ν t) (hρ : ContDiff ℝ 2 ρ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    fokkerPlanckOp (fun y : EuclideanSpace ℝ (Fin 1) ↦ ν (y 0))
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ ρ (y 0)) x =
      deriv (fun t ↦ ν t * deriv (fun s ↦ ρ s / ν s) t) (x 0) := by
  change fokkerPlanckOp (ν ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    (ρ ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x = _
  rw [fokkerPlanckOp_eq_eucDiv (hν.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)
      (fun y ↦ hν_pos (y 0)) (hρ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff) x,
    ProbabilityTheory.eucDiv_apply, Fin.sum_univ_one]
  simp only [Function.comp_apply, EuclideanSpace.proj, PiLp.proj_apply]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (ν (y 0) • ProbabilityTheory.eucGrad (fun z ↦ ρ (z 0) / ν (z 0)) y) 0) =
      fun y ↦ (fun t ↦ ν t * deriv (fun s ↦ ρ s / ν s) t) (y 0) := by
    ext y; rw [PiLp.smul_apply, smul_eq_mul, ProbabilityTheory.eucGrad_coord]
    exact congrArg (ν (y 0) * ·) (eucPartial_zero_comp_zero (fun s ↦ ρ s / ν s) y)
  rw [hfun]; exact eucPartial_zero_comp_zero (fun t ↦ ν t * deriv (fun s ↦ ρ s / ν s) t) x

private lemma log_gaussianPDFReal_zero_eq' {σ : ℝ} (hσ : 0 < σ) :
    (fun s : ℝ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (varNN σ) s)) =
      fun s ↦ Real.log (√(2 * π) * σ)⁻¹ + (-s ^ 2 / (2 * σ ^ 2)) :=
  funext fun s ↦ by
    change Real.log (ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ s) = _
    rw [gaussianPDFReal_sq_eq' 0 hσ s, sub_zero,
      Real.log_mul (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ)).ne'
        (Real.exp_pos _).ne',
      Real.log_exp]

private lemma contDiff_gaussianPDFReal_zero' {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 (varNN σ) s) := by
  rw [show (fun s : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 (varNN σ) s) =
      fun s ↦ (√(2 * π) * σ)⁻¹ * Real.exp (-s ^ 2 / (2 * σ ^ 2)) from
    funext fun s ↦ by
      change ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ s = _
      rw [gaussianPDFReal_sq_eq' 0 hσ s, sub_zero]]
  fun_prop

private lemma scoreField_bimodalGaussianMixture_coord {D : ℕ} {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin (D + 1))) (k : Fin (D + 1)) :
    scoreField (bimodalGaussianMixture (D + 1) w₁ w₂ d σ) x k =
      ProbabilityTheory.eucPartial k (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦
        Real.log (bimodalGaussian1D w₁ w₂ d σ (y 0))) x +
      ∑ i : Fin D, ProbabilityTheory.eucPartial k (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦
        Real.log (ProbabilityTheory.gaussianPDFReal 0 (varNN σ) (y i.succ))) x := by
  have hlog_eq : (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦
      Real.log (bimodalGaussianMixture (D + 1) w₁ w₂ d σ y)) =
      fun y ↦ Real.log (bimodalGaussian1D w₁ w₂ d σ (y 0)) +
        ∑ i : Fin D, Real.log (ProbabilityTheory.gaussianPDFReal 0 (varNN σ) (y i.succ)) := by
    ext y; rw [bimodalGaussianMixture_succ_eq_prod w₁ w₂ d hσ y]
    have h1 := bimodalGaussian1D_pos d hw₁ hw₂ hw hσ (y 0)
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin D)),
        ProbabilityTheory.gaussianPDFReal 0 (varNN σ) (y i.succ) ≠ 0 := fun i _ ↦
      (ProbabilityTheory.gaussianPDFReal_pos 0 (varNN σ) (y i.succ) (var_ne_zero_mm hσ)).ne'
    have h2pos := Finset.prod_pos (s := Finset.univ) fun (i : Fin D) _ ↦
      ProbabilityTheory.gaussianPDFReal_pos 0 (varNN σ) (y i.succ) (var_ne_zero_mm hσ)
    change Real.log (bimodalGaussian1D w₁ w₂ d σ (y 0) *
      ∏ i : Fin D, ProbabilityTheory.gaussianPDFReal 0 (varNN σ) (y i.succ)) = _
    rw [Real.log_mul h1.ne' h2pos.ne', Real.log_prod h2]
  have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦
      Real.log (bimodalGaussian1D w₁ w₂ d σ (y 0))) x :=
    (differentiableAt_comp_proj_zero_iff _ x).mpr
      (((contDiff_bimodalGaussian1D w₁ w₂ d hσ).log fun t ↦
        (bimodalGaussian1D_pos d hw₁ hw₂ hw hσ t).ne').differentiable (by simp) (x 0))
  have hlog_diff : Differentiable ℝ (fun s : ℝ ↦
      Real.log (ProbabilityTheory.gaussianPDFReal 0 (varNN σ) s)) := by
    rw [log_gaussianPDFReal_zero_eq' hσ]; fun_prop
  have hdi : ∀ i : Fin D, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦
      Real.log (ProbabilityTheory.gaussianPDFReal 0 (varNN σ) (y i.succ))) x := fun i ↦ by
    change DifferentiableAt ℝ
      ((fun s ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (varNN σ) s)) ∘
        EuclideanSpace.proj (𝕜 := ℝ) (i.succ : Fin (D + 1))) x
    exact (hlog_diff (x i.succ)).comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (i.succ : Fin (D + 1))).differentiableAt
  rw [scoreField_apply, ProbabilityTheory.eucGrad_coord, hlog_eq,
    ProbabilityTheory.eucPartial_add k hd0 (DifferentiableAt.fun_sum fun i _ ↦ hdi i),
    ProbabilityTheory.eucPartial_apply, ProbabilityTheory.eucPartial_apply,
    fderiv_fun_sum (u := Finset.univ) (fun i _ ↦ hdi i),
    FunLike.coe_sum, Finset.sum_apply]
  rfl

/-- **Separation-axis score reduction**: the $0$-th coordinate of `scoreField` on
`bimodalGaussianMixture (D + 1)` equals the 1D bimodal score. -/
theorem scoreField_bimodalGaussianMixture_zero {D : ℕ} {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin (D + 1))) :
    scoreField (bimodalGaussianMixture (D + 1) w₁ w₂ d σ) x 0 =
      deriv (fun t ↦ Real.log (bimodalGaussian1D w₁ w₂ d σ t)) (x 0) := by
  rw [scoreField_bimodalGaussianMixture_coord d hw₁ hw₂ hw hσ x 0,
    eucPartial_zero_comp_zero (fun t ↦ Real.log (bimodalGaussian1D w₁ w₂ d σ t)) x,
    Finset.sum_eq_zero, add_zero]
  intro i _
  have hlog_diff : Differentiable ℝ (fun s : ℝ ↦
      Real.log (ProbabilityTheory.gaussianPDFReal 0 (varNN σ) s)) := by
    rw [log_gaussianPDFReal_zero_eq' hσ]; fun_prop
  have hc := (hlog_diff (x i.succ)).hasDerivAt.hasFDerivAt.comp x
    (EuclideanSpace.proj (𝕜 := ℝ) (i.succ : Fin (D + 1))).hasFDerivAt
  rw [ProbabilityTheory.eucPartial_apply]
  change fderiv ℝ ((fun s ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (varNN σ) s)) ∘
    EuclideanSpace.proj (𝕜 := ℝ) (i.succ : Fin (D + 1))) x (EuclideanSpace.single 0 1) = 0
  rw [hc.fderiv]; simp [Fin.succ_ne_zero]

/-- **Transverse score decoupling** for `j : Fin D`. -/
theorem scoreField_bimodalGaussianMixture_succ {D : ℕ} {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin (D + 1))) (j : Fin D) :
    scoreField (bimodalGaussianMixture (D + 1) w₁ w₂ d σ) x j.succ = -(x j.succ) / σ ^ 2 := by
  rw [scoreField_bimodalGaussianMixture_coord d hw₁ hw₂ hw hσ x j.succ,
    eucPartial_succ_comp_zero (fun t ↦ Real.log (bimodalGaussian1D w₁ w₂ d σ t)) x j,
    zero_add, Finset.sum_eq_single j]
  · have hlog_diff : Differentiable ℝ (fun s : ℝ ↦
        Real.log (ProbabilityTheory.gaussianPDFReal 0 (varNN σ) s)) := by
      rw [log_gaussianPDFReal_zero_eq' hσ]; fun_prop
    have hc := (hlog_diff (x j.succ)).hasDerivAt.hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (j.succ : Fin (D + 1))).hasFDerivAt
    rw [ProbabilityTheory.eucPartial_apply]
    change fderiv ℝ ((fun s ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (varNN σ) s)) ∘
      EuclideanSpace.proj (𝕜 := ℝ) (j.succ : Fin (D + 1))) x
      (EuclideanSpace.single j.succ 1) = _
    rw [hc.fderiv]; simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.proj,
      PiLp.proj_apply, PiLp.single_apply, ↓reduceIte,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [log_gaussianPDFReal_zero_eq' hσ]
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-(2 * x j.succ)) (x j.succ) :=
      (hasDerivAt_pow 2 (x j.succ)).neg.congr_deriv (by ring)
    have hsq : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (2 * σ ^ 2)) (-(x j.succ) / σ ^ 2) (x j.succ) := by
      convert h1.div_const (2 * σ ^ 2) using 1; field_simp [hσ.ne']
    exact (hsq.const_add _).deriv
  · intro i _ hij
    have hlog_diff : Differentiable ℝ (fun s : ℝ ↦
        Real.log (ProbabilityTheory.gaussianPDFReal 0 (varNN σ) s)) := by
      rw [log_gaussianPDFReal_zero_eq' hσ]; fun_prop
    have hc := (hlog_diff (x i.succ)).hasDerivAt.hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (i.succ : Fin (D + 1))).hasFDerivAt
    rw [ProbabilityTheory.eucPartial_apply]
    change fderiv ℝ ((fun s ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (varNN σ) s)) ∘
      EuclideanSpace.proj (𝕜 := ℝ) (i.succ : Fin (D + 1))) x
      (EuclideanSpace.single j.succ 1) = 0
    rw [hc.fderiv]; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **First-coordinate backward-generator reduction** to `backwardGenerator1D`. -/
theorem fodpGenerator_bimodalGaussianMixture_comp_zero {D : ℕ} {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (T : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (D + 1))) :
    fodpGenerator (bimodalGaussianMixture (D + 1) w₁ w₂ d σ)
        (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦ T (y 0)) x =
      backwardGenerator1D (bimodalGaussian1D w₁ w₂ d σ) T (x 0) := by
  rw [fodpGenerator_apply, backwardGenerator1D_apply, eucGrad_comp_zero T x,
    eucLaplacian_comp_zero T x, inner_smul_right, EuclideanSpace.inner_single_right,
    scoreField_bimodalGaussianMixture_zero d hw₁ hw₂ hw hσ x]
  simp only [conj_trivial]; ring

/-- **First-coordinate Fokker--Planck product reduction** in $D + 1$ dimensions. -/
theorem fokkerPlanckOp_bimodalGaussianMixture_prod {D : ℕ} {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    {ρ₁ : ℝ → ℝ} (hρ₁ : ContDiff ℝ 2 ρ₁) (x : EuclideanSpace ℝ (Fin (D + 1))) :
    fokkerPlanckOp (bimodalGaussianMixture (D + 1) w₁ w₂ d σ)
        (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦
          ρ₁ (y 0) *
            ∏ i : Fin D, ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (y i.succ)) x =
      (∏ i : Fin D, ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (x i.succ)) *
        fokkerPlanckOp
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ bimodalGaussian1D w₁ w₂ d σ (z 0))
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ ρ₁ (z 0))
          (WithLp.toLp 2 fun _ : Fin 1 ↦ x 0) := by
  let ν₁ := bimodalGaussian1D w₁ w₂ d σ
  let gD : EuclideanSpace ℝ (Fin (D + 1)) → ℝ :=
    fun y ↦ ∏ i : Fin D, ProbabilityTheory.gaussianPDFReal 0 (varNN σ) (y i.succ)
  have hgi_cd : ∀ i : Fin D, ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦
      ProbabilityTheory.gaussianPDFReal 0 (varNN σ) (y i.succ)) := fun i ↦
    ((contDiff_gaussianPDFReal_zero' hσ).of_le (by norm_num)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (i.succ : Fin (D + 1))).contDiff
  have hgD_cd : ContDiff ℝ 2 gD := contDiff_prod fun i _ ↦ hgi_cd i
  have hρ_cd : ContDiff ℝ 2 (fun y ↦ ρ₁ (y 0) * gD y) :=
    (hρ₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D + 1))).contDiff).mul hgD_cd
  have hratio : (fun z ↦ (ρ₁ (z 0) * gD z) / bimodalGaussianMixture (D + 1) w₁ w₂ d σ z) =
      fun z ↦ ρ₁ (z 0) / ν₁ (z 0) := by
    ext z; rw [bimodalGaussianMixture_succ_eq_prod w₁ w₂ d hσ z]
    have hg_pos : gD z ≠ 0 := (Finset.prod_pos (s := Finset.univ) fun (i : Fin D) _ ↦
      ProbabilityTheory.gaussianPDFReal_pos 0 (varNN σ) (z i.succ) (var_ne_zero_mm hσ)).ne'
    change (ρ₁ (z 0) * gD z) / (ν₁ (z 0) * gD z) = _
    field_simp [hg_pos]
  change fokkerPlanckOp (bimodalGaussianMixture (D + 1) w₁ w₂ d σ) (fun y ↦ ρ₁ (y 0) * gD y) x = _
  rw [fokkerPlanckOp_eq_eucDiv
      ((contDiff_bimodalGaussianMixture (D + 1) w₁ w₂ d σ).of_le (by norm_num))
      (bimodalGaussianMixture_pos (D + 1) d hw₁ hw₂ hw hσ) hρ_cd x, hratio]
  have hflux : (fun y ↦ bimodalGaussianMixture (D + 1) w₁ w₂ d σ y •
      ProbabilityTheory.eucGrad (fun z ↦ ρ₁ (z 0) / ν₁ (z 0)) y) =
      fun y ↦ (gD y * (ν₁ (y 0) * deriv (fun s ↦ ρ₁ s / ν₁ s) (y 0))) •
        EuclideanSpace.single 0 1 := by
    ext y k
    rw [PiLp.smul_apply, PiLp.smul_apply, eucGrad_comp_zero (fun s ↦ ρ₁ s / ν₁ s) y,
      PiLp.smul_apply, bimodalGaussianMixture_succ_eq_prod w₁ w₂ d hσ y]
    change (ν₁ (y 0) * gD y) * _ = _; simp only [smul_eq_mul]; ring
  rw [hflux, ProbabilityTheory.eucDiv_apply, Fin.sum_univ_succ]
  have hsum0 : ∑ j : Fin D, ProbabilityTheory.eucPartial j.succ
      (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦
        ((gD y * (ν₁ (y 0) * deriv (fun s ↦ ρ₁ s / ν₁ s) (y 0))) •
          (EuclideanSpace.single (0 : Fin (D + 1)) 1 :
            EuclideanSpace ℝ (Fin (D + 1)))) j.succ) x = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hz : (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦
          ((gD y * (ν₁ (y 0) * deriv (fun s ↦ ρ₁ s / ν₁ s) (y 0))) •
            (EuclideanSpace.single (0 : Fin (D + 1)) 1 :
              EuclideanSpace ℝ (Fin (D + 1)))) j.succ) = fun _ ↦ 0 := by
        ext y; simp [PiLp.smul_apply, Fin.succ_ne_zero]
      rw [hz]; simp [ProbabilityTheory.eucPartial_apply]
  rw [hsum0, add_zero]
  have hfun0 : (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦
      ((gD y * (ν₁ (y 0) * deriv (fun s ↦ ρ₁ s / ν₁ s) (y 0))) •
        (EuclideanSpace.single (0 : Fin (D + 1)) 1 : EuclideanSpace ℝ (Fin (D + 1)))) 0) =
      fun y ↦ gD y * (ν₁ (y 0) * deriv (fun s ↦ ρ₁ s / ν₁ s) (y 0)) := by
    ext y; simp [PiLp.smul_apply]
  rw [hfun0]
  have hgD_p0 : ProbabilityTheory.eucPartial 0 gD x = 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single (0 : Fin (D + 1)) 1)
        (EuclideanSpace.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 0 (1 : ℝ))).const_add x
    have hc : HasDerivAt (fun t : ℝ ↦ gD (x + t • EuclideanSpace.single 0 1))
        (fderiv ℝ gD x (EuclideanSpace.single 0 1)) 0 := by
      have hf := (hgD_cd.differentiable (by norm_num) (x + (0 : ℝ) •
        EuclideanSpace.single 0 1)).hasFDerivAt.comp_hasDerivAt 0 hline
      change HasDerivAt (fun t ↦ gD (x + t • EuclideanSpace.single 0 1)) _ 0 at hf
      simpa using hf
    have hconst : (fun t : ℝ ↦ gD (x + t • EuclideanSpace.single 0 1)) = fun _ ↦ gD x := by
      ext t; dsimp [gD]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Fin.succ_ne_zero]
    rw [hconst] at hc
    rw [ProbabilityTheory.eucPartial_apply]
    exact hc.unique (hasDerivAt_const 0 (gD x))
  have h1d_cd : ContDiff ℝ 1 (fun t ↦ ν₁ t * deriv (fun s ↦ ρ₁ s / ν₁ s) t) :=
    ((contDiff_bimodalGaussian1D w₁ w₂ d hσ).of_le (by norm_num)).mul
      ((hρ₁.div ((contDiff_bimodalGaussian1D w₁ w₂ d hσ).of_le (by norm_num))
        fun s ↦ (bimodalGaussian1D_pos d hw₁ hw₂ hw hσ s).ne').deriv')
  have hcomp_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦
      (fun t ↦ ν₁ t * deriv (fun s ↦ ρ₁ s / ν₁ s) t) (y 0)) x :=
    (h1d_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D + 1))).contDiff).differentiable
      one_ne_zero x
  rw [ProbabilityTheory.eucPartial_mul 0 (hgD_cd.differentiable (by norm_num) x) hcomp_diff,
    hgD_p0, zero_mul, zero_add,
    eucPartial_zero_comp_zero (fun t ↦ ν₁ t * deriv (fun s ↦ ρ₁ s / ν₁ s) t) x,
    fokkerPlanckOp_finOne_eq_deriv ((contDiff_bimodalGaussian1D w₁ w₂ d hσ).of_le (by norm_num))
      (bimodalGaussian1D_pos d hw₁ hw₂ hw hσ) hρ₁]
  rfl

/-- First-coordinate marginal of `lebesgueDensityMeasure (bimodalGaussianMixture (D + 1) ...)`. -/
theorem map_proj_zero_lebesgueDensityMeasure_bimodalGaussianMixture {D : ℕ} {w₁ w₂ : ℝ} (d : ℝ)
    {σ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) :
    (ProbabilityTheory.lebesgueDensityMeasure
        (bimodalGaussianMixture (D + 1) w₁ w₂ d σ)).map (fun x ↦ x 0) =
      volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (bimodalGaussian1D w₁ w₂ d σ t)) := by
  let ν := bimodalGaussianMixture (D + 1) w₁ w₂ d σ
  have hZ : ∫ y, ν y = 1 := integral_bimodalGaussianMixture (D + 1) d hw hσ
  rw [ProbabilityTheory.lebesgueDensityMeasure_def, hZ, inv_one]
  simp only [one_mul]
  refine Measure.ext fun s hs ↦ ?_
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin (D + 1)) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D + 1))).continuous.measurable
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_bimodalGaussianMixture (D + 1) w₁ w₂ d hσ).integrableOn
      (ae_of_all _ fun x ↦ (bimodalGaussianMixture_pos (D + 1) d hw₁ hw₂ hw hσ x).le),
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_bimodalGaussian1D w₁ w₂ d σ).integrableOn
      (ae_of_all _ fun t ↦ (bimodalGaussian1D_pos d hw₁ hw₂ hw hσ t).le)]
  congr 1
  change (∫ x in {z : EuclideanSpace ℝ (Fin (D + 1)) | z 0 ∈ s}, ν x) = _
  simpa only [one_mul] using
    setIntegral_preimage_zero_bimodalGaussianMixture w₁ w₂ d hσ hs (fun _ ↦ 1)

end BridgesAndReduction

/-! ### 3. Exponential Poincaré Constant Growth in All Dimensions $D \ge 1$ -/

section PoincareBarriers

private lemma hasDerivAt_expNegInvGlue_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  have hev : expNegInvGlue =ᶠ[𝓝 x] fun t ↦ Real.exp (-t⁻¹) := by
    filter_upwards [lt_mem_nhds hx] with t ht; simp [expNegInvGlue, ht.not_ge]
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t⁻¹)) (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
    simpa [neg_neg] using (hasDerivAt_inv hx.ne').neg.exp
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have hval : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, hx.not_ge]
  rw [hval, inv_pow]; ring

private lemma deriv_smoothTransition_eq_zero_of_outside {u : ℝ} (hu : u ≤ 0 ∨ 1 ≤ u) :
    deriv Real.smoothTransition u = 0 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  rcases hu with hu0 | hu1
  · rcases hu0.eq_or_lt with rfl | hu0'
    · refine tendsto_nhds_unique (hcont.continuousWithinAt (s := Iio 0) (x := 0))
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [gt_mem_nhds ht] with s hs; exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq, deriv_const]
    · have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [gt_mem_nhds hu0'] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq, deriv_const]
  · rcases hu1.eq_or_lt with rfl | hu1'
    · refine tendsto_nhds_unique (hcont.continuousWithinAt (s := Ioi 1) (x := 1))
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [lt_mem_nhds ht] with s hs; exact Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const]
    · have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hu1'] with s hs; exact Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const]

private lemma deriv_smoothTransition_Ioo_formula {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    deriv Real.smoothTransition u =
      (u⁻¹ ^ 2 * expNegInvGlue u * expNegInvGlue (1 - u) +
        expNegInvGlue u * (1 - u)⁻¹ ^ 2 * expNegInvGlue (1 - u)) /
        (expNegInvGlue u + expNegInvGlue (1 - u)) ^ 2 := by
  have hd1 := hasDerivAt_expNegInvGlue_pos hu0
  have hd2 : HasDerivAt (fun t : ℝ ↦ expNegInvGlue (1 - t))
      (-((1 - u)⁻¹ ^ 2 * expNegInvGlue (1 - u))) u := by
    have hc := (hasDerivAt_expNegInvGlue_pos (sub_pos.mpr hu1)).comp u
      ((hasDerivAt_id u).const_sub 1)
    change HasDerivAt (fun t ↦ expNegInvGlue (1 - t)) _ u at hc
    exact hc.congr_deriv (by ring)
  have hq := hd1.div (hd1.add hd2) (Real.smoothTransition.pos_denom u).ne'
  change HasDerivAt Real.smoothTransition _ u at hq
  rw [hq.deriv]; simp only [Pi.add_apply]; ring

private lemma deriv_smoothTransition_le_19_half {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 1 / 2) :
    deriv Real.smoothTransition u ≤ 19 := by
  have hu1 : u < 1 := lt_of_le_of_lt hu2 (by norm_num)
  rw [deriv_smoothTransition_Ioo_formula hu0 hu1, add_div]
  set a := expNegInvGlue u
  set b := expNegInvGlue (1 - u)
  have ha_pos : 0 < a := expNegInvGlue.pos_of_pos hu0
  have hb_pos : 0 < b := expNegInvGlue.pos_of_pos (sub_pos.mpr hu1)
  have hpow2 : u⁻¹ ^ 2 * a ≤ 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (inv_pos.mpr hu0).le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one] at hsum
    have hsq : u⁻¹ ^ 2 / 2 ≤ Real.exp u⁻¹ := by linarith [inv_pos.mpr hu0]
    rw [show a = Real.exp (-u⁻¹) by simp [a, expNegInvGlue, hu0.not_ge], Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hb_ge : Real.exp (-2) ≤ b := by
    rw [show b = Real.exp (-(1 - u)⁻¹) by simp [b, expNegInvGlue, (sub_pos.mpr hu1).not_ge]]
    exact Real.exp_le_exp.mpr (by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 / 2 : ℝ) ≤ 1 - u)
      linarith)
  have hexp2_lt : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hterm1 : u⁻¹ ^ 2 * a * b / (a + b) ^ 2 ≤ 18 := by
    have h1 : u⁻¹ ^ 2 * a * b / (a + b) ^ 2 ≤ u⁻¹ ^ 2 * a / b := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (add_pos ha_pos hb_pos)) hb_pos]
      have hsq : b * b ≤ (a + b) ^ 2 := by nlinarith [ha_pos.le, hb_pos.le]
      calc u⁻¹ ^ 2 * a * b * b = (u⁻¹ ^ 2 * a) * (b * b) := by ring
        _ ≤ (u⁻¹ ^ 2 * a) * (a + b) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg _) ha_pos.le)
    have h2 : u⁻¹ ^ 2 * a / b ≤ 2 / Real.exp (-2) :=
      div_le_div₀ (by positivity) hpow2 (Real.exp_pos (-2)) hb_ge
    rw [Real.exp_neg, div_inv_eq_mul] at h2; linarith
  have hterm2 : a * (1 - u)⁻¹ ^ 2 * b / (a + b) ^ 2 ≤ 1 := by
    have h1u_inv : (1 - u)⁻¹ ≤ 2 := by
      rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith)
    have hsq_inv : (1 - u)⁻¹ ^ 2 ≤ 4 := by nlinarith [inv_pos.mpr (sub_pos.mpr hu1)]
    have hamgm : a * b / (a + b) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (add_pos ha_pos hb_pos)) (by norm_num)]
      nlinarith [sq_nonneg (a - b)]
    rw [show a * (1 - u)⁻¹ ^ 2 * b / (a + b) ^ 2 = (1 - u)⁻¹ ^ 2 * (a * b / (a + b) ^ 2) by ring]
    calc (1 - u)⁻¹ ^ 2 * (a * b / (a + b) ^ 2) ≤ 4 * (1 / 4) :=
          mul_le_mul hsq_inv hamgm (by positivity) (by positivity)
      _ = 1 := by norm_num
  linarith

private lemma abs_deriv_smoothTransition_le_19 (u : ℝ) :
    |deriv Real.smoothTransition u| ≤ 19 := by
  refine abs_le.mpr ⟨by linarith [Real.smoothTransition.monotone.deriv_nonneg (x := u)], ?_⟩
  by_cases hu0 : u ≤ 0
  · rw [deriv_smoothTransition_eq_zero_of_outside (Or.inl hu0)]; norm_num
  · by_cases hu1 : 1 ≤ u
    · rw [deriv_smoothTransition_eq_zero_of_outside (Or.inr hu1)]; norm_num
    · have hu0' : 0 < u := not_le.mp hu0
      have hu1' : u < 1 := not_le.mp hu1
      by_cases hu2 : u ≤ 1 / 2
      · exact deriv_smoothTransition_le_19_half hu0' hu2
      · have hsym : deriv Real.smoothTransition u = deriv Real.smoothTransition (1 - u) := by
          rw [deriv_smoothTransition_Ioo_formula hu0' hu1',
            deriv_smoothTransition_Ioo_formula (sub_pos.mpr hu1') (by linarith), sub_sub_cancel]
          ring
        rw [hsym]; exact deriv_smoothTransition_le_19_half (sub_pos.mpr hu1') (by linarith)

private lemma bimodalGaussian1D_le_on_subinterval' {w₁ w₂ d σ r t : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hrd : r ≤ d) (ht : t ∈ Icc (-r) r) :
    bimodalGaussian1D w₁ w₂ d σ t ≤
      (√(2 * π) * σ)⁻¹ * Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2)) := by
  have hdr_nn : 0 ≤ d - r := sub_nonneg.mpr hrd
  have hsq1 : (d - r) ^ 2 ≤ (t - d) ^ 2 := by
    have := mul_self_le_mul_self hdr_nn (by linarith [ht.2] : d - r ≤ d - t); nlinarith
  have hsq2 : (d - r) ^ 2 ≤ (t - -d) ^ 2 := by
    have := mul_self_le_mul_self hdr_nn (by linarith [ht.1] : d - r ≤ t + d); nlinarith
  have hexp1 :
      Real.exp (-(t - d) ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hexp2 :
      Real.exp (-(t - -d) ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hc : 0 ≤ (√(2 * π) * σ)⁻¹ := by positivity
  rw [bimodalGaussian1D_apply, gaussianPDFReal_sq_eq' d hσ t, gaussianPDFReal_sq_eq' (-d) hσ t]
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 hc) hw₁
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2 hc) hw₂
  calc w₁ * ((√(2 * π) * σ)⁻¹ * Real.exp (-(t - d) ^ 2 / (2 * σ ^ 2))) +
        w₂ * ((√(2 * π) * σ)⁻¹ * Real.exp (-(t - -d) ^ 2 / (2 * σ ^ 2)))
      ≤ (w₁ + w₂) * ((√(2 * π) * σ)⁻¹ * Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2))) := by linarith
    _ = (√(2 * π) * σ)⁻¹ * Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2)) := by rw [hw, one_mul]

private lemma integral_lebesgueDensityMeasure_bimodal_comp_zero {D : ℕ} {w₁ w₂ : ℝ} (d : ℝ)
    {σ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (h : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin (D + 1)), h (x 0)
        ∂ProbabilityTheory.lebesgueDensityMeasure (bimodalGaussianMixture (D + 1) w₁ w₂ d σ)) =
      ∫ t : ℝ, h t
        ∂(volume.withDensity fun s ↦ ENNReal.ofReal (bimodalGaussian1D w₁ w₂ d σ s)) := by
  let ν := bimodalGaussianMixture (D + 1) w₁ w₂ d σ
  let ν₁ := bimodalGaussian1D w₁ w₂ d σ
  have hμ : ProbabilityTheory.lebesgueDensityMeasure ν =
      volume.withDensity fun x ↦ ENNReal.ofReal (ν x) := by
    rw [ProbabilityTheory.lebesgueDensityMeasure_def,
      integral_bimodalGaussianMixture (D + 1) d hw hσ, inv_one]; simp only [one_mul]
  rw [hμ,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_bimodalGaussianMixture (D + 1) w₁ w₂ d σ).measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul
      (continuous_bimodalGaussian1D w₁ w₂ d hσ).measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hlhs : (fun x : EuclideanSpace ℝ (Fin (D + 1)) ↦ (ENNReal.ofReal (ν x)).toReal • h (x 0)) =
      fun x ↦ h (x 0) * ν x := funext fun x ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal
      (bimodalGaussianMixture_pos (D + 1) d hw₁ hw₂ hw hσ x).le, mul_comm]
  have hrhs : (fun t : ℝ ↦ (ENNReal.ofReal (ν₁ t)).toReal • h t) = fun t ↦ h t * ν₁ t :=
    funext fun t ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (bimodalGaussian1D_pos d hw₁ hw₂ hw hσ t).le, mul_comm]
  rw [hlhs, hrhs]
  exact integral_comp_zero_mul_bimodalGaussianMixture w₁ w₂ d hσ h

/-- **Quantitative exponential Poincaré inequality lower bound on `[-r, r]` in all $D \ge 1$**. -/
theorem poincareInequality_bimodalGaussianMixture_ge_of_subinterval
    (D : ℕ) [NeZero D] {w₁ w₂ d σ r C : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hr : 0 < r) (hrd : r ≤ d)
    (hP : (ProbabilityTheory.lebesgueDensityMeasure
      (bimodalGaussianMixture D w₁ w₂ d σ)).PoincareInequality C) :
    (w₁ * w₂ * r * √(2 * π) * σ / (2 * 19 ^ 2)) *
        Real.exp ((d - r) ^ 2 / (2 * σ ^ 2)) ≤ C := by
  obtain ⟨D', hD'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne D)
  subst hD'
  let ν := bimodalGaussianMixture (D' + 1) w₁ w₂ d σ
  let ν₁ := bimodalGaussian1D w₁ w₂ d σ
  let μ := ProbabilityTheory.lebesgueDensityMeasure ν
  let μ₁ : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (ν₁ t)
  have hμ_prob : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_lebesgueDensityMeasure
      (continuous_bimodalGaussianMixture (D' + 1) w₁ w₂ d σ)
      (bimodalGaussianMixture_pos (D' + 1) d hw₁.le hw₂.le hw hσ)
      (integrable_bimodalGaussianMixture (D' + 1) w₁ w₂ d hσ)
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_bimodalGaussian1D w₁ w₂ d σ)
        (ae_of_all _ fun t ↦ (bimodalGaussian1D_pos d hw₁.le hw₂.le hw hσ t).le),
      integral_bimodalGaussian1D d hw hσ, ENNReal.ofReal_one]⟩
  let g : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t + r) / (2 * r))
  let f : EuclideanSpace ℝ (Fin (D' + 1)) → ℝ := fun x ↦ g (x 0)
  have hg_cd : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const (2 * r))
  have hf_cd : ContDiff ℝ ∞ f :=
    hg_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D' + 1))).contDiff
  have hf_lp : MemLp f 2 μ := MemLp.of_bound hf_cd.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _)
  have hg_lp : MemLp g 2 μ₁ := MemLp.of_bound hg_cd.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _)
  have hf_deriv_bound : ∀ x, ‖fderiv ℝ f x‖ ≤ 19 / (2 * r) := fun x ↦ by
    have hcomp := (hg_cd.differentiable (by simp) (x 0)).hasDerivAt.hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D' + 1))).hasFDerivAt
    have hfd : fderiv ℝ f x = (deriv g (x 0)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D' + 1)) :
          EuclideanSpace ℝ (Fin (D' + 1)) →L[ℝ] ℝ) := by
      change fderiv ℝ (g ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D' + 1))) x = _
      rw [hcomp.fderiv]; ext v; simp [mul_comm]
    have hproj : ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D' + 1)) :
        EuclideanSpace ℝ (Fin (D' + 1)) →L[ℝ] ℝ)‖ = 1 := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          simpa using PiLp.norm_apply_le v 0) ?_
      have hle := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D' + 1))).le_opNorm
        (EuclideanSpace.single (0 : Fin (D' + 1)) (1 : ℝ))
      simpa [PiLp.norm_single, PiLp.single_apply, Real.norm_eq_abs] using hle
    rw [hfd, norm_smul, Real.norm_eq_abs, hproj, mul_one]
    have hlin : HasDerivAt (fun s : ℝ ↦ (s + r) / (2 * r)) (2 * r)⁻¹ (x 0) := by
      simpa using ((hasDerivAt_id (x 0)).add_const r).div_const (2 * r)
    have hst := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((x 0 + r) / (2 * r))).hasDerivAt.comp (x 0) hlin
    change HasDerivAt g _ (x 0) at hst
    rw [hst.deriv, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * r))]
    calc |deriv Real.smoothTransition ((x 0 + r) / (2 * r))| * (2 * r)⁻¹
        ≤ 19 * (2 * r)⁻¹ := mul_le_mul_of_nonneg_right (abs_deriv_smoothTransition_le_19 _)
          (by positivity)
      _ = 19 / (2 * r) := by ring
  have hdf_lp : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ :=
    MemLp.of_bound (hf_cd.continuous_fderiv (by simp)).norm.aestronglyMeasurable
      (19 / (2 * r)) (ae_of_all _ fun x ↦ by simpa only [norm_norm] using hf_deriv_bound x)
  have hP_app := hP.apply f hf_cd hf_lp hdf_lp
  have hvar_eq : ProbabilityTheory.variance f μ = ProbabilityTheory.variance g μ₁ := by
    rw [ProbabilityTheory.variance_eq_sub hf_lp, ProbabilityTheory.variance_eq_sub hg_lp]
    change (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 = (∫ t, g t ^ 2 ∂μ₁) - (∫ t, g t ∂μ₁) ^ 2
    rw [integral_lebesgueDensityMeasure_bimodal_comp_zero d hw₁.le hw₂.le hw hσ (fun t ↦ g t ^ 2),
      integral_lebesgueDensityMeasure_bimodal_comp_zero d hw₁.le hw₂.le hw hσ g]
  have hvar_ge : w₁ * w₂ / 4 ≤ ProbabilityTheory.variance f μ := by
    rw [hvar_eq]
    have h2var := TauCeti.integral_norm_sub_sq_prod (μ := μ₁) hg_lp
    have huniv : μ₁.real univ = 1 := by simp [measureReal_def]
    rw [huniv, one_mul] at h2var
    have h2var_eq :
        ∫ z : ℝ × ℝ, (g z.1 - g z.2) ^ 2 ∂(μ₁.prod μ₁) = 2 * ProbabilityTheory.variance g μ₁ := by
      rw [ProbabilityTheory.variance_eq_sub hg_lp]
      simpa only [Real.norm_eq_abs, sq_abs, Pi.pow_apply] using h2var
    let A : Set (ℝ × ℝ) := Iic (-r) ×ˢ Ici r
    let B : Set (ℝ × ℝ) := Ici r ×ˢ Iic (-r)
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨hx₁, _⟩ ⟨hx₂, _⟩ ↦ by
      linarith [mem_Iic.mp hx₁, mem_Ici.mp hx₂]
    have hint_prod : Integrable (fun z : ℝ × ℝ ↦ (g z.1 - g z.2) ^ 2) (μ₁.prod μ₁) := by
      simpa only [Real.norm_eq_abs, sq_abs] using hg_lp.integrable_norm_sub_sq_prod
    have hset_le : (∫ z in A, (g z.1 - g z.2) ^ 2 ∂(μ₁.prod μ₁)) +
        (∫ z in B, (g z.1 - g z.2) ^ 2 ∂(μ₁.prod μ₁)) ≤
        ∫ z : ℝ × ℝ, (g z.1 - g z.2) ^ 2 ∂(μ₁.prod μ₁) := by
      rw [← setIntegral_union hAB_disj (measurableSet_Ici.prod measurableSet_Iic)
        hint_prod.integrableOn hint_prod.integrableOn]
      exact setIntegral_le_integral hint_prod (ae_of_all _ fun z ↦ sq_nonneg _)
    have hg_zero : ∀ t ≤ -r, g t = 0 := fun t ht ↦ Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have hg_one : ∀ t, r ≤ t → g t = 1 := fun t ht ↦ Real.smoothTransition.one_of_one_le
      ((one_le_div (by positivity)).2 (by linarith))
    have hval_A : ∫ z in A, (g z.1 - g z.2) ^ 2 ∂(μ₁.prod μ₁) =
        μ₁.real (Iic (-r)) * μ₁.real (Ici r) := by
      have hA_eq : Set.EqOn (fun z : ℝ × ℝ ↦ (g z.1 - g z.2) ^ 2) (fun _ ↦ 1) A :=
        fun z hz ↦ by dsimp only; rw [hg_zero z.1 hz.1, hg_one z.2 hz.2]; norm_num
      rw [setIntegral_congr_fun (measurableSet_Iic.prod measurableSet_Ici) hA_eq,
        setIntegral_const, smul_eq_mul, mul_one]; simp [measureReal_def, Measure.prod_prod]
    have hval_B : ∫ z in B, (g z.1 - g z.2) ^ 2 ∂(μ₁.prod μ₁) =
        μ₁.real (Ici r) * μ₁.real (Iic (-r)) := by
      have hB_eq : Set.EqOn (fun z : ℝ × ℝ ↦ (g z.1 - g z.2) ^ 2) (fun _ ↦ 1) B :=
        fun z hz ↦ by dsimp only; rw [hg_one z.1 hz.1, hg_zero z.2 hz.2]; norm_num
      rw [setIntegral_congr_fun (measurableSet_Ici.prod measurableSet_Iic) hB_eq,
        setIntegral_const, smul_eq_mul, mul_one]; simp [measureReal_def, Measure.prod_prod]
    have hμ₁_meas : ∀ s : Set ℝ, MeasurableSet s → μ₁.real s = ∫ t in s, ν₁ t := fun s hs ↦ by
      rw [measureReal_def, withDensity_apply _ hs,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_bimodalGaussian1D w₁ w₂ d σ).integrableOn
          (ae_of_all _ fun t ↦ (bimodalGaussian1D_pos d hw₁.le hw₂.le hw hσ t).le),
        ENNReal.toReal_ofReal (integral_nonneg fun t ↦
          (bimodalGaussian1D_pos d hw₁.le hw₂.le hw hσ t).le)]
    have hmL : w₂ / 2 ≤ μ₁.real (Iic (-r)) := by
      have hmono : μ₁.real (Iic (-d)) ≤ μ₁.real (Iic (-r)) :=
        ENNReal.toReal_mono (measure_ne_top μ₁ _) (measure_mono (Iic_subset_Iic.mpr (by linarith)))
      rw [hμ₁_meas _ measurableSet_Iic, ← densityCDF_apply] at hmono
      have h1 := one_sub_densityCDF_bimodalGaussian1D (w₁ := w₁) (w₂ := w₂) d hw hσ (-d)
      rw [neg_add_cancel, zero_div, TauCeti.Real.erfc_zero, mul_one] at h1
      linarith [mul_le_mul_of_nonneg_left
        (TauCeti.Real.erfc_lt_two ((-d - d) / (√2 * σ))).le hw₁.le]
    have hmR : w₁ / 2 ≤ μ₁.real (Ici r) := by
      have hmono : μ₁.real (Ici d) ≤ μ₁.real (Ici r) :=
        ENNReal.toReal_mono (measure_ne_top μ₁ _) (measure_mono (Ici_subset_Ici.mpr hrd))
      have hcompl : μ₁.real (Ici d) = 1 - densityCDF ν₁ d := by
        have hiio_eq : ∫ t in Iio d, ν₁ t = ∫ t in Iic d, ν₁ t :=
          setIntegral_congr_set (Iio_ae_eq_Iic (a := d) (μ := volume))
        rw [show (Ici d : Set ℝ) = (Iio d)ᶜ from by ext t; simp,
          measureReal_compl measurableSet_Iio, show μ₁.real univ = 1 from by simp [measureReal_def],
          hμ₁_meas _ measurableSet_Iio, hiio_eq, densityCDF_apply]
      have h1 := one_sub_densityCDF_bimodalGaussian1D (w₁ := w₁) (w₂ := w₂) d hw hσ d
      rw [sub_self, zero_div, TauCeti.Real.erfc_zero, mul_one] at h1
      linarith [mul_nonneg hw₂.le (TauCeti.Real.erfc_pos ((d + d) / (√2 * σ))).le]
    have hprod_ge : w₁ * w₂ / 4 ≤ μ₁.real (Iic (-r)) * μ₁.real (Ici r) := by nlinarith
    linarith
  have henergy_le : (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) ≤
      (19 ^ 2 / (2 * r)) * (√(2 * π) * σ)⁻¹ * Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2)) := by
    have hrew : (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) = ∫ x, ‖fderiv ℝ f x‖ ^ 2 * ν x := by
      have hμ_eq : μ = volume.withDensity fun x ↦ ENNReal.ofReal (ν x) := by
        dsimp [μ]; rw [ProbabilityTheory.lebesgueDensityMeasure_def,
          integral_bimodalGaussianMixture (D' + 1) d hw hσ, inv_one]; simp only [one_mul]
      rw [hμ_eq, integral_withDensity_eq_integral_toReal_smul
        (continuous_bimodalGaussianMixture (D' + 1) w₁ w₂ d σ).measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal
        (bimodalGaussianMixture_pos (D' + 1) d hw₁.le hw₂.le hw hσ x).le, mul_comm]
    have hzero_out : ∀ x, x 0 ∉ Icc (-r) r → ‖fderiv ℝ f x‖ = 0 := fun x hx ↦ by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      obtain ⟨c, hc⟩ : ∃ c : ℝ, f =ᶠ[𝓝 x] fun _ ↦ c := by
        rcases hx with hlt | hgt
        · refine ⟨0, ?_⟩
          filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D' + 1))).continuous
            continuous_const).mem_nhds hlt] with y hy
          exact Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith [show y 0 < -r from hy]) (by positivity))
        · refine ⟨1, ?_⟩
          filter_upwards [(isOpen_lt continuous_const
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D' + 1))).continuous).mem_nhds hgt] with y hy
          exact Real.smoothTransition.one_of_one_le
            ((one_le_div (by positivity)).2 (by linarith [show r < y 0 from hy]))
      simp [hc.fderiv_eq]
    let B : ℝ := (19 / (2 * r)) ^ 2
    have hpt_le : ∀ x, ‖fderiv ℝ f x‖ ^ 2 * ν x ≤ (Icc (-r) r).indicator (fun _ ↦ B) (x 0) * ν x :=
      fun x ↦ by
        by_cases hx : x 0 ∈ Icc (-r) r
        · rw [Set.indicator_of_mem hx]
          exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2
            (hf_deriv_bound x)) (bimodalGaussianMixture_pos (D' + 1) d hw₁.le hw₂.le hw hσ x).le
        · rw [hzero_out x hx, sq, zero_mul, zero_mul, Set.indicator_of_notMem hx, zero_mul]
    have hint1 : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2 * ν x) volume :=
      ((integrable_bimodalGaussianMixture (D' + 1) w₁ w₂ d hσ).const_mul B).mono'
        (((hf_cd.continuous_fderiv (by simp)).norm.pow 2).mul
          (continuous_bimodalGaussianMixture (D' + 1) w₁ w₂ d σ)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          have hnn := (bimodalGaussianMixture_pos (D' + 1) d hw₁.le hw₂.le hw hσ x).le
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
          exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2
            (hf_deriv_bound x)) hnn)
    have hint2 : Integrable (fun x ↦ (Icc (-r) r).indicator (fun _ ↦ B) (x 0) * ν x) volume :=
      ((integrable_bimodalGaussianMixture (D' + 1) w₁ w₂ d hσ).const_mul B).mono'
        (((measurable_const.indicator measurableSet_Icc).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D' + 1))).continuous.measurable).mul
          (continuous_bimodalGaussianMixture (D' + 1) w₁ w₂ d σ).measurable).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          have hnn := (bimodalGaussianMixture_pos (D' + 1) d hw₁.le hw₂.le hw hσ x).le
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) hnn)]
          exact mul_le_mul_of_nonneg_right
            (Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ sq_nonneg _) _) hnn)
    rw [hrew]
    calc ∫ x, ‖fderiv ℝ f x‖ ^ 2 * ν x
        ≤ ∫ x, (Icc (-r) r).indicator (fun _ ↦ B) (x 0) * ν x := integral_mono hint1 hint2 hpt_le
      _ = ∫ t : ℝ, (Icc (-r) r).indicator (fun _ ↦ B) t * ν₁ t :=
          integral_comp_zero_mul_bimodalGaussianMixture w₁ w₂ d hσ _
      _ = ∫ t in Icc (-r) r, B * ν₁ t := by
          rw [← integral_indicator measurableSet_Icc]
          exact integral_congr_ae (ae_of_all _ fun t ↦ by
            by_cases ht : t ∈ Icc (-r) r <;> simp [ht])
      _ ≤ ∫ _t in Icc (-r) r,
            B * ((√(2 * π) * σ)⁻¹ * Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2))) :=
          setIntegral_mono_on ((integrable_bimodalGaussian1D w₁ w₂ d σ).const_mul B).integrableOn
            (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun t ht ↦
              mul_le_mul_of_nonneg_left
                (bimodalGaussian1D_le_on_subinterval' hw₁.le hw₂.le hw hσ hrd ht) (sq_nonneg _)
      _ = (19 ^ 2 / (2 * r)) * (√(2 * π) * σ)⁻¹ * Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          dsimp [B]; field_simp [hr.ne']; ring
  have hC_nn : 0 ≤ C := by
    by_contra hC
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hC).le
      (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)
    linarith [mul_pos hw₁ hw₂]
  have hbound := hvar_ge.trans (hP_app.trans (mul_le_mul_of_nonneg_left henergy_le hC_nn))
  have hden_pos : 0 < (19 ^ 2 / (2 * r)) * (√(2 * π) * σ)⁻¹ := by positivity
  have hexp_mul :
      Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2)) * Real.exp ((d - r) ^ 2 / (2 * σ ^ 2)) = 1 := by
    rw [← Real.exp_add]; simp [neg_div]
  have hsqrt_ne : (√(2 * π) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc (w₁ * w₂ * r * √(2 * π) * σ / (2 * 19 ^ 2)) * Real.exp ((d - r) ^ 2 / (2 * σ ^ 2))
      = (w₁ * w₂ / 4) * (((19 ^ 2 / (2 * r)) * (√(2 * π) * σ)⁻¹)⁻¹ *
          Real.exp ((d - r) ^ 2 / (2 * σ ^ 2))) := by
        field_simp [hr.ne', hσ.ne', hsqrt_ne]; norm_num
    _ ≤ C * ((19 ^ 2 / (2 * r)) * (√(2 * π) * σ)⁻¹ * Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2))) *
          (((19 ^ 2 / (2 * r)) * (√(2 * π) * σ)⁻¹)⁻¹ *
            Real.exp ((d - r) ^ 2 / (2 * σ ^ 2))) :=
        mul_le_mul_of_nonneg_right hbound
          (mul_nonneg (inv_pos.mpr hden_pos).le (Real.exp_pos _).le)
    _ = C := by
        calc _ = C * (((19 ^ 2 / (2 * r)) * (√(2 * π) * σ)⁻¹) *
              ((19 ^ 2 / (2 * r)) * (√(2 * π) * σ)⁻¹)⁻¹) *
              (Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2)) * Real.exp ((d - r) ^ 2 / (2 * σ ^ 2))) := by
                ring
          _ = C := by rw [mul_inv_cancel₀ hden_pos.ne', hexp_mul, mul_one, mul_one]

/-- Exponential lower bound on `MeasureTheory.Measure.poincareConstant` via `[-r, r]`. -/
theorem poincareConstant_bimodalGaussianMixture_ge_of_subinterval
    (D : ℕ) [NeZero D] {w₁ w₂ d σ r : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hr : 0 < r) (hrd : r ≤ d) :
    ENNReal.ofReal
        ((w₁ * w₂ * r * √(2 * π) * σ / (2 * 19 ^ 2)) *
          Real.exp ((d - r) ^ 2 / (2 * σ ^ 2))) ≤
      MeasureTheory.Measure.poincareConstant
        (ProbabilityTheory.lebesgueDensityMeasure (bimodalGaussianMixture D w₁ w₂ d σ)) := by
  refine MeasureTheory.Measure.le_poincareConstant fun C hC ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal
    (poincareInequality_bimodalGaussianMixture_ge_of_subinterval D hw₁ hw₂ hw hσ hr hrd hC)

/-- Exponential lower bound on `poincareConstant` for all `d > 0` and all `D ≥ 1` (`r = d/2`). -/
theorem poincareConstant_bimodalGaussianMixture_ge
    (D : ℕ) [NeZero D] {w₁ w₂ d σ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hd : 0 < d) :
    ENNReal.ofReal
        ((√(2 * π) / (4 * 19 ^ 2)) * w₁ * w₂ * σ * d *
          Real.exp (d ^ 2 / (8 * σ ^ 2))) ≤
      MeasureTheory.Measure.poincareConstant
        (ProbabilityTheory.lebesgueDensityMeasure (bimodalGaussianMixture D w₁ w₂ d σ)) := by
  have h := poincareConstant_bimodalGaussianMixture_ge_of_subinterval D hw₁ hw₂ hw hσ
    (half_pos hd) (half_le_self hd.le)
  have hexp_eq : Real.exp ((d - d / 2) ^ 2 / (2 * σ ^ 2)) = Real.exp (d ^ 2 / (8 * σ ^ 2)) :=
    congrArg Real.exp (by field_simp [hσ.ne']; ring)
  rw [hexp_eq] at h
  rwa [show (w₁ * w₂ * (d / 2) * √(2 * π) * σ / (2 * 19 ^ 2)) *
      Real.exp (d ^ 2 / (8 * σ ^ 2)) =
    (√(2 * π) / (4 * 19 ^ 2)) * w₁ * w₂ * σ * d * Real.exp (d ^ 2 / (8 * σ ^ 2)) by ring] at h

/-- Sharp exponential lower bound on `poincareConstant` for `2 * σ ≤ d` (`r = σ`). -/
theorem poincareConstant_bimodalGaussianMixture_ge_sharp
    (D : ℕ) [NeZero D] {w₁ w₂ d σ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hd : 2 * σ ≤ d) :
    ENNReal.ofReal
        ((√(2 * π) / (2 * 19 ^ 2)) * w₁ * w₂ * σ ^ 2 *
          Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2))) ≤
      MeasureTheory.Measure.poincareConstant
        (ProbabilityTheory.lebesgueDensityMeasure (bimodalGaussianMixture D w₁ w₂ d σ)) := by
  have h := poincareConstant_bimodalGaussianMixture_ge_of_subinterval D hw₁ hw₂ hw hσ hσ
    (by linarith)
  rwa [show (w₁ * w₂ * σ * √(2 * π) * σ / (2 * 19 ^ 2)) *
      Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2)) =
    (√(2 * π) / (2 * 19 ^ 2)) * w₁ * w₂ * σ ^ 2 * Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2)) by
      ring] at h

end PoincareBarriers


end Papers.arxiv_2610_02081
