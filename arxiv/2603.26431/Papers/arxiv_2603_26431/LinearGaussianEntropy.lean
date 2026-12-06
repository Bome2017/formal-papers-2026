module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc de Montella, Sebastian Sager,
   "Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental
   Design", arXiv:2603.26431 (arXiv:2603.26431v3), https://arxiv.org/abs/2603.26431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density

import Papers.arxiv_2603_26431.TiltedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Linear-Gaussian Predictive Likelihood, Differential Entropy, and Uniform Bounds

This module defines the multi-sensor linear-Gaussian predictive likelihood `lgLikelihoodReal`,
observation measure `lgObsMeasure`, predictive marginal density `lgMarginalDensity`, expected
negative log-marginal `lgExpectedNegLogMarginal`, and expected negative log-likelihood
`lgExpectedNegLogLikelihood`, and proves the closed-form differential entropy formula and uniform
quadratic bounds for Appendix Lemma 3 of de Montella and Sager (`arXiv:2603.26431v3`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.26431».lgLikelihoodReal`,
  `Papers.«arxiv-2603.26431».lgObsMeasure`,
  `Papers.«arxiv-2603.26431».lgMarginalDensity`,
  `Papers.«arxiv-2603.26431».lgExpectedNegLogMarginal`,
  `Papers.«arxiv-2603.26431».lgExpectedNegLogLikelihood`
- `Papers.«arxiv-2603.26431».lgExpectedNegLogLikelihood_eq_const`
- `Papers.«arxiv-2603.26431».exists_abs_lgExpectedNegLogMarginal_le`

## Source correspondence

- `sections/appendix.tex` (`lmm:behavior_denom_eig_gauss`: predictive marginal density bounds
  and quadratic growth estimates).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_26431

section LinearGaussianBase

variable {D ι ι_y : Type*} [Fintype D] [Fintype ι] [DecidableEq ι]
  [Fintype ι_y] [DecidableEq ι_y]

/-- Multi-sensor linear-Gaussian observation likelihood `ℓ(y | θ)` across active sensors `d : D`:
`∏ d, N(y_d | H_d θ + b_d, R_d)`. -/
def lgLikelihoodReal (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (R : D → Matrix ι_y ι_y ℝ) (θ : EuclideanSpace ℝ ι)
    (y : D → EuclideanSpace ℝ ι_y) : ℝ :=
  ∏ d : D, TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d) (R d)
    (y d)

/-- Definitional equation for `lgLikelihoodReal`. -/
theorem lgLikelihoodReal_def (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (R : D → Matrix ι_y ι_y ℝ) (θ : EuclideanSpace ℝ ι) (y : D → EuclideanSpace ℝ ι_y) :
    lgLikelihoodReal H b R θ y =
      ∏ d : D, TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
        (R d) (y d) := by
  rfl

/-- Conditional joint observation measure `ℓ(· | θ)` across active sensors `d : D`, defined as
the product of multivariate Gaussian measures `N(H_d θ + b_d, R_d)`. -/
def lgObsMeasure (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (R : D → Matrix ι_y ι_y ℝ) (θ : EuclideanSpace ℝ ι) : Measure (D → EuclideanSpace ℝ ι_y) :=
  Measure.pi fun d ↦ multivariateGaussian ((H d).toEuclideanLin θ + b d) (R d)

/-- Definitional equation for `lgObsMeasure`. -/
theorem lgObsMeasure_def (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (R : D → Matrix ι_y ι_y ℝ) (θ : EuclideanSpace ℝ ι) :
    lgObsMeasure H b R θ =
      Measure.pi fun d ↦ multivariateGaussian ((H d).toEuclideanLin θ + b d) (R d) := by
  rfl

instance isProbabilityMeasure_lgObsMeasure (H : D → Matrix ι_y ι ℝ)
    (b : D → EuclideanSpace ℝ ι_y) (R : D → Matrix ι_y ι_y ℝ) (θ : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (lgObsMeasure H b R θ) := by
  rw [lgObsMeasure_def]
  infer_instance

/-- Predictive marginal observation density `m(y) = ∫ ℓ(y | θ') dq(θ')`. -/
def lgMarginalDensity (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (R : D → Matrix ι_y ι_y ℝ) (q : Measure (EuclideanSpace ℝ ι))
    (y : D → EuclideanSpace ℝ ι_y) : ℝ :=
  ∫ θ', lgLikelihoodReal H b R θ' y ∂q

/-- Definitional equation for `lgMarginalDensity`. -/
theorem lgMarginalDensity_def (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (R : D → Matrix ι_y ι_y ℝ) (q : Measure (EuclideanSpace ℝ ι))
    (y : D → EuclideanSpace ℝ ι_y) :
    lgMarginalDensity H b R q y = ∫ θ', lgLikelihoodReal H b R θ' y ∂q := by
  rfl

/-- Expected negative log-predictive marginal `g(θ) = -E_{Y ~ ℓ(·|θ)}[log m(Y)]`. -/
def lgExpectedNegLogMarginal (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (R : D → Matrix ι_y ι_y ℝ) (q : Measure (EuclideanSpace ℝ ι))
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  -∫ y, Real.log (lgMarginalDensity H b R q y) ∂(lgObsMeasure H b R θ)

/-- Definitional equation for `lgExpectedNegLogMarginal`. -/
theorem lgExpectedNegLogMarginal_def (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (R : D → Matrix ι_y ι_y ℝ) (q : Measure (EuclideanSpace ℝ ι))
    (θ : EuclideanSpace ℝ ι) :
    lgExpectedNegLogMarginal H b R q θ =
      -∫ y, Real.log (lgMarginalDensity H b R q y) ∂(lgObsMeasure H b R θ) := by
  rfl

/-- Expected negative log-likelihood `f_lg(θ) = -E_{Y ~ ℓ(·|θ)}[log ℓ(Y | θ)]`. -/
def lgExpectedNegLogLikelihood (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (R : D → Matrix ι_y ι_y ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  -∫ y, Real.log (lgLikelihoodReal H b R θ y) ∂(lgObsMeasure H b R θ)

/-- Definitional equation for `lgExpectedNegLogLikelihood`. -/
theorem lgExpectedNegLogLikelihood_def (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (R : D → Matrix ι_y ι_y ℝ) (θ : EuclideanSpace ℝ ι) :
    lgExpectedNegLogLikelihood H b R θ =
      -∫ y, Real.log (lgLikelihoodReal H b R θ y) ∂(lgObsMeasure H b R θ) := by
  rfl

/-- Normalization constant `∏ d, (2π)^{-n_y/2} (det R_d)^{-1/2}` of the multi-sensor Gaussian
likelihood. -/
def lgConstFactor (R : D → Matrix ι_y ι_y ℝ) : ℝ :=
  ∏ d : D, (2 * π) ^ (-(Fintype.card ι_y : ℝ) / 2) * (R d).det ^ (-(1 : ℝ) / 2)

/-- Definitional equation for `lgConstFactor`. -/
theorem lgConstFactor_def (R : D → Matrix ι_y ι_y ℝ) :
    lgConstFactor R =
      ∏ d : D, (2 * π) ^ (-(Fintype.card ι_y : ℝ) / 2) * (R d).det ^ (-(1 : ℝ) / 2) := by
  rfl

theorem lgConstFactor_pos {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef) :
    0 < lgConstFactor R := by
  refine Finset.prod_pos fun d _ ↦ ?_
  have hdet := (hR d).det_pos
  positivity

@[fun_prop]
theorem continuous_lgLikelihoodReal_uncurry (H : D → Matrix ι_y ι ℝ)
    (b : D → EuclideanSpace ℝ ι_y) (R : D → Matrix ι_y ι_y ℝ) :
    Continuous (fun p : EuclideanSpace ℝ ι × (D → EuclideanSpace ℝ ι_y) ↦
      lgLikelihoodReal H b R p.1 p.2) := by
  unfold lgLikelihoodReal
  simp_rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  refine continuous_finsetProd Finset.univ fun d _ ↦ ?_
  refine continuous_const.mul (Real.continuous_exp.comp ?_)
  refine (Continuous.inner ?_ ?_).neg.div_const 2
  · exact (continuous_apply d |>.comp continuous_snd).sub
      ((H d).toEuclideanLin.continuous_of_finiteDimensional.comp continuous_fst |>.add
        continuous_const)
  · exact (R d)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
      ((continuous_apply d |>.comp continuous_snd).sub
        ((H d).toEuclideanLin.continuous_of_finiteDimensional.comp continuous_fst |>.add
          continuous_const))

theorem lgLikelihoodReal_pos {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (θ : EuclideanSpace ℝ ι) (y : D → EuclideanSpace ℝ ι_y) :
    0 < lgLikelihoodReal H b R θ y :=
  Finset.prod_pos fun d _ ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos (hR d).det_pos _ _

theorem lgLikelihoodReal_le_const {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (θ : EuclideanSpace ℝ ι) (y : D → EuclideanSpace ℝ ι_y) :
    lgLikelihoodReal H b R θ y ≤ lgConstFactor R := by
  rw [lgLikelihoodReal_def, lgConstFactor]
  refine Finset.prod_le_prod₀ (fun d _ ↦
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) fun d _ ↦ ?_
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hexp : Real.exp
      (-⟪y d - ((H d).toEuclideanLin θ + b d),
        (R d)⁻¹.toEuclideanLin (y d - ((H d).toEuclideanLin θ + b d))⟫ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hq := inner_toEuclideanLin_nonneg_of_posSemidef (hR d).inv.posSemidef
      (y d - ((H d).toEuclideanLin θ + b d))
    linarith
  have hdet := (hR d).det_pos
  exact mul_le_of_le_one_right (by positivity) hexp

theorem integrable_lgLikelihoodReal (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef) (q : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure q] (y : D → EuclideanSpace ℝ ι_y) :
    Integrable (fun θ' ↦ lgLikelihoodReal H b R θ' y) q := by
  refine (integrable_const (lgConstFactor R)).mono'
    ((continuous_lgLikelihoodReal_uncurry H b R).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun θ' ↦ ?_)
  rw [Real.norm_of_nonneg (lgLikelihoodReal_pos hR H b θ' y).le]
  exact lgLikelihoodReal_le_const hR H b θ' y

theorem lgLikelihoodReal_ge_const_exp {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y) :
    ∃ A : ℝ, 0 < A ∧ ∀ (θ : EuclideanSpace ℝ ι) (y : D → EuclideanSpace ℝ ι_y),
      lgConstFactor R * Real.exp (-A * (1 + ‖y‖ ^ 2 + ‖θ‖ ^ 2)) ≤
        lgLikelihoodReal H b R θ y := by
  classical
  set A₀ : ℝ :=
    (∑ d : D, 2⁻¹ * ‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap‖ * 3 *
      (1 + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ ^ 2 + ‖b d‖ ^ 2)) + 1
  have hA₀ : 0 < A₀ := by positivity
  refine ⟨A₀, hA₀, fun θ y ↦ ?_⟩
  have hfactor : lgLikelihoodReal H b R θ y =
      lgConstFactor R * Real.exp (-(∑ d : D,
        2⁻¹ * ⟪y d - ((H d).toEuclideanLin θ + b d),
          (R d)⁻¹.toEuclideanLin (y d - ((H d).toEuclideanLin θ + b d))⟫)) := by
    rw [lgLikelihoodReal_def, lgConstFactor]
    simp_rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hfactor]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (lgConstFactor_pos hR).le
  rw [show -A₀ * (1 + ‖y‖ ^ 2 + ‖θ‖ ^ 2) = -(A₀ * (1 + ‖y‖ ^ 2 + ‖θ‖ ^ 2)) by ring]
  refine neg_le_neg ?_
  have hterm : ∀ d : D,
      2⁻¹ * ⟪y d - ((H d).toEuclideanLin θ + b d),
        (R d)⁻¹.toEuclideanLin (y d - ((H d).toEuclideanLin θ + b d))⟫ ≤
        2⁻¹ * ‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap‖ * 3 *
          (1 + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ ^ 2 + ‖b d‖ ^ 2) *
          (1 + ‖y‖ ^ 2 + ‖θ‖ ^ 2) := by
    intro d
    set v := y d - ((H d).toEuclideanLin θ + b d)
    set Ld := (R d)⁻¹.toEuclideanLin.toContinuousLinearMap
    set Hd := (H d).toEuclideanLin.toContinuousLinearMap
    have hnorm_yd : ‖y d‖ ≤ ‖y‖ := norm_le_pi_norm y d
    have hv_norm : ‖v‖ ^ 2 ≤ 3 * (‖y‖ ^ 2 + ‖Hd‖ ^ 2 * ‖θ‖ ^ 2 + ‖b d‖ ^ 2) := by
      have hv1 : ‖v‖ ≤ ‖y d‖ + ‖Hd θ‖ + ‖b d‖ := by
        calc ‖y d - (Hd θ + b d)‖ ≤ ‖y d‖ + ‖Hd θ + b d‖ := norm_sub_le _ _
          _ ≤ ‖y d‖ + (‖Hd θ‖ + ‖b d‖) := by gcongr; exact norm_add_le _ _
          _ = ‖y d‖ + ‖Hd θ‖ + ‖b d‖ := by ring
      have hv2 : ‖y d‖ + ‖Hd θ‖ + ‖b d‖ ≤ ‖y‖ + ‖Hd‖ * ‖θ‖ + ‖b d‖ := by
        have hhd := Hd.le_opNorm θ
        linarith
      have hsq : (‖y‖ + ‖Hd‖ * ‖θ‖ + ‖b d‖) ^ 2 ≤
          3 * (‖y‖ ^ 2 + (‖Hd‖ * ‖θ‖) ^ 2 + ‖b d‖ ^ 2) := by
        nlinarith [sq_nonneg (‖y‖ - ‖Hd‖ * ‖θ‖), sq_nonneg (‖y‖ - ‖b d‖),
          sq_nonneg (‖Hd‖ * ‖θ‖ - ‖b d‖)]
      calc ‖v‖ ^ 2 ≤ (‖y‖ + ‖Hd‖ * ‖θ‖ + ‖b d‖) ^ 2 := by
            gcongr; exact hv1.trans hv2
        _ ≤ 3 * (‖y‖ ^ 2 + (‖Hd‖ * ‖θ‖) ^ 2 + ‖b d‖ ^ 2) := hsq
        _ = 3 * (‖y‖ ^ 2 + ‖Hd‖ ^ 2 * ‖θ‖ ^ 2 + ‖b d‖ ^ 2) := by ring
    have hq_norm : ⟪v, (R d)⁻¹.toEuclideanLin v⟫ ≤ ‖Ld‖ * ‖v‖ ^ 2 := by
      change ⟪v, Ld v⟫ ≤ ‖Ld‖ * ‖v‖ ^ 2
      calc ⟪v, Ld v⟫ ≤ |⟪v, Ld v⟫| := le_abs_self _
        _ ≤ ‖v‖ * ‖Ld v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖Ld‖ * ‖v‖) := by gcongr; exact Ld.le_opNorm v
        _ = ‖Ld‖ * ‖v‖ ^ 2 := by ring
    have hprod_le : ‖y‖ ^ 2 + ‖Hd‖ ^ 2 * ‖θ‖ ^ 2 + ‖b d‖ ^ 2 ≤
        (1 + ‖Hd‖ ^ 2 + ‖b d‖ ^ 2) * (1 + ‖y‖ ^ 2 + ‖θ‖ ^ 2) := by
      have hy0 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
      have hθ0 : 0 ≤ ‖θ‖ ^ 2 := sq_nonneg _
      have hH0 : 0 ≤ ‖Hd‖ ^ 2 := sq_nonneg _
      have hb0 : 0 ≤ ‖b d‖ ^ 2 := sq_nonneg _
      nlinarith
    calc 2⁻¹ * ⟪v, (R d)⁻¹.toEuclideanLin v⟫
        ≤ 2⁻¹ * (‖Ld‖ * ‖v‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_left hq_norm (by positivity)
      _ ≤ 2⁻¹ * (‖Ld‖ * (3 * (‖y‖ ^ 2 + ‖Hd‖ ^ 2 * ‖θ‖ ^ 2 + ‖b d‖ ^ 2))) := by gcongr
      _ ≤ 2⁻¹ * (‖Ld‖ * (3 * ((1 + ‖Hd‖ ^ 2 + ‖b d‖ ^ 2) *
            (1 + ‖y‖ ^ 2 + ‖θ‖ ^ 2)))) := by gcongr
      _ = 2⁻¹ * ‖Ld‖ * 3 * (1 + ‖Hd‖ ^ 2 + ‖b d‖ ^ 2) * (1 + ‖y‖ ^ 2 + ‖θ‖ ^ 2) := by ring
  calc ∑ d : D, 2⁻¹ * ⟪y d - ((H d).toEuclideanLin θ + b d),
          (R d)⁻¹.toEuclideanLin (y d - ((H d).toEuclideanLin θ + b d))⟫
      ≤ ∑ d : D, 2⁻¹ * ‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap‖ * 3 *
          (1 + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ ^ 2 + ‖b d‖ ^ 2) *
          (1 + ‖y‖ ^ 2 + ‖θ‖ ^ 2) :=
        Finset.sum_le_sum fun d _ ↦ hterm d
    _ = (∑ d : D, 2⁻¹ * ‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap‖ * 3 *
          (1 + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ ^ 2 + ‖b d‖ ^ 2)) *
          (1 + ‖y‖ ^ 2 + ‖θ‖ ^ 2) := by
        rw [Finset.sum_mul]
    _ ≤ A₀ * (1 + ‖y‖ ^ 2 + ‖θ‖ ^ 2) := by
        gcongr
        dsimp only [A₀]
        linarith

theorem lgObsMeasure_eq_map_add (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (R : D → Matrix ι_y ι_y ℝ) (hR : ∀ d, (R d).PosSemidef) (θ : EuclideanSpace ℝ ι) :
    lgObsMeasure H b R θ =
      (Measure.pi fun d ↦ multivariateGaussian (0 : EuclideanSpace ℝ ι_y) (R d)).map
        (fun z d ↦ (H d).toEuclideanLin θ + b d + z d) := by
  have hfac : ∀ d : D,
      multivariateGaussian ((H d).toEuclideanLin θ + b d) (R d) =
        (multivariateGaussian (0 : EuclideanSpace ℝ ι_y) (R d)).map
          (fun z_d ↦ (H d).toEuclideanLin θ + b d + z_d) := fun d ↦ by
    have hm := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι_y)
      (hR d) ((H d).toEuclideanLin θ + b d) 1
    simpa only [one_smul, one_pow, add_zero] using hm.symm
  rw [lgObsMeasure_def]
  simp_rw [hfac]
  rw [← Measure.pi_map_pi fun d ↦ (measurable_const_add _).aemeasurable]

theorem integrable_norm_sq_lgObsMeasure_zero (R : D → Matrix ι_y ι_y ℝ) :
    Integrable (fun z : D → EuclideanSpace ℝ ι_y ↦ ‖z‖ ^ 2)
      (Measure.pi fun d ↦ multivariateGaussian (0 : EuclideanSpace ℝ ι_y) (R d)) := by
  let μ_pi := fun d : D ↦ multivariateGaussian (0 : EuclideanSpace ℝ ι_y) (R d)
  have heval : ∀ d : D,
      Integrable (fun z : D → EuclideanSpace ℝ ι_y ↦ ‖z d‖ ^ 2) (Measure.pi μ_pi) := fun d ↦ by
    have hcomp : Integrable (fun x : EuclideanSpace ℝ ι_y ↦ ‖x‖ ^ 2) (μ_pi d) := by
      have hm2 : MemLp (id : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y) 2 (μ_pi d) :=
        IsGaussian.memLp_two_id
      exact hm2.norm.integrable_sq
    exact (MeasureTheory.measurePreserving_eval μ_pi d).integrable_comp_of_integrable hcomp
  have hsum : Integrable (fun z : D → EuclideanSpace ℝ ι_y ↦ ∑ d : D, ‖z d‖ ^ 2)
      (Measure.pi μ_pi) :=
    integrable_finsetSum Finset.univ fun d _ ↦ heval d
  refine hsum.mono' (continuous_norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.norm_def]
  have hsup : ((Finset.univ.sup fun d : D ↦ ‖z d‖₊ : ℝ≥0) : ℝ) ^ 2 ≤ ∑ d : D, ‖z d‖ ^ 2 := by
    by_cases hD : Nonempty D
    · obtain ⟨d₀, _, hd₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun d : D ↦ ‖z d‖₊)
      rw [hd₀, coe_nnNorm]
      exact Finset.single_le_sum (fun d _ ↦ sq_nonneg ‖z d‖) (Finset.mem_univ d₀)
    · rw [not_nonempty_iff] at hD
      simp
  simpa only [NNReal.coe_mk] using hsup

theorem integrable_norm_sq_lgObsMeasure (H : D → Matrix ι_y ι ℝ)
    (b : D → EuclideanSpace ℝ ι_y) {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosSemidef)
    (θ : EuclideanSpace ℝ ι) :
    Integrable (fun y : D → EuclideanSpace ℝ ι_y ↦ ‖y‖ ^ 2) (lgObsMeasure H b R θ) := by
  rw [lgObsMeasure_eq_map_add H b R hR θ]
  have hmeas : Measurable (fun z : D → EuclideanSpace ℝ ι_y ↦
      fun d ↦ (H d).toEuclideanLin θ + b d + z d) := by
    rw [measurable_pi_iff]
    intro d
    exact measurable_const.add (measurable_pi_apply d)
  let sqF : (D → EuclideanSpace ℝ ι_y) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hcont_sq : Continuous sqF := continuous_norm.pow 2
  refine (integrable_map_measure hcont_sq.aestronglyMeasurable hmeas.aemeasurable).2 ?_
  set C_θ : ℝ := 2 * ‖fun d ↦ (H d).toEuclideanLin θ + b d‖ ^ 2 + 2
  have hdom : Integrable
      (fun z : D → EuclideanSpace ℝ ι_y ↦ C_θ * (1 + ‖z‖ ^ 2))
      (Measure.pi fun d ↦ multivariateGaussian (0 : EuclideanSpace ℝ ι_y) (R d)) :=
    ((integrable_const (1 : ℝ)).add (integrable_norm_sq_lgObsMeasure_zero R)).const_mul C_θ
  have hcont : Continuous (fun z : D → EuclideanSpace ℝ ι_y ↦
      sqF (fun d ↦ (H d).toEuclideanLin θ + b d + z d)) :=
    hcont_sq.comp (continuous_pi fun d ↦ continuous_const.add (continuous_apply d))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  dsimp only [Function.comp_apply, sqF]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖fun d ↦ (H d).toEuclideanLin θ + b d + z d‖ ≤
      ‖fun d ↦ (H d).toEuclideanLin θ + b d‖ + ‖z‖ :=
    norm_add_le (fun d ↦ (H d).toEuclideanLin θ + b d) z
  have hsq : (‖fun d ↦ (H d).toEuclideanLin θ + b d‖ + ‖z‖) ^ 2 ≤
      2 * ‖fun d ↦ (H d).toEuclideanLin θ + b d‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg (‖fun d ↦ (H d).toEuclideanLin θ + b d‖ - ‖z‖)]
  have hle : ‖fun d ↦ (H d).toEuclideanLin θ + b d + z d‖ ^ 2 ≤
      2 * ‖fun d ↦ (H d).toEuclideanLin θ + b d‖ ^ 2 + 2 * ‖z‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hC0 : 0 ≤ ‖fun d ↦ (H d).toEuclideanLin θ + b d‖ ^ 2 := sq_nonneg _
  have hz0 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  dsimp only [C_θ]
  nlinarith

theorem exists_integral_norm_sq_lgObsMeasure_le (H : D → Matrix ι_y ι ℝ)
    (b : D → EuclideanSpace ℝ ι_y) {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosSemidef) :
    ∃ B > 0, ∀ θ : EuclideanSpace ℝ ι,
      ∫ y, ‖y‖ ^ 2 ∂(lgObsMeasure H b R θ) ≤ B * (1 + ‖θ‖ ^ 2) := by
  let μ₀ := Measure.pi fun d : D ↦ multivariateGaussian (0 : EuclideanSpace ℝ ι_y) (R d)
  have hμ₀_int : Integrable (fun z : D → EuclideanSpace ℝ ι_y ↦ ‖z‖ ^ 2) μ₀ :=
    integrable_norm_sq_lgObsMeasure_zero R
  set S₀ : ℝ := ∫ z, ‖z‖ ^ 2 ∂μ₀
  have hS₀ : 0 ≤ S₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let Hmax : ℝ := ∑ d : D, ‖(H d).toEuclideanLin.toContinuousLinearMap‖
  let bmax : ℝ := ∑ d : D, ‖b d‖
  set B : ℝ := 2 * S₀ + 4 * Hmax ^ 2 + 4 * bmax ^ 2 + 1
  have hB : 0 < B := by positivity
  refine ⟨B, hB, fun θ ↦ ?_⟩
  rw [lgObsMeasure_eq_map_add H b R hR θ]
  let shift : (D → EuclideanSpace ℝ ι_y) → (D → EuclideanSpace ℝ ι_y) :=
    fun z d ↦ (H d).toEuclideanLin θ + b d + z d
  have hmeas : Measurable shift := by
    rw [measurable_pi_iff]
    intro d
    exact measurable_const.add (measurable_pi_apply d)
  let sqF : (D → EuclideanSpace ℝ ι_y) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hcont_sq : Continuous sqF := continuous_norm.pow 2
  have hmap_int : ∫ y, sqF y ∂(μ₀.map shift) = ∫ z, sqF (shift z) ∂μ₀ :=
    integral_map hmeas.aemeasurable hcont_sq.aestronglyMeasurable
  change ∫ y, sqF y ∂(μ₀.map shift) ≤ B * (1 + ‖θ‖ ^ 2)
  rw [hmap_int]
  have hshift_bd : ∀ d : D, ‖(H d).toEuclideanLin θ + b d‖ ≤ Hmax * ‖θ‖ + bmax := fun d ↦ by
    calc ‖(H d).toEuclideanLin θ + b d‖
        ≤ ‖(H d).toEuclideanLin θ‖ + ‖b d‖ := norm_add_le _ _
      _ ≤ ‖(H d).toEuclideanLin.toContinuousLinearMap‖ * ‖θ‖ + ‖b d‖ := by
          gcongr; exact (H d).toEuclideanLin.toContinuousLinearMap.le_opNorm θ
      _ ≤ Hmax * ‖θ‖ + bmax := by
          gcongr
          · exact Finset.single_le_sum (fun (j : D) _ ↦
              norm_nonneg ((H j).toEuclideanLin.toContinuousLinearMap)) (Finset.mem_univ d)
          · exact Finset.single_le_sum (fun (j : D) _ ↦ norm_nonneg (b j)) (Finset.mem_univ d)
  have hpi_bd : ‖fun d : D ↦ (H d).toEuclideanLin θ + b d‖ ≤ Hmax * ‖θ‖ + bmax := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    exact hshift_bd
  have hpt : ∀ z : D → EuclideanSpace ℝ ι_y,
      sqF (shift z) ≤ 2 * ‖z‖ ^ 2 + 4 * Hmax ^ 2 * ‖θ‖ ^ 2 + 4 * bmax ^ 2 := fun z ↦ by
    dsimp only [sqF, shift]
    have h1 : ‖fun d ↦ (H d).toEuclideanLin θ + b d + z d‖ ≤ Hmax * ‖θ‖ + bmax + ‖z‖ :=
      (norm_add_le (fun d ↦ (H d).toEuclideanLin θ + b d) z).trans (by linarith [hpi_bd])
    calc ‖fun d ↦ (H d).toEuclideanLin θ + b d + z d‖ ^ 2
        ≤ ((Hmax * ‖θ‖ + bmax) + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ 2 * (Hmax * ‖θ‖ + bmax) ^ 2 + 2 * ‖z‖ ^ 2 := by
          nlinarith [sq_nonneg (Hmax * ‖θ‖ + bmax - ‖z‖)]
      _ ≤ 2 * (2 * (Hmax * ‖θ‖) ^ 2 + 2 * bmax ^ 2) + 2 * ‖z‖ ^ 2 := by
          nlinarith [sq_nonneg (Hmax * ‖θ‖ - bmax)]
      _ = 2 * ‖z‖ ^ 2 + 4 * Hmax ^ 2 * ‖θ‖ ^ 2 + 4 * bmax ^ 2 := by ring
  have hint_lhs : Integrable (fun z ↦ sqF (shift z)) μ₀ := by
    have hi : Integrable sqF (lgObsMeasure H b R θ) := integrable_norm_sq_lgObsMeasure H b hR θ
    rw [lgObsMeasure_eq_map_add H b R hR θ] at hi
    exact (integrable_map_measure hcont_sq.aestronglyMeasurable hmeas.aemeasurable).1 hi
  let f1 : (D → EuclideanSpace ℝ ι_y) → ℝ := fun z ↦ 2 * ‖z‖ ^ 2
  let f2 : (D → EuclideanSpace ℝ ι_y) → ℝ := fun _ ↦ 4 * Hmax ^ 2 * ‖θ‖ ^ 2 + 4 * bmax ^ 2
  have hint_rhs : Integrable (fun z ↦ f1 z + f2 z) μ₀ :=
    (hμ₀_int.const_mul 2).add (integrable_const _)
  have hrhs_eval : ∫ z, (f1 z + f2 z) ∂μ₀ =
      2 * S₀ + 4 * Hmax ^ 2 * ‖θ‖ ^ 2 + 4 * bmax ^ 2 := by
    rw [integral_add (hμ₀_int.const_mul 2) (integrable_const _)]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul, S₀]
    ring
  calc ∫ z, sqF (shift z) ∂μ₀
      ≤ ∫ z, (f1 z + f2 z) ∂μ₀ :=
        integral_mono hint_lhs hint_rhs fun z ↦ by dsimp only [f1, f2]; linarith [hpt z]
    _ = 2 * S₀ + 4 * Hmax ^ 2 * ‖θ‖ ^ 2 + 4 * bmax ^ 2 := hrhs_eval
    _ ≤ B * (1 + ‖θ‖ ^ 2) := by
        have hH0 : 0 ≤ Hmax ^ 2 := sq_nonneg _
        have hb0 : 0 ≤ bmax ^ 2 := sq_nonneg _
        have hθ0 : 0 ≤ ‖θ‖ ^ 2 := sq_nonneg _
        dsimp only [B]
        nlinarith

private lemma integral_inner_inv_lgObsMeasure (H : D → Matrix ι_y ι ℝ)
    (b : D → EuclideanSpace ℝ ι_y) {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    (θ : EuclideanSpace ℝ ι) (d : D) :
    ∫ y : D → EuclideanSpace ℝ ι_y,
      ⟪y d - ((H d).toEuclideanLin θ + b d),
        (R d)⁻¹.toEuclideanLin (y d - ((H d).toEuclideanLin θ + b d))⟫
      ∂(lgObsMeasure H b R θ) = (Fintype.card ι_y : ℝ) := by
  let μ_pi : D → Measure (EuclideanSpace ℝ ι_y) :=
    fun j ↦ multivariateGaussian ((H j).toEuclideanLin θ + b j) (R j)
  let g_d : EuclideanSpace ℝ ι_y → ℝ := fun y_d ↦
    ⟪y_d - ((H d).toEuclideanLin θ + b d),
      (R d)⁻¹.toEuclideanLin (y_d - ((H d).toEuclideanLin θ + b d))⟫
  have hg_cont : Continuous g_d := by
    refine Continuous.inner (continuous_id.sub continuous_const) ?_
    exact (R d)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)
  have hmap_eq : (Measure.pi μ_pi).map (fun y : D → EuclideanSpace ℝ ι_y ↦ y d) = μ_pi d :=
    (MeasureTheory.measurePreserving_eval μ_pi d).map_eq
  rw [lgObsMeasure_def]
  change ∫ y, g_d ((fun y : D → EuclideanSpace ℝ ι_y ↦ y d) y) ∂(Measure.pi μ_pi) =
    (Fintype.card ι_y : ℝ)
  rw [← integral_map (measurable_pi_apply d).aemeasurable hg_cont.aestronglyMeasurable, hmap_eq]
  dsimp only [g_d, μ_pi]
  rw [InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
    IsGaussian.memLp_two_id (hR d).inv.isHermitian,
    integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian _ (hR d).posSemidef,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hR d).det_pos.ne'),
    Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero]

/-- Closed-form differential entropy identity for the linear-Gaussian likelihood:
`lgExpectedNegLogLikelihood H b R θ` is independent of `θ` and equals
`(1/2) * ∑ d, ((Fintype.card ι_y : ℝ) * (1 + log (2π)) + log (R d).det)`. -/
theorem lgExpectedNegLogLikelihood_eq_const (H : D → Matrix ι_y ι ℝ)
    (b : D → EuclideanSpace ℝ ι_y) {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    (θ : EuclideanSpace ℝ ι) :
    lgExpectedNegLogLikelihood H b R θ =
      2⁻¹ * ∑ d : D, ((Fintype.card ι_y : ℝ) * (1 + Real.log (2 * π)) + Real.log (R d).det) := by
  have hlog : ∀ y : D → EuclideanSpace ℝ ι_y,
      Real.log (lgLikelihoodReal H b R θ y) =
        ∑ d : D, (-(Fintype.card ι_y : ℝ) / 2 * Real.log (2 * π) -
          2⁻¹ * Real.log (R d).det -
          2⁻¹ * ⟪y d - ((H d).toEuclideanLin θ + b d),
            (R d)⁻¹.toEuclideanLin (y d - ((H d).toEuclideanLin θ + b d))⟫) := fun y ↦ by
    rw [lgLikelihoodReal_def,
      Real.log_prod fun d _ ↦
        (TauCeti.Probability.multivariateGaussianPDFReal_pos (hR d).det_pos _ _).ne']
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hdet : 0 < (R d).det := (hR d).det_pos
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
      Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_exp]
    ring
  have hq_int : ∀ d : D, Integrable (fun y : D → EuclideanSpace ℝ ι_y ↦
      ⟪y d - ((H d).toEuclideanLin θ + b d),
        (R d)⁻¹.toEuclideanLin (y d - ((H d).toEuclideanLin θ + b d))⟫)
      (lgObsMeasure H b R θ) := fun d ↦ by
    rw [lgObsMeasure_def]
    have heval : MeasurePreserving (Function.eval d)
        (Measure.pi fun j ↦ multivariateGaussian ((H j).toEuclideanLin θ + b j) (R j))
        (multivariateGaussian ((H d).toEuclideanLin θ + b d) (R d)) :=
      MeasureTheory.measurePreserving_eval _ d
    have hi : Integrable (fun x : EuclideanSpace ℝ ι_y ↦
        ⟪x - ((H d).toEuclideanLin θ + b d),
          (R d)⁻¹.toEuclideanLin (x - ((H d).toEuclideanLin θ + b d))⟫)
        (multivariateGaussian ((H d).toEuclideanLin θ + b d) (R d)) :=
      InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
        IsGaussian.memLp_two_id (R d)⁻¹ ((H d).toEuclideanLin θ + b d)
    exact heval.integrable_comp_of_integrable hi
  have hterm_int : ∀ d : D,
      Integrable (fun y : D → EuclideanSpace ℝ ι_y ↦
        -(Fintype.card ι_y : ℝ) / 2 * Real.log (2 * π) - 2⁻¹ * Real.log (R d).det -
        2⁻¹ * ⟪y d - ((H d).toEuclideanLin θ + b d),
          (R d)⁻¹.toEuclideanLin (y d - ((H d).toEuclideanLin θ + b d))⟫)
        (lgObsMeasure H b R θ) := fun d ↦
    (integrable_const _).sub ((hq_int d).const_mul 2⁻¹)
  have hterm_eval : ∀ d : D,
      ∫ y : D → EuclideanSpace ℝ ι_y,
        (-(Fintype.card ι_y : ℝ) / 2 * Real.log (2 * π) - 2⁻¹ * Real.log (R d).det -
          2⁻¹ * ⟪y d - ((H d).toEuclideanLin θ + b d),
            (R d)⁻¹.toEuclideanLin (y d - ((H d).toEuclideanLin θ + b d))⟫)
        ∂(lgObsMeasure H b R θ) =
      -(2⁻¹ * ((Fintype.card ι_y : ℝ) * (1 + Real.log (2 * π)) + Real.log (R d).det)) := fun d ↦ by
    rw [integral_sub (integrable_const _) ((hq_int d).const_mul 2⁻¹), integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_inner_inv_lgObsMeasure H b hR θ d]
    ring
  rw [lgExpectedNegLogLikelihood_def]
  simp_rw [hlog]
  rw [integral_finsetSum Finset.univ fun d _ ↦ hterm_int d]
  simp_rw [hterm_eval, Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum]

theorem continuous_lgExpectedNegLogLikelihood (H : D → Matrix ι_y ι ℝ)
    (b : D → EuclideanSpace ℝ ι_y) {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef) :
    Continuous (lgExpectedNegLogLikelihood H b R) := by
  have heq : lgExpectedNegLogLikelihood H b R =
      fun _ ↦ 2⁻¹ * ∑ d : D,
        ((Fintype.card ι_y : ℝ) * (1 + Real.log (2 * π)) + Real.log (R d).det) :=
    funext (lgExpectedNegLogLikelihood_eq_const H b hR)
  rw [heq]
  exact continuous_const

theorem exists_abs_lgExpectedNegLogLikelihood_le (H : D → Matrix ι_y ι ℝ)
    (b : D → EuclideanSpace ℝ ι_y) {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef) :
    ∃ C > 0, ∀ θ, |lgExpectedNegLogLikelihood H b R θ| ≤ C * (1 + ‖θ‖ ^ 2) := by
  set c : ℝ :=
    |2⁻¹ * ∑ d : D, ((Fintype.card ι_y : ℝ) * (1 + Real.log (2 * π)) + Real.log (R d).det)| + 1
  refine ⟨c, by positivity, fun θ ↦ ?_⟩
  rw [lgExpectedNegLogLikelihood_eq_const H b hR θ]
  have hc1 : |2⁻¹ * ∑ d : D,
      ((Fintype.card ι_y : ℝ) * (1 + Real.log (2 * π)) + Real.log (R d).det)| ≤ c := by
    dsimp only [c]; linarith
  exact hc1.trans (le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg ‖θ‖]))

theorem lgMarginalDensity_pos_and_le (H : D → Matrix ι_y ι ℝ)
    (b : D → EuclideanSpace ℝ ι_y) {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    (q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q]
    (hq : Integrable (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖ ^ 2) q)
    (y : D → EuclideanSpace ℝ ι_y) :
    0 < lgMarginalDensity H b R q y ∧ lgMarginalDensity H b R q y ≤ lgConstFactor R := by
  obtain ⟨A, hA, hlow⟩ := lgLikelihoodReal_ge_const_exp hR H b
  have hint : Integrable (fun θ' ↦ lgLikelihoodReal H b R θ' y) q :=
    integrable_lgLikelihoodReal H b hR q y
  have hupper : lgMarginalDensity H b R q y ≤ lgConstFactor R := by
    rw [lgMarginalDensity_def]
    calc ∫ θ', lgLikelihoodReal H b R θ' y ∂q
        ≤ ∫ _, lgConstFactor R ∂q :=
          integral_mono hint (integrable_const _) fun θ' ↦ lgLikelihoodReal_le_const hR H b θ' y
      _ = lgConstFactor R := by simp
  have hpot_int : Integrable (fun θ' : EuclideanSpace ℝ ι ↦ -A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) q := by
    have heq : (fun θ' : EuclideanSpace ℝ ι ↦ -A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) =
        fun θ' ↦ (-A) * ((1 + ‖y‖ ^ 2) + ‖θ'‖ ^ 2) := funext fun θ' ↦ by ring
    rw [heq]
    exact ((integrable_const (1 + ‖y‖ ^ 2)).add hq).const_mul (-A)
  have hexp_int : Integrable (fun θ' : EuclideanSpace ℝ ι ↦
      Real.exp (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2))) q := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (continuous_norm.pow 2)))).aestronglyMeasurable
      (ae_of_all _ fun θ' ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hA.le) (by positivity)
  have hjensen :
      Real.exp (∫ θ', (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q) ≤
        ∫ θ', Real.exp (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) hpot_int hexp_int
  have hpos_low : 0 < lgConstFactor R * Real.exp (∫ θ', (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q) :=
    mul_pos (lgConstFactor_pos hR) (Real.exp_pos _)
  have hlower :
      lgConstFactor R * Real.exp (∫ θ', (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q) ≤
        lgMarginalDensity H b R q y := by
    rw [lgMarginalDensity_def]
    calc lgConstFactor R * Real.exp (∫ θ', (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q)
        ≤ lgConstFactor R * ∫ θ', Real.exp (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q :=
          mul_le_mul_of_nonneg_left hjensen (lgConstFactor_pos hR).le
      _ = ∫ θ', lgConstFactor R * Real.exp (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ θ', lgLikelihoodReal H b R θ' y ∂q :=
          integral_mono (hexp_int.const_mul _) hint fun θ' ↦ hlow θ' y
  exact ⟨hpos_low.trans_le hlower, hupper⟩

theorem exists_abs_log_lgMarginalDensity_le (H : D → Matrix ι_y ι ℝ)
    (b : D → EuclideanSpace ℝ ι_y) {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q],
      Integrable (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖ ^ 2) q →
      (∫ θ : EuclideanSpace ℝ ι, ‖θ‖ ^ 2 ∂q ≤ M) →
      ∀ y : D → EuclideanSpace ℝ ι_y,
        |Real.log (lgMarginalDensity H b R q y)| ≤ C * (1 + ‖y‖ ^ 2) := by
  obtain ⟨A, hA, hlow⟩ := lgLikelihoodReal_ge_const_exp hR H b
  set c := lgConstFactor R
  have hc : 0 < c := lgConstFactor_pos hR
  set C : ℝ := |Real.log c| + A * (1 + M) + 1
  refine ⟨C, by positivity, fun q hq_prob hq_int hq_bd y ↦ ?_⟩
  have hpos_le := lgMarginalDensity_pos_and_le H b hR q hq_int y
  have hpot_int : Integrable (fun θ' : EuclideanSpace ℝ ι ↦ -A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) q := by
    have heq : (fun θ' : EuclideanSpace ℝ ι ↦ -A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) =
        fun θ' ↦ (-A) * ((1 + ‖y‖ ^ 2) + ‖θ'‖ ^ 2) := funext fun θ' ↦ by ring
    rw [heq]
    exact ((integrable_const (1 + ‖y‖ ^ 2)).add hq_int).const_mul (-A)
  have hexp_int : Integrable (fun θ' : EuclideanSpace ℝ ι ↦
      Real.exp (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2))) q := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (continuous_norm.pow 2)))).aestronglyMeasurable
      (ae_of_all _ fun θ' ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hA.le) (by positivity)
  have hint := integrable_lgLikelihoodReal H b hR q y
  have hjensen :
      Real.exp (∫ θ', (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q) ≤
        ∫ θ', Real.exp (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) hpot_int hexp_int
  have hlower :
      c * Real.exp (∫ θ', (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q) ≤
        lgMarginalDensity H b R q y := by
    rw [lgMarginalDensity_def]
    calc c * Real.exp (∫ θ', (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q)
        ≤ c * ∫ θ', Real.exp (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q :=
          mul_le_mul_of_nonneg_left hjensen hc.le
      _ = ∫ θ', c * Real.exp (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ θ', lgLikelihoodReal H b R θ' y ∂q :=
          integral_mono (hexp_int.const_mul _) hint fun θ' ↦ hlow θ' y
  have hpot_val :
      ∫ θ', (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) ∂q =
        -A * (1 + ‖y‖ ^ 2 + ∫ θ', ‖θ'‖ ^ 2 ∂q) := by
    have heq : (fun θ' : EuclideanSpace ℝ ι ↦ -A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) =
        fun θ' ↦ (-A) * ((1 + ‖y‖ ^ 2) + ‖θ'‖ ^ 2) := by ext θ'; ring
    rw [heq, integral_const_mul, integral_add (integrable_const _) hq_int, integral_const,
      probReal_univ, one_smul]
  have hlog_low :
      Real.log c - A * (1 + ‖y‖ ^ 2 + M) ≤ Real.log (lgMarginalDensity H b R q y) := by
    have h1 := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hlower
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, hpot_val] at h1
    have h2 : Real.log c - A * (1 + ‖y‖ ^ 2 + M) ≤
        Real.log c + -A * (1 + ‖y‖ ^ 2 + ∫ θ', ‖θ'‖ ^ 2 ∂q) := by
      nlinarith
    exact h2.trans h1
  have hlog_up : Real.log (lgMarginalDensity H b R q y) ≤ Real.log c :=
    Real.log_le_log hpos_le.1 hpos_le.2
  have habs : |Real.log (lgMarginalDensity H b R q y)| ≤
      |Real.log c| + A * (1 + ‖y‖ ^ 2 + M) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hle : -|Real.log c| ≤ Real.log c := neg_abs_le _
      linarith
    · exact hlog_up.trans (le_add_of_le_of_nonneg (le_abs_self _)
        (mul_nonneg hA.le (by positivity)))
  have hy0 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
  have hbound : |Real.log c| + A * (1 + ‖y‖ ^ 2 + M) ≤ C * (1 + ‖y‖ ^ 2) := by
    dsimp only [C]
    nlinarith [mul_nonneg hA.le (mul_nonneg hy0 hM), abs_nonneg (Real.log c)]
  exact habs.trans hbound

theorem continuous_lgLikelihoodReal_comp {X : Type*} [TopologicalSpace X]
    (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y) (R : D → Matrix ι_y ι_y ℝ)
    {fθ : X → EuclideanSpace ℝ ι} {fy : X → D → EuclideanSpace ℝ ι_y}
    (hfθ : Continuous fθ) (hfy : Continuous fy) :
    Continuous (fun x ↦ lgLikelihoodReal H b R (fθ x) (fy x)) := by
  unfold lgLikelihoodReal
  simp_rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  refine continuous_finsetProd Finset.univ fun d _ ↦ ?_
  refine continuous_const.mul (Real.continuous_exp.comp ?_)
  refine (Continuous.inner ?_ ?_).neg.div_const 2
  · exact ((continuous_apply d).comp hfy).sub
      ((H d).toEuclideanLin.continuous_of_finiteDimensional.comp hfθ |>.add continuous_const)
  · exact (R d)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
      (((continuous_apply d).comp hfy).sub
        ((H d).toEuclideanLin.continuous_of_finiteDimensional.comp hfθ |>.add continuous_const))

theorem continuous_lgMarginalDensity (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef) (q : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure q] :
    Continuous (lgMarginalDensity H b R q) := by
  refine continuous_of_dominated
    (F := fun y θ' ↦ lgLikelihoodReal H b R θ' y) (bound := fun _ ↦ lgConstFactor R)
    (fun y ↦ (continuous_lgLikelihoodReal_comp H b R continuous_id
      continuous_const).aestronglyMeasurable)
    (fun y ↦ ae_of_all _ fun θ' ↦ by
      rw [Real.norm_of_nonneg (lgLikelihoodReal_pos hR H b θ' y).le]
      exact lgLikelihoodReal_le_const hR H b θ' y)
    (integrable_const _)
    (ae_of_all _ fun θ' ↦ continuous_lgLikelihoodReal_comp H b R continuous_const continuous_id)

/-- Uniform quadratic bound on the expected negative log-predictive marginals `g_k(θ)`. -/
theorem exists_abs_lgExpectedNegLogMarginal_le (H : D → Matrix ι_y ι ℝ)
    (b : D → EuclideanSpace ℝ ι_y) {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q],
      Integrable (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖ ^ 2) q →
      (∫ θ : EuclideanSpace ℝ ι, ‖θ‖ ^ 2 ∂q ≤ M) →
      ∀ θ : EuclideanSpace ℝ ι,
        |lgExpectedNegLogMarginal H b R q θ| ≤ C * (1 + ‖θ‖ ^ 2) := by
  obtain ⟨C₁, hC₁, hlog_bd⟩ := exists_abs_log_lgMarginalDensity_le H b hR hM
  obtain ⟨B, hB, hY_bd⟩ := exists_integral_norm_sq_lgObsMeasure_le H b
    (fun d ↦ (hR d).posSemidef)
  refine ⟨C₁ * (1 + B), by positivity, fun q hq_prob hq_int hq_bd θ ↦ ?_⟩
  rw [lgExpectedNegLogMarginal_def, abs_neg]
  have hY_int : Integrable (fun y : D → EuclideanSpace ℝ ι_y ↦ ‖y‖ ^ 2) (lgObsMeasure H b R θ) :=
    integrable_norm_sq_lgObsMeasure H b (fun d ↦ (hR d).posSemidef) θ
  have hdom : Integrable (fun y : D → EuclideanSpace ℝ ι_y ↦ C₁ * (1 + ‖y‖ ^ 2))
      (lgObsMeasure H b R θ) :=
    ((integrable_const (1 : ℝ)).add hY_int).const_mul C₁
  have hlog_int : Integrable (fun y : D → EuclideanSpace ℝ ι_y ↦
      Real.log (lgMarginalDensity H b R q y)) (lgObsMeasure H b R θ) := by
    refine hdom.mono' ((continuous_lgMarginalDensity H b hR q).log fun y ↦
      (lgMarginalDensity_pos_and_le H b hR q hq_int y).1.ne').aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hlog_bd q hq_int hq_bd y
  calc |∫ y, Real.log (lgMarginalDensity H b R q y) ∂(lgObsMeasure H b R θ)|
      ≤ ∫ y, |Real.log (lgMarginalDensity H b R q y)| ∂(lgObsMeasure H b R θ) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, C₁ * (1 + ‖y‖ ^ 2) ∂(lgObsMeasure H b R θ) :=
        integral_mono hlog_int.abs hdom (fun y ↦ hlog_bd q hq_int hq_bd y)
    _ = C₁ * (1 + ∫ y, ‖y‖ ^ 2 ∂(lgObsMeasure H b R θ)) := by
        rw [integral_const_mul, integral_add (integrable_const _) hY_int, integral_const,
          probReal_univ, one_smul]
    _ ≤ C₁ * (1 + B * (1 + ‖θ‖ ^ 2)) := by gcongr; exact hY_bd θ
    _ ≤ C₁ * (1 + B) * (1 + ‖θ‖ ^ 2) := by
        have hθ0 : 0 ≤ ‖θ‖ ^ 2 := sq_nonneg _
        nlinarith

end LinearGaussianBase

end Papers.arxiv_2603_26431
