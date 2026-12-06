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

public import Papers.arxiv_2603_26431.LinearGaussianEntropy
public import Papers.arxiv_2603_26431.TiltedConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Linear-Gaussian Predictive Denominator Convergence (Appendix Lemma 3)

This module completes the formalization of Appendix Lemma 3 (`lmm:behavior_denom_eig_gauss`) of
de Montella and Sager (`arXiv:2603.26431v3`), establishing Lipschitz bounds on the multi-sensor
Gaussian likelihood, locally uniform convergence of `lgMarginalDensity` and
`log ∘ lgMarginalDensity`, and locally uniform convergence plus uniform quadratic growth of
`lgExpectedNegLogMarginal` under `W₂` convergence, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.26431».tendstoLocallyUniformly_lgExpectedNegLogMarginal`
- `Papers.«arxiv-2603.26431».tendstoLocallyUniformly_lgExpectedNegLogMarginal_gaussian`

## Source correspondence

- `sections/appendix.tex` (`lmm:behavior_denom_eig_gauss`: locally uniform convergence of
  `m_k`, `log m_k`, and `g_k`, and uniform quadratic growth of `g_k`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_26431

section LinearGaussianDenominator

variable {D ι ι_y : Type*} [Fintype D] [Fintype ι] [DecidableEq ι]
  [Fintype ι_y] [DecidableEq ι_y]

private lemma hasFDerivAt_lgLikelihoodReal_y [DecidableEq D] (H : D → Matrix ι_y ι ℝ)
    (b : D → EuclideanSpace ℝ ι_y) {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    (θ : EuclideanSpace ℝ ι) (y : D → EuclideanSpace ℝ ι_y) :
    HasFDerivAt (lgLikelihoodReal H b R θ)
      (∑ d : D,
        (∏ d' ∈ Finset.univ.erase d,
          TauCeti.Probability.multivariateGaussianPDFReal ((H d').toEuclideanLin θ + b d')
            (R d') (y d')) •
        ((TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
          (R d) (y d) •
          innerSL ℝ (-((R d)⁻¹.toEuclideanLin.toContinuousLinearMap
            (y d - ((H d).toEuclideanLin θ + b d))))).comp
          (ContinuousLinearMap.proj d)))
      y := by
  have hfactor : ∀ d : D,
      HasFDerivAt (fun y : D → EuclideanSpace ℝ ι_y ↦
        TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
          (R d) (y d))
        ((TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
          (R d) (y d) •
          innerSL ℝ (-((R d)⁻¹.toEuclideanLin.toContinuousLinearMap
            (y d - ((H d).toEuclideanLin θ + b d))))).comp
          (ContinuousLinearMap.proj d))
        y := by
    intro d
    set c_d := (H d).toEuclideanLin θ + b d
    set L_d := (R d)⁻¹.toEuclideanLin.toContinuousLinearMap
    set κ_d := (2 * π) ^ (-(Fintype.card ι_y : ℝ) / 2) * (R d).det ^ (-(1 : ℝ) / 2)
    have hL_sym : ∀ u v : EuclideanSpace ℝ ι_y, ⟪u, L_d v⟫ = ⟪L_d u, v⟫ := fun u v ↦
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hR d).inv.isHermitian u v).symm
    have hq_deriv : HasFDerivAt (fun x : EuclideanSpace ℝ ι_y ↦ ⟪x - c_d, L_d (x - c_d)⟫)
        (2 • innerSL ℝ (L_d (y d - c_d))) (y d) := by
      have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ ι_y ↦ x - c_d)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι_y)) (y d) :=
        (hasFDerivAt_id (y d)).sub_const c_d
      have hLsub : HasFDerivAt (fun x : EuclideanSpace ℝ ι_y ↦ L_d (x - c_d)) L_d (y d) :=
        L_d.hasFDerivAt.comp (y d) hsub
      have hprod := hsub.inner ℝ hLsub
      refine hprod.congr_fderiv ?_
      ext z
      rw [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply]
      rw [hL_sym (y d - c_d) z, real_inner_comm z (L_d (y d - c_d))]
      ring
    have hexp_arg : HasFDerivAt (fun x : EuclideanSpace ℝ ι_y ↦ -⟪x - c_d, L_d (x - c_d)⟫ / 2)
        (innerSL ℝ (-L_d (y d - c_d))) (y d) := by
      have hdiv : HasFDerivAt (fun x : EuclideanSpace ℝ ι_y ↦ -(2⁻¹ : ℝ) * ⟪x - c_d, L_d (x - c_d)⟫)
          (-(2⁻¹ : ℝ) • (2 • innerSL ℝ (L_d (y d - c_d)))) (y d) :=
        (hq_deriv.const_mul (-(2⁻¹ : ℝ)))
      have hsimpl : -(2⁻¹ : ℝ) • (2 • innerSL ℝ (L_d (y d - c_d))) =
          innerSL ℝ (-L_d (y d - c_d)) := by
        ext z
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, inner_neg_left]
        ring
      have hfun : (fun x : EuclideanSpace ℝ ι_y ↦ -⟪x - c_d, L_d (x - c_d)⟫ / 2) =
          fun x ↦ -(2⁻¹ : ℝ) * ⟪x - c_d, L_d (x - c_d)⟫ := by
        ext x; ring
      rw [hfun]
      exact hsimpl ▸ hdiv
    have hpdf : HasFDerivAt (fun x : EuclideanSpace ℝ ι_y ↦
        TauCeti.Probability.multivariateGaussianPDFReal c_d (R d) x)
        (TauCeti.Probability.multivariateGaussianPDFReal c_d (R d) (y d) •
          innerSL ℝ (-L_d (y d - c_d))) (y d) := by
      have hfun : (fun x : EuclideanSpace ℝ ι_y ↦
          TauCeti.Probability.multivariateGaussianPDFReal c_d (R d) x) =
          fun x ↦ κ_d * Real.exp (-⟪x - c_d, L_d (x - c_d)⟫ / 2) := by
        ext x
        rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
        rfl
      rw [hfun]
      have hcomp := (hexp_arg.exp).const_mul κ_d
      refine hcomp.congr_fderiv ?_
      ext z
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
      simp only [smul_apply, smul_eq_mul, κ_d]
      change κ_d * (Real.exp (-⟪y d - c_d, L_d (y d - c_d)⟫ / 2) *
          (innerSL ℝ (-L_d (y d - c_d))) z) =
        (κ_d * Real.exp (-⟪y d - c_d, L_d (y d - c_d)⟫ / 2)) *
          (innerSL ℝ (-L_d (y d - c_d))) z
      ring
    exact hpdf.comp y (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ EuclideanSpace ℝ ι_y)
      d).hasFDerivAt
  have hprod :
      HasFDerivAt
        (fun y : D → EuclideanSpace ℝ ι_y ↦
          ∏ d : D, TauCeti.Probability.multivariateGaussianPDFReal
            ((H d).toEuclideanLin θ + b d) (R d) (y d))
        (∑ d : D,
          (∏ d' ∈ Finset.univ.erase d,
            TauCeti.Probability.multivariateGaussianPDFReal ((H d').toEuclideanLin θ + b d')
              (R d') (y d')) •
          ((TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
            (R d) (y d) •
            innerSL ℝ (-((R d)⁻¹.toEuclideanLin.toContinuousLinearMap
              (y d - ((H d).toEuclideanLin θ + b d))))).comp
            (ContinuousLinearMap.proj d)))
        y :=
    HasFDerivAt.finsetProd (u := (Finset.univ : Finset D)) fun d _ ↦ hfactor d
  have hfun : lgLikelihoodReal H b R θ = fun y : D → EuclideanSpace ℝ ι_y ↦
      ∏ d : D, TauCeti.Probability.multivariateGaussianPDFReal
        ((H d).toEuclideanLin θ + b d) (R d) (y d) :=
    funext (lgLikelihoodReal_def H b R θ)
  exact hfun ▸ hprod

private lemma norm_clm_lgLikelihoodReal_le
    (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    (θ : EuclideanSpace ℝ ι) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {y : D → EuclideanSpace ℝ ι_y} (hy : ‖y‖ ≤ R₀) (d : D) :
    ‖(TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
      (R d) (y d) •
      innerSL ℝ (-((R d)⁻¹.toEuclideanLin.toContinuousLinearMap
        (y d - ((H d).toEuclideanLin θ + b d))))).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ EuclideanSpace ℝ ι_y) d)‖ ≤
    ((2 * π) ^ (-(Fintype.card ι_y : ℝ) / 2) * (R d).det ^ (-(1 : ℝ) / 2)) *
      (‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
        (R₀ + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ + ‖b d‖) * (1 + ‖θ‖)) := by
  have hdetd := (hR d).det_pos
  have hκd : 0 ≤ (2 * π) ^ (-(Fintype.card ι_y : ℝ) / 2) * (R d).det ^ (-(1 : ℝ) / 2) := by
    positivity
  have hfac_bd :
      TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
        (R d) (y d) ≤
      (2 * π) ^ (-(Fintype.card ι_y : ℝ) / 2) * (R d).det ^ (-(1 : ℝ) / 2) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hexp1 : Real.exp
        (-⟪y d - ((H d).toEuclideanLin θ + b d),
          (R d)⁻¹.toEuclideanLin (y d - ((H d).toEuclideanLin θ + b d))⟫ / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hq := inner_toEuclideanLin_nonneg_of_posSemidef (hR d).inv.posSemidef
        (y d - ((H d).toEuclideanLin θ + b d))
      linarith
    exact mul_le_of_le_one_right hκd hexp1
  have hv_norm : ‖y d - ((H d).toEuclideanLin θ + b d)‖ ≤
      (R₀ + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ + ‖b d‖) * (1 + ‖θ‖) := by
    have hy_d : ‖y d‖ ≤ R₀ := (norm_le_pi_norm y d).trans hy
    have h1 : ‖y d - ((H d).toEuclideanLin θ + b d)‖ ≤
        ‖y d‖ + ‖(H d).toEuclideanLin θ‖ + ‖b d‖ := by
      calc ‖y d - ((H d).toEuclideanLin θ + b d)‖
          ≤ ‖y d‖ + ‖(H d).toEuclideanLin θ + b d‖ := norm_sub_le _ _
        _ ≤ ‖y d‖ + (‖(H d).toEuclideanLin θ‖ + ‖b d‖) := by gcongr; exact norm_add_le _ _
        _ = ‖y d‖ + ‖(H d).toEuclideanLin θ‖ + ‖b d‖ := by ring
    have h2 : ‖(H d).toEuclideanLin θ‖ ≤
        ‖(H d).toEuclideanLin.toContinuousLinearMap‖ * ‖θ‖ :=
      (H d).toEuclideanLin.toContinuousLinearMap.le_opNorm θ
    have h4 : 0 ≤ ‖θ‖ := norm_nonneg θ
    nlinarith [norm_nonneg (b d), norm_nonneg (H d).toEuclideanLin.toContinuousLinearMap]
  have hproj : ‖ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : D ↦ EuclideanSpace ℝ ι_y) d‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm z d
  have hnorm_smul :
      ‖TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
          (R d) (y d) •
        innerSL ℝ (-((R d)⁻¹.toEuclideanLin.toContinuousLinearMap
          (y d - ((H d).toEuclideanLin θ + b d))))‖ =
      TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
          (R d) (y d) *
        ‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap
          (y d - ((H d).toEuclideanLin θ + b d))‖ := by
    rw [norm_smul, Real.norm_of_nonneg
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _),
      innerSL_apply_norm, norm_neg]
  have hop_comp :
      ‖(TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
          (R d) (y d) •
        innerSL ℝ (-((R d)⁻¹.toEuclideanLin.toContinuousLinearMap
          (y d - ((H d).toEuclideanLin θ + b d))))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ EuclideanSpace ℝ ι_y) d)‖ ≤
      TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
          (R d) (y d) *
        ‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap
          (y d - ((H d).toEuclideanLin θ + b d))‖ := by
    calc ‖(TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
            (R d) (y d) •
          innerSL ℝ (-((R d)⁻¹.toEuclideanLin.toContinuousLinearMap
            (y d - ((H d).toEuclideanLin θ + b d))))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ EuclideanSpace ℝ ι_y) d)‖
        ≤ ‖TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
              (R d) (y d) •
            innerSL ℝ (-((R d)⁻¹.toEuclideanLin.toContinuousLinearMap
              (y d - ((H d).toEuclideanLin θ + b d))))‖ *
            ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ EuclideanSpace ℝ ι_y) d‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
              (R d) (y d) •
            innerSL ℝ (-((R d)⁻¹.toEuclideanLin.toContinuousLinearMap
              (y d - ((H d).toEuclideanLin θ + b d))))‖ * 1 := by
          gcongr
      _ = _ := by rw [mul_one, hnorm_smul]
  have hop_lin :
      ‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap (y d - ((H d).toEuclideanLin θ + b d))‖ ≤
        ‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
          ((R₀ + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ + ‖b d‖) * (1 + ‖θ‖)) :=
    ((R d)⁻¹.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
  calc ‖(TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
          (R d) (y d) •
        innerSL ℝ (-((R d)⁻¹.toEuclideanLin.toContinuousLinearMap
          (y d - ((H d).toEuclideanLin θ + b d))))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ EuclideanSpace ℝ ι_y) d)‖
      ≤ TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
            (R d) (y d) *
          ‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap (y d - ((H d).toEuclideanLin θ + b d))‖ :=
        hop_comp
    _ ≤ ((2 * π) ^ (-(Fintype.card ι_y : ℝ) / 2) * (R d).det ^ (-(1 : ℝ) / 2)) *
          (‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            ((R₀ + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ + ‖b d‖) * (1 + ‖θ‖))) :=
        mul_le_mul hfac_bd hop_lin (norm_nonneg _) hκd
    _ = ((2 * π) ^ (-(Fintype.card ι_y : ℝ) / 2) * (R d).det ^ (-(1 : ℝ) / 2)) *
          (‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            (R₀ + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ + ‖b d‖) * (1 + ‖θ‖)) := by ring

private lemma norm_fderiv_lgLikelihoodReal_term_le [DecidableEq D]
    (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    (θ : EuclideanSpace ℝ ι) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {y : D → EuclideanSpace ℝ ι_y} (hy : ‖y‖ ≤ R₀) (d : D) :
    ‖(∏ d' ∈ Finset.univ.erase d,
        TauCeti.Probability.multivariateGaussianPDFReal ((H d').toEuclideanLin θ + b d')
          (R d') (y d')) •
      ((TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
        (R d) (y d) •
        innerSL ℝ (-((R d)⁻¹.toEuclideanLin.toContinuousLinearMap
          (y d - ((H d).toEuclideanLin θ + b d))))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ EuclideanSpace ℝ ι_y) d))‖ ≤
    lgConstFactor R * (‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
      (R₀ + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ + ‖b d‖)) * (1 + ‖θ‖) := by
  let κ_fn : D → ℝ := fun d' ↦
    (2 * π) ^ (-(Fintype.card ι_y : ℝ) / 2) * (R d').det ^ (-(1 : ℝ) / 2)
  have hprod_bd :
      |∏ d' ∈ Finset.univ.erase d,
        TauCeti.Probability.multivariateGaussianPDFReal ((H d').toEuclideanLin θ + b d')
          (R d') (y d')| ≤
      ∏ d' ∈ Finset.univ.erase d, κ_fn d' := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun d' _ ↦
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
    refine Finset.prod_le_prod₀ (fun d' _ ↦
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) fun d' _ ↦ ?_
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hdet' := (hR d').det_pos
    have hexp1 : Real.exp
        (-⟪y d' - ((H d').toEuclideanLin θ + b d'),
          (R d')⁻¹.toEuclideanLin (y d' - ((H d').toEuclideanLin θ + b d'))⟫ / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hq := inner_toEuclideanLin_nonneg_of_posSemidef (hR d').inv.posSemidef
        (y d' - ((H d').toEuclideanLin θ + b d'))
      linarith
    exact mul_le_of_le_one_right (by positivity) hexp1
  have hclm := norm_clm_lgLikelihoodReal_le H b hR θ hR₀ hy d
  rw [norm_smul, Real.norm_eq_abs]
  have hconst_prod : (∏ d' ∈ Finset.univ.erase d, κ_fn d') * κ_fn d = lgConstFactor R := by
    rw [lgConstFactor_def, ← Finset.prod_erase_mul Finset.univ κ_fn (Finset.mem_univ d)]
  have hprod_nn : 0 ≤ ∏ d' ∈ Finset.univ.erase d, κ_fn d' :=
    Finset.prod_nonneg fun d' _ ↦ by have hdet' := (hR d').det_pos; positivity
  calc |∏ d' ∈ Finset.univ.erase d,
          TauCeti.Probability.multivariateGaussianPDFReal ((H d').toEuclideanLin θ + b d')
            (R d') (y d')| *
        ‖(TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
          (R d) (y d) •
          innerSL ℝ (-((R d)⁻¹.toEuclideanLin.toContinuousLinearMap
            (y d - ((H d).toEuclideanLin θ + b d))))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ EuclideanSpace ℝ ι_y) d)‖
      ≤ (∏ d' ∈ Finset.univ.erase d, κ_fn d') *
          (κ_fn d * (‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            (R₀ + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ + ‖b d‖) * (1 + ‖θ‖))) :=
        mul_le_mul hprod_bd hclm (norm_nonneg _) hprod_nn
    _ = lgConstFactor R * (‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
          (R₀ + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ + ‖b d‖)) * (1 + ‖θ‖) := by
        rw [← mul_assoc, hconst_prod]; ring

private lemma norm_lgLikelihoodReal_sub_le_on_compact (H : D → Matrix ι_y ι ℝ)
    (b : D → EuclideanSpace ℝ ι_y) {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    {K : Set (D → EuclideanSpace ℝ ι_y)} (hK : IsCompact K) (hK_cvx : Convex ℝ K) :
    ∃ L > 0, ∀ (θ : EuclideanSpace ℝ ι) {y₁ y₂ : D → EuclideanSpace ℝ ι_y},
      y₁ ∈ K → y₂ ∈ K →
      |lgLikelihoodReal H b R θ y₁ - lgLikelihoodReal H b R θ y₂| ≤
        L * (1 + ‖θ‖) * ‖y₁ - y₂‖ := by
  classical
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : D → EuclideanSpace ℝ ι_y)
  have hR₀_bd : ∀ y ∈ K, ‖y‖ ≤ max R₀ 0 := fun y hy ↦ by
    have h1 : ‖y‖ ≤ R₀ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR₀ hy
    exact h1.trans (le_max_left R₀ 0)
  set S_K : ℝ := ∑ d : D, lgConstFactor R *
    (‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
      (max R₀ 0 + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ + ‖b d‖))
  have hS_K_nonneg : 0 ≤ S_K := by
    refine Finset.sum_nonneg fun d _ ↦ mul_nonneg (lgConstFactor_pos hR).le ?_
    positivity
  refine ⟨S_K + 1, by positivity, fun θ y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  have hderiv_bd : ∀ y ∈ K, ‖fderiv ℝ (lgLikelihoodReal H b R θ) y‖ ≤ (S_K + 1) * (1 + ‖θ‖) := by
    intro y hy
    have hd := @hasFDerivAt_lgLikelihoodReal_y D ι ι_y _ _ _ _ _ (Classical.decEq D) H b R hR θ y
    rw [hd.fderiv]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d : D,
          ‖(∏ d' ∈ Finset.univ.erase d,
              TauCeti.Probability.multivariateGaussianPDFReal ((H d').toEuclideanLin θ + b d')
                (R d') (y d')) •
            ((TauCeti.Probability.multivariateGaussianPDFReal ((H d).toEuclideanLin θ + b d)
              (R d) (y d) •
              innerSL ℝ (-((R d)⁻¹.toEuclideanLin.toContinuousLinearMap
                (y d - ((H d).toEuclideanLin θ + b d))))).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ EuclideanSpace ℝ ι_y) d))‖
        ≤ ∑ d : D, lgConstFactor R * (‖(R d)⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            (max R₀ 0 + ‖(H d).toEuclideanLin.toContinuousLinearMap‖ + ‖b d‖)) * (1 + ‖θ‖) :=
          Finset.sum_le_sum fun d _ ↦
            norm_fderiv_lgLikelihoodReal_term_le H b hR θ (le_max_right R₀ 0) (hR₀_bd y hy) d
      _ = S_K * (1 + ‖θ‖) := by rw [← Finset.sum_mul]
      _ ≤ (S_K + 1) * (1 + ‖θ‖) := by
          have hθ0 : 0 ≤ 1 + ‖θ‖ := by positivity
          nlinarith
  have hmv := hK_cvx.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ ↦ (@hasFDerivAt_lgLikelihoodReal_y D ι ι_y _ _ _ _ _ (Classical.decEq D)
      H b R hR θ y).hasFDerivWithinAt.congr_fderiv
      (@hasFDerivAt_lgLikelihoodReal_y D ι ι_y _ _ _ _ _ (Classical.decEq D)
        H b R hR θ y).fderiv.symm)
    hderiv_bd hy₂ hy₁
  simpa only [Real.norm_eq_abs, abs_sub_comm] using hmv

omit [DecidableEq ι] in
private lemma integrable_norm_of_sq {q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure q]
    (hq : Integrable (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖ ^ 2) q) :
    Integrable (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖) q :=
  ((integrable_const (1 : ℝ)).add hq).mono'
    continuous_norm.aestronglyMeasurable (ae_of_all _ fun θ ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      change ‖θ‖ ≤ 1 + ‖θ‖ ^ 2
      nlinarith [sq_nonneg (‖θ‖ - 1)])

private lemma lgMarginalDensity_lipschitz_on_ball
    {q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure q]
    (hq_int : Integrable (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖ ^ 2) q)
    {M : ℝ} (hM_bd : ∫ θ : EuclideanSpace ℝ ι, ‖θ‖ ^ 2 ∂q ≤ M)
    (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    {B : Set (D → EuclideanSpace ℝ ι_y)} {L : ℝ} (hL : 0 < L)
    (hLip_ell : ∀ (θ : EuclideanSpace ℝ ι) {y₁ y₂ : D → EuclideanSpace ℝ ι_y},
      y₁ ∈ B → y₂ ∈ B →
      |lgLikelihoodReal H b R θ y₁ - lgLikelihoodReal H b R θ y₂| ≤ L * (1 + ‖θ‖) * ‖y₁ - y₂‖) :
    ∀ y₁ ∈ B, ∀ y₂ ∈ B,
      |lgMarginalDensity H b R q y₁ - lgMarginalDensity H b R q y₂| ≤
        (L * (2 + M)) * ‖y₁ - y₂‖ := by
  intro y₁ hy₁ y₂ hy₂
  have hint_y : ∀ y, Integrable (fun θ ↦ lgLikelihoodReal H b R θ y) q :=
    integrable_lgLikelihoodReal H b hR q
  have hsub_int :
      lgMarginalDensity H b R q y₁ - lgMarginalDensity H b R q y₂ =
        ∫ θ, (lgLikelihoodReal H b R θ y₁ - lgLikelihoodReal H b R θ y₂) ∂q := by
    rw [lgMarginalDensity_def, lgMarginalDensity_def, integral_sub (hint_y y₁) (hint_y y₂)]
  rw [hsub_int]
  have h1 := integrable_norm_of_sq hq_int
  have hM_first : ∫ θ : EuclideanSpace ℝ ι, ‖θ‖ ∂q ≤ 1 + M := by
    calc ∫ θ, ‖θ‖ ∂q ≤ ∫ θ, (1 + ‖θ‖ ^ 2) ∂q :=
          integral_mono h1 ((integrable_const (1 : ℝ)).add hq_int) fun θ ↦ by
            change ‖θ‖ ≤ 1 + ‖θ‖ ^ 2
            nlinarith [sq_nonneg (‖θ‖ - 1)]
      _ = 1 + ∫ θ, ‖θ‖ ^ 2 ∂q := by
          rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun θ ↦ ‖θ‖ ^ 2)
            (integrable_const _) hq_int, integral_const, probReal_univ, one_smul]
      _ ≤ 1 + M := by linarith
  have heq_f : (fun θ : EuclideanSpace ℝ ι ↦ L * (1 + ‖θ‖) * ‖y₁ - y₂‖) =
      fun θ ↦ (L * ‖y₁ - y₂‖) * (1 + ‖θ‖) := funext fun _ ↦ by ring
  have hdom : Integrable (fun θ : EuclideanSpace ℝ ι ↦ (L * ‖y₁ - y₂‖) * ((1 : ℝ) + ‖θ‖)) q :=
    ((integrable_const (1 : ℝ)).add h1).const_mul (L * ‖y₁ - y₂‖)
  have hint_1 : ∫ θ : EuclideanSpace ℝ ι, (1 + ‖θ‖) ∂q =
      1 + ∫ θ : EuclideanSpace ℝ ι, ‖θ‖ ∂q := by
    rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun θ ↦ ‖θ‖)
      (integrable_const _) h1, integral_const, probReal_univ, one_smul]
  calc |∫ θ, (lgLikelihoodReal H b R θ y₁ - lgLikelihoodReal H b R θ y₂) ∂q|
      ≤ ∫ θ, |lgLikelihoodReal H b R θ y₁ - lgLikelihoodReal H b R θ y₂| ∂q :=
        abs_integral_le_integral_abs
    _ ≤ ∫ θ, L * (1 + ‖θ‖) * ‖y₁ - y₂‖ ∂q := by
        refine integral_mono (hint_y y₁ |>.sub (hint_y y₂)).abs (hdom.congr (.of_forall fun θ ↦ by
          ring)) fun θ ↦ hLip_ell θ hy₁ hy₂
    _ = L * ‖y₁ - y₂‖ * ∫ θ, (1 + ‖θ‖) ∂q := by
        rw [heq_f, integral_const_mul]
    _ ≤ L * ‖y₁ - y₂‖ * (2 + M) := by
        have hnn : 0 ≤ L * ‖y₁ - y₂‖ := mul_nonneg hL.le (norm_nonneg _)
        nlinarith [hM_first, hint_1]
    _ = (L * (2 + M)) * ‖y₁ - y₂‖ := by ring

private lemma tendstoLocallyUniformly_lgMarginalDensity_aux
    {q : ℕ → Measure (EuclideanSpace ℝ ι)} {q₀ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure q₀]
    (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef)
    {K B : Set (D → EuclideanSpace ℝ ι_y)} (hK : IsCompact K) (hB_cpct : IsCompact B)
    (hKB : K ⊆ B)
    {C_lip : ℝ} (hC_lip : 0 < C_lip)
    (hm_equi : ∀ k, ∀ y₁ ∈ B, ∀ y₂ ∈ B,
      |lgMarginalDensity H b R (q k) y₁ - lgMarginalDensity H b R (q k) y₂| ≤
        C_lip * ‖y₁ - y₂‖)
    (hm_pt : ∀ y, Tendsto (fun k ↦ lgMarginalDensity H b R (q k) y) atTop
      (𝓝 (lgMarginalDensity H b R q₀ y))) :
    TendstoUniformlyOn (fun k y ↦ lgMarginalDensity H b R (q k) y)
      (lgMarginalDensity H b R q₀) atTop K := by
  have hm₀_cont : Continuous (lgMarginalDensity H b R q₀) :=
    continuous_lgMarginalDensity H b hR q₀
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1
    (hB_cpct.uniformContinuousOn_of_continuous hm₀_cont.continuousOn) (ε / 3) (by linarith)
  set r : ℝ := min (δ / 2) (ε / (3 * C_lip))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hcover : K ⊆ ⋃ y ∈ K, Metric.ball y r := fun y hy ↦
    Set.mem_iUnion₂.2 ⟨y, hy, Metric.mem_ball_self hr⟩
  obtain ⟨F, hFK, hF_fin, hF_cover⟩ := hK.elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball) hcover
  classical
  have hF_pt : ∀ᶠ k in atTop, ∀ y ∈ hF_fin.toFinset,
      |lgMarginalDensity H b R q₀ y - lgMarginalDensity H b R (q k) y| < ε / 3 := by
    refine (Filter.eventually_all_finset hF_fin.toFinset).2 fun y _ ↦ ?_
    exact (Metric.tendsto_nhds.1 (hm_pt y)) (ε / 3) (by linarith) |>.mono fun k hk ↦ by
      simpa only [Real.dist_eq, abs_sub_comm] using hk
  refine hF_pt.mono fun k hk y hy ↦ ?_
  obtain ⟨y₀, hy₀F, hy_ball⟩ := Set.mem_iUnion₂.1 (hF_cover hy)
  have hy₀K : y₀ ∈ K := hFK hy₀F
  have hy_B : y ∈ B := hKB hy
  have hy₀_B : y₀ ∈ B := hKB hy₀K
  have hdist_r : ‖y - y₀‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hy_ball
  have hdist_δ : dist y y₀ < δ := by
    rw [dist_eq_norm]
    exact hdist_r.trans_le ((min_le_left _ _).trans (by linarith))
  have h1 : |lgMarginalDensity H b R q₀ y - lgMarginalDensity H b R q₀ y₀| < ε / 3 := by
    simpa only [Real.dist_eq] using hδ_unif y hy_B y₀ hy₀_B hdist_δ
  have h2 : |lgMarginalDensity H b R q₀ y₀ - lgMarginalDensity H b R (q k) y₀| < ε / 3 :=
    hk y₀ (hF_fin.mem_toFinset.2 hy₀F)
  have h3 : |lgMarginalDensity H b R (q k) y₀ - lgMarginalDensity H b R (q k) y| < ε / 3 := by
    calc |lgMarginalDensity H b R (q k) y₀ - lgMarginalDensity H b R (q k) y|
        = |lgMarginalDensity H b R (q k) y - lgMarginalDensity H b R (q k) y₀| := abs_sub_comm _ _
      _ ≤ C_lip * ‖y - y₀‖ := hm_equi k y hy_B y₀ hy₀_B
      _ < C_lip * r := mul_lt_mul_of_pos_left hdist_r hC_lip
      _ ≤ C_lip * (ε / (3 * C_lip)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_lip.le
      _ = ε / 3 := by
          rw [mul_div_assoc', show 3 * C_lip = C_lip * 3 by ring,
            mul_div_mul_left _ _ hC_lip.ne']
  rw [Real.dist_eq]
  have htri1 :
      |lgMarginalDensity H b R q₀ y - lgMarginalDensity H b R (q k) y| ≤
        |lgMarginalDensity H b R q₀ y - lgMarginalDensity H b R q₀ y₀| +
          |lgMarginalDensity H b R q₀ y₀ - lgMarginalDensity H b R (q k) y| := by
    simpa only [sub_add_sub_cancel] using abs_add_le
      (lgMarginalDensity H b R q₀ y - lgMarginalDensity H b R q₀ y₀)
      (lgMarginalDensity H b R q₀ y₀ - lgMarginalDensity H b R (q k) y)
  have htri2 :
      |lgMarginalDensity H b R q₀ y₀ - lgMarginalDensity H b R (q k) y| ≤
        |lgMarginalDensity H b R q₀ y₀ - lgMarginalDensity H b R (q k) y₀| +
          |lgMarginalDensity H b R (q k) y₀ - lgMarginalDensity H b R (q k) y| := by
    simpa only [sub_add_sub_cancel] using abs_add_le
      (lgMarginalDensity H b R q₀ y₀ - lgMarginalDensity H b R (q k) y₀)
      (lgMarginalDensity H b R (q k) y₀ - lgMarginalDensity H b R (q k) y)
  linarith

private lemma continuous_lgLikelihoodReal_theta_local
    (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y) (R : D → Matrix ι_y ι_y ℝ)
    (y : D → EuclideanSpace ℝ ι_y) :
    Continuous (fun θ : EuclideanSpace ℝ ι ↦ lgLikelihoodReal H b R θ y) := by
  simp_rw [lgLikelihoodReal_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  refine continuous_finsetProd Finset.univ fun d _ ↦ ?_
  refine continuous_const.mul (Real.continuous_exp.comp ?_)
  refine (Continuous.inner ?_ ?_).neg.div_const 2
  · exact continuous_const.sub
      ((H d).toEuclideanLin.continuous_of_finiteDimensional.add continuous_const)
  · exact (R d)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_const.sub
        ((H d).toEuclideanLin.continuous_of_finiteDimensional.add continuous_const))

private lemma tendstoLocallyUniformly_lgMarginalDensity
    {q : ℕ → Measure (EuclideanSpace ℝ ι)} {q₀ : Measure (EuclideanSpace ℝ ι)}
    (hq : ∀ k, IsProbabilityMeasure (q k)) [IsProbabilityMeasure q₀]
    (hq_int : ∀ k, Integrable (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖ ^ 2) (q k))
    (h_mom : ∃ M : ℝ, 0 < M ∧ ∀ k, ∫ θ : EuclideanSpace ℝ ι, ‖θ‖ ^ 2 ∂(q k) ≤ M)
    (hconv : ∀ (f : EuclideanSpace ℝ ι → ℝ), Continuous f →
      (∃ C : ℝ, ∀ θ, |f θ| ≤ C * (1 + ‖θ‖ ^ 2)) →
      Tendsto (fun k ↦ ∫ θ, f θ ∂(q k)) atTop (𝓝 (∫ θ, f θ ∂q₀)))
    (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef) :
    TendstoLocallyUniformly (fun k y ↦ lgMarginalDensity H b R (q k) y)
      (lgMarginalDensity H b R q₀) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : D → EuclideanSpace ℝ ι_y)
  let B : Set (D → EuclideanSpace ℝ ι_y) := Metric.closedBall 0 (max R₀ 0)
  have hB_cvx : Convex ℝ B := convex_closedBall _ _
  have hB_cpct : IsCompact B := isCompact_closedBall _ _
  have hKB : K ⊆ B := fun y hy ↦ by
    have h1 : dist y 0 ≤ R₀ := hR₀ hy
    exact Metric.mem_closedBall.2 (h1.trans (le_max_left R₀ 0))
  obtain ⟨L, hL, hLip_ell⟩ := norm_lgLikelihoodReal_sub_le_on_compact H b hR hB_cpct hB_cvx
  obtain ⟨M, hM, hM_bd⟩ := h_mom
  set C_lip : ℝ := L * (2 + M)
  have hC_lip : 0 < C_lip := mul_pos hL (by linarith)
  have hm_equi : ∀ k, ∀ y₁ ∈ B, ∀ y₂ ∈ B,
      |lgMarginalDensity H b R (q k) y₁ - lgMarginalDensity H b R (q k) y₂| ≤
        C_lip * ‖y₁ - y₂‖ := fun k ↦ by
    have _ : IsProbabilityMeasure (q k) := hq k
    exact lgMarginalDensity_lipschitz_on_ball (hq_int k) (hM_bd k) H b hR hL hLip_ell
  have hm_pt : ∀ y, Tendsto (fun k ↦ lgMarginalDensity H b R (q k) y) atTop
      (𝓝 (lgMarginalDensity H b R q₀ y)) := fun y ↦ by
    simp_rw [lgMarginalDensity_def]
    exact hconv (fun θ ↦ lgLikelihoodReal H b R θ y)
      (continuous_lgLikelihoodReal_theta_local H b R y)
      ⟨lgConstFactor R, fun θ ↦ by
        rw [abs_of_nonneg (lgLikelihoodReal_pos hR H b θ y).le]
        exact (lgLikelihoodReal_le_const hR H b θ y).trans
          (le_mul_of_one_le_right (lgConstFactor_pos hR).le (by linarith [sq_nonneg ‖θ‖]))⟩
  exact tendstoLocallyUniformly_lgMarginalDensity_aux H b hR hK hB_cpct hKB hC_lip
    hm_equi hm_pt

private lemma tendstoLocallyUniformly_log_lgMarginalDensity
    {q : ℕ → Measure (EuclideanSpace ℝ ι)} {q₀ : Measure (EuclideanSpace ℝ ι)}
    (hq : ∀ k, IsProbabilityMeasure (q k)) [IsProbabilityMeasure q₀]
    (hq_int : ∀ k, Integrable (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖ ^ 2) (q k))
    (hq₀_int : Integrable (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖ ^ 2) q₀)
    (h_mom : ∃ M : ℝ, 0 < M ∧ ∀ k, ∫ θ : EuclideanSpace ℝ ι, ‖θ‖ ^ 2 ∂(q k) ≤ M)
    (hconv : ∀ (f : EuclideanSpace ℝ ι → ℝ), Continuous f →
      (∃ C : ℝ, ∀ θ, |f θ| ≤ C * (1 + ‖θ‖ ^ 2)) →
      Tendsto (fun k ↦ ∫ θ, f θ ∂(q k)) atTop (𝓝 (∫ θ, f θ ∂q₀)))
    (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef) :
    TendstoLocallyUniformly (fun k y ↦ Real.log (lgMarginalDensity H b R (q k) y))
      (fun y ↦ Real.log (lgMarginalDensity H b R q₀ y)) atTop := by
  have hm_unif := tendstoLocallyUniformly_lgMarginalDensity hq hq_int h_mom hconv H b hR
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hm_unif ⊢
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hK_ne : K.Nonempty
  · obtain ⟨y_min, hy_minK, hy_min⟩ := hK.exists_isMinOn hK_ne
      (continuous_lgMarginalDensity H b hR q₀).continuousOn
    set δ : ℝ := lgMarginalDensity H b R q₀ y_min
    have hδ : 0 < δ := (lgMarginalDensity_pos_and_le H b hR q₀ hq₀_int y_min).1
    have hδ_le : ∀ y ∈ K, δ ≤ lgMarginalDensity H b R q₀ y := fun y hy ↦
      show lgMarginalDensity H b R q₀ y_min ≤ lgMarginalDensity H b R q₀ y from hy_min hy
    have hlog_lip : ∀ u v : ℝ, δ / 2 ≤ u → δ / 2 ≤ v →
        |Real.log u - Real.log v| ≤ (2 / δ) * |u - v| := by
      intro u v hu hv
      wlog huv : u ≤ v generalizing u v
      · simpa only [abs_sub_comm] using this v u hv hu (le_of_not_ge huv)
      have hu0 : 0 < u := lt_of_lt_of_le (by linarith) hu
      have hv0 : 0 < v := lt_of_lt_of_le (by linarith) hv
      rw [abs_of_nonpos (sub_nonpos.2 (Real.log_le_log hu0 huv)),
        abs_of_nonpos (sub_nonpos.2 huv), neg_sub, neg_sub, ← Real.log_div hv0.ne' hu0.ne']
      have h1 : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
      have h2 : v / u - 1 = (v - u) / u := by field_simp [hu0.ne']
      rw [h2] at h1
      have h3 : (v - u) / u ≤ (2 / δ) * (v - u) := by
        rw [div_eq_mul_inv, mul_comm (2 / δ)]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 huv)
        have hinv : u⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ (by linarith) hu
        calc u⁻¹ ≤ (δ / 2)⁻¹ := hinv
          _ = 2 / δ := by field_simp [hδ.ne']
      exact h1.trans h3
    have hmK_unif := Metric.tendstoUniformlyOn_iff.1 (hm_unif K hK) (min (δ / 2) (ε * δ / 2))
      (lt_min (by positivity) (by positivity))
    refine hmK_unif.mono fun k hk y hy ↦ ?_
    have hdist_m := hk y hy
    rw [Real.dist_eq] at hdist_m
    have hm_low : δ / 2 ≤ lgMarginalDensity H b R (q k) y := by
      have h1 : |lgMarginalDensity H b R q₀ y - lgMarginalDensity H b R (q k) y| < δ / 2 :=
        hdist_m.trans_le (min_le_left _ _)
      have h2 : δ ≤ lgMarginalDensity H b R q₀ y := hδ_le y hy
      linarith [(abs_sub_lt_iff.1 h1).1]
    have hm₀_low : δ / 2 ≤ lgMarginalDensity H b R q₀ y := by
      linarith [hδ_le y hy]
    rw [Real.dist_eq]
    calc |Real.log (lgMarginalDensity H b R q₀ y) - Real.log (lgMarginalDensity H b R (q k) y)|
        ≤ (2 / δ) * |lgMarginalDensity H b R q₀ y - lgMarginalDensity H b R (q k) y| :=
          hlog_lip _ _ hm₀_low hm_low
      _ < (2 / δ) * (min (δ / 2) (ε * δ / 2)) := mul_lt_mul_of_pos_left hdist_m (by positivity)
      _ ≤ (2 / δ) * (ε * δ / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε := by field_simp [hδ.ne']
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    subst hK_ne
    exact Eventually.of_forall fun _ _ h ↦ False.elim h

/-- **Locally uniform convergence and uniform quadratic growth of expected negative log-predictive
marginals**: under `p_k → p₀` in `W₂`, `F.PosSemidef`, and positive-definite sensor noise
covariances `R_d`, the functions `g_k(θ) = -E_{Y ~ ℓ(·|θ)}[log m_k(Y)]` converge locally
uniformly to `g(θ)` and satisfy `|g_k(θ)| ≤ C (1 + ‖θ‖²)` uniformly in `k` and `θ`. -/
theorem tendstoLocallyUniformly_lgExpectedNegLogMarginal
    {p : ℕ → Measure (EuclideanSpace ℝ ι)} {p₀ : Measure (EuclideanSpace ℝ ι)}
    (hp : ∀ k, IsProbabilityMeasure (p k)) [IsProbabilityMeasure p₀]
    (h₀ : TauCeti.HasFiniteMoment 2 p₀)
    (hW : Tendsto (fun k ↦ TauCeti.wassersteinEDist 2 (p k) p₀) atTop (𝓝 0))
    {F : Matrix ι ι ℝ} (hF : F.PosSemidef)
    (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef) :
    TendstoLocallyUniformly
      (fun k ↦ lgExpectedNegLogMarginal H b R
        (tiltedMeasure (p k) (∫ x, x ∂(p k)) F))
      (lgExpectedNegLogMarginal H b R (tiltedMeasure p₀ (∫ x, x ∂p₀) F)) atTop ∧
    ∃ C > 0, ∀ k θ,
      |lgExpectedNegLogMarginal H b R
        (tiltedMeasure (p k) (∫ x, x ∂(p k)) F) θ| ≤ C * (1 + ‖θ‖ ^ 2) := by
  classical
  have hfin : ∀ᶠ k in atTop, TauCeti.wassersteinEDist 2 (p k) p₀ < ∞ :=
    hW.eventually (gt_mem_nhds (by simp))
  have hmom_k : ∀ᶠ k in atTop, TauCeti.HasFiniteMoment 2 (p k) := by
    refine hfin.mono fun k hk ↦ ?_
    have _ : IsProbabilityMeasure (p k) := hp k
    rw [TauCeti.wassersteinEDist_comm measurable_edist] at hk
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist h₀).2 hk.ne
  let q : ℕ → Measure (EuclideanSpace ℝ ι) :=
    fun k ↦ tiltedMeasure (p k) (∫ x, x ∂(p k)) F
  let q₀ : Measure (EuclideanSpace ℝ ι) := tiltedMeasure p₀ (∫ x, x ∂p₀) F
  have hq_prob : ∀ k, IsProbabilityMeasure (q k) := fun k ↦ by
    have _ : IsProbabilityMeasure (p k) := hp k
    exact isProbabilityMeasure_tiltedMeasure (p k) _ hF
  have _ : IsProbabilityMeasure q₀ := isProbabilityMeasure_tiltedMeasure p₀ _ hF
  have hq₀_int : Integrable (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖ ^ 2) q₀ := by
    have hm2 : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 q₀ :=
      (hasFiniteMoment_tiltedMeasure p₀ h₀ (∫ x, x ∂p₀) hF).memLp_id
    exact hm2.norm.integrable_sq
  obtain ⟨M, hM, hM_bd⟩ := exists_integral_norm_sq_tiltedMeasure_le hp h₀ hW hF
  let M' : ℝ := max M (∫ θ : EuclideanSpace ℝ ι, ‖θ‖ ^ 2 ∂q₀)
  have hM' : 0 ≤ M' := le_trans hM.le (le_max_left _ _)
  obtain ⟨C₁, hC₁, hlog_bd⟩ := exists_abs_log_lgMarginalDensity_le H b hR hM'
  have hconv_q : ∀ (f : EuclideanSpace ℝ ι → ℝ), Continuous f →
      (∃ C : ℝ, ∀ θ, |f θ| ≤ C * (1 + ‖θ‖ ^ 2)) →
      Tendsto (fun k ↦ ∫ θ, f θ ∂(q k)) atTop (𝓝 (∫ θ, f θ ∂q₀)) := by
    intro f hf ⟨Cf, hCf⟩
    have hconst : TendstoLocallyUniformly (fun (_ : ℕ) θ ↦ f θ) f atTop := fun u hu x ↦
      ⟨Set.univ, Filter.univ_mem, Eventually.of_forall fun _ y _ ↦ mem_uniformity_of_eq hu rfl⟩
    exact tendsto_integral_tiltedMeasure_of_tendsto_wassersteinEDist hp h₀ hW hF
      (fun _ ↦ hf) hconst (fun _ ↦ hCf)
  have hlog_0_bd : ∀ y : D → EuclideanSpace ℝ ι_y,
      |Real.log (lgMarginalDensity H b R q₀ y)| ≤ C₁ * (1 + ‖y‖ ^ 2) :=
    hlog_bd q₀ hq₀_int (le_max_right _ _)
  obtain ⟨C_g, hC_g, hg_bd_gen⟩ := exists_abs_lgExpectedNegLogMarginal_le H b hR hM'
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hmom_k
  have hq_int_tail : ∀ k ≥ K₀, Integrable (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖ ^ 2) (q k) :=
    fun k hk ↦ by
      have _ : IsProbabilityMeasure (p k) := hp k
      have hm2 : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 (q k) :=
        (hasFiniteMoment_tiltedMeasure (p k) (hK₀ k hk) (∫ x, x ∂(p k)) hF).memLp_id
      exact hm2.norm.integrable_sq
  let q_tail : ℕ → Measure (EuclideanSpace ℝ ι) := fun n ↦ q (n + K₀)
  have hq_tail_prob : ∀ n, IsProbabilityMeasure (q_tail n) := fun n ↦ hq_prob (n + K₀)
  have hq_tail_int : ∀ n, Integrable (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖ ^ 2) (q_tail n) :=
    fun n ↦ hq_int_tail (n + K₀) (Nat.le_add_left K₀ n)
  have hM_tail : ∃ M_t : ℝ, 0 < M_t ∧ ∀ n, ∫ θ : EuclideanSpace ℝ ι, ‖θ‖ ^ 2 ∂(q_tail n) ≤ M_t :=
    ⟨M, hM, fun n ↦ hM_bd (n + K₀)⟩
  have hconv_tail : ∀ (f : EuclideanSpace ℝ ι → ℝ), Continuous f →
      (∃ C : ℝ, ∀ θ, |f θ| ≤ C * (1 + ‖θ‖ ^ 2)) →
      Tendsto (fun n ↦ ∫ θ, f θ ∂(q_tail n)) atTop (𝓝 (∫ θ, f θ ∂q₀)) := by
    intro f hf hbd
    exact (hconv_q f hf hbd).comp (tendsto_add_atTop_nat K₀)
  have hlog_unif_tail :
      TendstoLocallyUniformly (fun n y ↦ Real.log (lgMarginalDensity H b R (q_tail n) y))
        (fun y ↦ Real.log (lgMarginalDensity H b R q₀ y)) atTop :=
    tendstoLocallyUniformly_log_lgMarginalDensity hq_tail_prob hq_tail_int hq₀_int
      hM_tail hconv_tail H b hR
  have hg_unif : TendstoLocallyUniformly
      (fun k θ ↦ lgExpectedNegLogMarginal H b R (q k) θ)
      (lgExpectedNegLogMarginal H b R q₀) atTop := by
    let μ₀ := Measure.pi fun d : D ↦ multivariateGaussian (0 : EuclideanSpace ℝ ι_y) (R d)
    have hμ₀_int : Integrable (fun z : D → EuclideanSpace ℝ ι_y ↦ ‖z‖ ^ 2) μ₀ :=
      integrable_norm_sq_lgObsMeasure_zero R
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨Rθ, hRθ⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ ι)
    have hθ_bd : ∀ θ ∈ K, ‖θ‖ ≤ max Rθ 0 := fun θ hθ ↦ by
      have h1 : ‖θ‖ ≤ Rθ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hRθ hθ
      exact h1.trans (le_max_left Rθ 0)
    let Hmax : ℝ := ∑ d : D, ‖(H d).toEuclideanLin.toContinuousLinearMap‖
    let bmax : ℝ := ∑ d : D, ‖b d‖
    let M_K : ℝ := Hmax * max Rθ 0 + bmax
    have hM_K : 0 ≤ M_K := by positivity
    have hdom_int : Integrable (fun z : D → EuclideanSpace ℝ ι_y ↦
        2 * C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2)) μ₀ := by
      have heq : (fun z : D → EuclideanSpace ℝ ι_y ↦ 2 * C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2)) =
          fun z ↦ (2 * C₁) * ((1 + 2 * M_K ^ 2) + 2 * ‖z‖ ^ 2) := funext fun z ↦ by ring
      rw [heq]
      exact ((integrable_const (1 + 2 * M_K ^ 2)).add (hμ₀_int.const_mul 2)).const_mul (2 * C₁)
    have hdom_tail :
        Tendsto (fun n : ℕ ↦
          ∫ z in {z : D → EuclideanSpace ℝ ι_y | (n : ℝ) ≤ ‖z‖},
            2 * C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2) ∂μ₀) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ ↦
          ∫ z, ({z : D → EuclideanSpace ℝ ι_y | (n : ℝ) ≤ ‖z‖}.indicator
            (fun z ↦ 2 * C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2)) z) ∂μ₀)
          atTop (𝓝 (∫ _ : D → EuclideanSpace ℝ ι_y, (0 : ℝ) ∂μ₀)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun z ↦ 2 * C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2))
          (fun n ↦ hdom_int.aestronglyMeasurable.indicator
            (measurableSet_le measurable_const continuous_norm.measurable))
          hdom_int
          (fun n ↦ ae_of_all _ fun z ↦ ?_)
          (ae_of_all _ fun z ↦ ?_)
        · rw [Real.norm_eq_abs, Set.indicator_apply]
          split_ifs
          · rw [abs_of_nonneg (by positivity)]
          · rw [abs_zero]; positivity
        · obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hnot : ¬((n : ℝ) ≤ ‖z‖) := by
            have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          simp [Set.indicator_of_notMem, hnot]
      simpa only [integral_zero, integral_indicator (measurableSet_le measurable_const
        continuous_norm.measurable)] using hsub
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hdom_tail) (ε / 4) (by linarith))
    have htail_val : ∫ z in {z : D → EuclideanSpace ℝ ι_y | (N₀ : ℝ) ≤ ‖z‖},
        2 * C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2) ∂μ₀ < ε / 4 := by
      have h1 := hN₀ N₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
        (measurableSet_le measurable_const continuous_norm.measurable)
        fun z _ ↦ by positivity)] at h1
      exact h1
    set R_y : ℝ := (N₀ : ℝ) + M_K + 1
    have hR_y : 0 < R_y := by positivity
    let K_y : Set (D → EuclideanSpace ℝ ι_y) := Metric.closedBall 0 R_y
    have hK_y : IsCompact K_y := isCompact_closedBall _ _
    have hlog_unif_Ky := Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformly_iff_forall_isCompact.1 hlog_unif_tail) K_y hK_y)
      (ε / 4) (by linarith)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hlog_unif_Ky
    rw [Filter.eventually_atTop]
    refine ⟨K₀ + N₁, fun k hk θ hθ ↦ ?_⟩
    set n := k - K₀
    have hk_eq : k = n + K₀ := (Nat.sub_add_cancel ((Nat.le_add_right K₀ N₁).trans hk)).symm
    have hn_ge : N₁ ≤ n := Nat.le_sub_of_add_le (by omega)
    have hq_n : q k = q_tail n := by rw [hk_eq]
    have hlog_Ky_n : ∀ y ∈ K_y,
        |Real.log (lgMarginalDensity H b R q₀ y) -
          Real.log (lgMarginalDensity H b R (q_tail n) y)| < ε / 4 := fun y hy ↦ by
      simpa only [Real.dist_eq] using hN₁ n hn_ge y hy
    have hshift_meas : Measurable (fun z : D → EuclideanSpace ℝ ι_y ↦
        fun d ↦ (H d).toEuclideanLin θ + b d + z d) := by
      rw [measurable_pi_iff]
      intro d
      exact measurable_const.add (measurable_pi_apply d)
    have hshift_norm : ∀ z : D → EuclideanSpace ℝ ι_y,
        ‖fun d ↦ (H d).toEuclideanLin θ + b d + z d‖ ≤ M_K + ‖z‖ := fun z ↦ by
      have hshift_d : ∀ d : D, ‖(H d).toEuclideanLin θ + b d‖ ≤ M_K := fun d ↦ by
        calc ‖(H d).toEuclideanLin θ + b d‖
            ≤ ‖(H d).toEuclideanLin θ‖ + ‖b d‖ := norm_add_le _ _
          _ ≤ ‖(H d).toEuclideanLin.toContinuousLinearMap‖ * ‖θ‖ + ‖b d‖ := by
              gcongr; exact (H d).toEuclideanLin.toContinuousLinearMap.le_opNorm θ
          _ ≤ Hmax * max Rθ 0 + bmax := by
              gcongr
              · exact Finset.single_le_sum (fun (j : D) _ ↦
                  norm_nonneg ((H j).toEuclideanLin.toContinuousLinearMap)) (Finset.mem_univ d)
              · exact hθ_bd θ hθ
              · exact Finset.single_le_sum (fun (j : D) _ ↦ norm_nonneg (b j)) (Finset.mem_univ d)
      have hpi : ‖fun d : D ↦ (H d).toEuclideanLin θ + b d‖ ≤ M_K := by
        rw [pi_norm_le_iff_of_nonneg hM_K]
        exact hshift_d
      exact (norm_add_le (fun d ↦ (H d).toEuclideanLin θ + b d) z).trans (by linarith)
    have hint_log_n : Integrable (fun z : D → EuclideanSpace ℝ ι_y ↦
        Real.log (lgMarginalDensity H b R (q_tail n)
          (fun d ↦ (H d).toEuclideanLin θ + b d + z d))) μ₀ := by
      refine hdom_int.mono' ?_ (ae_of_all _ fun z ↦ ?_)
      · exact ((continuous_lgMarginalDensity H b hR (q_tail n)).log fun y ↦
          (lgMarginalDensity_pos_and_le H b hR (q_tail n) (hq_tail_int n) y).1.ne').comp
          (continuous_pi fun d ↦ continuous_const.add (continuous_apply d)) |>.aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        have hbd1 := hlog_bd (q_tail n) (hq_tail_int n) ((hM_bd (n + K₀)).trans (le_max_left _ _))
          (fun d ↦ (H d).toEuclideanLin θ + b d + z d)
        have hsq : ‖fun d ↦ (H d).toEuclideanLin θ + b d + z d‖ ^ 2 ≤
            2 * M_K ^ 2 + 2 * ‖z‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hshift_norm z) 2
          nlinarith [sq_nonneg (M_K - ‖z‖)]
        have h1 : C₁ * (1 + ‖fun d ↦ (H d).toEuclideanLin θ + b d + z d‖ ^ 2) ≤
            2 * C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2) := by
          have hle1 : C₁ * (1 + ‖fun d ↦ (H d).toEuclideanLin θ + b d + z d‖ ^ 2) ≤
              C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hC₁.le
          have hnn : 0 ≤ C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2) := by positivity
          linarith
        exact hbd1.trans h1
    have hint_log_0 : Integrable (fun z : D → EuclideanSpace ℝ ι_y ↦
        Real.log (lgMarginalDensity H b R q₀
          (fun d ↦ (H d).toEuclideanLin θ + b d + z d))) μ₀ := by
      refine hdom_int.mono' ?_ (ae_of_all _ fun z ↦ ?_)
      · exact ((continuous_lgMarginalDensity H b hR q₀).log fun y ↦
          (lgMarginalDensity_pos_and_le H b hR q₀ hq₀_int y).1.ne').comp
          (continuous_pi fun d ↦ continuous_const.add (continuous_apply d)) |>.aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        have hbd0 := hlog_0_bd (fun d ↦ (H d).toEuclideanLin θ + b d + z d)
        have hsq : ‖fun d ↦ (H d).toEuclideanLin θ + b d + z d‖ ^ 2 ≤
            2 * M_K ^ 2 + 2 * ‖z‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hshift_norm z) 2
          nlinarith [sq_nonneg (M_K - ‖z‖)]
        have h1 : C₁ * (1 + ‖fun d ↦ (H d).toEuclideanLin θ + b d + z d‖ ^ 2) ≤
            2 * C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2) := by
          have hle1 : C₁ * (1 + ‖fun d ↦ (H d).toEuclideanLin θ + b d + z d‖ ^ 2) ≤
              C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hC₁.le
          have hnn : 0 ≤ C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2) := by positivity
          linarith
        exact hbd0.trans h1
    have hg_eq_diff :
        lgExpectedNegLogMarginal H b R q₀ θ - lgExpectedNegLogMarginal H b R (q k) θ =
          ∫ z, (Real.log (lgMarginalDensity H b R (q_tail n)
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d)) -
            Real.log (lgMarginalDensity H b R q₀
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d))) ∂μ₀ := by
      rw [lgExpectedNegLogMarginal_def, lgExpectedNegLogMarginal_def, hq_n,
        lgObsMeasure_eq_map_add H b R (fun d ↦ (hR d).posSemidef) θ,
        integral_map (f := fun y ↦ Real.log (lgMarginalDensity H b R q₀ y))
          hshift_meas.aemeasurable (((continuous_lgMarginalDensity H b hR q₀).log fun y ↦
            (lgMarginalDensity_pos_and_le H b hR q₀ hq₀_int y).1.ne').aestronglyMeasurable),
        integral_map (f := fun y ↦ Real.log (lgMarginalDensity H b R (q_tail n) y))
          hshift_meas.aemeasurable (((continuous_lgMarginalDensity H b hR (q_tail n)).log
            fun y ↦ (lgMarginalDensity_pos_and_le H b hR (q_tail n)
              (hq_tail_int n) y).1.ne').aestronglyMeasurable),
        integral_sub hint_log_n hint_log_0]
      ring
    rw [Real.dist_eq, hg_eq_diff]
    let S_bd : Set (D → EuclideanSpace ℝ ι_y) := {z | ‖z‖ < (N₀ : ℝ)}
    have hS_meas : MeasurableSet S_bd :=
      measurableSet_lt continuous_norm.measurable measurable_const
    have hSc_eq : S_bdᶜ = {z : D → EuclideanSpace ℝ ι_y | (N₀ : ℝ) ≤ ‖z‖} := by
      ext z; simp [S_bd]
    have hdiff_int : Integrable (fun z : D → EuclideanSpace ℝ ι_y ↦
        Real.log (lgMarginalDensity H b R (q_tail n)
          (fun d ↦ (H d).toEuclideanLin θ + b d + z d)) -
        Real.log (lgMarginalDensity H b R q₀
          (fun d ↦ (H d).toEuclideanLin θ + b d + z d))) μ₀ :=
      hint_log_n.sub hint_log_0
    have hsplit_int :
        ∫ z, (Real.log (lgMarginalDensity H b R (q_tail n)
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d)) -
            Real.log (lgMarginalDensity H b R q₀
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d))) ∂μ₀ =
          ∫ z in S_bd, (Real.log (lgMarginalDensity H b R (q_tail n)
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d)) -
            Real.log (lgMarginalDensity H b R q₀
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d))) ∂μ₀ +
          ∫ z in S_bdᶜ, (Real.log (lgMarginalDensity H b R (q_tail n)
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d)) -
            Real.log (lgMarginalDensity H b R q₀
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d))) ∂μ₀ :=
      (integral_add_compl hS_meas hdiff_int).symm
    have h_in :
        |∫ z in S_bd, (Real.log (lgMarginalDensity H b R (q_tail n)
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d)) -
            Real.log (lgMarginalDensity H b R q₀
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d))) ∂μ₀| ≤ ε / 4 := by
      calc |∫ z in S_bd, (Real.log (lgMarginalDensity H b R (q_tail n)
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d)) -
            Real.log (lgMarginalDensity H b R q₀
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d))) ∂μ₀|
          ≤ ∫ z in S_bd, |Real.log (lgMarginalDensity H b R (q_tail n)
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d)) -
            Real.log (lgMarginalDensity H b R q₀
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d))| ∂μ₀ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ in S_bd, (ε / 4) ∂μ₀ := by
            refine setIntegral_mono_on hdiff_int.abs.integrableOn
              (integrable_const _).integrableOn hS_meas fun z hz ↦ ?_
            have hzN : ‖z‖ < (N₀ : ℝ) := hz
            have hy_mem : (fun d ↦ (H d).toEuclideanLin θ + b d + z d) ∈ K_y := by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact (hshift_norm z).trans (by linarith)
            rw [abs_sub_comm]
            exact (hlog_Ky_n _ hy_mem).le
        _ = (ε / 4) * μ₀.real S_bd := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (ε / 4) * 1 := by gcongr; exact measureReal_le_one
        _ = ε / 4 := mul_one _
    have h_out :
        |∫ z in S_bdᶜ, (Real.log (lgMarginalDensity H b R (q_tail n)
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d)) -
            Real.log (lgMarginalDensity H b R q₀
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d))) ∂μ₀| ≤ ε / 4 := by
      calc |∫ z in S_bdᶜ, (Real.log (lgMarginalDensity H b R (q_tail n)
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d)) -
            Real.log (lgMarginalDensity H b R q₀
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d))) ∂μ₀|
          ≤ ∫ z in S_bdᶜ, |Real.log (lgMarginalDensity H b R (q_tail n)
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d)) -
            Real.log (lgMarginalDensity H b R q₀
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d))| ∂μ₀ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z in S_bdᶜ, 2 * C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2) ∂μ₀ := by
            refine setIntegral_mono_on hdiff_int.abs.integrableOn hdom_int.integrableOn
              hS_meas.compl fun z _ ↦ ?_
            have hsq : ‖fun d ↦ (H d).toEuclideanLin θ + b d + z d‖ ^ 2 ≤
                2 * M_K ^ 2 + 2 * ‖z‖ ^ 2 := by
              have h1 := pow_le_pow_left₀ (norm_nonneg _) (hshift_norm z) 2
              nlinarith [sq_nonneg (M_K - ‖z‖)]
            have h1 := hlog_bd (q_tail n) (hq_tail_int n)
              ((hM_bd (n + K₀)).trans (le_max_left _ _))
              (fun d ↦ (H d).toEuclideanLin θ + b d + z d)
            have h0 := hlog_0_bd (fun d ↦ (H d).toEuclideanLin θ + b d + z d)
            have hsum :
                |Real.log (lgMarginalDensity H b R (q_tail n)
                    (fun d ↦ (H d).toEuclideanLin θ + b d + z d)) -
                  Real.log (lgMarginalDensity H b R q₀
                    (fun d ↦ (H d).toEuclideanLin θ + b d + z d))| ≤
                2 * C₁ * (1 + ‖fun d ↦ (H d).toEuclideanLin θ + b d + z d‖ ^ 2) := by
              exact (abs_sub _ _).trans (by linarith)
            refine hsum.trans ?_
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ∫ z in {z : D → EuclideanSpace ℝ ι_y | (N₀ : ℝ) ≤ ‖z‖},
              2 * C₁ * (1 + 2 * M_K ^ 2 + 2 * ‖z‖ ^ 2) ∂μ₀ := by rw [hSc_eq]
        _ ≤ ε / 4 := htail_val.le
    rw [hsplit_int]
    exact (abs_add_le _ _).trans_lt (by linarith)
  refine ⟨hg_unif, ?_⟩
  obtain ⟨A, hA, hlow⟩ := lgLikelihoodReal_ge_const_exp hR H b
  obtain ⟨B, hB, hY_bd⟩ := exists_integral_norm_sq_lgObsMeasure_le H b
    (fun d ↦ (hR d).posSemidef)
  have hsingle_bd : ∀ k : ℕ, ∃ Ck > 0, ∀ θ : EuclideanSpace ℝ ι,
      |lgExpectedNegLogMarginal H b R (q k) θ| ≤ Ck * (1 + ‖θ‖ ^ 2) := by
    intro k
    have _ : IsProbabilityMeasure (q k) := hq_prob k
    have hball_pos : ∃ r : ℕ, 0 < (q k).real (Metric.closedBall (0 : EuclideanSpace ℝ ι) r) := by
      by_contra hnone
      push Not at hnone
      have hzero : ∀ r : ℕ, q k (Metric.closedBall (0 : EuclideanSpace ℝ ι) r) = 0 := fun r ↦ by
        have hle := hnone r
        have hle0 : (q k).real (Metric.closedBall (0 : EuclideanSpace ℝ ι) r) = 0 :=
          le_antisymm hle measureReal_nonneg
        rwa [measureReal_eq_zero_iff] at hle0
      have huniv : (⋃ r : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ ι) r) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
        exact exists_nat_ge ‖x‖
      have hq_univ : q k Set.univ = 0 := by
        rw [← huniv]
        exact measure_iUnion_null hzero
      simp [measure_univ] at hq_univ
    obtain ⟨r, hr⟩ := hball_pos
    set c := lgConstFactor R
    have hc : 0 < c := lgConstFactor_pos hR
    let S_r : Set (EuclideanSpace ℝ ι) := Metric.closedBall (0 : EuclideanSpace ℝ ι) r
    have hS_meas : MeasurableSet S_r := measurableSet_closedBall
    set α : ℝ := (q k).real S_r
    have hα : 0 < α := hr
    set Clog_k : ℝ := |Real.log c| + |Real.log (α * c)| + A * (1 + (r : ℝ) ^ 2) + 1
    have hClog_k : 0 < Clog_k := by positivity
    have hconst_low : ∀ y : D → EuclideanSpace ℝ ι_y,
        α * (c * Real.exp (-A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2))) ≤
          lgMarginalDensity H b R (q k) y := by
      intro y
      have hint_y := integrable_lgLikelihoodReal H b hR (q k) y
      rw [lgMarginalDensity_def]
      have hpt_low : ∀ θ' ∈ S_r,
          c * Real.exp (-A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2)) ≤ lgLikelihoodReal H b R θ' y := by
        intro θ' hθ'
        have hθr : ‖θ'‖ ≤ (r : ℝ) := by
          simpa only [S_r, Metric.mem_closedBall, dist_zero_right] using hθ'
        have h1 : c * Real.exp (-A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2)) ≤
            c * Real.exp (-A * (1 + ‖y‖ ^ 2 + ‖θ'‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le
          have hsq : ‖θ'‖ ^ 2 ≤ (r : ℝ) ^ 2 := by gcongr
          nlinarith
        exact h1.trans (hlow θ' y)
      calc α * (c * Real.exp (-A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2)))
          = ∫ _ in S_r, (c * Real.exp (-A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2))) ∂(q k) := by
              rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ θ' in S_r, lgLikelihoodReal H b R θ' y ∂(q k) := by
              refine setIntegral_mono_on (integrable_const _).integrableOn hint_y.integrableOn
                hS_meas hpt_low
        _ ≤ ∫ θ', lgLikelihoodReal H b R θ' y ∂(q k) := by
              refine setIntegral_le_integral hint_y (ae_of_all _ fun θ' ↦ ?_)
              exact (lgLikelihoodReal_pos hR H b θ' y).le
    have hm_pos_all : ∀ y : D → EuclideanSpace ℝ ι_y, 0 < lgMarginalDensity H b R (q k) y :=
      fun y ↦ (mul_pos hα (mul_pos hc (Real.exp_pos _))).trans_le (hconst_low y)
    have hlog_k_bd : ∀ y : D → EuclideanSpace ℝ ι_y,
        |Real.log (lgMarginalDensity H b R (q k) y)| ≤ Clog_k * (1 + ‖y‖ ^ 2) := by
      intro y
      have hint_y := integrable_lgLikelihoodReal H b hR (q k) y
      have hupper : lgMarginalDensity H b R (q k) y ≤ c := by
        rw [lgMarginalDensity_def]
        calc ∫ θ', lgLikelihoodReal H b R θ' y ∂(q k)
            ≤ ∫ _, c ∂(q k) :=
              integral_mono hint_y (integrable_const _)
                fun θ' ↦ lgLikelihoodReal_le_const hR H b θ' y
          _ = c := by simp
      have hlog_low :
          Real.log (α * c) - A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2) ≤
            Real.log (lgMarginalDensity H b R (q k) y) := by
        have h1 := Real.log_le_log (mul_pos hα (mul_pos hc (Real.exp_pos _))) (hconst_low y)
        rw [show α * (c * Real.exp (-A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2))) =
            (α * c) * Real.exp (-A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2)) by ring,
          Real.log_mul (mul_pos hα hc).ne' (Real.exp_pos _).ne', Real.log_exp] at h1
        linarith
      have hlog_up : Real.log (lgMarginalDensity H b R (q k) y) ≤ Real.log c :=
        Real.log_le_log (hm_pos_all y) hupper
      have habs : |Real.log (lgMarginalDensity H b R (q k) y)| ≤
          |Real.log c| + |Real.log (α * c)| + A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have hle : -|Real.log (α * c)| ≤ Real.log (α * c) := neg_abs_le _
          have h0 : 0 ≤ |Real.log c| := abs_nonneg _
          linarith
        · exact hlog_up.trans (le_add_of_le_of_nonneg
            (le_add_of_le_of_nonneg (le_abs_self _) (abs_nonneg _)) (by positivity))
      have hy0 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
      have hr0 : 0 ≤ (r : ℝ) ^ 2 := sq_nonneg _
      have hbound : |Real.log c| + |Real.log (α * c)| + A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2) ≤
          Clog_k * (1 + ‖y‖ ^ 2) := by
        dsimp only [Clog_k]
        nlinarith [mul_nonneg hA.le (mul_nonneg hy0 hr0), abs_nonneg (Real.log c),
          abs_nonneg (Real.log (α * c))]
      exact habs.trans hbound
    refine ⟨Clog_k * (1 + B), by positivity, fun θ ↦ ?_⟩
    rw [lgExpectedNegLogMarginal_def, abs_neg]
    have hY_int : Integrable (fun y : D → EuclideanSpace ℝ ι_y ↦ ‖y‖ ^ 2) (lgObsMeasure H b R θ) :=
      integrable_norm_sq_lgObsMeasure H b (fun d ↦ (hR d).posSemidef) θ
    have hdom : Integrable (fun y : D → EuclideanSpace ℝ ι_y ↦ Clog_k * (1 + ‖y‖ ^ 2))
        (lgObsMeasure H b R θ) :=
      ((integrable_const (1 : ℝ)).add hY_int).const_mul Clog_k
    have hlog_int : Integrable (fun y : D → EuclideanSpace ℝ ι_y ↦
        Real.log (lgMarginalDensity H b R (q k) y)) (lgObsMeasure H b R θ) := by
      refine hdom.mono' ((continuous_lgMarginalDensity H b hR (q k)).log
        fun y ↦ (hm_pos_all y).ne').aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      exact hlog_k_bd y
    calc |∫ y, Real.log (lgMarginalDensity H b R (q k) y) ∂(lgObsMeasure H b R θ)|
        ≤ ∫ y, |Real.log (lgMarginalDensity H b R (q k) y)| ∂(lgObsMeasure H b R θ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, Clog_k * (1 + ‖y‖ ^ 2) ∂(lgObsMeasure H b R θ) :=
          integral_mono hlog_int.abs hdom hlog_k_bd
      _ = Clog_k * (1 + ∫ y, ‖y‖ ^ 2 ∂(lgObsMeasure H b R θ)) := by
          rw [integral_const_mul, integral_add (integrable_const _) hY_int, integral_const,
            probReal_univ, one_smul]
      _ ≤ Clog_k * (1 + B * (1 + ‖θ‖ ^ 2)) := by gcongr; exact hY_bd θ
      _ ≤ Clog_k * (1 + B) * (1 + ‖θ‖ ^ 2) := by
          have hθ0 : 0 ≤ ‖θ‖ ^ 2 := sq_nonneg _
          nlinarith
  choose Ck hCk_pos hCk_bd using hsingle_bd
  set C_tot : ℝ := C_g + ∑ k ∈ Finset.range K₀, Ck k
  have hC_tot : 0 < C_tot := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K₀, Ck k :=
      Finset.sum_nonneg fun k _ ↦ (hCk_pos k).le
    linarith
  refine ⟨C_tot, hC_tot, fun k θ ↦ ?_⟩
  by_cases hk : K₀ ≤ k
  · have h1 := hg_bd_gen (q k) (hq_int_tail k hk) ((hM_bd k).trans (le_max_left _ _)) θ
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K₀, Ck j :=
      Finset.sum_nonneg fun j _ ↦ (hCk_pos j).le
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp only [C_tot]; linarith
  · have hlt : k < K₀ := Nat.lt_of_not_ge hk
    have h1 := hCk_bd k θ
    have hmem : k ∈ Finset.range K₀ := Finset.mem_range.2 hlt
    have hle : Ck k ≤ ∑ j ∈ Finset.range K₀, Ck j :=
      Finset.single_le_sum (fun j _ ↦ (hCk_pos j).le) hmem
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp only [C_tot]; linarith

/-- **Locally uniform convergence and uniform quadratic growth of expected negative log-predictive
marginals** specialized to a Gaussian limit law `p₀ = multivariateGaussian m₀ S`. -/
theorem tendstoLocallyUniformly_lgExpectedNegLogMarginal_gaussian
    {p : ℕ → Measure (EuclideanSpace ℝ ι)}
    (hp : ∀ k, IsProbabilityMeasure (p k))
    (m₀ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (hW : Tendsto (fun k ↦ TauCeti.wassersteinEDist 2 (p k) (multivariateGaussian m₀ S))
      atTop (𝓝 0))
    {F : Matrix ι ι ℝ} (hF : F.PosSemidef)
    (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    {R : D → Matrix ι_y ι_y ℝ} (hR : ∀ d, (R d).PosDef) :
    TendstoLocallyUniformly
      (fun k ↦ lgExpectedNegLogMarginal H b R
        (tiltedMeasure (p k) (∫ x, x ∂(p k)) F))
      (lgExpectedNegLogMarginal H b R (tiltedMeasure (multivariateGaussian m₀ S) m₀ F)) atTop ∧
    ∃ C > 0, ∀ k θ,
      |lgExpectedNegLogMarginal H b R
        (tiltedMeasure (p k) (∫ x, x ∂(p k)) F) θ| ≤ C * (1 + ‖θ‖ ^ 2) := by
  have h₀ : TauCeti.HasFiniteMoment 2 (multivariateGaussian m₀ S) := by
    refine TauCeti.hasFiniteMoment_def.2 ⟨0, ?_⟩
    have hm2 : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
        (multivariateGaussian m₀ S) := IsGaussian.memLp_two_id
    refine hm2.congr_eNorm measurable_edist_right.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simp [eDist_eq_eNorm_sub]
  have hmean : ∫ x, x ∂(multivariateGaussian m₀ S) = m₀ := integral_id_multivariateGaussian
  simpa only [hmean] using tendstoLocallyUniformly_lgExpectedNegLogMarginal hp h₀ hW hF H b hR

end LinearGaussianDenominator

end Papers.arxiv_2603_26431
