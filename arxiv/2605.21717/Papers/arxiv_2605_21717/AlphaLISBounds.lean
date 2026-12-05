module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Oliver R. A. Dunbar,
   "Likelihood-informed dimension reduction across tempered Bayesian posteriors",
   arXiv:2605.21717 (v1), https://arxiv.org/abs/2605.21717. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.KyFan
public import Papers.arxiv_2605_21717.AlphaLISGaussian

import PaperLib.Probability.LogSobolev.SubspaceGaussian
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# $\alpha$-LIS Upper Bounds, Projection Identities, and Remark 3 Specializations

Formalizes Appendix A (`sec:tempered-deriv`) and Remark 3 (`rem:tempered:out-α=0-diagnostic`) of
Arne Bouillon and Oliver R. A. Dunbar, *Likelihood-informed dimension reduction across tempered
Bayesian posteriors* (`arXiv:2605.21717v1`), building on `AlphaLISGaussian` under standard Lean
axioms:

1. **First-term LSI bound and Ky Fan optimality**:
   `firstTerm_le_half_mul_trace_alphaInputDiagnostic`, orthogonal-splitting trace identity
   `trace_orth_split_complement`, and Ky Fan optimality `kyFan_alphaInputDiagnostic_optimal`.
2. **$\Gamma$-orthogonal projection algebra and second-term LSI bound**: Moore–Penrose identity
   `gammaOrthProj_eq_sub_pinv`, exact complementary-subspace formula `gammaOrthProj_eq_perp_proj`,
   whitened specialization `gammaOrthProj_one_eq_perp`, gradient identity
   `grad_log_lik_sub_reduced_eq_gammaOrthProj`, and `secondTerm_le_half_mul_outputObjectiveJ`.
3. **Remark 3 specializations and errata witnesses**: `whitenedAlphaInputDiagnostic_zero`,
   `whitenedAlphaInputDiagnostic_one`, `outputObjectiveJ_zero_one`, the stray $\bar{C}/2$
   factor witness `outputObjectiveJ_zero_one_ne_half_C_bar_erratum`, and the missing $\Gamma^{-1}$
   witness `gammaOrthProj_ne_unwhitened_perp_formula`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_21717

/-! ### 2. First-term LSI bound and Ky Fan optimality -/

section FirstTermAndKyFan

/-- Pointwise mutual information $i(x_\perp; y \mid x_r) =
\log \frac{\pi(y\mid x)}{\pi(y\mid x_r)}$ in the first term of `eq:diag:two-terms`
(`main.tex:1203-1217`). -/
def firstTermLogRatio {ι ι₁ ι₂ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀]
    (Γ : Matrix κ κ ℝ) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ)
    (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (anisotropicGaussianLikelihood Γ G y x /
    ∫ x_perp, anisotropicGaussianLikelihood Γ G y
      (U_r.toEuclideanLin (U_rᵀ.toEuclideanLin x) + U_perp.toEuclideanLin x_perp)
      ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ (U_rᵀ.toEuclideanLin x)))

theorem firstTermLogRatio_def {ι ι₁ ι₂ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀]
    (Γ : Matrix κ κ ℝ) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ)
    (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    firstTermLogRatio π₀ Γ G U_r U_perp y x =
      Real.log (anisotropicGaussianLikelihood Γ G y x /
        ∫ x_perp, anisotropicGaussianLikelihood Γ G y
          (U_r.toEuclideanLin (U_rᵀ.toEuclideanLin x) + U_perp.toEuclideanLin x_perp)
          ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ (U_rᵀ.toEuclideanLin x))) :=
  by rfl

private theorem bayesianPosterior_disintegrate_orthSplit {ι ι₁ ι₂ κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ}
    (hU : IsOrthogonalSplit U_r U_perp) (y : EuclideanSpace ℝ κ)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : Measurable φ)
    (hInt : Integrable (fun x ↦ anisotropicGaussianLikelihood Γ G y x * φ x) π₀) :
    ∫ x, φ x ∂(bayesianPosterior π₀ Γ G y) =
      (gibbsPartition π₀ (anisotropicGaussianPotential Γ G y))⁻¹ *
        ∫ x_r, (∫ z, anisotropicGaussianLikelihood Γ G y
            (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z) *
            φ (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z)
          ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r))
          ∂(π₀.map U_rᵀ.toEuclideanLin) := by
  have hZpos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hΓ hG y
  have hL_m := measurable_anisotropicGaussianLikelihood Γ hG y
  have hUr_m : Measurable U_rᵀ.toEuclideanLin :=
    U_rᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hUp_m : Measurable U_perpᵀ.toEuclideanLin :=
    U_perpᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  set recon : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ → EuclideanSpace ℝ ι :=
    fun p ↦ U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2
  have hrec_m : Measurable recon :=
    (U_r.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp measurable_fst).add
      (U_perp.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp measurable_snd)
  have hrec_inv : ∀ x, recon (U_rᵀ.toEuclideanLin x, U_perpᵀ.toEuclideanLin x) = x := fun x ↦ by
    simpa [recon, splitEquiv_apply, splitEquiv_symm_apply] using (splitEquiv hU).symm_apply_apply x
  rw [bayesianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def]
  simp_rw [← gibbsDensity_def]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_gibbsDensity π₀ (measurable_anisotropicGaussianPotential Γ hG y)).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hgd : ∀ x, (ENNReal.ofReal (gibbsDensity π₀ (anisotropicGaussianPotential Γ G y) x)
      ).toReal • φ x = (gibbsPartition π₀ (anisotropicGaussianPotential Γ G y))⁻¹ *
      (anisotropicGaussianLikelihood Γ G y x * φ x) := fun x ↦ by
    rw [gibbsDensity_apply, ENNReal.toReal_ofReal
      (mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le), smul_eq_mul,
      anisotropicGaussianLikelihood_apply]; ring
  simp_rw [hgd, integral_const_mul]
  congr 1
  let g : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ → ℝ :=
    fun p ↦ anisotropicGaussianLikelihood Γ G y (recon p) * φ (recon p)
  have hg_sm : StronglyMeasurable g := ((hL_m.comp hrec_m).mul (hφ.comp hrec_m)).stronglyMeasurable
  have hg_comp : (fun x ↦ g (U_rᵀ.toEuclideanLin x, U_perpᵀ.toEuclideanLin x)) =
      fun x ↦ anisotropicGaussianLikelihood Γ G y x * φ x := by ext x; simp [g, hrec_inv x]
  have hce := condExp_prod_ae_eq_integral_condDistrib (μ := π₀)
    (X := U_rᵀ.toEuclideanLin) (Y := U_perpᵀ.toEuclideanLin) hUr_m hUp_m.aemeasurable hg_sm
    (by rwa [hg_comp])
  rw [integral_map hUr_m.aemeasurable hg_sm.integral_condDistrib.aestronglyMeasurable,
    ← integral_congr_ae hce,
    integral_condExp (MeasurableSpace.comap_le_iff_le_map.mpr hUr_m), hg_comp]

private theorem norm_innerSL_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ‖innerSL ℝ v‖ = ‖v‖ := by
  have h : innerSL ℝ v = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) v :=
    ContinuousLinearMap.ext fun w ↦ by simp
  rw [h, LinearIsometryEquiv.norm_map]

private theorem firstTerm_fiber_lsi_le {ι ι₁ ι₂ κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ}
    (hU : IsOrthogonalSplit U_r U_perp) (y : EuclideanSpace ℝ κ) (x_r : EuclideanSpace ℝ ι₁)
    {C_bar : ℝ}
    (hlsi_r : (condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r).LogSobolevInequality
      C_bar)
    (hFr : Integrable (fun z ↦ anisotropicGaussianLikelihood Γ G y
        (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z) *
        ((U_perpᵀ * (jacobianMatrix G (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z))ᵀ * Γ⁻¹) *
          vecOuter (y - G (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z))
            (y - G (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z)) *
          (U_perpᵀ * (jacobianMatrix G (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z))ᵀ *
            Γ⁻¹)ᵀ).trace)
      (condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r)) :
    let μr := condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r
    let recons := fun z ↦ U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z
    ∫ z, anisotropicGaussianLikelihood Γ G y (recons z) *
        firstTermLogRatio π₀ Γ G U_r U_perp y (recons z) ∂μr ≤
      (C_bar / 2) * ∫ z, anisotropicGaussianLikelihood Γ G y (recons z) *
        ((U_perpᵀ * (jacobianMatrix G (recons z))ᵀ * Γ⁻¹) *
          vecOuter (y - G (recons z)) (y - G (recons z)) *
          (U_perpᵀ * (jacobianMatrix G (recons z))ᵀ * Γ⁻¹)ᵀ).trace ∂μr := by
  intro μr recons
  have hΓt : Γ.IsSymm := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.isHermitian
  have hrec_cd : ContDiff ℝ (⊤ : ℕ∞) recons :=
    contDiff_const.add U_perp.toEuclideanLin.toContinuousLinearMap.contDiff
  set L := anisotropicGaussianLikelihood Γ G y
  set Zy := ∫ z, L (recons z) ∂μr
  have hZy_pos : 0 < Zy := by
    have hIntL : Integrable (fun z ↦ L (recons z)) μr :=
      (integrable_const (1 : ℝ)).mono'
        ((measurable_anisotropicGaussianLikelihood Γ hG.continuous.measurable y).comp
          hrec_cd.continuous.measurable).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (anisotropicGaussianLikelihood_pos Γ G y _).le]
          exact anisotropicGaussianLikelihood_le_one hΓ.posSemidef G y _)
    exact (integral_pos_iff_support_of_nonneg
      (fun z ↦ (anisotropicGaussianLikelihood_pos Γ G y _).le) hIntL).mpr (by
      rw [show Function.support (fun z ↦ L (recons z)) = univ by
        ext z; dsimp only [L]; simp,
        measure_univ]; exact one_pos)
  set h : EuclideanSpace ℝ ι₂ → ℝ := fun z ↦ L (recons z) / Zy
  have hUr_rec : ∀ z, U_rᵀ.toEuclideanLin (recons z) = x_r := fun z ↦ by
    simpa [recons, splitEquiv_apply, splitEquiv_symm_apply] using
      congrArg (fun p : WithLp 2 _ ↦ p.fst)
        ((splitEquiv hU).apply_symm_apply (WithLp.toLp 2 (x_r, z)))
  have hh_pos : ∀ z, 0 < h z := fun z ↦
    div_pos (anisotropicGaussianLikelihood_pos Γ G y _) hZy_pos
  have hh_le : ∀ z, h z ≤ Zy⁻¹ := fun z ↦
    (div_le_iff₀ hZy_pos).mpr (by
      rw [inv_mul_cancel₀ hZy_pos.ne']
      exact anisotropicGaussianLikelihood_le_one hΓ.posSemidef G y _)
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := by
    have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ y - G (recons z)) :=
      contDiff_const.sub (hG.comp hrec_cd)
    have hpot : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ anisotropicGaussianPotential Γ G y (recons z)) := by
      simp_rw [anisotropicGaussianPotential_apply]
      exact contDiff_const.mul
        (hsub.inner ℝ (Γ⁻¹.toEuclideanLin.toContinuousLinearMap.contDiff.comp hsub))
    have hh_eq : h = fun z ↦ Real.exp (-anisotropicGaussianPotential Γ G y (recons z)) / Zy := by
      ext z; simp [h, L, anisotropicGaussianLikelihood_apply]
    rw [hh_eq]
    exact (Real.contDiff_exp.comp hpot.neg).div_const Zy
  have hfd_sq : ∀ z, ‖fderiv ℝ (fun w ↦ Real.log (h w)) z‖ ^ 2 =
      ((U_perpᵀ * (jacobianMatrix G (recons z))ᵀ * Γ⁻¹) *
        vecOuter (y - G (recons z)) (y - G (recons z)) *
        (U_perpᵀ * (jacobianMatrix G (recons z))ᵀ * Γ⁻¹)ᵀ).trace := fun z ↦ by
    have hlog : (fun w ↦ Real.log (h w)) =
        fun w ↦ -anisotropicGaussianPotential Γ G y (recons w) - Real.log Zy := by
      ext w; simp only [h, L, anisotropicGaussianLikelihood_apply,
        Real.log_div (Real.exp_pos _).ne' hZy_pos.ne', Real.log_exp]
    rw [hlog]
    have hrecons_fd : HasFDerivAt recons U_perp.toEuclideanLin.toContinuousLinearMap z :=
      U_perp.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.const_add (U_r.toEuclideanLin x_r)
    have hfd : HasFDerivAt (fun w ↦ -anisotropicGaussianPotential Γ G y (recons w) - Real.log Zy)
        ((innerSL ℝ (((jacobianMatrix G (recons z))ᵀ * Γ⁻¹).toEuclideanLin (y - G (recons z)))
          ).comp U_perp.toEuclideanLin.toContinuousLinearMap) z :=
      ((hasFDerivAt_neg_anisotropicGaussianPotential hΓt y
        (hG.differentiable (by simp) _)).comp z hrecons_fd).sub_const (Real.log Zy)
    rw [hfd.fderiv]
    have hclm : (innerSL ℝ (((jacobianMatrix G (recons z))ᵀ * Γ⁻¹).toEuclideanLin
          (y - G (recons z)))).comp U_perp.toEuclideanLin.toContinuousLinearMap =
        innerSL ℝ ((U_perpᵀ * (jacobianMatrix G (recons z))ᵀ * Γ⁻¹).toEuclideanLin
          (y - G (recons z))) :=
      ContinuousLinearMap.ext fun w ↦ by
        simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          innerSL_apply_apply, Matrix.mul_assoc, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        rw [real_inner_comm, inner_toEuclideanLin_adj U_perp w, real_inner_comm]
    rw [hclm, norm_innerSL_eq, trace_mul_vecOuter_mul_transpose]
  have hbd := hlsi_r.integral_mul_log_le_half_mul_integral_mul_norm_fderiv_log_sq hh_cd hh_pos
    ((integrable_const Zy⁻¹).mono' hh_cd.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hh_pos z).le]; exact hh_le z))
    (integrable_mul_log_of_pos_le hh_cd.continuous.measurable hh_pos hh_le)
    (by simp_rw [hfd_sq]; simpa only [h, div_mul_eq_mul_div] using hFr.div_const Zy)
    (by simp only [h, integral_div]; exact div_self hZy_pos.ne')
  simp_rw [hfd_sq] at hbd
  have hfl : ∀ z, firstTermLogRatio π₀ Γ G U_r U_perp y (recons z) = Real.log (h z) := fun z ↦ by
    rw [firstTermLogRatio_def, hUr_rec z]
  have hLHS : ∫ z, L (recons z) * firstTermLogRatio π₀ Γ G U_r U_perp y (recons z) ∂μr =
      Zy * ∫ z, h z * Real.log (h z) ∂μr := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [hfl z]
    dsimp only [h]
    rw [← mul_assoc, mul_comm Zy (L (recons z) / Zy), div_mul_cancel₀ _ hZy_pos.ne']
  rw [hLHS]
  calc Zy * ∫ z, h z * Real.log (h z) ∂μr
      ≤ Zy * ((C_bar / 2) * ∫ z, h z * ((U_perpᵀ * (jacobianMatrix G (recons z))ᵀ * Γ⁻¹) *
          vecOuter (y - G (recons z)) (y - G (recons z)) *
          (U_perpᵀ * (jacobianMatrix G (recons z))ᵀ * Γ⁻¹)ᵀ).trace ∂μr) :=
        mul_le_mul_of_nonneg_left hbd hZy_pos.le
    _ = _ := by simp only [h, div_mul_eq_mul_div, integral_div]; field_simp [hZy_pos.ne']

private theorem firstTerm_pointwise_le {ι ι₁ ι₂ κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    {C_bar : ℝ}
    (hU_ae : ∀ᵐ x_r ∂(π₀.map U_rᵀ.toEuclideanLin),
      (condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r).LogSobolevInequality C_bar)
    (y : EuclideanSpace ℝ κ)
    (hInt_log : Integrable (firstTermLogRatio π₀ Γ G U_r U_perp y)
      (bayesianPosterior π₀ Γ G y))
    (hInt_grad : Integrable (fun x ↦
      ((U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹) * vecOuter (y - G x) (y - G x) *
        (U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹)ᵀ).trace)
      (bayesianPosterior π₀ Γ G y)) :
    ∫ x, firstTermLogRatio π₀ Γ G U_r U_perp y x ∂(bayesianPosterior π₀ Γ G y) ≤
      (C_bar / 2) * ∫ x, ((U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹) *
        vecOuter (y - G x) (y - G x) *
        (U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹)ᵀ).trace ∂(bayesianPosterior π₀ Γ G y) := by
  have hG_m : Measurable G := hG.continuous.measurable
  have hZpos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hΓ.posSemidef hG_m y
  have hL_m := measurable_anisotropicGaussianLikelihood Γ hG_m y
  have hUr_m : Measurable U_rᵀ.toEuclideanLin :=
    U_rᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hUp_m : Measurable U_perpᵀ.toEuclideanLin :=
    U_perpᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hrec_m : Measurable (fun p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦
      U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2) :=
    (U_r.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp measurable_fst).add
      (U_perp.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp measurable_snd)
  have hrec_inv : ∀ x, U_r.toEuclideanLin (U_rᵀ.toEuclideanLin x) +
      U_perp.toEuclideanLin (U_perpᵀ.toEuclideanLin x) = x := fun x ↦ by
    simpa [splitEquiv_apply, splitEquiv_symm_apply] using (splitEquiv hU).symm_apply_apply x
  have hLog_m : Measurable (firstTermLogRatio π₀ Γ G U_r U_perp y) :=
    (hL_m.div (((hL_m.comp hrec_m).stronglyMeasurable.integral_condDistrib).measurable.comp
      hUr_m)).log
  have hM_cont : ∀ i k, Continuous (fun x ↦ (U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹) i k) :=
    fun i k ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact continuous_sum_finset _ fun l _ ↦ continuous_sum_finset _ fun j _ ↦
        (continuous_const.mul (continuous_jacobianMatrix_entry hG l j)).mul continuous_const
  have hpair_m : Measurable (fun x : EuclideanSpace ℝ ι ↦ (x, y)) :=
    measurable_id.prodMk measurable_const
  have hF_m' := (continuous_trace_quad hG.continuous
    (fun x ↦ U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹) hM_cont).measurable.comp hpair_m
  have hF_m : Measurable (fun x ↦ ((U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹) *
      vecOuter (y - G x) (y - G x) *
      (U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹)ᵀ).trace) := hF_m'
  have hLlog := integrable_mul_likelihood_of_bayesianPosterior hΓ.posSemidef hG_m y hInt_log
  have hLF := integrable_mul_likelihood_of_bayesianPosterior hΓ.posSemidef hG_m y hInt_grad
  have hL_p' := hL_m.comp hrec_m
  have hLog_p' := hLog_m.comp hrec_m
  have hF_p' := hF_m.comp hrec_m
  have hL_p : Measurable (fun p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦
      anisotropicGaussianLikelihood Γ G y
        (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2)) := hL_p'
  have hLog_p : Measurable (fun p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦
      firstTermLogRatio π₀ Γ G U_r U_perp y
        (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2)) := hLog_p'
  have hF_p : Measurable (fun p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦
      ((U_perpᵀ * (jacobianMatrix G (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2))ᵀ *
          Γ⁻¹) *
        vecOuter (y - G (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2))
          (y - G (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2)) *
        (U_perpᵀ * (jacobianMatrix G (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2))ᵀ *
          Γ⁻¹)ᵀ).trace) := hF_p'
  have hLog_map : Integrable (fun p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦
      anisotropicGaussianLikelihood Γ G y
          (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2) *
        firstTermLogRatio π₀ Γ G U_r U_perp y
          (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2))
      (π₀.map fun x ↦ (U_rᵀ.toEuclideanLin x, U_perpᵀ.toEuclideanLin x)) :=
    (integrable_map_measure (hL_p.mul hLog_p).aestronglyMeasurable
      (hUr_m.prodMk hUp_m).aemeasurable).mpr
      (hLlog.congr (ae_of_all _ fun x ↦ by
        simp only [Function.comp_apply, Pi.mul_apply, hrec_inv x]))
  have hF_map : Integrable (fun p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦
      anisotropicGaussianLikelihood Γ G y
          (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2) *
        ((U_perpᵀ * (jacobianMatrix G (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2))ᵀ *
            Γ⁻¹) *
          vecOuter (y - G (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2))
            (y - G (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2)) *
          (U_perpᵀ * (jacobianMatrix G (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2))ᵀ *
            Γ⁻¹)ᵀ).trace)
      (π₀.map fun x ↦ (U_rᵀ.toEuclideanLin x, U_perpᵀ.toEuclideanLin x)) :=
    (integrable_map_measure (hL_p.mul hF_p).aestronglyMeasurable
      (hUr_m.prodMk hUp_m).aemeasurable).mpr
      (hLF.congr (ae_of_all _ fun x ↦ by
        simp only [Function.comp_apply, Pi.mul_apply, hrec_inv x]))
  have hF_ae : ∀ᵐ x_r ∂(π₀.map U_rᵀ.toEuclideanLin),
      Integrable (fun z ↦ anisotropicGaussianLikelihood Γ G y
          (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z) *
        ((U_perpᵀ * (jacobianMatrix G (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z))ᵀ *
            Γ⁻¹) *
          vecOuter (y - G (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z))
            (y - G (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z)) *
          (U_perpᵀ * (jacobianMatrix G (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z))ᵀ *
            Γ⁻¹)ᵀ).trace)
        (condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r) :=
    hF_map.condDistrib_ae_map hUr_m.aemeasurable hUp_m.aemeasurable
  rw [bayesianPosterior_disintegrate_orthSplit π₀ hΓ.posSemidef hG_m hU y hLog_m hLlog,
    bayesianPosterior_disintegrate_orthSplit π₀ hΓ.posSemidef hG_m hU y hF_m hLF,
    ← mul_assoc, mul_comm (C_bar / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZpos.le)
  rw [← integral_const_mul]
  refine integral_mono_ae
    (hLog_map.integral_condDistrib_map hUr_m.aemeasurable hUp_m.aemeasurable)
    ((hF_map.integral_condDistrib_map hUr_m.aemeasurable hUp_m.aemeasurable).const_mul
      (C_bar / 2)) ?_
  filter_upwards [hU_ae, hF_ae] with x_r hlsi_r hFr
  exact firstTerm_fiber_lsi_le π₀ hΓ hG hU y x_r hlsi_r hFr

/-- **First-term LSI bound (`main.tex:1203-1227`)**: under `PriorSubspaceLSI π₀ C_bar`
(`ass:prior`), smooth forward model `G`, $\Gamma \succ 0$, and orthogonal input splitting
`[U_r, U_perp]`, the expected conditional mutual information term in `eq:diag:two-terms` is
bounded above by $\frac{\bar{C}}{2} \mathrm{Tr}(U_\perp^\top H^\alpha_{X\mid y^\dagger} U_\perp)$
for all $\alpha \in [0, 1]$. -/
theorem firstTerm_le_half_mul_trace_alphaInputDiagnostic {ι ι₁ ι₂ κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {C_bar : ℝ} (hLSI : PriorSubspaceLSI π₀ C_bar)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    (y_dag : EuclideanSpace ℝ κ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hInt_diag : ∀ i j, Integrable (fun x ↦ ((jacobianMatrix G x)ᵀ * Γ⁻¹ *
      temperedKernelMatrix Γ y_dag (G x) α * Γ⁻¹ * jacobianMatrix G x) i j)
      (temperedPosterior π₀ Γ G y_dag α))
    (hInt_log : ∀ y, Integrable (firstTermLogRatio π₀ Γ G U_r U_perp y)
      (bayesianPosterior π₀ Γ G y))
    (hInt_grad : ∀ y, Integrable (fun x ↦
      (U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹ * vecOuter (y - G x) (y - G x) *
        Γ⁻¹ * jacobianMatrix G x * U_perp).trace) (bayesianPosterior π₀ Γ G y))
    (hInt_lhs : Integrable (fun y ↦ ∫ x, firstTermLogRatio π₀ Γ G U_r U_perp y x
      ∂(bayesianPosterior π₀ Γ G y)) (pAlphaMeasure π₀ Γ G y_dag α)) :
    ∫ y, (∫ x, firstTermLogRatio π₀ Γ G U_r U_perp y x ∂(bayesianPosterior π₀ Γ G y))
        ∂(pAlphaMeasure π₀ Γ G y_dag α) ≤
      (C_bar / 2) * (U_perpᵀ *
        alphaInputDiagnostic π₀ Γ G y_dag (jacobianMatrix G) α * U_perp).trace := by
  have hΓinv_t : Γ⁻¹ᵀ = Γ⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.inv.isHermitian.eq
  have hU' := (isOrthogonalSplit_iff U_r U_perp).mp hU
  have hU_ae := ((priorSubspaceLSI_iff π₀ C_bar).mp hLSI).ae_condDistrib_transpose_mul
    U_perp U_r hU'.2.1 hU'.1 hU.transpose_mul_symm (by rw [add_comm]; exact hU'.2.2.2)
  set M : EuclideanSpace ℝ ι → Matrix ι₂ κ ℝ := fun x ↦ U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹
  have hMt : ∀ x, (M x)ᵀ = Γ⁻¹ * jacobianMatrix G x * U_perp := fun x ↦ by
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hΓinv_t, Matrix.mul_assoc]
  have hM_cont : ∀ i k, Continuous (fun x ↦ M x i k) := fun i k ↦ by
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact continuous_sum_finset _ fun l _ ↦ continuous_sum_finset _ fun j _ ↦
      (continuous_const.mul (continuous_jacobianMatrix_entry hG l j)).mul continuous_const
  have hgrad_M : ∀ y, Integrable (fun x ↦ (M x * vecOuter (y - G x) (y - G x) * (M x)ᵀ).trace)
      (bayesianPosterior π₀ Γ G y) := fun y ↦
    (hInt_grad y).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [hMt]; simp only [M, Matrix.mul_assoc])
  have hgrad_M₀ : ∀ y, Integrable (fun x ↦
      ((U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹) * vecOuter (y - G x) (y - G x) *
        (U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹)ᵀ).trace) (bayesianPosterior π₀ Γ G y) :=
    fun y ↦ by have hy := hgrad_M y; dsimp only [M] at hy; exact hy
  have hpointwise : ∀ y : EuclideanSpace ℝ κ,
      ∫ x, firstTermLogRatio π₀ Γ G U_r U_perp y x ∂(bayesianPosterior π₀ Γ G y) ≤
        (C_bar / 2) * ∫ x, (M x * vecOuter (y - G x) (y - G x) * (M x)ᵀ).trace
          ∂(bayesianPosterior π₀ Γ G y) := fun y ↦ by
    dsimp only [M]
    exact firstTerm_pointwise_le π₀ hΓ hG hU hU_ae y (hInt_log y) (hgrad_M₀ y)
  have hdiag_int : ∀ i : ι₂, Integrable (fun x ↦
      (U_perpᵀ * ((jacobianMatrix G x)ᵀ * Γ⁻¹ * temperedKernelMatrix Γ y_dag (G x) α *
        Γ⁻¹ * jacobianMatrix G x) * U_perp) i i) (temperedPosterior π₀ Γ G y_dag α) := fun i ↦ by
    have hmul : ∀ (A : Matrix ι ι ℝ),
        (U_perpᵀ * A * U_perp) i i = ∑ l : ι, ∑ k : ι, U_perpᵀ i k * A k l * U_perp l i :=
      fun A ↦ by simp only [Matrix.mul_apply, Finset.sum_mul]
    simp_rw [hmul]
    exact (integrable_sum_finset Finset.univ fun l _ ↦
      (integrable_sum_finset Finset.univ fun k _ ↦
        ((hInt_diag k l).const_mul _).mul_const _).1).1
  have hdiag_tr : Integrable (fun x ↦ (M x * temperedKernelMatrix Γ y_dag (G x) α * (M x)ᵀ).trace)
      (temperedPosterior π₀ Γ G y_dag α) := by
    simp only [Matrix.trace, Matrix.diag]
    exact (integrable_sum_finset Finset.univ fun i _ ↦
      (hdiag_int i).congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [hMt]; simp only [M, Matrix.mul_assoc])).1
  have ⟨hRHS_int, hRHS_eq⟩ := integral_trace_quad_bayesianPosterior_pAlpha_eq π₀ hΓ hG.continuous
    y_dag hα M hM_cont hgrad_M hdiag_tr
  calc ∫ y, (∫ x, firstTermLogRatio π₀ Γ G U_r U_perp y x ∂(bayesianPosterior π₀ Γ G y))
          ∂(pAlphaMeasure π₀ Γ G y_dag α)
      ≤ ∫ y, (C_bar / 2) * (∫ x, (M x * vecOuter (y - G x) (y - G x) * (M x)ᵀ).trace
          ∂(bayesianPosterior π₀ Γ G y)) ∂(pAlphaMeasure π₀ Γ G y_dag α) :=
        integral_mono hInt_lhs (hRHS_int.const_mul (C_bar / 2)) hpointwise
    _ = (C_bar / 2) * ∫ y, (∫ x, (M x * vecOuter (y - G x) (y - G x) * (M x)ᵀ).trace
          ∂(bayesianPosterior π₀ Γ G y)) ∂(pAlphaMeasure π₀ Γ G y_dag α) := integral_const_mul _ _
    _ = (C_bar / 2) * (U_perpᵀ *
          alphaInputDiagnostic π₀ Γ G y_dag (jacobianMatrix G) α * U_perp).trace := by
        rw [hRHS_eq, alphaInputDiagnostic_def, mul_matrixIntegral_mul _ U_perpᵀ U_perp hInt_diag,
          trace_matrixIntegral _ hdiag_int]
        congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [hMt]; simp only [M, Matrix.mul_assoc]

/-- **First-term LSI bound at $\alpha = 1$ (DB-LIS endpoint, `main.tex:346-354, 1203-1227`)**:
pointwise at $y^\dagger$ ($p_1 = \delta_{y^\dagger}$), requiring integrability only at $y^\dagger$
under `PriorSubspaceLSI π₀ C_bar`. -/
theorem firstTerm_le_half_mul_trace_alphaInputDiagnostic_one {ι ι₁ ι₂ κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {C_bar : ℝ} (hLSI : PriorSubspaceLSI π₀ C_bar)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    (y_dag : EuclideanSpace ℝ κ)
    (hInt_log : Integrable (firstTermLogRatio π₀ Γ G U_r U_perp y_dag)
      (bayesianPosterior π₀ Γ G y_dag))
    (hInt_diag : ∀ i j, Integrable (fun x ↦ ((jacobianMatrix G x)ᵀ * Γ⁻¹ *
      temperedKernelMatrix Γ y_dag (G x) 1 * Γ⁻¹ * jacobianMatrix G x) i j)
      (temperedPosterior π₀ Γ G y_dag 1)) :
    ∫ y, (∫ x, firstTermLogRatio π₀ Γ G U_r U_perp y x ∂(bayesianPosterior π₀ Γ G y))
        ∂(pAlphaMeasure π₀ Γ G y_dag 1) ≤
      (C_bar / 2) * (U_perpᵀ *
        alphaInputDiagnostic π₀ Γ G y_dag (jacobianMatrix G) 1 * U_perp).trace := by
  have hΓinv_t : Γ⁻¹ᵀ = Γ⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.inv.isHermitian.eq
  have hU' := (isOrthogonalSplit_iff U_r U_perp).mp hU
  have hU_ae := ((priorSubspaceLSI_iff π₀ C_bar).mp hLSI).ae_condDistrib_transpose_mul
    U_perp U_r hU'.2.1 hU'.1 hU.transpose_mul_symm (by rw [add_comm]; exact hU'.2.2.2)
  have hMt : ∀ x, (U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹)ᵀ = Γ⁻¹ * jacobianMatrix G x * U_perp :=
    fun x ↦ by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hΓinv_t, Matrix.mul_assoc]
  have hdiag_int : ∀ i : ι₂, Integrable (fun x ↦
      (U_perpᵀ * ((jacobianMatrix G x)ᵀ * Γ⁻¹ * temperedKernelMatrix Γ y_dag (G x) 1 *
        Γ⁻¹ * jacobianMatrix G x) * U_perp) i i) (temperedPosterior π₀ Γ G y_dag 1) := fun i ↦ by
    have hmul : ∀ (A : Matrix ι ι ℝ),
        (U_perpᵀ * A * U_perp) i i = ∑ l : ι, ∑ k : ι, U_perpᵀ i k * A k l * U_perp l i :=
      fun A ↦ by simp only [Matrix.mul_apply, Finset.sum_mul]
    simp_rw [hmul]
    exact (integrable_sum_finset Finset.univ fun l _ ↦
      (integrable_sum_finset Finset.univ fun k _ ↦
        ((hInt_diag k l).const_mul _).mul_const _).1).1
  have hInt_grad : Integrable (fun x ↦ ((U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹) *
      vecOuter (y_dag - G x) (y_dag - G x) *
        (U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹)ᵀ).trace) (bayesianPosterior π₀ Γ G y_dag) := by
    simp only [Matrix.trace, Matrix.diag]
    exact (integrable_sum_finset Finset.univ fun i _ ↦ by
      have hi := hdiag_int i
      rw [temperedPosterior_one] at hi
      refine hi.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [hMt, temperedKernelMatrix_one]; simp only [Matrix.mul_assoc]).1
  have hpt := firstTerm_pointwise_le π₀ hΓ hG hU hU_ae y_dag hInt_log hInt_grad
  rw [pAlphaMeasure_one, integral_dirac, alphaInputDiagnostic_def,
    mul_matrixIntegral_mul _ U_perpᵀ U_perp hInt_diag, trace_matrixIntegral _ hdiag_int,
    temperedPosterior_one]
  refine hpt.trans_eq (congrArg ((C_bar / 2) * ·) (integral_congr_ae (ae_of_all _ fun x ↦ ?_)))
  dsimp only; rw [hMt, temperedKernelMatrix_one]; simp only [Matrix.mul_assoc]

/-- Symmetry of the $\alpha$-LIS input diagnostic matrix $H^\alpha_{X\mid y^\dagger}$. -/
theorem isSymm_alphaInputDiagnostic {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) {Γ : Matrix κ κ ℝ} (hΓ : Γ.IsSymm)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α : ℝ) :
    (alphaInputDiagnostic π₀ Γ G y_dag J α).IsSymm := by
  rw [alphaInputDiagnostic_def]
  refine isSymm_matrixIntegral _ fun x ↦ ?_
  have hΓinv : Γ⁻¹ᵀ = Γ⁻¹ := by rw [Matrix.transpose_nonsing_inv, hΓ.eq]
  have hM := (isSymm_temperedKernelMatrix hΓ y_dag (G x) α).eq
  rw [Matrix.IsSymm]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hΓinv, hM, Matrix.mul_assoc]

/-- Orthogonal-splitting trace identity: for `IsOrthogonalSplit U_r U_perp` and any
$H \in \mathbb{R}^{d_x \times d_x}$,
$\mathrm{Tr}(U_\perp^\top H U_\perp) = \mathrm{Tr}(H) - \mathrm{Tr}(U_r^\top H U_r)$. -/
theorem trace_orth_split_complement {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    (H : Matrix ι ι ℝ) :
    (U_perpᵀ * H * U_perp).trace = H.trace - (U_rᵀ * H * U_r).trace := by
  have h1 : (U_rᵀ * H * U_r).trace = (H * (U_r * U_rᵀ)).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  have h2 : (U_perpᵀ * H * U_perp).trace = (H * (U_perp * U_perpᵀ)).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  have hsum : (U_rᵀ * H * U_r).trace + (U_perpᵀ * H * U_perp).trace = H.trace := by
    rw [h1, h2, ← Matrix.trace_add, ← Matrix.mul_add, hU.mul_transpose_add, Matrix.mul_one]
  linarith

/-- **Ky Fan optimality for $\alpha$-LIS input reduction (`main.tex:1249`)**: for any symmetric
matrix $H \in \mathbb{R}^{d_x \times d_x}$ and $r \le d_x$, minimizing
$\mathrm{Tr}(U_\perp^\top H U_\perp)$ over orthogonal splits `[U_r, U_perp]` is equivalent to
maximizing $\mathrm{Tr}(U_r^\top H U_r)$, bounded by $\sum_{i=1}^r \lambda_i(H)$ and attained by
the $r$ leading eigenvectors. -/
theorem kyFan_alphaInputDiagnostic_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {r : ℕ} (hr : r ≤ Fintype.card ι) :
    (∀ {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] {U_r : Matrix ι (Fin r) ℝ}
      {U_perp : Matrix ι ι₂ ℝ}, IsOrthogonalSplit U_r U_perp →
      (U_rᵀ * H * U_r).trace ≤ ∑ i : Fin r, hH.eigenvalues₀ (Fin.castLE hr i) ∧
      H.trace - ∑ i : Fin r, hH.eigenvalues₀ (Fin.castLE hr i) ≤ (U_perpᵀ * H * U_perp).trace) ∧
    (∃ U_r ∈ Matrix.stiefelMatrixSet ι (Fin r),
      (U_rᵀ * H * U_r).trace = ∑ i : Fin r, hH.eigenvalues₀ (Fin.castLE hr i)) := by
  refine ⟨fun {ι₂} _ _ {U_r U_perp} hU ↦ ?_,
    hH.exists_mem_stiefelMatrixSet_trace_eq_sum_eigenvalues₀ hr⟩
  have hmem : U_r ∈ Matrix.stiefelMatrixSet ι (Fin r) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    exact (isHalfOrthogonal_iff U_r).mp hU.halfOrthogonal_left
  have hle := hH.trace_transpose_mul_le_sum_eigenvalues₀ hr hmem
  exact ⟨hle, by rw [trace_orth_split_complement hU H]; linarith⟩

end FirstTermAndKyFan

/-! ### 3. $\Gamma$-orthogonal projection identities and second-term LSI bound -/

section SecondTermAndGammaProj

/-- Moore–Penrose pseudoinverse formula (`main.tex:1266`): for $\Gamma \succ 0$ and
half-orthogonal $V_s$ ($V_s^\top V_s = I$),
$(V_s V_s^\top \Gamma V_s V_s^\top)^+ = V_s (V_s^\top \Gamma V_s)^{-1} V_s^\top$ and
$P_s = \Gamma^{-1} - (V_s V_s^\top \Gamma V_s V_s^\top)^+$. -/
theorem gammaOrthProj_eq_sub_pinv {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) :
    V_s * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ = (V_s * V_sᵀ * Γ * V_s * V_sᵀ).pinv ∧
      gammaOrthProj Γ V_s = Γ⁻¹ - (V_s * V_sᵀ * Γ * V_s * V_sᵀ).pinv := by
  set B := V_sᵀ * Γ * V_s
  set A := V_s * V_sᵀ * Γ * V_s * V_sᵀ
  set G := V_s * B⁻¹ * V_sᵀ
  have hVtV : V_sᵀ * V_s = 1 := (isHalfOrthogonal_iff V_s).mp hV
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (hV.posDef_conj hΓ).det_pos.ne'
  have hAeq : A = V_s * B * V_sᵀ := by simp only [A, B, Matrix.mul_assoc]
  have hAG : A * G = V_s * V_sᵀ := by
    calc A * G = V_s * B * (V_sᵀ * V_s) * B⁻¹ * V_sᵀ := by simp only [hAeq, G, Matrix.mul_assoc]
      _ = V_s * (B * B⁻¹) * V_sᵀ := by rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V_s * V_sᵀ := by rw [Matrix.mul_nonsing_inv B hBu, Matrix.mul_one]
  have hGA : G * A = V_s * V_sᵀ := by
    calc G * A = V_s * B⁻¹ * (V_sᵀ * V_s) * B * V_sᵀ := by simp only [hAeq, G, Matrix.mul_assoc]
      _ = V_s * (B⁻¹ * B) * V_sᵀ := by rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V_s * V_sᵀ := by rw [Matrix.nonsing_inv_mul B hBu, Matrix.mul_one]
  have hsymVV : (V_s * V_sᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hpinv : G = A.pinv := Matrix.IsMoorePenroseInverse.eq_pinv ⟨by
    rw [hAG, hAeq]
    calc V_s * V_sᵀ * (V_s * B * V_sᵀ) = V_s * (V_sᵀ * V_s) * B * V_sᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V_s * B * V_sᵀ := by rw [hVtV, Matrix.mul_one], by
    rw [hGA]
    calc V_s * V_sᵀ * (V_s * B⁻¹ * V_sᵀ) = V_s * (V_sᵀ * V_s) * B⁻¹ * V_sᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V_s * B⁻¹ * V_sᵀ := by rw [hVtV, Matrix.mul_one], by rw [hAG]; exact hsymVV,
    by rw [hGA]; exact hsymVV⟩
  exact ⟨hpinv, by rw [gammaOrthProj_def, ← hpinv]⟩

/-- Exact complementary-subspace formula for $P_s$ (`rem:tempered:out-α=0-diagnostic`): for
$\Gamma \succ 0$ and orthogonal splitting $[V_s, V_\perp]$,
$P_s = \Gamma^{-1} V_\perp (V_\perp^\top \Gamma^{-1} V_\perp)^{-1} V_\perp^\top \Gamma^{-1}$,
supplying the outer $\Gamma^{-1}$ factors omitted in `main.tex:349`. -/
theorem gammaOrthProj_eq_perp_proj {κ κ₁ κ₂ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {V_s : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ}
    (hV : IsOrthogonalSplit V_s V_perp) :
    gammaOrthProj Γ V_s =
      Γ⁻¹ * V_perp * (V_perpᵀ * Γ⁻¹ * V_perp)⁻¹ * V_perpᵀ * Γ⁻¹ := by
  set P := gammaOrthProj Γ V_s
  set Q := Γ⁻¹ * V_perp * (V_perpᵀ * Γ⁻¹ * V_perp)⁻¹ * V_perpᵀ * Γ⁻¹
  set D := P - Q
  have hΓt : Γ.IsSymm := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.isHermitian
  have hΓinv_t : Γ⁻¹ᵀ = Γ⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.inv.isHermitian.eq
  have hΓinvΓ : Γ⁻¹ * Γ = 1 :=
    Matrix.nonsing_inv_mul Γ (isUnit_iff_ne_zero.mpr hΓ.det_pos.ne')
  have hMpos : (V_perpᵀ * Γ⁻¹ * V_perp).PosDef := hV.halfOrthogonal_right.posDef_conj hΓ.inv
  have hMinv_t : ((V_perpᵀ * Γ⁻¹ * V_perp)⁻¹)ᵀ = (V_perpᵀ * Γ⁻¹ * V_perp)⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hMpos.inv.isHermitian.eq
  have hDt : Dᵀ = D := by
    have hPt : Pᵀ = P := (isSymm_gammaOrthProj hΓt V_s).eq
    have hQt : Qᵀ = Q := by
      simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, hΓinv_t]
      rw [hMinv_t]; simp only [Matrix.mul_assoc]
    simp only [D, Matrix.transpose_sub, hPt, hQt]
  have hDVs : D * Γ * V_s = 0 := by
    have hQVs : Q * Γ * V_s = 0 := by
      calc Q * Γ * V_s = Γ⁻¹ * V_perp * (V_perpᵀ * Γ⁻¹ * V_perp)⁻¹ * V_perpᵀ * (Γ⁻¹ * Γ) * V_s := by
            simp only [Q, Matrix.mul_assoc]
        _ = Γ⁻¹ * V_perp * (V_perpᵀ * Γ⁻¹ * V_perp)⁻¹ * (V_perpᵀ * V_s) := by
            rw [hΓinvΓ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hV.transpose_mul_symm, Matrix.mul_zero]
    rw [Matrix.sub_mul, Matrix.sub_mul, gammaOrthProj_mul_mul_right hΓ hV.halfOrthogonal_left,
      hQVs, sub_zero]
  have hVpD : V_perpᵀ * D = 0 := by
    have hVpP : V_perpᵀ * P = V_perpᵀ * Γ⁻¹ := by
      simp only [P, gammaOrthProj_def, Matrix.mul_sub]
      rw [show V_perpᵀ * (V_s * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ) = 0 by
        calc V_perpᵀ * (V_s * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ)
            = (V_perpᵀ * V_s) * ((V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hV.transpose_mul_symm, Matrix.zero_mul], sub_zero]
    have hVpQ : V_perpᵀ * Q = V_perpᵀ * Γ⁻¹ := by
      calc V_perpᵀ * Q = ((V_perpᵀ * Γ⁻¹ * V_perp) * (V_perpᵀ * Γ⁻¹ * V_perp)⁻¹) *
            (V_perpᵀ * Γ⁻¹) := by
            simp only [Q, Matrix.mul_assoc]
        _ = V_perpᵀ * Γ⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMpos.det_pos.ne'), Matrix.one_mul]
    rw [Matrix.mul_sub, hVpP, hVpQ, sub_self]
  have hD0 : D = 0 := by
    ext i j
    have hvec : ∀ x : κ → ℝ, D *ᵥ x = 0 := fun x ↦ by
      set y := D *ᵥ x
      have hy_perp : V_perpᵀ *ᵥ y = 0 := by rw [Matrix.mulVec_mulVec, hVpD, Matrix.zero_mulVec]
      have hy_Vs : y = V_s *ᵥ (V_sᵀ *ᵥ y) := by
        have h1 : (V_s * V_sᵀ + V_perp * V_perpᵀ) *ᵥ y = y := by
          rw [hV.mul_transpose_add, Matrix.one_mulVec]
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy_perp,
          Matrix.mulVec_zero, add_zero] at h1
        exact h1.symm
      have hq : star y ⬝ᵥ (Γ *ᵥ y) = 0 := by
        calc star y ⬝ᵥ (Γ *ᵥ y) = (D *ᵥ x) ⬝ᵥ (Γ *ᵥ (V_s *ᵥ (V_sᵀ *ᵥ y))) := by
              rw [star_trivial]; nth_rw 2 [hy_Vs]
          _ = x ⬝ᵥ ((Dᵀ * Γ * V_s) *ᵥ (V_sᵀ *ᵥ y)) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm,
                ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                Matrix.mul_assoc]
          _ = 0 := by rw [hDt, hDVs, Matrix.zero_mulVec, dotProduct_zero]
      by_contra hy0; exact (hΓ.dotProduct_mulVec_pos hy0).ne' hq
    simpa [Matrix.mulVec_single] using congrFun (hvec (Pi.single j (1 : ℝ))) i
  exact sub_eq_zero.mp hD0

/-- Whitened specialization ($\Gamma = I$) of $P_s$ (`main.tex:349`):
$P_s = V_\perp V_\perp^\top$ and $P_s^2 = P_s$. -/
theorem gammaOrthProj_one_eq_perp {κ κ₁ κ₂ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {V_s : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ} (hV : IsOrthogonalSplit V_s V_perp) :
    gammaOrthProj (1 : Matrix κ κ ℝ) V_s = V_perp * V_perpᵀ ∧
      gammaOrthProj (1 : Matrix κ κ ℝ) V_s * gammaOrthProj (1 : Matrix κ κ ℝ) V_s =
        gammaOrthProj (1 : Matrix κ κ ℝ) V_s := by
  have hP : gammaOrthProj (1 : Matrix κ κ ℝ) V_s = V_perp * V_perpᵀ := by
    rw [gammaOrthProj_one hV.halfOrthogonal_left]
    exact (eq_sub_of_add_eq' hV.mul_transpose_add).symm
  refine ⟨hP, ?_⟩
  rw [hP]
  calc (V_perp * V_perpᵀ) * (V_perp * V_perpᵀ) = V_perp * (V_perpᵀ * V_perp) * V_perpᵀ := by
        simp only [Matrix.mul_assoc]
    _ = V_perp * V_perpᵀ := by
        rw [(isHalfOrthogonal_iff V_perp).mp hV.halfOrthogonal_right, Matrix.mul_one]

/-- Gradient difference identity (`main.tex:1263-1264`):
$(\Gamma^{-1} - V_s (V_s^\top \Gamma V_s)^{-1} V_s^\top) (y - z) = P_s (y - z)$. -/
theorem grad_log_lik_sub_reduced_eq_gammaOrthProj {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] (Γ : Matrix κ κ ℝ) (V_s : Matrix κ κ₁ ℝ)
    (y z : EuclideanSpace ℝ κ) :
    (Γ⁻¹ - V_s * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ) *ᵥ (y - z) =
      gammaOrthProj Γ V_s *ᵥ (y - z) := by
  rw [gammaOrthProj_def]

/-- Pointwise mutual information $i(x; y_\perp \mid y_s) = \log \frac{\pi(x\mid y)}{\pi(x\mid y_s)}$
in the second term of `eq:diag:two-terms` (`main.tex:1256-1272`). -/
def secondTermLogRatio {ι κ κ₁ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (V_s : Matrix κ κ₁ ℝ)
    (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.log ((gibbsPartition π₀ (anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
        (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y)) /
      gibbsPartition π₀ (anisotropicGaussianPotential Γ G y)) *
    (anisotropicGaussianLikelihood Γ G y x /
      anisotropicGaussianLikelihood (V_sᵀ * Γ * V_s)
        (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y) x))

theorem secondTermLogRatio_def {ι κ κ₁ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (V_s : Matrix κ κ₁ ℝ)
    (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    secondTermLogRatio π₀ Γ G V_s y x =
      Real.log ((gibbsPartition π₀ (anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
            (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y)) /
          gibbsPartition π₀ (anisotropicGaussianPotential Γ G y)) *
        (anisotropicGaussianLikelihood Γ G y x /
          anisotropicGaussianLikelihood (V_sᵀ * Γ * V_s)
            (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y) x)) := by rfl

/-- Under `JointSubspaceLSI π₀ Γ G C_bar` (`ass:joint`, `cor:joint`), the reduced Bayesian
posterior conditioned on `V_sᵀ y` satisfies the logarithmic Sobolev inequality with constant
`C_bar` for `evidenceMeasure π₀ Γ G`-almost every observation `y`. -/
theorem ae_logSobolevInequality_reducedPosterior_of_jointSubspaceLSI
    {ι κ κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    [IsFiniteMeasure (bayesianJointMeasure π₀ Γ G)]
    {C_bar : ℝ} (hLSI : JointSubspaceLSI π₀ Γ G C_bar)
    {V_s : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ} (hV : IsOrthogonalSplit V_s V_perp) :
    ∀ᵐ y ∂(evidenceMeasure π₀ Γ G),
      (bayesianPosterior π₀ (V_sᵀ * Γ * V_s) (fun z ↦ V_sᵀ.toEuclideanLin (G z))
        (V_sᵀ.toEuclideanLin y)).LogSobolevInequality C_bar := by
  have hV' := (isOrthogonalSplit_iff V_s V_perp).mp hV
  have hjoint_ae := ((jointSubspaceLSI_iff π₀ Γ G C_bar).mp hLSI
    ).ae_condDistrib_left_given_transpose_mul_right V_s V_perp hV'.1 hV'.2.1 hV'.2.2.1 hV'.2.2.2
  have hR : (V_sᵀ * Γ * V_s).PosDef := hV.halfOrthogonal_left.posDef_conj hΓ
  have hVs_m : Measurable V_sᵀ.toEuclideanLin :=
    V_sᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hVsG : Measurable (fun z ↦ V_sᵀ.toEuclideanLin (G z)) := hVs_m.comp hG
  set P := π₀.prod (multivariateGaussian (0 : EuclideanSpace ℝ κ) Γ)
  set W₁ : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ₁ :=
    fun p ↦ V_sᵀ.toEuclideanLin p.2
  have hW_law : P.map W₁ = multivariateGaussian (0 : EuclideanSpace ℝ κ₁) (V_sᵀ * Γ * V_s) := by
    rw [show P.map W₁ = (P.map Prod.snd).map V_sᵀ.toEuclideanLin from
      (Measure.map_map hVs_m measurable_snd).symm, Measure.map_snd_prod, measure_univ, one_smul]
    simpa [Matrix.transpose_transpose] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ κ) hΓ.posSemidef
        V_sᵀ (0 : EuclideanSpace ℝ κ₁)
  have hind : IndepFun (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → _) W₁ P := by
    have hprod : IndepFun (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → _) Prod.snd P :=
      (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable).mpr (by simp [P, Measure.map_fst_prod, Measure.map_snd_prod])
    exact hprod.comp measurable_id hVs_m
  have hcond_eq := condDistrib_eq_anisotropicGibbsPosteriorKernel (P := P) (π₀ := π₀) hR hVsG
    measurable_fst (hVs_m.comp measurable_snd) (by simp [P, Measure.map_fst_prod]) hW_law hind
  set φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ →
      WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
    fun p ↦ WithLp.toLp 2 (p.1, G p.1 + p.2)
  have hφ_m : Measurable φ := by fun_prop
  have hmap_eq : (bayesianJointMeasure π₀ Γ G).map (fun z ↦ V_sᵀ.toEuclideanLin z.snd) =
      P.map (fun p ↦ V_sᵀ.toEuclideanLin (G p.1) + W₁ p) := by
    rw [bayesianJointMeasure_def, Measure.map_map (by fun_prop) hφ_m]
    congr 1; ext p; simp [φ, W₁]
  have hcd_ae : condDistrib (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ z.fst)
      (fun z ↦ V_sᵀ.toEuclideanLin z.snd) (bayesianJointMeasure π₀ Γ G) =ᵐ[
        P.map (fun p ↦ V_sᵀ.toEuclideanLin (G p.1) + W₁ p)]
      condDistrib Prod.fst (fun p ↦ V_sᵀ.toEuclideanLin (G p.1) + W₁ p) P := by
    have hcd_subst : ∀ (μ : Measure (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)))
        [IsFiniteMeasure μ], μ = P.map φ →
        condDistrib (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ z.fst)
          (fun z ↦ V_sᵀ.toEuclideanLin z.snd) μ =
        condDistrib (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ z.fst)
          (fun z ↦ V_sᵀ.toEuclideanLin z.snd) (P.map φ) := by
      rintro μ _ rfl; rfl
    have hcm := condDistrib_map (ν := P) (f := φ)
      (X := fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ V_sᵀ.toEuclideanLin z.snd)
      (Y := fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ z.fst)
      (by fun_prop) (by fun_prop) hφ_m.aemeasurable
    have hmap_phi : Measure.map ((fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦
        V_sᵀ.toEuclideanLin z.snd) ∘ φ) P =
        P.map (fun p ↦ V_sᵀ.toEuclideanLin (G p.1) + W₁ p) := by
      congr 1; ext p; simp [φ, W₁]
    rw [hmap_phi] at hcm
    rw [hcd_subst (bayesianJointMeasure π₀ Γ G) (bayesianJointMeasure_def π₀ Γ G)]
    refine hcm.trans (ae_of_all _ fun y_s ↦ ?_)
    have heq1 : (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦
        V_sᵀ.toEuclideanLin z.snd) ∘ φ = fun p ↦ V_sᵀ.toEuclideanLin (G p.1) + W₁ p := by
      ext p; simp [φ, W₁]
    have heq2 : (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ z.fst) ∘ φ =
        Prod.fst := by ext p; rfl
    rw [heq1, heq2]
  rw [hmap_eq] at hjoint_ae
  have hev_map : (evidenceMeasure π₀ Γ G).map V_sᵀ.toEuclideanLin =
      P.map (fun p ↦ V_sᵀ.toEuclideanLin (G p.1) + W₁ p) := by
    rw [evidenceMeasure_def, Measure.map_map hVs_m
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).continuous.measurable]
    exact hmap_eq
  refine ae_of_ae_map (p := fun y_s ↦ (bayesianPosterior π₀ (V_sᵀ * Γ * V_s)
    (fun z ↦ V_sᵀ.toEuclideanLin (G z)) y_s).LogSobolevInequality C_bar) hVs_m.aemeasurable ?_
  rw [hev_map]
  filter_upwards [hjoint_ae, hcd_ae, hcond_eq] with y_s hlsi_s hcd_s hks
  have h1 : condDistrib (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ z.fst)
      (fun z ↦ V_sᵀ.toEuclideanLin z.snd) (bayesianJointMeasure π₀ Γ G) y_s =
      bayesianPosterior π₀ (V_sᵀ * Γ * V_s) (fun z ↦ V_sᵀ.toEuclideanLin (G z)) y_s := by
    dsimp only [W₁] at hcd_s
    simp only [Function.comp_apply] at hks
    rw [hcd_s, hks, anisotropicGibbsPosteriorKernel_apply, bayesianPosterior_def]
  rwa [h1] at hlsi_s

private theorem secondTerm_pointwise_le {ι κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    {C_bar : ℝ} (y : EuclideanSpace ℝ κ)
    (hlsi_y : (bayesianPosterior π₀ (V_sᵀ * Γ * V_s) (fun z ↦ V_sᵀ.toEuclideanLin (G z))
      (V_sᵀ.toEuclideanLin y)).LogSobolevInequality C_bar)
    (hInt_grad : Integrable (fun x ↦ (((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s) *
      vecOuter (y - G x) (y - G x) * ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s)ᵀ).trace)
      (bayesianPosterior π₀ Γ G y)) :
    ∫ x, secondTermLogRatio π₀ Γ G V_s y x ∂(bayesianPosterior π₀ Γ G y) ≤
      (C_bar / 2) * ∫ x, (((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s) *
        vecOuter (y - G x) (y - G x) * ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s)ᵀ).trace
        ∂(bayesianPosterior π₀ Γ G y) := by
  have hG_m : Measurable G := hG.continuous.measurable
  have hΓt : Γ.IsSymm := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.isHermitian
  have hR : (V_sᵀ * Γ * V_s).PosDef := hV.posDef_conj hΓ
  have hRt : (V_sᵀ * Γ * V_s).IsSymm := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian
  have hVsG_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V_sᵀ.toEuclideanLin (G z)) :=
    V_sᵀ.toEuclideanLin.toContinuousLinearMap.contDiff.comp hG
  set μs := bayesianPosterior π₀ (V_sᵀ * Γ * V_s) (fun z ↦ V_sᵀ.toEuclideanLin (G z))
    (V_sᵀ.toEuclideanLin y)
  have : IsProbabilityMeasure μs := by
    rw [show μs = gibbsPosterior π₀ (anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
      (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y)) from bayesianPosterior_def ..]
    exact isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential hR.posSemidef
      hVsG_cd.continuous.measurable _
  set Z := gibbsPartition π₀ (anisotropicGaussianPotential Γ G y)
  set Zs := gibbsPartition π₀ (anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
    (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y))
  have hZpos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hΓ.posSemidef hG_m y
  have hZspos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hR.posSemidef
    hVsG_cd.continuous.measurable (V_sᵀ.toEuclideanLin y)
  set h : EuclideanSpace ℝ ι → ℝ := fun x ↦
    (Zs / Z) * (anisotropicGaussianLikelihood Γ G y x /
      anisotropicGaussianLikelihood (V_sᵀ * Γ * V_s)
        (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y) x)
  have hpot_diff : ∀ x, anisotropicGaussianPotential Γ G y x -
      anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
        (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y) x =
      2⁻¹ * ⟪y - G x, (gammaOrthProj Γ V_s).toEuclideanLin (y - G x)⟫_ℝ := fun x ↦ by
    rw [anisotropicGaussianPotential_apply, anisotropicGaussianPotential_apply, gammaOrthProj_def]
    have hsub : V_sᵀ.toEuclideanLin y - V_sᵀ.toEuclideanLin (G x) = V_sᵀ.toEuclideanLin (y - G x) :=
      (map_sub _ _ _).symm
    have hterm : ⟪V_sᵀ.toEuclideanLin (y - G x),
        (V_sᵀ * Γ * V_s)⁻¹.toEuclideanLin (V_sᵀ.toEuclideanLin (y - G x))⟫_ℝ =
        ⟪y - G x, (V_s * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ).toEuclideanLin (y - G x)⟫_ℝ := by
      rw [Matrix.mul_assoc V_s, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, LinearMap.comp_apply]
      simpa [Matrix.transpose_transpose] using inner_toEuclideanLin_adj V_sᵀ (y - G x)
        ((V_sᵀ * Γ * V_s)⁻¹.toEuclideanLin (V_sᵀ.toEuclideanLin (y - G x)))
    rw [hsub, hterm, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, inner_sub_right]; ring
  have hh_exp : ∀ x, h x = (Zs / Z) * Real.exp (-(2⁻¹ * ⟪y - G x,
      (gammaOrthProj Γ V_s).toEuclideanLin (y - G x)⟫_ℝ)) := fun x ↦ by
    simp only [h, anisotropicGaussianLikelihood_apply, ← Real.exp_sub]
    congr 2; linarith [hpot_diff x]
  have hh_pos : ∀ x, 0 < h x := fun x ↦ by
    rw [hh_exp]; exact mul_pos (div_pos hZspos hZpos) (Real.exp_pos _)
  have hh_le : ∀ x, h x ≤ Zs / Z := fun x ↦ by
    rw [hh_exp]
    have hq : 0 ≤ ⟪y - G x, (gammaOrthProj Γ V_s).toEuclideanLin (y - G x)⟫_ℝ := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
      exact (posSemidef_gammaOrthProj hΓ hV).dotProduct_mulVec_nonneg (y - G x).ofLp
    have hexp : Real.exp (-(2⁻¹ * ⟪y - G x, (gammaOrthProj Γ V_s).toEuclideanLin (y - G x)⟫_ℝ))
        ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [div_pos hZspos hZpos]
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := by
    rw [funext hh_exp]
    have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ y - G x) := contDiff_const.sub hG
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
      (hsub.inner ℝ ((gammaOrthProj Γ V_s).toEuclideanLin.toContinuousLinearMap.contDiff.comp
        hsub))).neg)
  have hchange : ∀ φ : EuclideanSpace ℝ ι → ℝ,
      ∫ x, h x * φ x ∂μs = ∫ x, φ x ∂(bayesianPosterior π₀ Γ G y) := fun φ ↦ by
    rw [bayesianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def]
    simp_rw [← gibbsDensity_def]
    rw [integral_withDensity_eq_integral_toReal_smul
      ((measurable_gibbsDensity π₀ (measurable_anisotropicGaussianPotential Γ hG_m y)
        ).ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hμs : μs = π₀.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity π₀
        (anisotropicGaussianPotential (V_sᵀ * Γ * V_s) (fun z ↦ V_sᵀ.toEuclideanLin (G z))
          (V_sᵀ.toEuclideanLin y)) x)) := by
      simp only [μs, bayesianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def,
        gibbsDensity_def]
    rw [hμs, integral_withDensity_eq_integral_toReal_smul
      ((measurable_gibbsDensity π₀ (measurable_anisotropicGaussianPotential _
        hVsG_cd.continuous.measurable _)).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [gibbsDensity_apply, gibbsDensity_apply,
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZspos.le) (Real.exp_pos _).le)]
    simp only [h, smul_eq_mul, anisotropicGaussianLikelihood_apply, Z, Zs]
    have he := (Real.exp_pos (-anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
      (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y) x)).ne'
    field_simp [hZpos.ne', hZspos.ne', he]
  have hh_one : ∫ x, h x ∂μs = 1 := by
    have : IsProbabilityMeasure (bayesianPosterior π₀ Γ G y) := by
      rw [bayesianPosterior_def]
      exact isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential hΓ.posSemidef hG_m y
    simpa [probReal_univ] using hchange (fun _ ↦ 1)
  have hfd_sq : ∀ x, ‖fderiv ℝ (fun z ↦ Real.log (h z)) x‖ ^ 2 =
      (((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s) * vecOuter (y - G x) (y - G x) *
        ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s)ᵀ).trace := fun x ↦ by
    have hlog : (fun z ↦ Real.log (h z)) = fun z ↦
        Real.log (Zs / Z) + (-anisotropicGaussianPotential Γ G y z) -
          (-anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
            (fun w ↦ V_sᵀ.toEuclideanLin (G w)) (V_sᵀ.toEuclideanLin y) z) := by
      ext z
      rw [hh_exp z, Real.log_mul (div_pos hZspos hZpos).ne' (Real.exp_pos _).ne',
        Real.log_exp, ← hpot_diff z]; ring
    rw [hlog]
    have hJ : jacobianMatrix (fun w ↦ V_sᵀ.toEuclideanLin (G w)) x = V_sᵀ * jacobianMatrix G x := by
      have h1 : HasFDerivAt (fun w ↦ V_sᵀ.toEuclideanLin (G w))
          (V_sᵀ.toEuclideanLin.toContinuousLinearMap.comp
            (jacobianMatrix G x).toEuclideanLin.toContinuousLinearMap) x :=
        V_sᵀ.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp x (by
          have hfd := (hG.differentiable (by simp) x).hasFDerivAt
          have heq : fderiv ℝ G x = (jacobianMatrix G x).toEuclideanLin.toContinuousLinearMap :=
            ContinuousLinearMap.ext fun v ↦ by
              rw [jacobianMatrix_def]
              exact (LinearMap.congr_fun
                (Matrix.toEuclideanLin.apply_symm_apply (fderiv ℝ G x).toLinearMap) v).symm
          rwa [heq] at hfd)
      exact jacobianMatrix_eq_of_hasFDerivAt h1 (by ext v; simp [Matrix.toLpLin_mul_same])
    have hfd : HasFDerivAt (fun z ↦ Real.log (Zs / Z) + (-anisotropicGaussianPotential Γ G y z) -
        (-anisotropicGaussianPotential (V_sᵀ * Γ * V_s) (fun w ↦ V_sᵀ.toEuclideanLin (G w))
          (V_sᵀ.toEuclideanLin y) z))
        ((0 + innerSL ℝ (((jacobianMatrix G x)ᵀ * Γ⁻¹).toEuclideanLin (y - G x))) -
          innerSL ℝ (((jacobianMatrix (fun w ↦ V_sᵀ.toEuclideanLin (G w)) x)ᵀ *
            (V_sᵀ * Γ * V_s)⁻¹).toEuclideanLin
            (V_sᵀ.toEuclideanLin y - V_sᵀ.toEuclideanLin (G x)))) x :=
      ((hasFDerivAt_const (Real.log (Zs / Z)) x).add
        (hasFDerivAt_neg_anisotropicGaussianPotential hΓt y (hG.differentiable (by simp) x))).sub
        (hasFDerivAt_neg_anisotropicGaussianPotential hRt (V_sᵀ.toEuclideanLin y)
          (hVsG_cd.differentiable (by simp) x))
    rw [hfd.fderiv]
    have hclm : (0 + innerSL ℝ (((jacobianMatrix G x)ᵀ * Γ⁻¹).toEuclideanLin (y - G x))) -
        innerSL ℝ (((jacobianMatrix (fun w ↦ V_sᵀ.toEuclideanLin (G w)) x)ᵀ *
          (V_sᵀ * Γ * V_s)⁻¹).toEuclideanLin
          (V_sᵀ.toEuclideanLin y - V_sᵀ.toEuclideanLin (G x))) =
        innerSL ℝ (((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s).toEuclideanLin (y - G x)) := by
      rw [zero_add, hJ, ← map_sub (innerSL ℝ), Matrix.transpose_mul, Matrix.transpose_transpose,
        ← map_sub V_sᵀ.toEuclideanLin]
      congr 1
      rw [gammaOrthProj_def, Matrix.mul_sub, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]
      congr 1; simp only [Matrix.mul_assoc, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hclm, norm_innerSL_eq, trace_mul_vecOuter_mul_transpose]
  have hh_grad : Integrable (fun x ↦ h x * ‖fderiv ℝ (fun z ↦ Real.log (h z)) x‖ ^ 2) μs := by
    simp_rw [hfd_sq]
    have hL_int := integrable_mul_likelihood_of_bayesianPosterior hΓ.posSemidef hG_m y hInt_grad
    have hμs : μs = π₀.withDensity (fun x ↦ ((gibbsDensity π₀ (anisotropicGaussianPotential
        (V_sᵀ * Γ * V_s) (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y))
        x).toNNReal : ℝ≥0∞)) := by
      simp only [μs, bayesianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def,
        gibbsDensity_def]; rfl
    rw [hμs, integrable_withDensity_iff_integrable_smul₀ ((measurable_gibbsDensity π₀
      (measurable_anisotropicGaussianPotential _ hVsG_cd.continuous.measurable _)
      ).real_toNNReal.aemeasurable)]
    refine (hL_int.const_mul Z⁻¹).congr (ae_of_all _ fun x ↦ ?_)
    simp only [NNReal.smul_def, smul_eq_mul, gibbsDensity_apply, h,
      anisotropicGaussianLikelihood_apply]
    rw [Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hZspos.le) (Real.exp_pos _).le)]
    have he := (Real.exp_pos (-anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
      (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y) x)).ne'
    field_simp [hZpos.ne', hZspos.ne', he]; rfl
  have hbd := hlsi_y.integral_mul_log_le_half_mul_integral_mul_norm_fderiv_log_sq
    hh_cd hh_pos ((integrable_const (Zs / Z)).mono' hh_cd.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hh_pos x).le]; exact hh_le x))
    (integrable_mul_log_of_pos_le hh_cd.continuous.measurable hh_pos hh_le) hh_grad hh_one
  simp_rw [hfd_sq] at hbd
  rw [← hchange (secondTermLogRatio π₀ Γ G V_s y), ← hchange]
  simpa only [secondTermLogRatio_def, h] using hbd

/-- **Second-term LSI bound (`main.tex:1256-1277`)**: under `JointSubspaceLSI π₀ Γ G C_bar`
(`ass:joint`, `cor:joint`), smooth forward model `G`, $\Gamma \succ 0$, and orthogonal output
splitting `[V_s, V_perp]`, the expected output mutual information term in `eq:diag:two-terms`
is bounded above by $\frac{\bar{C}}{2} J_\alpha(V_s)$ for all $\alpha \in [0, 1)$. -/
theorem secondTerm_le_half_mul_outputObjectiveJ {ι κ κ₁ κ₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    [IsFiniteMeasure (bayesianJointMeasure π₀ Γ G)]
    {C_bar : ℝ} (hLSI : JointSubspaceLSI π₀ Γ G C_bar)
    {V_s : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ} (hV : IsOrthogonalSplit V_s V_perp)
    (y_dag : EuclideanSpace ℝ κ) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    (hInt_obj : ∀ i : ι, Integrable (fun x ↦ ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s *
      temperedKernelMatrix Γ y_dag (G x) α * gammaOrthProj Γ V_s * jacobianMatrix G x) i i)
      (temperedPosterior π₀ Γ G y_dag α))
    (hInt_grad : ∀ y, Integrable (fun x ↦
      ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s * vecOuter (y - G x) (y - G x) *
        gammaOrthProj Γ V_s * jacobianMatrix G x).trace) (bayesianPosterior π₀ Γ G y))
    (hInt_lhs : Integrable (fun y ↦ ∫ x, secondTermLogRatio π₀ Γ G V_s y x
      ∂(bayesianPosterior π₀ Γ G y)) (pAlphaMeasure π₀ Γ G y_dag α)) :
    ∫ y, (∫ x, secondTermLogRatio π₀ Γ G V_s y x ∂(bayesianPosterior π₀ Γ G y))
        ∂(pAlphaMeasure π₀ Γ G y_dag α) ≤
      (C_bar / 2) * outputObjectiveJ π₀ Γ G y_dag (jacobianMatrix G) α V_s := by
  have hΓt : Γ.IsSymm := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.isHermitian
  have hPs_t : (gammaOrthProj Γ V_s)ᵀ = gammaOrthProj Γ V_s := (isSymm_gammaOrthProj hΓt V_s).eq
  set M : EuclideanSpace ℝ ι → Matrix ι κ ℝ := fun x ↦ (jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s
  have hMt : ∀ x, (M x)ᵀ = gammaOrthProj Γ V_s * jacobianMatrix G x := fun x ↦ by
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hPs_t]
  have hM_cont : ∀ i k, Continuous (fun x ↦ M x i k) := fun i k ↦ by
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_sum_finset _ fun l _ ↦
      (continuous_jacobianMatrix_entry hG l i).mul continuous_const
  have hae_ev := ae_logSobolevInequality_reducedPosterior_of_jointSubspaceLSI π₀ hΓ
    hG.continuous.measurable hLSI hV
  have hae_pAlpha : ∀ᵐ y ∂(pAlphaMeasure π₀ Γ G y_dag α),
      (bayesianPosterior π₀ (V_sᵀ * Γ * V_s) (fun z ↦ V_sᵀ.toEuclideanLin (G z))
        (V_sᵀ.toEuclideanLin y)).LogSobolevInequality C_bar := by
    by_cases hα0 : α = 0
    · subst hα0; rwa [pAlphaMeasure_zero]
    · rw [pAlphaMeasure_of_mem_Ioo π₀ Γ G y_dag ⟨lt_of_le_of_ne hα.1 (Ne.symm hα0), hα.2⟩,
        weightedGibbsPosterior_def]
      exact (MeasureTheory.withDensity_absolutelyContinuous _ _) hae_ev
  have hgrad_M : ∀ y, Integrable (fun x ↦ (M x * vecOuter (y - G x) (y - G x) * (M x)ᵀ).trace)
      (bayesianPosterior π₀ Γ G y) := fun y ↦
    (hInt_grad y).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [hMt]; simp only [M, Matrix.mul_assoc])
  have hobj_tr : Integrable (fun x ↦ (M x * temperedKernelMatrix Γ y_dag (G x) α * (M x)ᵀ).trace)
      (temperedPosterior π₀ Γ G y_dag α) := by
    simp only [Matrix.trace, Matrix.diag]
    exact (integrable_sum_finset Finset.univ fun i _ ↦
      (hInt_obj i).congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [hMt]; simp only [M, Matrix.mul_assoc])).1
  have ⟨hRHS_int, hRHS_eq⟩ := integral_trace_quad_bayesianPosterior_pAlpha_eq π₀ hΓ hG.continuous
    y_dag ⟨hα.1, hα.2.le⟩ M hM_cont hgrad_M hobj_tr
  calc ∫ y, (∫ x, secondTermLogRatio π₀ Γ G V_s y x ∂(bayesianPosterior π₀ Γ G y))
          ∂(pAlphaMeasure π₀ Γ G y_dag α)
      ≤ ∫ y, (C_bar / 2) * (∫ x, (M x * vecOuter (y - G x) (y - G x) * (M x)ᵀ).trace
          ∂(bayesianPosterior π₀ Γ G y)) ∂(pAlphaMeasure π₀ Γ G y_dag α) :=
        integral_mono_ae hInt_lhs (hRHS_int.const_mul (C_bar / 2))
          (hae_pAlpha.mono fun y hy ↦
            secondTerm_pointwise_le π₀ hΓ hG hV.halfOrthogonal_left y hy (hgrad_M y))
    _ = (C_bar / 2) * ∫ y, (∫ x, (M x * vecOuter (y - G x) (y - G x) * (M x)ᵀ).trace
          ∂(bayesianPosterior π₀ Γ G y)) ∂(pAlphaMeasure π₀ Γ G y_dag α) := integral_const_mul _ _
    _ = (C_bar / 2) * outputObjectiveJ π₀ Γ G y_dag (jacobianMatrix G) α V_s := by
        rw [hRHS_eq, outputObjectiveJ_def, trace_matrixIntegral _ hInt_obj]
        congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [hMt]; simp only [M, Matrix.mul_assoc]

/-- **Second-term LSI bound at $\alpha = 1$ (DB-LIS endpoint, `main.tex:346-354, 1256-1277`)**:
at $\alpha = 1$ ($p_1 = \delta_{y^\dagger}$), whenever the reduced posterior conditioned on
$V_s^\top y^\dagger$ satisfies the logarithmic Sobolev inequality with constant $\bar{C}$
(as guaranteed for `evidenceMeasure`-a.e. $y^\dagger$ by `cor:joint`), the second-term output
KL contribution is bounded by $\frac{\bar{C}}{2} J_1(V_s)$. -/
theorem secondTerm_le_half_mul_outputObjectiveJ_one {ι κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    {C_bar : ℝ} (y_dag : EuclideanSpace ℝ κ)
    (hlsi_y : (bayesianPosterior π₀ (V_sᵀ * Γ * V_s) (fun z ↦ V_sᵀ.toEuclideanLin (G z))
      (V_sᵀ.toEuclideanLin y_dag)).LogSobolevInequality C_bar)
    (hInt_obj : ∀ i : ι, Integrable (fun x ↦ ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s *
      temperedKernelMatrix Γ y_dag (G x) 1 * gammaOrthProj Γ V_s * jacobianMatrix G x) i i)
      (temperedPosterior π₀ Γ G y_dag 1)) :
    ∫ y, (∫ x, secondTermLogRatio π₀ Γ G V_s y x ∂(bayesianPosterior π₀ Γ G y))
        ∂(pAlphaMeasure π₀ Γ G y_dag 1) ≤
      (C_bar / 2) * outputObjectiveJ π₀ Γ G y_dag (jacobianMatrix G) 1 V_s := by
  have hΓt : Γ.IsSymm := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.isHermitian
  have hPs_t : (gammaOrthProj Γ V_s)ᵀ = gammaOrthProj Γ V_s := (isSymm_gammaOrthProj hΓt V_s).eq
  have hMt : ∀ x, ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s)ᵀ =
      gammaOrthProj Γ V_s * jacobianMatrix G x := fun x ↦ by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPs_t]
  have hInt_grad : Integrable (fun x ↦ (((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s) *
      vecOuter (y_dag - G x) (y_dag - G x) *
        ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s)ᵀ).trace)
      (bayesianPosterior π₀ Γ G y_dag) := by
    simp only [Matrix.trace, Matrix.diag]
    exact (integrable_sum_finset Finset.univ fun i _ ↦ by
      have hi := hInt_obj i
      rw [temperedPosterior_one] at hi
      refine hi.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [hMt, temperedKernelMatrix_one]; simp only [Matrix.mul_assoc]).1
  have hpt := secondTerm_pointwise_le π₀ hΓ hG hV y_dag hlsi_y hInt_grad
  rw [pAlphaMeasure_one, integral_dirac, outputObjectiveJ_def, trace_matrixIntegral _ hInt_obj,
    temperedPosterior_one]
  refine hpt.trans_eq (congrArg ((C_bar / 2) * ·) (integral_congr_ae (ae_of_all _ fun x ↦ ?_)))
  dsimp only; rw [hMt, temperedKernelMatrix_one]; simp only [Matrix.mul_assoc]

/-- **Evidence-a.e. second-term LSI bound at $\alpha = 1$ (`main.tex:283-303, 346-354,
1256-1277`)**: under `JointSubspaceLSI π₀ Γ G C_bar` (`ass:joint`, `cor:joint`), the $\alpha = 1$
(DB-LIS) second-term bound $\le \frac{\bar{C}}{2} J_1(V_s)$ holds for `evidenceMeasure π₀ Γ G`-a.e.
observation $y^\dagger$. -/
theorem ae_secondTerm_le_half_mul_outputObjectiveJ_one {ι κ κ₁ κ₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    [IsFiniteMeasure (bayesianJointMeasure π₀ Γ G)]
    {C_bar : ℝ} (hLSI : JointSubspaceLSI π₀ Γ G C_bar)
    {V_s : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ} (hV : IsOrthogonalSplit V_s V_perp) :
    ∀ᵐ y_dag ∂(evidenceMeasure π₀ Γ G),
      (∀ i : ι, Integrable (fun x ↦ ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s *
        temperedKernelMatrix Γ y_dag (G x) 1 * gammaOrthProj Γ V_s * jacobianMatrix G x) i i)
        (temperedPosterior π₀ Γ G y_dag 1)) →
      ∫ y, (∫ x, secondTermLogRatio π₀ Γ G V_s y x ∂(bayesianPosterior π₀ Γ G y))
          ∂(pAlphaMeasure π₀ Γ G y_dag 1) ≤
        (C_bar / 2) * outputObjectiveJ π₀ Γ G y_dag (jacobianMatrix G) 1 V_s :=
  (ae_logSobolevInequality_reducedPosterior_of_jointSubspaceLSI π₀ hΓ hG.continuous.measurable
    hLSI hV).mono fun y_dag hlsi_y hInt_obj ↦
      secondTerm_le_half_mul_outputObjectiveJ_one π₀ hΓ hG hV.halfOrthogonal_left y_dag hlsi_y
        hInt_obj

end SecondTermAndGammaProj

/-! ### 4. Remark 3 specializations and errata witnesses -/

section Remark3AndErrata

/-- Remark 3 (`rem:tempered:out-α=0-diagnostic`, $\alpha = 0$ input specialization):
$H^0_{\bar{X}\mid y^\dagger} = H_{\bar{X}}$ (data-free LIS). -/
theorem whitenedAlphaInputDiagnostic_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ)
    (hInt : ∀ i j, Integrable (fun x ↦ ((J x)ᵀ * Γ⁻¹ * J x) i j) π₀) :
    whitenedAlphaInputDiagnostic π₀ hΓ₀ Γ G y_dag J 0 =
      dflisInputDiagnostic π₀ Γ₀ Γ J := by
  have hΓinvΓ : Γ⁻¹ * Γ = 1 :=
    Matrix.nonsing_inv_mul Γ (isUnit_iff_ne_zero.mpr hΓ.det_pos.ne')
  rw [whitenedAlphaInputDiagnostic_def, alphaInputDiagnostic_def, temperedPosterior_zero,
    dflisInputDiagnostic_def]
  have hcongr : (fun x ↦ (J x)ᵀ * Γ⁻¹ * temperedKernelMatrix Γ y_dag (G x) 0 * Γ⁻¹ * J x) =
      fun x ↦ (J x)ᵀ * Γ⁻¹ * J x := by
    ext x i j
    simp only [temperedKernelMatrix_zero]
    rw [Matrix.mul_assoc ((J x)ᵀ) Γ⁻¹ Γ, hΓinvΓ, Matrix.mul_one]
  rw [hcongr, mul_matrixIntegral_mul π₀ (CFC.sqrt Γ₀) (CFC.sqrt Γ₀) hInt]
  congr 1; ext x i j; simp only [Matrix.mul_assoc]

/-- Remark 3 (`rem:tempered:out-α=0-diagnostic`, $\alpha = 1$ input specialization):
$H^1_{\bar{X}\mid y^\dagger} = H_{\bar{X}\mid y^\dagger}$ (data-based LIS). -/
theorem whitenedAlphaInputDiagnostic_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι))
    {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ)
    (hInt : ∀ i j, Integrable (fun x ↦
      ((J x)ᵀ * Γ⁻¹ * vecOuter (y_dag - G x) (y_dag - G x) * Γ⁻¹ * J x) i j)
      (bayesianPosterior π₀ Γ G y_dag)) :
    whitenedAlphaInputDiagnostic π₀ hΓ₀ Γ G y_dag J 1 =
      dblisInputDiagnostic π₀ Γ₀ Γ G y_dag J := by
  rw [whitenedAlphaInputDiagnostic_def, alphaInputDiagnostic_def, temperedPosterior_one,
    dblisInputDiagnostic_def]
  simp_rw [temperedKernelMatrix_one]
  rw [mul_matrixIntegral_mul _ (CFC.sqrt Γ₀) (CFC.sqrt Γ₀) hInt]
  congr 1; ext x i j; simp only [Matrix.mul_assoc]

/-- Remark 3 (`rem:tempered:out-α=0-diagnostic`, $\alpha = 0, \Gamma = I$ output specialization):
$J_0(V_s) = \mathrm{Tr}(V_\perp^\top [\int J(x) J(x)^\top\,\mathrm{d}\pi_0(x)] V_\perp)
= \mathrm{Tr}(V_\perp^\top H_{\bar{Y}} V_\perp)$, with **no** stray $\bar{C}/2$ factor. -/
theorem outputObjectiveJ_zero_one {ι κ κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ)
    {V_s : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ} (hV : IsOrthogonalSplit V_s V_perp)
    (hInt_JJ : ∀ i j, Integrable (fun x ↦ (J x * (J x)ᵀ) i j) π₀)
    (hInt_lhs : ∀ i : ι, Integrable (fun x ↦
      ((J x)ᵀ * gammaOrthProj (1 : Matrix κ κ ℝ) V_s * (1 : Matrix κ κ ℝ) *
        gammaOrthProj (1 : Matrix κ κ ℝ) V_s * J x) i i) π₀) :
    outputObjectiveJ π₀ (1 : Matrix κ κ ℝ) G y_dag J 0 V_s =
        (V_perpᵀ * matrixIntegral π₀ (fun x ↦ J x * (J x)ᵀ) * V_perp).trace ∧
      outputObjectiveJ π₀ (1 : Matrix κ κ ℝ) G y_dag J 0 V_s =
        (V_perpᵀ * dflisOutputDiagnostic π₀ (1 : Matrix ι ι ℝ) Matrix.PosDef.one J *
          V_perp).trace := by
  have ⟨hP, hPP⟩ := gammaOrthProj_one_eq_perp hV
  have hmain : outputObjectiveJ π₀ (1 : Matrix κ κ ℝ) G y_dag J 0 V_s =
      (V_perpᵀ * matrixIntegral π₀ (fun x ↦ J x * (J x)ᵀ) * V_perp).trace := by
    rw [outputObjectiveJ_def, temperedPosterior_zero]
    simp_rw [temperedKernelMatrix_zero]
    rw [trace_matrixIntegral π₀ hInt_lhs, mul_matrixIntegral_mul π₀ V_perpᵀ V_perp hInt_JJ]
    have hInt_rhs : ∀ i : κ₂, Integrable (fun x ↦ (V_perpᵀ * (J x * (J x)ᵀ) * V_perp) i i) π₀ :=
      fun i ↦ by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        exact (integrable_sum_finset Finset.univ fun l _ ↦
          (integrable_sum_finset Finset.univ fun k _ ↦
            ((hInt_JJ k l).const_mul _).mul_const _).1).1
    rw [trace_matrixIntegral π₀ hInt_rhs]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hstep : (J x)ᵀ * gammaOrthProj (1 : Matrix κ κ ℝ) V_s * (1 : Matrix κ κ ℝ) *
        gammaOrthProj (1 : Matrix κ κ ℝ) V_s * J x = ((J x)ᵀ * V_perp) * (V_perpᵀ * J x) := by
      rw [Matrix.mul_one, Matrix.mul_assoc ((J x)ᵀ) (gammaOrthProj 1 V_s), hPP, hP]
      simp only [Matrix.mul_assoc]
    dsimp only; rw [hstep, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  refine ⟨hmain, ?_⟩
  rw [hmain, dflisOutputDiagnostic_def]
  have hinv : (Matrix.PosDef.one (n := κ) (R := ℝ)).invSqrt = 1 := by
    rw [Matrix.PosDef.invSqrt_def, CFC.sqrt_one, inv_one]
  simp only [hinv, Matrix.one_mul, Matrix.mul_one]

/-- Erratum witness for the stray $\bar{C}/2$ factor in Remark 3 (`main.tex:351`): on `Fin 1`
with standard Gaussian prior $\pi_0 = \mathcal{N}(0, 1)$ (`PriorSubspaceLSI π₀ 1`),
$G = \mathrm{id}$, $\Gamma = 1$, $V_s = 0$, $V_\perp = 1$, and $\bar{C} = 1$,
$J_0(V_s) = 1 \neq \frac{1}{2} =
\frac{\bar{C}}{2} \mathrm{Tr}(V_\perp^\top H_{\bar{Y}} V_\perp)$. -/
theorem outputObjectiveJ_zero_one_ne_half_C_bar_erratum :
    let π₀ : Measure (EuclideanSpace ℝ (Fin 1)) := stdGaussian (EuclideanSpace ℝ (Fin 1))
    let G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let J : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := jacobianMatrix G
    let V_s : Matrix (Fin 1) (Fin 0) ℝ := 0
    let V_perp : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C_bar : ℝ := 1
    PriorSubspaceLSI π₀ C_bar ∧ IsOrthogonalSplit V_s V_perp ∧
      outputObjectiveJ π₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) G 0 J 0 V_s = 1 ∧
      (C_bar / 2) * (V_perpᵀ * dflisOutputDiagnostic π₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
        Matrix.PosDef.one J * V_perp).trace = 1 / 2 ∧
      outputObjectiveJ π₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) G 0 J 0 V_s ≠
        (C_bar / 2) * (V_perpᵀ * dflisOutputDiagnostic π₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
          Matrix.PosDef.one J * V_perp).trace := by
  intro π₀ G J V_s V_perp C_bar
  have hLSI : PriorSubspaceLSI π₀ C_bar :=
    (priorSubspaceLSI_iff π₀ C_bar).mpr (subspaceLogSobolevInequality_stdGaussian _)
  have hsplit : IsOrthogonalSplit V_s V_perp := by
    rw [isOrthogonalSplit_iff]
    exact ⟨by ext i; exact i.elim0, by simp [V_perp],
      by ext i; exact i.elim0, by simp [V_s, V_perp]⟩
  have hJ : ∀ x, J x = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun x ↦ by
    have hid : G = fun z ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin z := by ext z i; simp [G]
    simpa [J, hid] using jacobianMatrix_linear (1 : Matrix (Fin 1) (Fin 1) ℝ) x
  have hObj := outputObjectiveJ_zero_one π₀ G 0 J hsplit
    (fun i j ↦ by simp_rw [hJ]; exact integrable_const _)
    (fun i ↦ by simp_rw [hJ]; exact integrable_const _)
  have htr : (V_perpᵀ * dflisOutputDiagnostic π₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
      Matrix.PosDef.one J * V_perp).trace = 1 := by
    rw [dflisOutputDiagnostic_def]
    have hinv : (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).invSqrt = 1 := by
      rw [Matrix.PosDef.invSqrt_def, CFC.sqrt_one, inv_one]
    simp_rw [hJ, hinv, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one, V_perp]
    simp [matrixIntegral_apply, Matrix.trace, Matrix.diag, probReal_univ]
  have hJ_val : outputObjectiveJ π₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) G 0 J 0 V_s = 1 := by
    rw [hObj.2, htr]
  have hhalf : (C_bar / 2) * (V_perpᵀ * dflisOutputDiagnostic π₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
      Matrix.PosDef.one J * V_perp).trace = 1 / 2 := by rw [htr]; norm_num [C_bar]
  exact ⟨hLSI, hsplit, hJ_val, hhalf, by rw [hJ_val, hhalf]; norm_num⟩

/-- Erratum witness for the omitted $\Gamma^{-1}$ factors in Remark 3 (`main.tex:349`): for
non-diagonal $\Gamma = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix} \succ 0$ and the coordinate
splitting $V_s = e_0$, $V_\perp = e_1$, the unwhitened formula
$P_s = V_\perp (V_\perp^\top \Gamma V_\perp)^{-1} V_\perp^\top$ fails (`P_s 0 1 = -1/3 ≠ 0`),
whereas `gammaOrthProj_eq_perp_proj` holds identically. -/
theorem gammaOrthProj_ne_unwhitened_perp_formula :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let V_s : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let V_perp : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    Γ.PosDef ∧ IsOrthogonalSplit V_s V_perp ∧
      gammaOrthProj Γ V_s ≠ V_perp * (V_perpᵀ * Γ * V_perp)⁻¹ * V_perpᵀ := by
  intro Γ V_s V_perp
  have hΓ : Γ.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
    · have hq : star x ⬝ᵥ (Γ *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
        simp [Γ, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hq]; by_contra hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hsplit : IsOrthogonalSplit V_s V_perp := by
    rw [isOrthogonalSplit_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [V_s, V_perp, Matrix.mul_apply, Fin.sum_univ_two, Function.swap, Matrix.vecHead]
  have hΓinv : Γ⁻¹ = !![(2 : ℝ) / 3, -1 / 3; -1 / 3, 2 / 3] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Γ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hAinv : (V_sᵀ * Γ * V_s)⁻¹ = !![(2 : ℝ)⁻¹] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i; fin_cases j; simp [Γ, V_s, Matrix.mul_apply, Fin.sum_univ_two]
  have hBinv : (V_perpᵀ * Γ * V_perp)⁻¹ = !![(2 : ℝ)⁻¹] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i; fin_cases j; simp [Γ, V_perp, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hΓ, hsplit, fun heq ↦ ?_⟩
  have h01 := congrFun (congrFun heq 0) 1
  rw [gammaOrthProj_def, hΓinv, hAinv, hBinv] at h01
  simp only [V_s, V_perp, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h01
  norm_num at h01

end Remark3AndErrata

end Papers.arxiv_2605_21717
