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

public import Papers.arxiv_2605_21717.AlphaLISBounds
public import Papers.arxiv_2605_21717.InformationBounds

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# End-to-End $\alpha$-LIS KL Divergence Bounds and Accumulated Posterior Information

Formalizes the measure-level KL divergence upper bounds and accumulated posterior information
theorems of Arne Bouillon and Oliver R. A. Dunbar, *Likelihood-informed dimension reduction across
tempered Bayesian posteriors* (`arXiv:2605.21717v1`), combining `InformationBounds` and
`AlphaLISBounds` under strictly standard Lean axioms:

1. **True KL divergence between `bayesianPosterior` and `reducedPosterior`**:
   `integrable_firstTermLogRatio`, `integrable_secondTermLogRatio`,
   `klDiv_bayesianPosterior_reducedPosterior_eq`,
   `integrable_llr_bayesianPosterior_reducedPosterior`, and
   `klDiv_bayesianPosterior_reducedPosterior_ne_top`.
2. **Pointwise two-term KL inequality (`main.tex:1164-1192`)**:
   `klDiv_bayesianPosterior_reducedPosterior_le_first_add_second`.
3. **End-to-end expected $\alpha$-LIS KL bound (`eq:diag:two-terms`, `eq:tempered:HX`,
   `eq:tempered:J`)**: `measurable_toReal_klDiv_bayesianPosterior_reducedPosterior` and
   `kl_expected_alpha_le_alphaLIS`.
4. **Accumulated posterior information (`sec:tempered:acc`, `main.tex:358-370`)**:
   `isSymm_accumulatedInputDiagnostic`, `isHermitian_accumulatedInputDiagnostic`,
   `posSemidef_alphaInputDiagnostic`, `posSemidef_accumulatedInputDiagnostic`,
   `accumulatedInputDiagnostic_add_adjacent`, `accumulatedOutputObjectiveJ_add_adjacent`,
   `kl_accumulated_le_alphaLIS`, and `kyFan_accumulatedInputDiagnostic_optimal`.

## Source correspondence

* `main.tex`: `eq:diag:two-terms`, `eq:diag:X-iint`,
  `eq:tempered:HX`, `eq:tempered:J`, `sec:tempered:acc` (`main.tex:358-370`), Appendix A
  (`main.tex:1163-1277`).
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_21717

/-! ### Private likelihood, disintegration, and measurability helpers -/

section PrivateBasic

private lemma neg_mul_log_le_one_of_pos_le_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    0 ≤ -(u * Real.log u) ∧ -(u * Real.log u) ≤ 1 := by
  have hlog := Real.log_nonpos hu0.le hu1
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
  rw [Real.log_inv] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv hu0.le
  rw [mul_sub, mul_inv_cancel₀ hu0.ne', mul_one] at hmul
  exact ⟨by nlinarith, by linarith⟩

private lemma anisotropicGaussianLikelihood_le_reduced {ι κ κ₁ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) (y : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    anisotropicGaussianLikelihood Γ G y x ≤
      anisotropicGaussianLikelihood (V_sᵀ * Γ * V_s)
        (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y) x := by
  rw [anisotropicGaussianLikelihood_apply, anisotropicGaussianLikelihood_apply,
    Real.exp_le_exp, neg_le_neg_iff]
  have hdiff : anisotropicGaussianPotential Γ G y x -
      anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
        (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y) x =
      2⁻¹ * ⟪y - G x, (gammaOrthProj Γ V_s).toEuclideanLin (y - G x)⟫_ℝ := by
    rw [anisotropicGaussianPotential_apply, anisotropicGaussianPotential_apply, gammaOrthProj_def]
    have hsub : V_sᵀ.toEuclideanLin y - V_sᵀ.toEuclideanLin (G x) =
        V_sᵀ.toEuclideanLin (y - G x) := (map_sub _ _ _).symm
    have hterm : ⟪V_sᵀ.toEuclideanLin (y - G x),
          (V_sᵀ * Γ * V_s)⁻¹.toEuclideanLin (V_sᵀ.toEuclideanLin (y - G x))⟫_ℝ =
        ⟪y - G x, (V_s * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ).toEuclideanLin (y - G x)⟫_ℝ := by
      rw [Matrix.mul_assoc V_s, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, LinearMap.comp_apply]
      simpa [Matrix.transpose_transpose] using inner_toEuclideanLin_adj V_sᵀ (y - G x)
        ((V_sᵀ * Γ * V_s)⁻¹.toEuclideanLin (V_sᵀ.toEuclideanLin (y - G x)))
    rw [hsub, hterm, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, inner_sub_right]; ring
  have hnn : 0 ≤ ⟪y - G x, (gammaOrthProj Γ V_s).toEuclideanLin (y - G x)⟫_ℝ := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    exact (posSemidef_gammaOrthProj hΓ hV).dotProduct_mulVec_nonneg (y - G x).ofLp
  linarith

private lemma integrable_bayesianPosterior_of_mul_likelihood {ι κ : Type*}
    [Fintype κ] [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) (y : EuclideanSpace ℝ κ) {φ : EuclideanSpace ℝ ι → ℝ}
    (hInt : Integrable (fun x ↦ anisotropicGaussianLikelihood Γ G y x * φ x) π₀) :
    Integrable φ (bayesianPosterior π₀ Γ G y) := by
  have hZpos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hΓ hG y
  rw [bayesianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def]
  simp_rw [← gibbsDensity_def]
  change Integrable φ (π₀.withDensity fun θ ↦
    ((gibbsDensity π₀ (anisotropicGaussianPotential Γ G y) θ).toNNReal : ℝ≥0∞))
  rw [integrable_withDensity_iff_integrable_smul₀ ((measurable_gibbsDensity π₀
    (measurable_anisotropicGaussianPotential Γ hG y)).real_toNNReal.aemeasurable)]
  refine (hInt.const_mul (gibbsPartition π₀ (anisotropicGaussianPotential Γ G y))⁻¹).congr
    (ae_of_all _ fun x ↦ ?_)
  simp only [NNReal.smul_def, smul_eq_mul, gibbsDensity_apply]
  rw [Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le),
    anisotropicGaussianLikelihood_apply]; ring

private lemma integrable_likelihood_mul_neg_log_self {ι κ : Type*}
    [Fintype κ] [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) (y : EuclideanSpace ℝ κ) :
    Integrable (fun x ↦ anisotropicGaussianLikelihood Γ G y x *
      (-Real.log (anisotropicGaussianLikelihood Γ G y x))) π₀ := by
  have hL_m := measurable_anisotropicGaussianLikelihood Γ hG y
  refine (integrable_const (1 : ℝ)).mono' (hL_m.mul hL_m.log.neg).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have ⟨hnn, hle⟩ := neg_mul_log_le_one_of_pos_le_one
    (anisotropicGaussianLikelihood_pos Γ G y x) (anisotropicGaussianLikelihood_le_one hΓ G y x)
  rw [mul_neg, Real.norm_of_nonneg hnn]; exact hle

end PrivateBasic

section PrivateHelpers

variable {ι ι₁ ι₂ κ κ₁ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]

private lemma orthSplit_ur_rec {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ}
    (hU : IsOrthogonalSplit U_r U_perp) (x_r : EuclideanSpace ℝ ι₁) (z : EuclideanSpace ℝ ι₂) :
    U_rᵀ.toEuclideanLin (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z) = x_r := by
  simpa [splitEquiv_apply, splitEquiv_symm_apply] using
    congrArg (fun p : WithLp 2 _ ↦ p.fst)
      ((splitEquiv hU).apply_symm_apply (WithLp.toLp 2 (x_r, z)))

private lemma fiberLikelihood_pos_and_le_one
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ)
    (y : EuclideanSpace ℝ κ) (x_r : EuclideanSpace ℝ ι₁) :
    let μr := condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r
    let recons := fun z ↦ U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z
    Integrable (fun z ↦ anisotropicGaussianLikelihood Γ G y (recons z)) μr ∧
      0 < ∫ z, anisotropicGaussianLikelihood Γ G y (recons z) ∂μr ∧
      ∫ z, anisotropicGaussianLikelihood Γ G y (recons z) ∂μr ≤ 1 := by
  intro μr recons
  have hrec_m : Measurable recons :=
    (measurable_const : Measurable fun _ : EuclideanSpace ℝ ι₂ ↦ U_r.toEuclideanLin x_r).add
      U_perp.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hInt : Integrable (fun z ↦ anisotropicGaussianLikelihood Γ G y (recons z)) μr :=
    (integrable_const (1 : ℝ)).mono'
      ((measurable_anisotropicGaussianLikelihood Γ hG y).comp hrec_m).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (anisotropicGaussianLikelihood_pos Γ G y _).le]
        exact anisotropicGaussianLikelihood_le_one hΓ G y _)
  refine ⟨hInt, (integral_pos_iff_support_of_nonneg
      (fun z ↦ (anisotropicGaussianLikelihood_pos Γ G y _).le) hInt).mpr (by
      rw [show Function.support (fun z ↦ anisotropicGaussianLikelihood Γ G y (recons z)) = univ by
        ext z; simp, measure_univ]; exact one_pos), by
    simpa [probReal_univ] using integral_mono hInt (integrable_const (1 : ℝ))
      (fun z ↦ anisotropicGaussianLikelihood_le_one hΓ G y _)⟩

private lemma reducedMarginalLikelihood_eq_const_mul
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀]
    (Γ : Matrix κ κ ℝ) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) (V_s : Matrix κ κ₁ ℝ)
    (y : EuclideanSpace ℝ κ) (x_r : EuclideanSpace ℝ ι₁) :
    reducedMarginalLikelihood G Γ U_r U_perp V_s π₀ (V_sᵀ.toEuclideanLin y) x_r =
      ((2 * π) ^ (-(Fintype.card κ₁ : ℝ) / 2) * (V_sᵀ * Γ * V_s).det ^ (-(1 : ℝ) / 2)) *
        ∫ z, anisotropicGaussianLikelihood (V_sᵀ * Γ * V_s)
          (fun w ↦ V_sᵀ.toEuclideanLin (G w)) (V_sᵀ.toEuclideanLin y)
          (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z)
          ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r) := by
  rw [reducedMarginalLikelihood_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def,
    anisotropicGaussianLikelihood_apply, anisotropicGaussianPotential_apply]
  congr 1; congr 1; ring

private lemma reducedMarginalLikelihood_pos
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    (y : EuclideanSpace ℝ κ) (x_r : EuclideanSpace ℝ ι₁) :
    0 < reducedMarginalLikelihood G Γ U_r U_perp V_s π₀ (V_sᵀ.toEuclideanLin y) x_r := by
  have hS := hV.posDef_conj hΓ
  have hVsG := V_sᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hG
  have ⟨_, hpos, _⟩ := fiberLikelihood_pos_and_le_one π₀ hS.posSemidef hVsG U_r U_perp
    (V_sᵀ.toEuclideanLin y) x_r
  rw [reducedMarginalLikelihood_eq_const_mul]; have := hS.det_pos
  exact mul_pos (by positivity) hpos

private lemma reducedPosterior_partition_eq_const_mul
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ}
    (hU : IsOrthogonalSplit U_r U_perp) {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    (y : EuclideanSpace ℝ κ) :
    weightedGibbsPartition π₀
        (fun x ↦ reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
          (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin x)) (fun _ ↦ 0) =
      ((2 * π) ^ (-(Fintype.card κ₁ : ℝ) / 2) * (V_sᵀ * Γ * V_s).det ^ (-(1 : ℝ) / 2)) *
        gibbsPartition π₀ (anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
          (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y)) := by
  rw [reducedPosterior_normalizing_partition hG hΓ hU hV π₀ y, gibbsPartition_eq_integral,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def,
    anisotropicGaussianPotential_apply]
  congr 1; congr 1; ring

private lemma measurable_fiberLikelihood
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    (Γ : Matrix κ κ ℝ) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) :
    Measurable (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι₁ ↦
      ∫ z, anisotropicGaussianLikelihood Γ G p.1
        (U_r.toEuclideanLin p.2 + U_perp.toEuclideanLin z)
        ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ p.2)) := by
  let κcd := condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀
  let η : Kernel (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι₁) (EuclideanSpace ℝ ι₂) :=
    { toFun := fun p ↦ κcd p.2, measurable' := κcd.measurable.comp measurable_snd }
  have : IsMarkovKernel η := ⟨fun p ↦ inferInstanceAs (IsProbabilityMeasure (κcd p.2))⟩
  let f : (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι₁) × EuclideanSpace ℝ ι₂ → ℝ := fun q ↦
    anisotropicGaussianLikelihood Γ G q.1.1 (U_r.toEuclideanLin q.1.2 + U_perp.toEuclideanLin q.2)
  have hf_m : Measurable f := (measurable_uncurry_anisotropicGaussianLikelihood Γ hG).comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((U_r.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
        (measurable_snd.comp measurable_fst)).add
        (U_perp.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp measurable_snd)))
  exact (hf_m.stronglyMeasurable.integral_kernel_prod_right' (κ := η)).measurable

private lemma integrable_bayesianPosterior_log_div_fiber
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ}
    (hU : IsOrthogonalSplit U_r U_perp) (y : EuclideanSpace ℝ κ)
    {L₀ : EuclideanSpace ℝ ι₁ → ℝ} (hL₀_m : Measurable L₀)
    (hL₀_bd : ∀ x_r, 0 < L₀ x_r ∧ L₀ x_r ≤ 1)
    (hL₀_ge : ∀ x_r, ∫ z, anisotropicGaussianLikelihood Γ G y
        (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z)
        ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r) ≤ L₀ x_r) :
    Integrable (fun x ↦ Real.log (anisotropicGaussianLikelihood Γ G y x /
      L₀ (U_rᵀ.toEuclideanLin x))) (bayesianPosterior π₀ Γ G y) := by
  let L := anisotropicGaussianLikelihood Γ G y
  let u := U_rᵀ.toEuclideanLin; let v := U_perpᵀ.toEuclideanLin
  let recon : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ → EuclideanSpace ℝ ι :=
    fun p ↦ U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2
  have hL_m := measurable_anisotropicGaussianLikelihood Γ hG y
  have hu_m : Measurable u := u.toContinuousLinearMap.continuous.measurable
  have hv_m : Measurable v := v.toContinuousLinearMap.continuous.measurable
  have hrec_m : Measurable recon :=
    (U_r.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp measurable_fst).add
      (U_perp.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp measurable_snd)
  have h2_m : Measurable (fun x ↦ L x * (-Real.log (L₀ (u x)))) :=
    hL_m.mul (hL₀_m.comp hu_m).log.neg
  have h2_int : Integrable (fun x ↦ L x * (-Real.log (L₀ (u x)))) π₀ := by
    refine ⟨h2_m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ by
      have ⟨hp, hl⟩ := hL₀_bd (u x)
      exact mul_nonneg (anisotropicGaussianLikelihood_pos Γ G y x).le
        (neg_nonneg.mpr (Real.log_nonpos hp.le hl)))).mpr (lt_of_le_of_lt ?_ ENNReal.one_lt_top)⟩
    calc ∫⁻ x, ENNReal.ofReal (L x * (-Real.log (L₀ (u x)))) ∂π₀
        = ∫⁻ x, ENNReal.ofReal (L (recon (u x, v x)) *
            (-Real.log (L₀ (u (recon (u x, v x)))))) ∂π₀ :=
            lintegral_congr fun x ↦ by dsimp only [recon, u, v]; rw [splitEquiv_reconstruct hU x]
      _ = ∫⁻ p, ENNReal.ofReal (L (recon p) * (-Real.log (L₀ (u (recon p)))))
            ∂(π₀.map fun x ↦ (u x, v x)) :=
            (lintegral_map (h2_m.ennreal_ofReal.comp hrec_m) (hu_m.prodMk hv_m)).symm
      _ = ∫⁻ x_r, ∫⁻ z, ENNReal.ofReal (L (recon (x_r, z)) *
              (-Real.log (L₀ (u (recon (x_r, z)))))) ∂(condDistrib v u π₀ x_r) ∂(π₀.map u) := by
            rw [← compProd_map_condDistrib (μ := π₀) hu_m.aemeasurable hv_m.aemeasurable]
            exact Measure.lintegral_compProd (h2_m.ennreal_ofReal.comp hrec_m)
      _ ≤ ∫⁻ _x_r, (1 : ℝ≥0∞) ∂(π₀.map u) := lintegral_mono fun x_r ↦ by
            have ⟨hIntL, hLx_pos, _⟩ := fiberLikelihood_pos_and_le_one π₀ hΓ hG U_r U_perp y x_r
            have ⟨hp, hl⟩ := hL₀_bd x_r
            have h1' : L₀ x_r * (-Real.log (L₀ x_r)) ≤ 1 := by
              rw [mul_neg]; exact (neg_mul_log_le_one_of_pos_le_one hp hl).2
            have hbound := (mul_le_mul_of_nonneg_right (hL₀_ge x_r)
              (neg_nonneg.mpr (Real.log_nonpos hp.le hl))).trans h1'
            have hcongr : ∀ z, ENNReal.ofReal (L (recon (x_r, z)) *
                  (-Real.log (L₀ (u (recon (x_r, z)))))) =
                ENNReal.ofReal (L (recon (x_r, z))) * ENNReal.ofReal (-Real.log (L₀ x_r)) :=
              fun z ↦ by
                rw [show u (recon (x_r, z)) = x_r from orthSplit_ur_rec hU x_r z,
                  ENNReal.ofReal_mul (anisotropicGaussianLikelihood_pos ..).le]
            have hLr_m : Measurable fun z ↦ ENNReal.ofReal (L (recon (x_r, z))) :=
              (hL_m.comp (hrec_m.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
            simp_rw [hcongr]; rw [lintegral_mul_const _ hLr_m]
            rw [← ofReal_integral_eq_lintegral_ofReal hIntL
              (ae_of_all _ fun z ↦ (anisotropicGaussianLikelihood_pos Γ G y _).le),
              ← ENNReal.ofReal_mul hLx_pos.le]
            exact ENNReal.ofReal_le_one.mpr hbound
      _ = 1 := by rw [lintegral_const, one_mul, Measure.map_apply hu_m MeasurableSet.univ,
          preimage_univ, measure_univ]
  have h1 := integrable_likelihood_mul_neg_log_self π₀ hΓ hG y
  exact integrable_bayesianPosterior_of_mul_likelihood π₀ hΓ hG y
    ((h1.neg.sub h2_int.neg).congr (ae_of_all _ fun x ↦ by
      dsimp only [Pi.sub_apply, Pi.neg_apply]
      rw [Real.log_div (anisotropicGaussianLikelihood_pos Γ G y x).ne' (hL₀_bd (u x)).1.ne']; ring))

private lemma bayesianPosterior_disintegrate_orthSplit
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
  let recon : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ → EuclideanSpace ℝ ι :=
    fun p ↦ U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2
  have hrec_m : Measurable recon :=
    (U_r.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp measurable_fst).add
      (U_perp.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp measurable_snd)
  rw [bayesianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def]
  simp_rw [← gibbsDensity_def]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_gibbsDensity π₀ (measurable_anisotropicGaussianPotential Γ hG y)).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [show ∀ x, (ENNReal.ofReal (gibbsDensity π₀ (anisotropicGaussianPotential Γ G y) x)
      ).toReal • φ x = (gibbsPartition π₀ (anisotropicGaussianPotential Γ G y))⁻¹ *
      (anisotropicGaussianLikelihood Γ G y x * φ x) from fun x ↦ by
    rw [gibbsDensity_apply, ENNReal.toReal_ofReal
      (mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le), smul_eq_mul,
      anisotropicGaussianLikelihood_apply]; ring, integral_const_mul]
  congr 1
  let g : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ → ℝ :=
    fun p ↦ anisotropicGaussianLikelihood Γ G y (recon p) * φ (recon p)
  have hg_sm : StronglyMeasurable g := ((hL_m.comp hrec_m).mul (hφ.comp hrec_m)).stronglyMeasurable
  have hg_comp : (fun x ↦ g (U_rᵀ.toEuclideanLin x, U_perpᵀ.toEuclideanLin x)) =
      fun x ↦ anisotropicGaussianLikelihood Γ G y x * φ x := by
    ext x; simp [g, recon, splitEquiv_reconstruct hU x]
  have hce := condExp_prod_ae_eq_integral_condDistrib (μ := π₀)
    (X := U_rᵀ.toEuclideanLin) (Y := U_perpᵀ.toEuclideanLin) hUr_m hUp_m.aemeasurable hg_sm
    (by rwa [hg_comp])
  have hdis : ∫ x_r, (∫ z, g (x_r, z)
        ∂condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r)
      ∂(π₀.map U_rᵀ.toEuclideanLin) = ∫ x, anisotropicGaussianLikelihood Γ G y x * φ x ∂π₀ := by
    rw [integral_map (μ := π₀) hUr_m.aemeasurable
      (hg_sm.integral_condDistrib (X := U_rᵀ.toEuclideanLin)
        (Y := U_perpᵀ.toEuclideanLin) (μ := π₀)).aestronglyMeasurable,
      ← integral_congr_ae hce,
      integral_condExp (MeasurableSpace.comap_le_iff_le_map.mpr hUr_m), hg_comp]
  exact hdis.symm

private lemma bayesianPosterior_div_reducedPosterior_density_eq
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ}
    (hU : IsOrthogonalSplit U_r U_perp) {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    gibbsDensity π₀ (anisotropicGaussianPotential Γ G y) x /
      weightedGibbsDensity π₀
        (fun z ↦ reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
          (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin z)) (fun _ ↦ 0) x =
      (gibbsPartition π₀ (anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
          (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y)) /
        gibbsPartition π₀ (anisotropicGaussianPotential Γ G y)) *
        (anisotropicGaussianLikelihood Γ G y x /
          ∫ z, anisotropicGaussianLikelihood (V_sᵀ * Γ * V_s)
            (fun w ↦ V_sᵀ.toEuclideanLin (G w)) (V_sᵀ.toEuclideanLin y)
            (U_r.toEuclideanLin (U_rᵀ.toEuclideanLin x) + U_perp.toEuclideanLin z)
            ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀
              (U_rᵀ.toEuclideanLin x))) := by
  have hS := hV.posDef_conj hΓ
  have hVsG := V_sᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hG
  have hZpos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hΓ.posSemidef hG y
  have hZspos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hS.posSemidef hVsG
    (V_sᵀ.toEuclideanLin y)
  have ⟨_, hLred_pos, _⟩ := fiberLikelihood_pos_and_le_one π₀ hS.posSemidef hVsG U_r U_perp
    (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin x)
  let cs := (2 * π) ^ (-(Fintype.card κ₁ : ℝ) / 2) * (V_sᵀ * Γ * V_s).det ^ (-(1 : ℝ) / 2)
  have hcs : cs ≠ 0 := by have := hS.det_pos; positivity
  let Z := gibbsPartition π₀ (anisotropicGaussianPotential Γ G y)
  let Zs := gibbsPartition π₀ (anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
    (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y))
  let L := anisotropicGaussianLikelihood Γ G y x
  let Lred := ∫ z, anisotropicGaussianLikelihood (V_sᵀ * Γ * V_s)
    (fun w ↦ V_sᵀ.toEuclideanLin (G w)) (V_sᵀ.toEuclideanLin y)
    (U_r.toEuclideanLin (U_rᵀ.toEuclideanLin x) + U_perp.toEuclideanLin z)
    ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ (U_rᵀ.toEuclideanLin x))
  rw [gibbsDensity_apply, weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, neg_zero,
    Real.exp_zero, mul_one, reducedPosterior_partition_eq_const_mul π₀ hΓ hG hU hV y,
    reducedMarginalLikelihood_eq_const_mul, ← anisotropicGaussianLikelihood_apply]
  change (Z⁻¹ * L) / ((cs * Zs)⁻¹ * (cs * Lred)) = (Zs / Z) * (L / Lred)
  field_simp [hcs, hZpos.ne', hZspos.ne', hLred_pos.ne']

private lemma llr_bayesianPosterior_reducedPosterior_ae_eq
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) (y : EuclideanSpace ℝ κ) :
    let μy := bayesianPosterior π₀ Γ G y
    let νy := reducedPosterior π₀ Γ G U_r U_perp V_s y
    IsProbabilityMeasure μy ∧ IsProbabilityMeasure νy ∧ μy ≪ νy ∧
      llr μy νy =ᵐ[μy] fun x ↦ Real.log (gibbsDensity π₀ (anisotropicGaussianPotential Γ G y) x /
        weightedGibbsDensity π₀
          (fun z ↦ reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
            (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin z)) (fun _ ↦ 0) x) := by
  intro μy νy
  let p := gibbsDensity π₀ (anisotropicGaussianPotential Γ G y)
  let A : EuclideanSpace ℝ ι → ℝ := fun z ↦
    reducedMarginalLikelihood G Γ U_r U_perp V_s π₀ (V_sᵀ.toEuclideanLin y)
      (U_rᵀ.toEuclideanLin z)
  let q := weightedGibbsDensity π₀ A (fun _ ↦ 0)
  have hS := hV.posDef_conj hΓ
  have hVsG := V_sᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hG
  have hA_m : Measurable A := by
    simp_rw [A, reducedMarginalLikelihood_eq_const_mul]
    exact measurable_const.mul ((measurable_fiberLikelihood π₀ (V_sᵀ * Γ * V_s) hVsG U_r
      U_perp).comp (measurable_const.prodMk
      U_rᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable))
  have hp_m := measurable_gibbsDensity π₀ (measurable_anisotropicGaussianPotential Γ hG y)
  have hq_m := measurable_weightedGibbsDensity π₀ hA_m
    (measurable_const : Measurable fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ))
  have hZpos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hΓ.posSemidef hG y
  have hA_pos : ∀ x, 0 < A x := fun x ↦
    reducedMarginalLikelihood_pos π₀ hΓ hG U_r U_perp hV y (U_rᵀ.toEuclideanLin x)
  have hA_int : Integrable A π₀ := (integrable_const (μ := π₀)
      ((2 * π) ^ (-(Fintype.card κ₁ : ℝ) / 2) * (V_sᵀ * Γ * V_s).det ^ (-(1 : ℝ) / 2))).mono'
      hA_m.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hA_pos x).le]; dsimp only [A]
        rw [reducedMarginalLikelihood_eq_const_mul]
        have ⟨_, _, hle⟩ := fiberLikelihood_pos_and_le_one π₀ hS.posSemidef hVsG U_r U_perp
          (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin x)
        exact mul_le_of_le_one_right (by have := hS.det_pos; positivity) hle)
  have hZred_pos := weightedGibbsPartition_pos (ψ₀ := π₀) (A := A) (Φ := fun _ ↦ 0)
    (ae_of_all _ hA_pos) (by simpa [weightedGibbsLikelihood_def] using hA_int)
  have hp_pos : ∀ x, 0 < p x := fun x ↦ by
    rw [show p x = gibbsDensity π₀ (anisotropicGaussianPotential Γ G y) x from rfl,
      gibbsDensity_apply]; exact mul_pos (inv_pos.mpr hZpos) (Real.exp_pos _)
  have hq_pos : ∀ x, 0 < q x := fun x ↦ by
    rw [show q x = weightedGibbsDensity π₀ A (fun _ ↦ 0) x from rfl,
      weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero, mul_one]
    exact mul_pos (inv_pos.mpr hZred_pos) (hA_pos x)
  have hμ_prob : IsProbabilityMeasure μy := by
    rw [show μy = gibbsPosterior π₀ (anisotropicGaussianPotential Γ G y) from
      bayesianPosterior_def ..]
    exact isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential hΓ.posSemidef hG y
  have hν_prob : IsProbabilityMeasure νy :=
    isProbabilityMeasure_reducedPosterior hG hΓ U_r U_perp hV π₀ y
  have hμ_eq : μy = π₀.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
    simp only [μy, bayesianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def,
      ← gibbsDensity_def]; rfl
  have hν_eq : νy = π₀.withDensity (fun x ↦ ENNReal.ofReal (q x)) := by
    simp only [νy, reducedPosterior_def, weightedGibbsPosterior_def]; rfl
  have hfq_ne0 : ∀ x, ENNReal.ofReal (q x) ≠ 0 := fun x ↦ (ENNReal.ofReal_pos.mpr (hq_pos x)).ne'
  have hμπ : μy ≪ π₀ := by rw [hμ_eq]; exact withDensity_absolutelyContinuous π₀ _
  have hμν : μy ≪ νy := hμπ.trans (by
    rw [hν_eq]
    exact withDensity_absolutelyContinuous' hq_m.ennreal_ofReal.aemeasurable (ae_of_all _ hfq_ne0))
  refine ⟨hμ_prob, hν_prob, hμν, ?_⟩
  have hrn1 : μy.rnDeriv νy =ᵐ[νy] fun x ↦ ENNReal.ofReal (p x) * π₀.rnDeriv νy x := by
    rw [hμ_eq]
    exact Measure.rnDeriv_withDensity_left hp_m.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hrn2 : π₀.rnDeriv νy =ᵐ[π₀] fun x ↦ (ENNReal.ofReal (q x))⁻¹ * π₀.rnDeriv π₀ x := by
    rw [hν_eq]
    exact Measure.rnDeriv_withDensity_right π₀ π₀ hq_m.ennreal_ofReal.aemeasurable
      (ae_of_all _ hfq_ne0) (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  filter_upwards [hμν.ae_le hrn1, hμπ.ae_le hrn2, hμπ.ae_le (π₀.rnDeriv_self)]
    with x hx1 hx2 hx3
  rw [llr, hx1, hx2, hx3, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hp_pos x).le, ENNReal.toReal_ofReal (hq_pos x).le, div_eq_mul_inv]

end PrivateHelpers

/-! ### 1. True KL divergence between `bayesianPosterior` and `reducedPosterior` -/

section TrueKLDivergence

/-- The first-term conditional mutual information integrand `firstTermLogRatio π₀ Γ G U_r U_perp y`
is unconditionally integrable with respect to `bayesianPosterior π₀ Γ G y`. -/
theorem integrable_firstTermLogRatio {ι ι₁ ι₂ κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    (y : EuclideanSpace ℝ κ) :
    Integrable (firstTermLogRatio π₀ Γ G U_r U_perp y) (bayesianPosterior π₀ Γ G y) := by
  let Lx : EuclideanSpace ℝ ι₁ → ℝ := fun x_r ↦
    ∫ z, anisotropicGaussianLikelihood Γ G y (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z)
      ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r)
  have hLx_m : Measurable Lx :=
    (measurable_fiberLikelihood π₀ Γ hG U_r U_perp).comp (measurable_const.prodMk measurable_id)
  rw [show firstTermLogRatio π₀ Γ G U_r U_perp y =
      fun x ↦ Real.log (anisotropicGaussianLikelihood Γ G y x / Lx (U_rᵀ.toEuclideanLin x)) from
    funext fun x ↦ firstTermLogRatio_def ..]
  exact integrable_bayesianPosterior_log_div_fiber π₀ hΓ hG hU y hLx_m
    (fun x_r ↦ (fiberLikelihood_pos_and_le_one π₀ hΓ hG U_r U_perp y x_r).2) (fun _ ↦ le_rfl)

/-- The second-term conditional mutual information integrand `secondTermLogRatio π₀ Γ G V_s y` is
unconditionally integrable with respect to `bayesianPosterior π₀ Γ G y`. -/
theorem integrable_secondTermLogRatio {ι κ κ₁ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) (y : EuclideanSpace ℝ κ) :
    Integrable (secondTermLogRatio π₀ Γ G V_s y) (bayesianPosterior π₀ Γ G y) := by
  have : IsProbabilityMeasure (bayesianPosterior π₀ Γ G y) := by
    rw [bayesianPosterior_def]
    exact isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential hΓ.posSemidef hG y
  have hS := hV.posDef_conj hΓ
  have hVsG := V_sᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hG
  let L := anisotropicGaussianLikelihood Γ G y
  let Ls := anisotropicGaussianLikelihood (V_sᵀ * Γ * V_s)
    (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y)
  have hL_m := measurable_anisotropicGaussianLikelihood Γ hG y
  have hLs_m := measurable_anisotropicGaussianLikelihood (V_sᵀ * Γ * V_s) hVsG
    (V_sᵀ.toEuclideanLin y)
  have hZpos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hΓ.posSemidef hG y
  have hZspos : 0 < gibbsPartition π₀ (anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
      (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y)) :=
    gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hS.posSemidef hVsG _
  have h1 := integrable_likelihood_mul_neg_log_self π₀ hΓ.posSemidef hG y
  have h2 : Integrable (fun x ↦ L x * (-Real.log (Ls x))) π₀ :=
    (integrable_const (1 : ℝ)).mono' (hL_m.mul hLs_m.log.neg).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        have hLs_pos := anisotropicGaussianLikelihood_pos (V_sᵀ * Γ * V_s)
          (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y) x
        have hLs_le := anisotropicGaussianLikelihood_le_one hS.posSemidef
          (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y) x
        have h1' : Ls x * (-Real.log (Ls x)) ≤ 1 := by
          rw [mul_neg]; exact (neg_mul_log_le_one_of_pos_le_one hLs_pos hLs_le).2
        have hneg_nn : 0 ≤ -Real.log (Ls x) := neg_nonneg.mpr (Real.log_nonpos hLs_pos.le hLs_le)
        rw [Real.norm_of_nonneg (mul_nonneg (anisotropicGaussianLikelihood_pos Γ G y x).le hneg_nn)]
        exact (mul_le_mul_of_nonneg_right (anisotropicGaussianLikelihood_le_reduced hΓ G hV y x)
          hneg_nn).trans h1')
  have hprod : Integrable (fun x ↦ L x * (Real.log (L x) - Real.log (Ls x))) π₀ :=
    (h1.neg.sub h2.neg).congr (ae_of_all _ fun x ↦ by
      dsimp only [Pi.sub_apply, Pi.neg_apply]; ring)
  have hvar := integrable_bayesianPosterior_of_mul_likelihood π₀ hΓ.posSemidef hG y hprod
  refine ((integrable_const (Real.log (gibbsPartition π₀ (anisotropicGaussianPotential
      (V_sᵀ * Γ * V_s) (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y)) /
    gibbsPartition π₀ (anisotropicGaussianPotential Γ G y)))).add hvar).congr
    (ae_of_all _ fun x ↦ ?_)
  rw [Pi.add_apply, secondTermLogRatio_def, Real.log_mul (div_pos hZspos hZpos).ne'
      (div_pos (anisotropicGaussianLikelihood_pos Γ G y x)
        (anisotropicGaussianLikelihood_pos _ _ _ x)).ne',
    Real.log_div (anisotropicGaussianLikelihood_pos Γ G y x).ne'
      (anisotropicGaussianLikelihood_pos _ _ _ x).ne']

/-- **Explicit log-ratio representation of the true KL divergence**: for any probability prior
`π₀`, positive definite `Γ`, measurable `G`, half-orthogonal `V_s`, and observation `y`,
`(klDiv (bayesianPosterior π₀ Γ G y) (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal` equals
the posterior expectation of the log density ratio `log (p(x|y) / q*(x|y))`. -/
theorem klDiv_bayesianPosterior_reducedPosterior_eq {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) (y : EuclideanSpace ℝ κ) :
    (klDiv (bayesianPosterior π₀ Γ G y)
        (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal =
      ∫ x, Real.log (gibbsDensity π₀ (anisotropicGaussianPotential Γ G y) x /
        weightedGibbsDensity π₀
          (fun z ↦ reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
            (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin z))
          (fun _ ↦ 0) x) ∂(bayesianPosterior π₀ Γ G y) := by
  have ⟨_, _, hμν, hllr⟩ :=
    llr_bayesianPosterior_reducedPosterior_ae_eq π₀ hΓ hG U_r U_perp hV y
  rw [toReal_klDiv_of_measure_eq hμν (by simp)]
  exact integral_congr_ae hllr

/-- Unconditional integrability of the log-likelihood ratio `llr μy νy` and finiteness
`klDiv (bayesianPosterior π₀ Γ G y) (reducedPosterior π₀ Γ G U_r U_perp V_s y) ≠ ⊤`. -/
theorem integrable_llr_bayesianPosterior_reducedPosterior {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) (y : EuclideanSpace ℝ κ) :
    let μy := bayesianPosterior π₀ Γ G y
    let νy := reducedPosterior π₀ Γ G U_r U_perp V_s y
    Integrable (fun x ↦ Real.log (gibbsDensity π₀ (anisotropicGaussianPotential Γ G y) x /
      weightedGibbsDensity π₀
        (fun z ↦ reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
          (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin z))
        (fun _ ↦ 0) x)) μy ∧
      Integrable (llr μy νy) μy ∧ klDiv μy νy ≠ ⊤ := by
  intro μy νy
  have hS := hV.posDef_conj hΓ
  have hVsG := V_sᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hG
  let Lred : EuclideanSpace ℝ ι₁ → ℝ := fun x_r ↦
    ∫ z, anisotropicGaussianLikelihood (V_sᵀ * Γ * V_s)
      (fun w ↦ V_sᵀ.toEuclideanLin (G w)) (V_sᵀ.toEuclideanLin y)
      (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z)
      ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r)
  have hLred_m : Measurable Lred := (measurable_fiberLikelihood π₀ (V_sᵀ * Γ * V_s) hVsG U_r
    U_perp).comp (measurable_const.prodMk measurable_id)
  have hLred_bd : ∀ x_r, 0 < Lred x_r ∧ Lred x_r ≤ 1 := fun x_r ↦
    (fiberLikelihood_pos_and_le_one π₀ hS.posSemidef hVsG U_r U_perp
      (V_sᵀ.toEuclideanLin y) x_r).2
  have hvar := integrable_bayesianPosterior_log_div_fiber π₀ hΓ.posSemidef hG hU y
    hLred_m hLred_bd fun x_r ↦ integral_mono
      (fiberLikelihood_pos_and_le_one π₀ hΓ.posSemidef hG U_r U_perp y x_r).1
      (fiberLikelihood_pos_and_le_one π₀ hS.posSemidef hVsG U_r U_perp
        (V_sᵀ.toEuclideanLin y) x_r).1
      fun z ↦ anisotropicGaussianLikelihood_le_reduced hΓ G hV y _
  have ⟨_, _, hμν, hllr⟩ :=
    llr_bayesianPosterior_reducedPosterior_ae_eq π₀ hΓ hG U_r U_perp hV y
  have hZpos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hΓ.posSemidef hG y
  have hZspos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hS.posSemidef hVsG
    (V_sᵀ.toEuclideanLin y)
  have hlog_int : Integrable (fun x ↦ Real.log (gibbsDensity π₀
      (anisotropicGaussianPotential Γ G y) x / weightedGibbsDensity π₀
        (fun z ↦ reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
          (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin z)) (fun _ ↦ 0) x)) μy := by
    refine ((integrable_const (Real.log (gibbsPartition π₀ (anisotropicGaussianPotential
        (V_sᵀ * Γ * V_s) (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y)) /
      gibbsPartition π₀ (anisotropicGaussianPotential Γ G y)))).add hvar).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [bayesianPosterior_div_reducedPosterior_density_eq π₀ hΓ hG hU hV y x]
    change Real.log (_ / _) + Real.log (anisotropicGaussianLikelihood Γ G y x /
        Lred (U_rᵀ.toEuclideanLin x)) =
      Real.log ((_ / _) * (anisotropicGaussianLikelihood Γ G y x /
        Lred (U_rᵀ.toEuclideanLin x)))
    exact (Real.log_mul (div_pos hZspos hZpos).ne'
      (div_pos (anisotropicGaussianLikelihood_pos Γ G y x)
        (hLred_bd (U_rᵀ.toEuclideanLin x)).1).ne').symm
  have hllr_int : Integrable (llr μy νy) μy := hlog_int.congr hllr.symm
  exact ⟨hlog_int, hllr_int, klDiv_ne_top hμν hllr_int⟩

/-- Unconditional finiteness `klDiv (bayesianPosterior π₀ Γ G y) (reducedPosterior ...) ≠ ⊤`. -/
theorem klDiv_bayesianPosterior_reducedPosterior_ne_top {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) (y : EuclideanSpace ℝ κ) :
    klDiv (bayesianPosterior π₀ Γ G y) (reducedPosterior π₀ Γ G U_r U_perp V_s y) ≠ ⊤ :=
  (integrable_llr_bayesianPosterior_reducedPosterior π₀ hΓ hG hU hV y).2.2

end TrueKLDivergence

/-! ### 2. Pointwise two-term KL inequality (`main.tex:1164-1192`) -/

section PointwiseTwoTermKL

/-- **Pointwise two-term KL upper bound (`main.tex:1164-1192`)**: for every observation `y`,
$D_{\mathrm{KL}}(\pi(\cdot\mid y)\,\Vert\,\pi^*(\cdot\mid y)) \le
\mathbb{E}_{X\sim\pi(\cdot\mid y)}[i(X_\perp; y\mid X_r)] +
\mathbb{E}_{X\sim\pi(\cdot\mid y)}[i(X; y_\perp\mid y_s)]$. -/
theorem klDiv_bayesianPosterior_reducedPosterior_le_first_add_second {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) (y : EuclideanSpace ℝ κ) :
    (klDiv (bayesianPosterior π₀ Γ G y)
        (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal ≤
      (∫ x, firstTermLogRatio π₀ Γ G U_r U_perp y x ∂(bayesianPosterior π₀ Γ G y)) +
        (∫ x, secondTermLogRatio π₀ Γ G V_s y x ∂(bayesianPosterior π₀ Γ G y)) := by
  let μy := bayesianPosterior π₀ Γ G y
  have hS := hV.posDef_conj hΓ
  have hVsG := V_sᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hG
  have hUr_m := U_rᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  let L := anisotropicGaussianLikelihood Γ G y
  let Ls := anisotropicGaussianLikelihood (V_sᵀ * Γ * V_s)
    (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y)
  let Lx : EuclideanSpace ℝ ι₁ → ℝ := fun x_r ↦
    ∫ z, L (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z)
      ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r)
  let Lred : EuclideanSpace ℝ ι₁ → ℝ := fun x_r ↦
    ∫ z, Ls (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z)
      ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r)
  have hL_m := measurable_anisotropicGaussianLikelihood Γ hG y
  have hLs_m := measurable_anisotropicGaussianLikelihood (V_sᵀ * Γ * V_s) hVsG
    (V_sᵀ.toEuclideanLin y)
  have hLx_m : Measurable Lx :=
    (measurable_fiberLikelihood π₀ Γ hG U_r U_perp).comp (measurable_const.prodMk measurable_id)
  have hLred_m : Measurable Lred := (measurable_fiberLikelihood π₀ (V_sᵀ * Γ * V_s) hVsG U_r
    U_perp).comp (measurable_const.prodMk measurable_id)
  let p := gibbsDensity π₀ (anisotropicGaussianPotential Γ G y)
  let q := weightedGibbsDensity π₀ (fun z ↦ reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
    (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin z)) (fun _ ↦ 0)
  have hInt1 := integrable_firstTermLogRatio π₀ hΓ.posSemidef hG hU y
  have hInt2 := integrable_secondTermLogRatio π₀ hΓ hG hV y
  have hIntRatio := (integrable_llr_bayesianPosterior_reducedPosterior π₀ hΓ hG hU hV y).1
  let φ : EuclideanSpace ℝ ι → ℝ := fun x ↦
    firstTermLogRatio π₀ Γ G U_r U_perp y x + secondTermLogRatio π₀ Γ G V_s y x -
      Real.log (p x / q x)
  let Z := gibbsPartition π₀ (anisotropicGaussianPotential Γ G y)
  let Zs := gibbsPartition π₀ (anisotropicGaussianPotential (V_sᵀ * Γ * V_s)
    (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y))
  have hZpos : 0 < Z :=
    gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hΓ.posSemidef hG y
  have hZspos : 0 < Zs := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hS.posSemidef
    hVsG (V_sᵀ.toEuclideanLin y)
  have hφ_eq : ∀ x, φ x =
      Real.log ((L x / Lx (U_rᵀ.toEuclideanLin x)) / (Ls x / Lred (U_rᵀ.toEuclideanLin x))) :=
    fun x ↦ by
      have hLx_pos : 0 < Lx (U_rᵀ.toEuclideanLin x) :=
        (fiberLikelihood_pos_and_le_one π₀ hΓ.posSemidef hG U_r U_perp y
          (U_rᵀ.toEuclideanLin x)).2.1
      have hLred_pos : 0 < Lred (U_rᵀ.toEuclideanLin x) :=
        (fiberLikelihood_pos_and_le_one π₀ hS.posSemidef hVsG U_r U_perp
          (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin x)).2.1
      have hL_pos : 0 < L x := anisotropicGaussianLikelihood_pos Γ G y x
      have hLs_pos : 0 < Ls x := anisotropicGaussianLikelihood_pos (V_sᵀ * Γ * V_s)
        (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin y) x
      dsimp only [φ]
      rw [firstTermLogRatio_def, secondTermLogRatio_def,
        bayesianPosterior_div_reducedPosterior_density_eq π₀ hΓ hG hU hV y x]
      change Real.log (L x / Lx (U_rᵀ.toEuclideanLin x)) +
          Real.log ((Zs / Z) * (L x / Ls x)) -
          Real.log ((Zs / Z) * (L x / Lred (U_rᵀ.toEuclideanLin x))) = _
      rw [← Real.log_mul (div_pos hL_pos hLx_pos).ne'
          (mul_pos (div_pos hZspos hZpos) (div_pos hL_pos hLs_pos)).ne',
        ← Real.log_div (mul_pos (div_pos hL_pos hLx_pos)
          (mul_pos (div_pos hZspos hZpos) (div_pos hL_pos hLs_pos))).ne'
          (mul_pos (div_pos hZspos hZpos) (div_pos hL_pos hLred_pos)).ne']
      congr 1
      field_simp [hZpos.ne', hZspos.ne', hL_pos.ne', hLs_pos.ne', hLx_pos.ne', hLred_pos.ne']
  have hφ_m : Measurable φ := by
    rw [show φ = fun x ↦ Real.log ((L x / Lx (U_rᵀ.toEuclideanLin x)) /
        (Ls x / Lred (U_rᵀ.toEuclideanLin x))) from funext hφ_eq]
    exact ((hL_m.div (hLx_m.comp hUr_m)).div (hLs_m.div (hLred_m.comp hUr_m))).log
  have hLφ := integrable_mul_likelihood_of_bayesianPosterior hΓ.posSemidef hG y
    ((hInt1.add hInt2).sub hIntRatio)
  have hφ_nn : 0 ≤ ∫ x, φ x ∂μy := by
    rw [bayesianPosterior_disintegrate_orthSplit π₀ hΓ.posSemidef hG hU y hφ_m hLφ]
    refine mul_nonneg (inv_nonneg.mpr hZpos.le) (integral_nonneg fun x_r ↦ ?_)
    let μr := condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r
    let recons : EuclideanSpace ℝ ι₂ → EuclideanSpace ℝ ι :=
      fun z ↦ U_r.toEuclideanLin x_r + U_perp.toEuclideanLin z
    have ⟨hIntL, hLx_pos', _⟩ := fiberLikelihood_pos_and_le_one π₀ hΓ.posSemidef hG U_r U_perp y x_r
    have ⟨hIntLs, hLred_pos', _⟩ := fiberLikelihood_pos_and_le_one π₀ hS.posSemidef hVsG U_r U_perp
      (V_sᵀ.toEuclideanLin y) x_r
    have hLx_pos : 0 < Lx x_r := hLx_pos'; have hLred_pos : 0 < Lred x_r := hLred_pos'
    let pf : EuclideanSpace ℝ ι₂ → ℝ := fun z ↦ L (recons z) / Lx x_r
    let qf : EuclideanSpace ℝ ι₂ → ℝ := fun z ↦ Ls (recons z) / Lred x_r
    have hrec_z : Measurable recons :=
      (measurable_const : Measurable fun _ : EuclideanSpace ℝ ι₂ ↦ U_r.toEuclideanLin x_r).add
        U_perp.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    have hkl_int : Integrable (fun z ↦ pf z * Real.log (pf z / qf z)) μr := by
      have hlog_m := (((hL_m.comp hrec_z).div_const (Lx x_r)).div
        ((hLs_m.comp hrec_z).div_const (Lred x_r))).log
      refine (integrable_const ((Lx x_r)⁻¹ * (1 + |Real.log (Lred x_r / Lx x_r)|))).mono'
        ((hIntL.div_const (Lx x_r)).aestronglyMeasurable.mul hlog_m.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      have hL_pos : 0 < L (recons z) := anisotropicGaussianLikelihood_pos Γ G y (recons z)
      have hLs_pos : 0 < Ls (recons z) := anisotropicGaussianLikelihood_pos (V_sᵀ * Γ * V_s)
        (fun w ↦ V_sᵀ.toEuclideanLin (G w)) (V_sᵀ.toEuclideanLin y) (recons z)
      have hu_pos : 0 < L (recons z) / Ls (recons z) := div_pos hL_pos hLs_pos
      have ⟨hnn1, hle1⟩ := neg_mul_log_le_one_of_pos_le_one hu_pos
        ((div_le_one hLs_pos).mpr (anisotropicGaussianLikelihood_le_reduced hΓ G hV y (recons z)))
      have hsplit : pf z * Real.log (pf z / qf z) = (Lx x_r)⁻¹ *
          (Ls (recons z) * ((L (recons z) / Ls (recons z)) *
            Real.log (L (recons z) / Ls (recons z))) +
            L (recons z) * Real.log (Lred x_r / Lx x_r)) := by
        rw [show pf z / qf z = (L (recons z) / Ls (recons z)) * (Lred x_r / Lx x_r) by
            dsimp only [pf, qf]; field_simp [hLx_pos.ne', hLred_pos.ne', hLs_pos.ne'],
          Real.log_mul hu_pos.ne' (div_pos hLred_pos hLx_pos).ne']
        dsimp only [pf]; field_simp [hLx_pos.ne', hLs_pos.ne']
      rw [hsplit, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hLx_pos)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
        (inv_pos.mpr hLx_pos).le
      · rw [abs_mul, abs_of_pos hLs_pos, show |(L (recons z) / Ls (recons z)) *
            Real.log (L (recons z) / Ls (recons z))| = -((L (recons z) / Ls (recons z)) *
            Real.log (L (recons z) / Ls (recons z))) by rw [← abs_neg, abs_of_nonneg hnn1]]
        exact (mul_le_of_le_one_left hnn1
          (anisotropicGaussianLikelihood_le_one hS.posSemidef _ _ _)).trans hle1
      · rw [abs_mul, abs_of_pos hL_pos]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (anisotropicGaussianLikelihood_le_one hΓ.posSemidef _ _ _)
    have hgibbs := integral_mul_log_div_nonneg
      (fun z ↦ div_pos (anisotropicGaussianLikelihood_pos Γ G y _) hLx_pos)
      (fun z ↦ div_pos (anisotropicGaussianLikelihood_pos _ _ _ _) hLred_pos)
      (hIntL.div_const _) (hIntLs.div_const _)
      (by simp only [integral_div]; exact div_self hLx_pos.ne')
      (by simp only [integral_div]; exact div_self hLred_pos.ne') hkl_int
    rw [show ∫ z, L (recons z) * φ (recons z) ∂μr =
        Lx x_r * ∫ z, pf z * Real.log (pf z / qf z) ∂μr by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only; rw [hφ_eq (recons z), orthSplit_ur_rec hU x_r z]
      dsimp only [pf, qf]
      rw [← mul_assoc, mul_comm (Lx x_r) (L (recons z) / Lx x_r), div_mul_cancel₀ _ hLx_pos.ne']]
    exact mul_nonneg hLx_pos.le hgibbs
  rw [klDiv_bayesianPosterior_reducedPosterior_eq π₀ hΓ hG U_r U_perp hV y]
  have hdiff : ∫ x, φ x ∂μy =
      (∫ x, firstTermLogRatio π₀ Γ G U_r U_perp y x ∂μy) +
        (∫ x, secondTermLogRatio π₀ Γ G V_s y x ∂μy) -
        ∫ x, Real.log (p x / q x) ∂μy := by
    have h12 : Integrable (fun x ↦ firstTermLogRatio π₀ Γ G U_r U_perp y x +
        secondTermLogRatio π₀ Γ G V_s y x) μy := hInt1.add hInt2
    change ∫ x, (firstTermLogRatio π₀ Γ G U_r U_perp y x +
        secondTermLogRatio π₀ Γ G V_s y x) - Real.log (p x / q x) ∂μy = _
    rw [integral_sub h12 hIntRatio, integral_add hInt1 hInt2]
  linarith

end PointwiseTwoTermKL

/-! ### 3. End-to-end expected KL upper bound (`eq:diag:two-terms`, `eq:tempered:HX`,
`eq:tempered:J`) -/

section EndToEndKLBound

/-- Measurability of $y \mapsto D_{\mathrm{KL}}(\pi(\cdot\mid y)\,\Vert\,\pi^*(\cdot\mid y))$. -/
theorem measurable_toReal_klDiv_bayesianPosterior_reducedPosterior {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) :
    Measurable (fun y ↦ (klDiv (bayesianPosterior π₀ Γ G y)
      (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal) := by
  have hVs_m := V_sᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hUr_m := U_rᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hVsG := hVs_m.comp hG
  have hS := hV.posDef_conj hΓ
  let cs := (2 * π) ^ (-(Fintype.card κ₁ : ℝ) / 2) * (V_sᵀ * Γ * V_s).det ^ (-(1 : ℝ) / 2)
  have hcs1 : (2 * π) ^ (-(Fintype.card κ₁ : ℝ) / 2) ≠ 0 := by positivity
  have hcs2 : (V_sᵀ * Γ * V_s).det ^ (-(1 : ℝ) / 2) ≠ 0 := by have := hS.det_pos; positivity
  let f : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι → ℝ := fun y x ↦
    Real.log (gibbsDensity π₀ (anisotropicGaussianPotential Γ G y) x /
      weightedGibbsDensity π₀
        (fun z ↦ reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
          (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin z)) (fun _ ↦ 0) x)
  have heq_f : ∀ p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι,
      Function.uncurry f p = Real.log (((cs * gibbsPartition π₀ (anisotropicGaussianPotential
          (V_sᵀ * Γ * V_s) (fun z ↦ V_sᵀ.toEuclideanLin (G z)) (V_sᵀ.toEuclideanLin p.1))) /
        gibbsPartition π₀ (anisotropicGaussianPotential Γ G p.1)) *
        (anisotropicGaussianLikelihood Γ G p.1 p.2 /
          reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
            (V_sᵀ.toEuclideanLin p.1) (U_rᵀ.toEuclideanLin p.2))) := fun p ↦ by
    dsimp only [Function.uncurry, f, cs]
    have hZpos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hΓ.posSemidef hG p.1
    have hZspos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hS.posSemidef hVsG
      (V_sᵀ.toEuclideanLin p.1)
    have hRML_pos := reducedMarginalLikelihood_pos π₀ hΓ hG U_r U_perp hV p.1
      (U_rᵀ.toEuclideanLin p.2)
    rw [gibbsDensity_apply, weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, neg_zero,
      Real.exp_zero, mul_one, reducedPosterior_partition_eq_const_mul π₀ hΓ hG hU hV p.1,
      ← anisotropicGaussianLikelihood_apply]
    congr 1; field_simp [hcs1, hcs2, hZpos.ne', hZspos.ne', hRML_pos.ne']
  have hrml_m : Measurable (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι₁ ↦
      reducedMarginalLikelihood G Γ U_r U_perp V_s π₀ (V_sᵀ.toEuclideanLin p.1) p.2) := by
    simp_rw [reducedMarginalLikelihood_eq_const_mul]
    exact measurable_const.mul
      ((measurable_fiberLikelihood π₀ (V_sᵀ * Γ * V_s) hVsG U_r U_perp).comp
        ((hVs_m.comp measurable_fst).prodMk measurable_snd))
  have hf_m : Measurable (Function.uncurry f) := by
    rw [funext heq_f]
    exact (((measurable_const.mul ((measurable_gibbsPartition_anisotropicGaussianPotential π₀
        (V_sᵀ * Γ * V_s) hVsG).comp (hVs_m.comp measurable_fst))).div
      ((measurable_gibbsPartition_anisotropicGaussianPotential π₀ Γ hG).comp measurable_fst)).mul
      ((measurable_uncurry_anisotropicGaussianLikelihood Γ hG).div
        (hrml_m.comp (measurable_fst.prodMk (hUr_m.comp measurable_snd))))).log
  let κp := anisotropicGibbsPosteriorKernel π₀ hΓ.posSemidef hG
  rw [show (fun y ↦ (klDiv (bayesianPosterior π₀ Γ G y)
        (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal) =
      fun y ↦ ∫ x, f y x ∂(κp y) from funext fun y ↦ by
    rw [klDiv_bayesianPosterior_reducedPosterior_eq π₀ hΓ hG U_r U_perp hV y,
      bayesianPosterior_def, anisotropicGibbsPosteriorKernel_apply]]
  exact (hf_m.stronglyMeasurable.integral_kernel_prod_right' (κ := κp)).measurable

/-- **End-to-end expected $\alpha$-LIS KL upper bound (`eq:diag:two-terms`, `eq:tempered:HX`,
`eq:tempered:J`)**: for $\alpha \in [0, 1)$, under `PriorSubspaceLSI π₀ C_bar` (`ass:prior`) and
`JointSubspaceLSI π₀ Γ G C_bar` (`ass:joint`), smooth forward map `G`, $\Gamma \succ 0$, and
orthogonal input/output splittings `[U_r, U_perp]` and `[V_s, V_perp]`,
$$\mathbb{E}_{y\sim p_\alpha}\bigl[D_{\mathrm{KL}}(\pi(\cdot\mid y)\,\Vert\,\pi^*(\cdot\mid y))
\bigr] \le \frac{\bar C}{2}\bigl(\mathrm{Tr}(U_\perp^\top H^\alpha_{X\mid y^\dagger} U_\perp)
+ J_\alpha(V_s)\bigr),$$
and the expected KL integrand is `pAlphaMeasure π₀ Γ G y_dag α`-integrable. -/
theorem kl_expected_alpha_le_alphaLIS {ι ι₁ ι₂ κ κ₁ κ₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {C_bar : ℝ} (hPrior : PriorSubspaceLSI π₀ C_bar)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    [IsFiniteMeasure (bayesianJointMeasure π₀ Γ G)]
    (hJoint : JointSubspaceLSI π₀ Γ G C_bar)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    {V_s : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ} (hV : IsOrthogonalSplit V_s V_perp)
    (y_dag : EuclideanSpace ℝ κ) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    (hInt_diag : ∀ i j, Integrable (fun x ↦ ((jacobianMatrix G x)ᵀ * Γ⁻¹ *
      temperedKernelMatrix Γ y_dag (G x) α * Γ⁻¹ * jacobianMatrix G x) i j)
      (temperedPosterior π₀ Γ G y_dag α))
    (hInt_obj : ∀ i : ι, Integrable (fun x ↦ ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s *
      temperedKernelMatrix Γ y_dag (G x) α * gammaOrthProj Γ V_s * jacobianMatrix G x) i i)
      (temperedPosterior π₀ Γ G y_dag α))
    (hInt_grad_in : ∀ y, Integrable (fun x ↦
      (U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹ * vecOuter (y - G x) (y - G x) *
        Γ⁻¹ * jacobianMatrix G x * U_perp).trace) (bayesianPosterior π₀ Γ G y))
    (hInt_grad_out : ∀ y, Integrable (fun x ↦
      ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s * vecOuter (y - G x) (y - G x) *
        gammaOrthProj Γ V_s * jacobianMatrix G x).trace) (bayesianPosterior π₀ Γ G y))
    (hInt_lhs_in : Integrable (fun y ↦ ∫ x, firstTermLogRatio π₀ Γ G U_r U_perp y x
      ∂(bayesianPosterior π₀ Γ G y)) (pAlphaMeasure π₀ Γ G y_dag α))
    (hInt_lhs_out : Integrable (fun y ↦ ∫ x, secondTermLogRatio π₀ Γ G V_s y x
      ∂(bayesianPosterior π₀ Γ G y)) (pAlphaMeasure π₀ Γ G y_dag α)) :
    Integrable (fun y ↦ (klDiv (bayesianPosterior π₀ Γ G y)
        (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal)
        (pAlphaMeasure π₀ Γ G y_dag α) ∧
      ∫ y, (klDiv (bayesianPosterior π₀ Γ G y)
          (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal
          ∂(pAlphaMeasure π₀ Γ G y_dag α) ≤
        (C_bar / 2) *
          ((U_perpᵀ * alphaInputDiagnostic π₀ Γ G y_dag (jacobianMatrix G) α * U_perp).trace +
            outputObjectiveJ π₀ Γ G y_dag (jacobianMatrix G) α V_s) := by
  have hG_m := hG.continuous.measurable
  have hkl_m := measurable_toReal_klDiv_bayesianPosterior_reducedPosterior π₀ hΓ hG_m hU
    hV.halfOrthogonal_left
  have hpt := fun y ↦ klDiv_bayesianPosterior_reducedPosterior_le_first_add_second π₀ hΓ hG_m hU
    hV.halfOrthogonal_left y
  have hkl_int : Integrable (fun y ↦ (klDiv (bayesianPosterior π₀ Γ G y)
      (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal) (pAlphaMeasure π₀ Γ G y_dag α) :=
    (hInt_lhs_in.add hInt_lhs_out).mono' hkl_m.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hpt y)
  have h1 := firstTerm_le_half_mul_trace_alphaInputDiagnostic π₀ hPrior hΓ hG hU y_dag
    ⟨hα.1, hα.2.le⟩ hInt_diag (fun y ↦ integrable_firstTermLogRatio π₀ hΓ.posSemidef hG_m hU y)
    hInt_grad_in hInt_lhs_in
  have h2 := secondTerm_le_half_mul_outputObjectiveJ π₀ hΓ hG hJoint hV y_dag hα hInt_obj
    hInt_grad_out hInt_lhs_out
  refine ⟨hkl_int, ?_⟩
  calc ∫ y, (klDiv (bayesianPosterior π₀ Γ G y)
          (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal ∂(pAlphaMeasure π₀ Γ G y_dag α)
      ≤ ∫ y, ((∫ x, firstTermLogRatio π₀ Γ G U_r U_perp y x ∂(bayesianPosterior π₀ Γ G y)) +
          (∫ x, secondTermLogRatio π₀ Γ G V_s y x ∂(bayesianPosterior π₀ Γ G y)))
          ∂(pAlphaMeasure π₀ Γ G y_dag α) :=
        integral_mono hkl_int (hInt_lhs_in.add hInt_lhs_out) hpt
    _ = (∫ y, (∫ x, firstTermLogRatio π₀ Γ G U_r U_perp y x ∂(bayesianPosterior π₀ Γ G y))
          ∂(pAlphaMeasure π₀ Γ G y_dag α)) +
        (∫ y, (∫ x, secondTermLogRatio π₀ Γ G V_s y x ∂(bayesianPosterior π₀ Γ G y))
          ∂(pAlphaMeasure π₀ Γ G y_dag α)) := integral_add hInt_lhs_in hInt_lhs_out
    _ ≤ _ := by linarith

/-- **End-to-end $\alpha = 1$ (DB-LIS) KL upper bound (`eq:diag:two-terms`,
`rem:tempered:out-α=0-diagnostic`, `main.tex:346-354, 1203-1277`)**: at $\alpha = 1$
($p_1 = \delta_{y^\dagger}$), under `PriorSubspaceLSI π₀ C_bar` and the reduced-posterior LSI at
$V_s^\top y^\dagger$ (guaranteed for `evidenceMeasure`-a.e. $y^\dagger$ by `cor:joint`),
$$D_{\mathrm{KL}}(\pi(\cdot\mid y^\dagger)\,\Vert\,\pi^*(\cdot\mid y^\dagger)) \le
\frac{\bar{C}}{2}\bigl(\mathrm{Tr}(U_\perp^\top H^1_{X\mid y^\dagger} U_\perp) +
J_1(V_s)\bigr).$$ -/
theorem kl_expected_alpha_le_alphaLIS_one {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {C_bar : ℝ} (hPrior : PriorSubspaceLSI π₀ C_bar)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    (y_dag : EuclideanSpace ℝ κ)
    (hlsi_y : (bayesianPosterior π₀ (V_sᵀ * Γ * V_s) (fun z ↦ V_sᵀ.toEuclideanLin (G z))
      (V_sᵀ.toEuclideanLin y_dag)).LogSobolevInequality C_bar)
    (hInt_diag : ∀ i j, Integrable (fun x ↦ ((jacobianMatrix G x)ᵀ * Γ⁻¹ *
      temperedKernelMatrix Γ y_dag (G x) 1 * Γ⁻¹ * jacobianMatrix G x) i j)
      (temperedPosterior π₀ Γ G y_dag 1))
    (hInt_obj : ∀ i : ι, Integrable (fun x ↦ ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s *
      temperedKernelMatrix Γ y_dag (G x) 1 * gammaOrthProj Γ V_s * jacobianMatrix G x) i i)
      (temperedPosterior π₀ Γ G y_dag 1)) :
    ∫ y, (klDiv (bayesianPosterior π₀ Γ G y)
        (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal
        ∂(pAlphaMeasure π₀ Γ G y_dag 1) ≤
      (C_bar / 2) *
        ((U_perpᵀ * alphaInputDiagnostic π₀ Γ G y_dag (jacobianMatrix G) 1 * U_perp).trace +
          outputObjectiveJ π₀ Γ G y_dag (jacobianMatrix G) 1 V_s) := by
  have hG_m := hG.continuous.measurable
  have hpt := klDiv_bayesianPosterior_reducedPosterior_le_first_add_second π₀ hΓ hG_m hU hV y_dag
  have h1 := firstTerm_le_half_mul_trace_alphaInputDiagnostic_one π₀ hPrior hΓ hG hU y_dag
    (integrable_firstTermLogRatio π₀ hΓ.posSemidef hG_m hU y_dag) hInt_diag
  have h2 := secondTerm_le_half_mul_outputObjectiveJ_one π₀ hΓ hG hV y_dag hlsi_y hInt_obj
  rw [pAlphaMeasure_one, integral_dirac] at h1 h2 ⊢
  linarith

/-- **Evidence-a.e. end-to-end $\alpha = 1$ (DB-LIS) KL upper bound (`main.tex:283-303, 346-354,
1203-1277`)**: under `PriorSubspaceLSI π₀ C_bar` (`ass:prior`) and `JointSubspaceLSI π₀ Γ G C_bar`
(`ass:joint`), the $\alpha = 1$ KL upper bound holds for `evidenceMeasure π₀ Γ G`-almost every
observation $y^\dagger$. -/
theorem ae_kl_expected_alpha_le_alphaLIS_one {ι ι₁ ι₂ κ κ₁ κ₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {C_bar : ℝ} (hPrior : PriorSubspaceLSI π₀ C_bar)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    [IsFiniteMeasure (bayesianJointMeasure π₀ Γ G)]
    (hJoint : JointSubspaceLSI π₀ Γ G C_bar)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    {V_s : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ} (hV : IsOrthogonalSplit V_s V_perp) :
    ∀ᵐ y_dag ∂(evidenceMeasure π₀ Γ G),
      (∀ i j, Integrable (fun x ↦ ((jacobianMatrix G x)ᵀ * Γ⁻¹ *
        temperedKernelMatrix Γ y_dag (G x) 1 * Γ⁻¹ * jacobianMatrix G x) i j)
        (temperedPosterior π₀ Γ G y_dag 1)) →
      (∀ i : ι, Integrable (fun x ↦ ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s *
        temperedKernelMatrix Γ y_dag (G x) 1 * gammaOrthProj Γ V_s * jacobianMatrix G x) i i)
        (temperedPosterior π₀ Γ G y_dag 1)) →
      ∫ y, (klDiv (bayesianPosterior π₀ Γ G y)
          (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal
          ∂(pAlphaMeasure π₀ Γ G y_dag 1) ≤
        (C_bar / 2) *
          ((U_perpᵀ * alphaInputDiagnostic π₀ Γ G y_dag (jacobianMatrix G) 1 * U_perp).trace +
            outputObjectiveJ π₀ Γ G y_dag (jacobianMatrix G) 1 V_s) :=
  (ae_logSobolevInequality_reducedPosterior_of_jointSubspaceLSI π₀ hΓ hG.continuous.measurable
    hJoint hV).mono fun y_dag hlsi_y hInt_diag hInt_obj ↦
      kl_expected_alpha_le_alphaLIS_one π₀ hPrior hΓ hG hU hV.halfOrthogonal_left y_dag hlsi_y
        hInt_diag hInt_obj

end EndToEndKLBound

/-! ### 4. Accumulated posterior information (`sec:tempered:acc`, `main.tex:358-370`) -/

section AccumulatedPosteriorInformation

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons c s hc ih =>
    have hc' : IntervalIntegrable (f c) volume a b := hf c (Finset.mem_cons_self _ _)
    have hs' := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    refine ⟨by simp only [Finset.sum_cons]; exact hc'.add hs'.1, ?_⟩
    simp only [Finset.sum_cons]; rw [intervalIntegral.integral_add hc' hs'.1, hs'.2]

private lemma mul_matrixIntervalIntegral_mul {l m n p : Type*} [Fintype m] [Fintype n]
    (a b : ℝ) (A : Matrix l m ℝ) {F : ℝ → Matrix m n ℝ} (B : Matrix n p ℝ)
    (hInt : ∀ j k, IntervalIntegrable (fun t ↦ F t j k) volume a b) :
    A * matrixIntervalIntegral a b F * B = matrixIntervalIntegral a b (fun t ↦ A * F t * B) := by
  ext i r
  simp only [Matrix.mul_apply, matrixIntervalIntegral_apply, Finset.sum_mul]
  rw [(intervalIntegrable_sum_finset Finset.univ fun k _ ↦
    (intervalIntegrable_sum_finset Finset.univ fun j _ ↦
      ((hInt j k).const_mul (A i j)).mul_const (B k r)).1).2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(intervalIntegrable_sum_finset Finset.univ fun j _ ↦
    ((hInt j k).const_mul (A i j)).mul_const (B k r)).2]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

private lemma trace_matrixIntervalIntegral {m : Type*} [Fintype m]
    (a b : ℝ) {F : ℝ → Matrix m m ℝ}
    (hInt : ∀ i : m, IntervalIntegrable (fun t ↦ F t i i) volume a b) :
    (matrixIntervalIntegral a b F).trace = ∫ t in a..b, (F t).trace := by
  simp only [Matrix.trace, Matrix.diag, matrixIntervalIntegral_apply]
  exact (intervalIntegrable_sum_finset Finset.univ fun i _ ↦ hInt i).2.symm

/-- Symmetry of the accumulated $\alpha$-LIS input diagnostic matrix
$H^{[\alpha_0, \alpha_1]}_{X\mid y^\dagger}$. -/
theorem isSymm_accumulatedInputDiagnostic {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) {Γ : Matrix κ κ ℝ} (hΓ : Γ.IsSymm)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α₀ α₁ : ℝ) :
    (accumulatedInputDiagnostic π₀ Γ G y_dag J α₀ α₁).IsSymm := by
  ext i j
  simp only [accumulatedInputDiagnostic_def, Matrix.transpose_apply, matrixIntervalIntegral_apply]
  exact intervalIntegral.integral_congr fun α _ ↦
    congr_fun (congr_fun (isSymm_alphaInputDiagnostic π₀ hΓ G y_dag J α).eq i) j

/-- Hermitianness of the real symmetric accumulated input diagnostic matrix
$H^{[\alpha_0, \alpha_1]}_{X\mid y^\dagger}$. -/
theorem isHermitian_accumulatedInputDiagnostic {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) {Γ : Matrix κ κ ℝ} (hΓ : Γ.IsSymm)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α₀ α₁ : ℝ) :
    (accumulatedInputDiagnostic π₀ Γ G y_dag J α₀ α₁).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (isSymm_accumulatedInputDiagnostic π₀ hΓ G y_dag J α₀ α₁).eq

/-- Positive semidefiniteness of the $\alpha$-LIS input diagnostic matrix
$H^\alpha_{X\mid y^\dagger}$ for $\alpha \le 1$. -/
theorem posSemidef_alphaInputDiagnostic {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) {α : ℝ} (hα : α ≤ 1)
    (hInt : ∀ i j, Integrable (fun x ↦ ((J x)ᵀ * Γ⁻¹ * temperedKernelMatrix Γ y_dag (G x) α *
      Γ⁻¹ * J x) i j) (temperedPosterior π₀ Γ G y_dag α)) :
    (alphaInputDiagnostic π₀ Γ G y_dag J α).PosSemidef := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hΓt : Γ.IsSymm := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.isHermitian
  have hΓinv_t : Γ⁻¹ᵀ = Γ⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.inv.isHermitian.eq
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isSymm_alphaInputDiagnostic π₀ hΓt G y_dag J α) fun v ↦ ?_
  have hquad : star v ⬝ᵥ (alphaInputDiagnostic π₀ Γ G y_dag J α *ᵥ v) =
      ∫ x, star v ⬝ᵥ (((J x)ᵀ * Γ⁻¹ * temperedKernelMatrix Γ y_dag (G x) α *
        Γ⁻¹ * J x) *ᵥ v) ∂(temperedPosterior π₀ Γ G y_dag α) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, alphaInputDiagnostic_def,
      matrixIntegral_apply, Finset.mul_sum]
    simp_rw [← integral_mul_const, ← integral_const_mul]
    simp_rw [← (integrable_sum_finset Finset.univ fun j _ ↦
      ((hInt _ j).mul_const (v j)).const_mul (v _)).2]
    rw [← (integrable_sum_finset Finset.univ fun i _ ↦ (integrable_sum_finset Finset.univ
      fun j _ ↦ ((hInt i j).mul_const (v j)).const_mul (v i)).1).2]
  rw [hquad]
  refine integral_nonneg fun x ↦ ?_
  rw [show (J x)ᵀ * Γ⁻¹ * temperedKernelMatrix Γ y_dag (G x) α * Γ⁻¹ * J x =
      ((J x)ᵀ * Γ⁻¹) * temperedKernelMatrix Γ y_dag (G x) α * ((J x)ᵀ * Γ⁻¹)ᴴ by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, hΓinv_t, Matrix.mul_assoc]]
  exact ((posSemidef_temperedKernelMatrix hΓ.posSemidef y_dag (G x) hα
    ).mul_mul_conjTranspose_same _).dotProduct_mulVec_nonneg v

/-- Positive semidefiniteness of the accumulated input diagnostic matrix
$H^{[\alpha_0, \alpha_1]}_{X\mid y^\dagger}$ for $[\alpha_0, \alpha_1] \subseteq [0, 1]$ with
$\alpha_0 \le \alpha_1$. -/
theorem posSemidef_accumulatedInputDiagnostic {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) {α₀ α₁ : ℝ} (h01 : α₀ ≤ α₁)
    (hsub : Icc α₀ α₁ ⊆ Icc (0 : ℝ) 1)
    (hInt_alpha : ∀ α ∈ Icc α₀ α₁, ∀ i j, Integrable (fun x ↦
      ((J x)ᵀ * Γ⁻¹ * temperedKernelMatrix Γ y_dag (G x) α * Γ⁻¹ * J x) i j)
      (temperedPosterior π₀ Γ G y_dag α))
    (hInt_acc : ∀ i j, IntervalIntegrable
      (fun α ↦ alphaInputDiagnostic π₀ Γ G y_dag J α i j) volume α₀ α₁) :
    (accumulatedInputDiagnostic π₀ Γ G y_dag J α₀ α₁).PosSemidef := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hΓt : Γ.IsSymm := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isSymm_accumulatedInputDiagnostic π₀ hΓt G y_dag J α₀ α₁) fun v ↦ ?_
  have hquad : star v ⬝ᵥ (accumulatedInputDiagnostic π₀ Γ G y_dag J α₀ α₁ *ᵥ v) =
      ∫ α in α₀..α₁, star v ⬝ᵥ (alphaInputDiagnostic π₀ Γ G y_dag J α *ᵥ v) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, accumulatedInputDiagnostic_def,
      matrixIntervalIntegral_apply, Finset.mul_sum]
    simp_rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    simp_rw [← (intervalIntegrable_sum_finset Finset.univ fun j _ ↦
      ((hInt_acc _ j).mul_const (v j)).const_mul (v _)).2]
    rw [← (intervalIntegrable_sum_finset Finset.univ fun i _ ↦ (intervalIntegrable_sum_finset
      Finset.univ fun j _ ↦ ((hInt_acc i j).mul_const (v j)).const_mul (v i)).1).2]
  rw [hquad]
  exact intervalIntegral.integral_nonneg h01 fun α hα ↦
    (posSemidef_alphaInputDiagnostic π₀ hΓ G y_dag J (hsub hα).2
      (hInt_alpha α hα)).dotProduct_mulVec_nonneg v

/-- Interval additivity of the accumulated input diagnostic matrix (`sec:tempered:acc`):
$H^{[\alpha_0, \alpha_1]}_{X\mid y^\dagger} + H^{[\alpha_1, \alpha_2]}_{X\mid y^\dagger} =
H^{[\alpha_0, \alpha_2]}_{X\mid y^\dagger}$. -/
theorem accumulatedInputDiagnostic_add_adjacent {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) {α₀ α₁ α₂ : ℝ}
    (h01 : ∀ i j, IntervalIntegrable (fun α ↦ alphaInputDiagnostic π₀ Γ G y_dag J α i j)
      volume α₀ α₁)
    (h12 : ∀ i j, IntervalIntegrable (fun α ↦ alphaInputDiagnostic π₀ Γ G y_dag J α i j)
      volume α₁ α₂) :
    accumulatedInputDiagnostic π₀ Γ G y_dag J α₀ α₁ +
        accumulatedInputDiagnostic π₀ Γ G y_dag J α₁ α₂ =
      accumulatedInputDiagnostic π₀ Γ G y_dag J α₀ α₂ := by
  ext i j
  simp only [Matrix.add_apply, accumulatedInputDiagnostic_def, matrixIntervalIntegral_apply]
  exact intervalIntegral.integral_add_adjacent_intervals (h01 i j) (h12 i j)

/-- Interval additivity of the accumulated output objective (`sec:tempered:acc`):
$J^{[\alpha_0, \alpha_1]}(V_s) + J^{[\alpha_1, \alpha_2]}(V_s) =
J^{[\alpha_0, \alpha_2]}(V_s)$. -/
theorem accumulatedOutputObjectiveJ_add_adjacent {ι κ κ₁ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) {α₀ α₁ α₂ : ℝ} (V_s : Matrix κ κ₁ ℝ)
    (h01 : IntervalIntegrable (fun α ↦ outputObjectiveJ π₀ Γ G y_dag J α V_s) volume α₀ α₁)
    (h12 : IntervalIntegrable (fun α ↦ outputObjectiveJ π₀ Γ G y_dag J α V_s) volume α₁ α₂) :
    accumulatedOutputObjectiveJ π₀ Γ G y_dag J α₀ α₁ V_s +
        accumulatedOutputObjectiveJ π₀ Γ G y_dag J α₁ α₂ V_s =
      accumulatedOutputObjectiveJ π₀ Γ G y_dag J α₀ α₂ V_s := by
  simp only [accumulatedOutputObjectiveJ_def]
  exact intervalIntegral.integral_add_adjacent_intervals h01 h12

/-- **Accumulated expected KL upper bound (`sec:tempered:acc`, `main.tex:358-370`)**: for
$[\alpha_0, \alpha_1] \subseteq [0, 1]$ with $\alpha_0 \le \alpha_1$, integrating
`kl_expected_alpha_le_alphaLIS` over $\alpha \in [\alpha_0, \alpha_1]$ (using that the single
endpoint $\{1\}$ has Lebesgue measure zero) yields
$$\int_{\alpha_0}^{\alpha_1} \mathbb{E}_{y\sim p_\alpha}\bigl[
D_{\mathrm{KL}}(\pi(\cdot\mid y)\,\Vert\,\pi^*(\cdot\mid y))\bigr]\,\mathrm{d}\alpha
\le \frac{\bar{C}}{2}\bigl(\mathrm{Tr}(U_\perp^\top H^{[\alpha_0, \alpha_1]}_{X\mid y^\dagger}
U_\perp) + J^{[\alpha_0, \alpha_1]}(V_s)\bigr).$$ -/
theorem kl_accumulated_le_alphaLIS {ι ι₁ ι₂ κ κ₁ κ₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {C_bar : ℝ} (hPrior : PriorSubspaceLSI π₀ C_bar)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    [IsFiniteMeasure (bayesianJointMeasure π₀ Γ G)]
    (hJoint : JointSubspaceLSI π₀ Γ G C_bar)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    {V_s : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ} (hV : IsOrthogonalSplit V_s V_perp)
    (y_dag : EuclideanSpace ℝ κ) {α₀ α₁ : ℝ} (h01 : α₀ ≤ α₁)
    (hsub : Icc α₀ α₁ ⊆ Icc (0 : ℝ) 1)
    (hInt_diag : ∀ α ∈ Icc α₀ α₁, ∀ i j, Integrable (fun x ↦ ((jacobianMatrix G x)ᵀ * Γ⁻¹ *
      temperedKernelMatrix Γ y_dag (G x) α * Γ⁻¹ * jacobianMatrix G x) i j)
      (temperedPosterior π₀ Γ G y_dag α))
    (hInt_obj : ∀ α ∈ Icc α₀ α₁, ∀ i : ι, Integrable (fun x ↦ ((jacobianMatrix G x)ᵀ *
      gammaOrthProj Γ V_s * temperedKernelMatrix Γ y_dag (G x) α * gammaOrthProj Γ V_s *
      jacobianMatrix G x) i i) (temperedPosterior π₀ Γ G y_dag α))
    (hInt_grad_in : ∀ y, Integrable (fun x ↦
      (U_perpᵀ * (jacobianMatrix G x)ᵀ * Γ⁻¹ * vecOuter (y - G x) (y - G x) *
        Γ⁻¹ * jacobianMatrix G x * U_perp).trace) (bayesianPosterior π₀ Γ G y))
    (hInt_grad_out : ∀ y, Integrable (fun x ↦
      ((jacobianMatrix G x)ᵀ * gammaOrthProj Γ V_s * vecOuter (y - G x) (y - G x) *
        gammaOrthProj Γ V_s * jacobianMatrix G x).trace) (bayesianPosterior π₀ Γ G y))
    (hInt_lhs_in : ∀ α ∈ Icc α₀ α₁, Integrable (fun y ↦ ∫ x, firstTermLogRatio π₀ Γ G U_r U_perp
      y x ∂(bayesianPosterior π₀ Γ G y)) (pAlphaMeasure π₀ Γ G y_dag α))
    (hInt_lhs_out : ∀ α ∈ Icc α₀ α₁, Integrable (fun y ↦ ∫ x, secondTermLogRatio π₀ Γ G V_s y x
      ∂(bayesianPosterior π₀ Γ G y)) (pAlphaMeasure π₀ Γ G y_dag α))
    (hInt_kl : IntervalIntegrable (fun α ↦ ∫ y, (klDiv (bayesianPosterior π₀ Γ G y)
      (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal ∂(pAlphaMeasure π₀ Γ G y_dag α))
      volume α₀ α₁)
    (hInt_accH : ∀ i j, IntervalIntegrable
      (fun α ↦ alphaInputDiagnostic π₀ Γ G y_dag (jacobianMatrix G) α i j) volume α₀ α₁)
    (hInt_accJ : IntervalIntegrable
      (fun α ↦ outputObjectiveJ π₀ Γ G y_dag (jacobianMatrix G) α V_s) volume α₀ α₁) :
    ∫ α in α₀..α₁, ∫ y, (klDiv (bayesianPosterior π₀ Γ G y)
        (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal
        ∂(pAlphaMeasure π₀ Γ G y_dag α) ≤
      (C_bar / 2) *
        ((U_perpᵀ * accumulatedInputDiagnostic π₀ Γ G y_dag (jacobianMatrix G) α₀ α₁ *
            U_perp).trace +
          accumulatedOutputObjectiveJ π₀ Γ G y_dag (jacobianMatrix G) α₀ α₁ V_s) := by
  have htr_int : ∀ i : ι₂, IntervalIntegrable (fun α ↦
      (U_perpᵀ * alphaInputDiagnostic π₀ Γ G y_dag (jacobianMatrix G) α * U_perp) i i)
      volume α₀ α₁ := fun i ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact (intervalIntegrable_sum_finset Finset.univ fun l _ ↦
      (intervalIntegrable_sum_finset Finset.univ fun k _ ↦
        ((hInt_accH k l).const_mul _).mul_const _).1).1
  have hH_tr_int : IntervalIntegrable (fun α ↦
      (U_perpᵀ * alphaInputDiagnostic π₀ Γ G y_dag (jacobianMatrix G) α * U_perp).trace)
      volume α₀ α₁ := by
    simp only [Matrix.trace, Matrix.diag]
    exact (intervalIntegrable_sum_finset Finset.univ fun i _ ↦ htr_int i).1
  have hrhs_int : IntervalIntegrable (fun α ↦ (C_bar / 2) *
      ((U_perpᵀ * alphaInputDiagnostic π₀ Γ G y_dag (jacobianMatrix G) α * U_perp).trace +
        outputObjectiveJ π₀ Γ G y_dag (jacobianMatrix G) α V_s)) volume α₀ α₁ :=
    (hH_tr_int.add hInt_accJ).const_mul (C_bar / 2)
  have hne1 : ∀ᵐ α : ℝ ∂volume, α ≠ 1 := by
    rw [ae_iff]; simp
  have hae : ∀ᵐ α ∂(volume.restrict (Icc α₀ α₁)),
      ∫ y, (klDiv (bayesianPosterior π₀ Γ G y)
          (reducedPosterior π₀ Γ G U_r U_perp V_s y)).toReal
          ∂(pAlphaMeasure π₀ Γ G y_dag α) ≤
        (C_bar / 2) *
          ((U_perpᵀ * alphaInputDiagnostic π₀ Γ G y_dag (jacobianMatrix G) α * U_perp).trace +
            outputObjectiveJ π₀ Γ G y_dag (jacobianMatrix G) α V_s) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine hne1.mono fun α hα_ne1 hα_icc ↦ ?_
    have hα_ico : α ∈ Ico (0 : ℝ) 1 :=
      ⟨(hsub hα_icc).1, lt_of_le_of_ne (hsub hα_icc).2 hα_ne1⟩
    exact (kl_expected_alpha_le_alphaLIS π₀ hPrior hΓ hG hJoint hU hV y_dag hα_ico
      (hInt_diag α hα_icc) (hInt_obj α hα_icc) hInt_grad_in hInt_grad_out
      (hInt_lhs_in α hα_icc) (hInt_lhs_out α hα_icc)).2
  have hmono := intervalIntegral.integral_mono_ae_restrict h01 hInt_kl hrhs_int hae
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hH_tr_int hInt_accJ,
    ← trace_matrixIntervalIntegral α₀ α₁ htr_int,
    ← mul_matrixIntervalIntegral_mul α₀ α₁ U_perpᵀ U_perp hInt_accH,
    ← accumulatedInputDiagnostic_def, ← accumulatedOutputObjectiveJ_def] at hmono
  exact hmono

/-- **Ky Fan optimality for accumulated $\alpha$-LIS input reduction (`sec:tempered:acc`,
`main.tex:1249`)**: for symmetric $\Gamma$, minimizing
$\mathrm{Tr}(U_\perp^\top H^{[\alpha_0, \alpha_1]}_{X\mid y^\dagger} U_\perp)$ over orthogonal
splits `[U_r, U_perp]` is equivalent to maximizing
$\mathrm{Tr}(U_r^\top H^{[\alpha_0, \alpha_1]}_{X\mid y^\dagger} U_r)$, bounded by the sum of the
top $r$ eigenvalues and attained by the $r$ leading eigenvectors. -/
theorem kyFan_accumulatedInputDiagnostic_optimal {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι))
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.IsSymm) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (y_dag : EuclideanSpace ℝ κ) (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α₀ α₁ : ℝ)
    {r : ℕ} (hr : r ≤ Fintype.card ι) :
    let H := accumulatedInputDiagnostic π₀ Γ G y_dag J α₀ α₁
    let hH := isHermitian_accumulatedInputDiagnostic π₀ hΓ G y_dag J α₀ α₁
    (∀ {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] {U_r : Matrix ι (Fin r) ℝ}
      {U_perp : Matrix ι ι₂ ℝ}, IsOrthogonalSplit U_r U_perp →
      (U_rᵀ * H * U_r).trace ≤ ∑ i : Fin r, hH.eigenvalues₀ (Fin.castLE hr i) ∧
      H.trace - ∑ i : Fin r, hH.eigenvalues₀ (Fin.castLE hr i) ≤ (U_perpᵀ * H * U_perp).trace) ∧
    (∃ U_r ∈ Matrix.stiefelMatrixSet ι (Fin r),
      (U_rᵀ * H * U_r).trace = ∑ i : Fin r, hH.eigenvalues₀ (Fin.castLE hr i)) :=
  kyFan_alphaInputDiagnostic_optimal
    (isHermitian_accumulatedInputDiagnostic π₀ hΓ G y_dag J α₀ α₁) hr

end AccumulatedPosteriorInformation

end Papers.arxiv_2605_21717
