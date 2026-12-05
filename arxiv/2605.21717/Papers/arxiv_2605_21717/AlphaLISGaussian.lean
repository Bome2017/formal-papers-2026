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

public import Papers.arxiv_2605_21717.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Product, Quadratic Expectation, and Disintegration Identities

Formalizes the Gaussian likelihood tempering identities and tilted-posterior disintegration
bridges of Appendix A (`sec:tempered-deriv`) of Arne Bouillon and Oliver R. A. Dunbar,
*Likelihood-informed dimension reduction across tempered Bayesian posteriors*
(`arXiv:2605.21717v1`), under standard Lean axioms:

1. **Shared analytic and measure-theoretic helpers**: adjoint linear actions
   `inner_toEuclideanLin_adj`, finite-sum integrability/continuity, matrix integral linearity
   `mul_matrixIntegral_mul`, trace outer-product norm `trace_mul_vecOuter_mul_transpose`,
   smooth Jacobian entry continuity `continuous_jacobianMatrix_entry`, Fréchet derivative
   `hasFDerivAt_neg_anisotropicGaussianPotential`, and posterior/entropy integrability helpers.
2. **Gaussian product and quadratic expectation identities**: tempering power law
   `multivariateGaussianPDFReal_rpow_eq`, product-of-Gaussians completion
   `multivariateGaussianPDFReal_mul_tempered`, quadratic expectation
   `matrixIntegral_vecOuter_sub_multivariateGaussian` (plus boundary cases $\alpha = 0, 1$),
   evidence density `evidenceMeasure_eq_withDensity`, exact partition normalization
   `weightedGibbsPartition_pAlpha_eq`, unnormalized vs. normalized proportionality
   `matrixIntegral_vecOuter_mul_tempered`, tilted-posterior Fubini bridge
   `lintegral_bayesianPosterior_pAlpha_eq_temperedPosterior`, and trace-quadratic bridge
   `integral_trace_quad_bayesianPosterior_pAlpha_eq`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_21717

/-! ### 0. Shared algebraic, analytic, and measure-theoretic helpers -/

section SharedHelpers

private theorem smul_inv_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {c : ℝ} (hc : c ≠ 0) :
    (c • Γ)⁻¹ = c⁻¹ • Γ⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΓ.det_pos.ne')]

/-- Adjoint identity `⟪A u, v⟫ = ⟪u, Aᵀ v⟫` for `Matrix.toEuclideanLin`. -/
theorem inner_toEuclideanLin_adj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (u : EuclideanSpace ℝ n)
    (v : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, Aᵀ.toEuclideanLin v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = (Aᵀ *ᵥ v.ofLp) ⬝ᵥ u.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Integrability and linearity of Bochner integrals for finite `Finset` sums. -/
theorem integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih =>
    have ha' : Integrable (fun x ↦ f a x) μ := hf a (Finset.mem_cons_self _ _)
    have hs' := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    refine ⟨by simp only [Finset.sum_cons]; exact ha'.add hs'.1, ?_⟩
    simp only [Finset.sum_cons]; rw [integral_add ha' hs'.1, hs'.2]

/-- Continuity of finite `Finset` sums of real-valued continuous functions. -/
theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have ha' : Continuous (fun x ↦ f a x) := hf a (Finset.mem_cons_self _ _)
    have hs' := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    simp only [Finset.sum_cons]; exact ha'.add hs'

/-- Left and right matrix multiplication commutes with entrywise `matrixIntegral`. -/
theorem mul_matrixIntegral_mul {Ω l m n p : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] (μ : Measure Ω) (A : Matrix l m ℝ) {F : Ω → Matrix m n ℝ}
    (B : Matrix n p ℝ) (hInt : ∀ j k, Integrable (fun x ↦ F x j k) μ) :
    A * matrixIntegral μ F * B = matrixIntegral μ (fun x ↦ A * F x * B) := by
  ext i r
  simp only [Matrix.mul_apply, matrixIntegral_apply, Finset.sum_mul]
  rw [(integrable_sum_finset Finset.univ fun k (_ : k ∈ Finset.univ) ↦
    (integrable_sum_finset Finset.univ fun j (_ : j ∈ Finset.univ) ↦
      ((hInt j k).const_mul (A i j)).mul_const (B k r)).1).2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(integrable_sum_finset Finset.univ fun j (_ : j ∈ Finset.univ) ↦
    ((hInt j k).const_mul (A i j)).mul_const (B k r)).2]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, integral_const_mul]

/-- Norm-squared of `A u` expressed as `Tr(A (u uᵀ) Aᵀ)`. -/
theorem trace_mul_vecOuter_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (u : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin u‖ ^ 2 = (A * vecOuter u u * Aᵀ).trace := by
  rw [mul_vecOuter, vecOuter_mul, Matrix.transpose_transpose, trace_vecOuter,
    real_inner_self_eq_norm_sq]

/-- Entrywise continuity of `jacobianMatrix G` when `G` is smooth (`ContDiff ℝ ⊤`). -/
theorem continuous_jacobianMatrix_entry {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (k : κ) (i : ι) : Continuous (fun x ↦ jacobianMatrix G x k i) := by
  have hentry : ∀ x, jacobianMatrix G x k i = (fderiv ℝ G x (EuclideanSpace.single i 1)) k := by
    intro x
    have h := congrFun (congrArg WithLp.ofLp
      (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply (fderiv ℝ G x).toLinearMap)
        (EuclideanSpace.single i (1 : ℝ)))) k
    rw [← jacobianMatrix_def] at h
    have hmul : (jacobianMatrix G x).toEuclideanLin (EuclideanSpace.single i (1 : ℝ)) k =
        jacobianMatrix G x k i := by
      change (jacobianMatrix G x *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) k = _
      simp [Matrix.mulVec, dotProduct]
    exact hmul.symm.trans h
  simp_rw [hentry]
  exact (PiLp.continuous_apply 2 _ k).comp
    ((hG.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- Fréchet derivative of `-anisotropicGaussianPotential Γ G y` at a differentiable point `x`
when `Γ` is symmetric. -/
theorem hasFDerivAt_neg_anisotropicGaussianPotential {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {Γ : Matrix κ κ ℝ} (hΓ : Γ.IsSymm)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (y : EuclideanSpace ℝ κ)
    {x : EuclideanSpace ℝ ι} (hG : DifferentiableAt ℝ G x) :
    HasFDerivAt (fun z ↦ -anisotropicGaussianPotential Γ G y z)
      (innerSL ℝ (((jacobianMatrix G x)ᵀ * Γ⁻¹).toEuclideanLin (y - G x))) x := by
  have hL : HasFDerivAt G (jacobianMatrix G x).toEuclideanLin.toContinuousLinearMap x := by
    have hfd := hG.hasFDerivAt
    have heq : fderiv ℝ G x = (jacobianMatrix G x).toEuclideanLin.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun v ↦ by
        rw [jacobianMatrix_def]
        exact (LinearMap.congr_fun
          (Matrix.toEuclideanLin.apply_symm_apply (fderiv ℝ G x).toLinearMap) v).symm
    rwa [heq] at hfd
  have hsub := (hasFDerivAt_const y x).sub hL
  have hpot := ((hsub.inner ℝ (Γ⁻¹.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp x
    hsub)).const_mul (2⁻¹ : ℝ)).neg
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (show Γ⁻¹.IsHermitian by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_nonsing_inv, hΓ.eq])
  convert hpot using 1
  · ext z; simp [anisotropicGaussianPotential_apply]
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply, smul_eq_mul,
      zero_sub, Pi.sub_apply, Function.comp_apply, map_neg, inner_neg_left, inner_neg_right]
    have hsym : ⟪y - G x, Γ⁻¹.toEuclideanLin ((jacobianMatrix G x).toEuclideanLin v)⟫_ℝ =
        ⟪(jacobianMatrix G x).toEuclideanLin v, Γ⁻¹.toEuclideanLin (y - G x)⟫_ℝ := by
      rw [← hT (y - G x), real_inner_comm]
    have hadj : ⟪(jacobianMatrix G x).toEuclideanLin v, Γ⁻¹.toEuclideanLin (y - G x)⟫_ℝ =
        ⟪v, ((jacobianMatrix G x)ᵀ * Γ⁻¹).toEuclideanLin (y - G x)⟫_ℝ := by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      exact inner_toEuclideanLin_adj (jacobianMatrix G x) v (Γ⁻¹.toEuclideanLin (y - G x))
    rw [hsym, hadj, real_inner_comm v]; ring

/-- Integrability of `h * log h` under any finite measure when `0 < h x ≤ M`. -/
theorem integrable_mul_log_of_pos_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {h : E → ℝ} (hm : Measurable h) (hpos : ∀ x, 0 < h x)
    {M : ℝ} (hle : ∀ x, h x ≤ M) :
    Integrable (fun x ↦ h x * Real.log (h x)) μ := by
  by_cases hE : Nonempty E
  · set B : ℝ := max 1 (M * max 0 (Real.log M))
    refine (integrable_const B).mono' (hm.mul (Real.measurable_log.comp hm)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hx0 := hpos x
    have hxM := hle x
    constructor
    · have hmul := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
      rw [Real.log_inv] at hmul
      have hstep := mul_le_mul_of_nonneg_left hmul hx0.le
      field_simp [hx0.ne'] at hstep
      linarith [le_max_left 1 (M * max 0 (Real.log M))]
    · exact le_trans (le_trans (mul_le_mul_of_nonneg_left (le_trans (Real.log_le_log hx0 hxM)
        (le_max_right _ _)) hx0.le) (mul_le_mul_of_nonneg_right hxM (le_max_left _ _)))
        (le_max_right _ _)
  · have : IsEmpty E := not_nonempty_iff.mp hE
    rw [Measure.eq_zero_of_isEmpty μ]; exact integrable_zero_measure

/-- Transfer integrability against `bayesianPosterior π₀ Γ G y` to prior integrability of
`anisotropicGaussianLikelihood Γ G y * φ`. -/
theorem integrable_mul_likelihood_of_bayesianPosterior {ι κ : Type*}
    [Fintype κ] [DecidableEq κ] {π₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) (y : EuclideanSpace ℝ κ) {φ : EuclideanSpace ℝ ι → ℝ}
    (hInt : Integrable φ (bayesianPosterior π₀ Γ G y)) :
    Integrable (fun x ↦ anisotropicGaussianLikelihood Γ G y x * φ x) π₀ := by
  have hZpos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hΓ hG y
  rw [bayesianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def] at hInt
  simp_rw [← gibbsDensity_def] at hInt
  change Integrable φ (π₀.withDensity fun θ ↦
    ((gibbsDensity π₀ (anisotropicGaussianPotential Γ G y) θ).toNNReal : ℝ≥0∞)) at hInt
  rw [integrable_withDensity_iff_integrable_smul₀ ((measurable_gibbsDensity π₀
    (measurable_anisotropicGaussianPotential Γ hG y)).real_toNNReal.aemeasurable)] at hInt
  refine (hInt.const_mul (gibbsPartition π₀ (anisotropicGaussianPotential Γ G y))).congr
    (ae_of_all _ fun x ↦ ?_)
  simp only [NNReal.smul_def, smul_eq_mul, gibbsDensity_apply]
  rw [Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le),
    anisotropicGaussianLikelihood_apply]
  field_simp [hZpos.ne']

private theorem lintegral_bayesianPosterior_eq {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) (y : EuclideanSpace ℝ κ) {f : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂(bayesianPosterior π₀ Γ G y) =
      ENNReal.ofReal (gibbsPartition π₀ (anisotropicGaussianPotential Γ G y))⁻¹ *
        ∫⁻ x, ENNReal.ofReal (anisotropicGaussianLikelihood Γ G y x) * f x ∂π₀ := by
  rw [bayesianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def]
  simp_rw [← gibbsDensity_def]
  rw [lintegral_withDensity_eq_lintegral_mul _
    ((measurable_gibbsDensity π₀ (measurable_anisotropicGaussianPotential Γ hG y)).ennreal_ofReal)
    hf]
  have hZ := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hΓ hG y
  simp_rw [Pi.mul_apply, gibbsDensity_apply, ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), mul_assoc,
    ← anisotropicGaussianLikelihood_apply]
  exact lintegral_const_mul _ (((measurable_anisotropicGaussianLikelihood Γ hG y).ennreal_ofReal
    ).mul hf)

private theorem measurable_lintegral_bayesianPosterior {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun y ↦ ∫⁻ x, F x y ∂(bayesianPosterior π₀ Γ G y)) := by
  have hFx : ∀ y, Measurable (fun x ↦ F x y) := fun y ↦
    hF.comp (measurable_id.prodMk measurable_const)
  simp_rw [fun y ↦ lintegral_bayesianPosterior_eq π₀ hΓ hG y (hFx y)]
  refine (measurable_gibbsPartition_anisotropicGaussianPotential π₀ Γ hG).inv.ennreal_ofReal.mul ?_
  have hprod : Measurable (Function.uncurry fun y x ↦
      ENNReal.ofReal (anisotropicGaussianLikelihood Γ G y x) * F x y) :=
    ((measurable_uncurry_anisotropicGaussianLikelihood Γ hG).ennreal_ofReal).mul
      (hF.comp measurable_swap)
  exact hprod.lintegral_prod_right

end SharedHelpers

/-! ### 1. Gaussian product and quadratic expectation identities -/

section GaussianIdentities

/-- Tempering power law for a multivariate Gaussian PDF (`main.tex:1228`):
$f_{\mathrm{gauss}}(y; m, \Gamma)^\alpha = c(\alpha, \Gamma)
f_{\mathrm{gauss}}(y; m, \alpha^{-1}\Gamma)$ with $c(\alpha, \Gamma)$ independent of $m, y$. -/
theorem multivariateGaussianPDFReal_rpow_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {α : ℝ} (hα : 0 < α)
    (m y : EuclideanSpace ℝ κ) :
    TauCeti.Probability.multivariateGaussianPDFReal m Γ y ^ α =
      (2 * π) ^ ((1 - α) * (Fintype.card κ : ℝ) / 2) * Γ.det ^ ((1 - α) / 2) *
        α ^ (-(Fintype.card κ : ℝ) / 2) *
        TauCeti.Probability.multivariateGaussianPDFReal m (α⁻¹ • Γ) y := by
  have h2pi : 0 < 2 * π := by positivity
  have hdet : 0 < Γ.det := hΓ.det_pos
  have hαinv : 0 < α⁻¹ := inv_pos.mpr hα
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [smul_inv_of_posDef hΓ hαinv.ne', inv_inv, Matrix.det_smul,
    map_smul, LinearMap.smul_apply, inner_smul_right,
    Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul h2pi.le, ← Real.rpow_mul hdet.le, ← Real.exp_mul,
    Real.mul_rpow (by positivity) hdet.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hαinv.le, Real.inv_rpow hα.le, ← Real.rpow_neg hα.le]
  have h2pi_p : (2 * π) ^ ((1 - α) * (Fintype.card κ : ℝ) / 2) *
      (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) = (2 * π) ^ (-(Fintype.card κ : ℝ) / 2 * α) := by
    rw [← Real.rpow_add h2pi]; congr 1; ring
  have hdet_p : Γ.det ^ ((1 - α) / 2) * Γ.det ^ (-(1 : ℝ) / 2) =
      Γ.det ^ (-(1 : ℝ) / 2 * α) := by rw [← Real.rpow_add hdet]; congr 1; ring
  have hα_p : α ^ (-(Fintype.card κ : ℝ) / 2) *
      α ^ (-((Fintype.card κ : ℝ) * (-(1 : ℝ) / 2))) = 1 := by
    rw [← Real.rpow_add hα, show -(Fintype.card κ : ℝ) / 2 +
      -((Fintype.card κ : ℝ) * (-(1 : ℝ) / 2)) = 0 by ring, Real.rpow_zero]
  rw [show (-⟪y - m, Γ⁻¹.toEuclideanLin (y - m)⟫_ℝ / 2) * α =
    -(α * ⟪y - m, Γ⁻¹.toEuclideanLin (y - m)⟫_ℝ) / 2 by ring, ← h2pi_p, ← hdet_p]
  calc ((2 * π) ^ ((1 - α) * (Fintype.card κ : ℝ) / 2) * (2 * π) ^ (-(Fintype.card κ : ℝ) / 2)) *
        (Γ.det ^ ((1 - α) / 2) * Γ.det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-(α * ⟪y - m, Γ⁻¹.toEuclideanLin (y - m)⟫_ℝ) / 2)
      = ((2 * π) ^ ((1 - α) * (Fintype.card κ : ℝ) / 2) * (2 * π) ^ (-(Fintype.card κ : ℝ) / 2)) *
        (Γ.det ^ ((1 - α) / 2) * Γ.det ^ (-(1 : ℝ) / 2)) *
        (α ^ (-(Fintype.card κ : ℝ) / 2) * α ^ (-((Fintype.card κ : ℝ) * (-(1 : ℝ) / 2)))) *
        Real.exp (-(α * ⟪y - m, Γ⁻¹.toEuclideanLin (y - m)⟫_ℝ) / 2) := by rw [hα_p, mul_one]
    _ = _ := by ring

/-- Exact Gaussian product identity (`main.tex:1232`): for $\alpha \in (0, 1)$ and $\Gamma \succ 0$,
$f_{\mathrm{gauss}}(y; z, \Gamma) f_{\mathrm{gauss}}(y; y^\dagger, \frac{1-\alpha}{\alpha}\Gamma)
= f_{\mathrm{gauss}}(z; y^\dagger, \alpha^{-1}\Gamma)
f_{\mathrm{gauss}}(y; (1-\alpha)z + \alpha y^\dagger, (1-\alpha)\Gamma)$. -/
theorem multivariateGaussianPDFReal_mul_tempered {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (z y_dag y : EuclideanSpace ℝ κ) :
    TauCeti.Probability.multivariateGaussianPDFReal z Γ y *
        TauCeti.Probability.multivariateGaussianPDFReal y_dag (((1 - α) / α) • Γ) y =
      TauCeti.Probability.multivariateGaussianPDFReal y_dag (α⁻¹ • Γ) z *
        TauCeti.Probability.multivariateGaussianPDFReal
          ((1 - α) • z + α • y_dag) ((1 - α) • Γ) y := by
  have hα0 : 0 < α := hα.1
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hdet : 0 < Γ.det := hΓ.det_pos
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [smul_inv_of_posDef hΓ (div_pos h1α hα0).ne', smul_inv_of_posDef hΓ (inv_pos.mpr hα0).ne',
    smul_inv_of_posDef hΓ h1α.ne', inv_inv, inv_div,
    Matrix.det_smul, Matrix.det_smul, Matrix.det_smul,
    Real.mul_rpow (by positivity) hdet.le, Real.mul_rpow (by positivity) hdet.le,
    Real.mul_rpow (by positivity) hdet.le]
  have hpow : (((1 - α) / α) ^ Fintype.card κ) ^ (-(1 : ℝ) / 2) =
      ((α⁻¹) ^ Fintype.card κ) ^ (-(1 : ℝ) / 2) *
        ((1 - α) ^ Fintype.card κ) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← mul_pow, inv_mul_eq_div]
  have hquad :
      -⟪y - z, Γ⁻¹.toEuclideanLin (y - z)⟫_ℝ / 2 +
        -⟪y - y_dag, ((α / (1 - α)) • Γ⁻¹).toEuclideanLin (y - y_dag)⟫_ℝ / 2 =
      -⟪z - y_dag, (α • Γ⁻¹).toEuclideanLin (z - y_dag)⟫_ℝ / 2 +
        -⟪y - ((1 - α) • z + α • y_dag),
          ((1 - α)⁻¹ • Γ⁻¹).toEuclideanLin (y - ((1 - α) • z + α • y_dag))⟫_ℝ / 2 := by
    set u : EuclideanSpace ℝ κ := y - z
    set v : EuclideanSpace ℝ κ := z - y_dag
    have huv : y - y_dag = u + v := by ext i; simp [u, v]
    have hmu : y - ((1 - α) • z + α • y_dag) = u + α • v := by ext i; simp [u, v]; ring
    have hsym : ⟪u, Γ⁻¹.toEuclideanLin v⟫_ℝ = ⟪v, Γ⁻¹.toEuclideanLin u⟫_ℝ := by
      rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hΓ.inv.isHermitian u v, real_inner_comm]
    rw [huv, hmu]
    simp only [map_smul, LinearMap.smul_apply, map_add, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hsym]
    field_simp [h1α.ne']; ring
  set A := (2 * π) ^ (-(Fintype.card κ : ℝ) / 2)
  set D := Γ.det ^ (-(1 : ℝ) / 2)
  set E₁ := Real.exp (-⟪y - z, Γ⁻¹.toEuclideanLin (y - z)⟫_ℝ / 2)
  set E₂ := Real.exp (-⟪y - y_dag, ((α / (1 - α)) • Γ⁻¹).toEuclideanLin (y - y_dag)⟫_ℝ / 2)
  set E₃ := Real.exp (-⟪z - y_dag, (α • Γ⁻¹).toEuclideanLin (z - y_dag)⟫_ℝ / 2)
  set E₄ := Real.exp (-⟪y - ((1 - α) • z + α • y_dag),
      ((1 - α)⁻¹ • Γ⁻¹).toEuclideanLin (y - ((1 - α) • z + α • y_dag))⟫_ℝ / 2)
  have hE : E₁ * E₂ = E₃ * E₄ := by simp only [E₁, E₂, E₃, E₄, ← Real.exp_add, hquad]
  calc (A * D * E₁) * (A * ((((1 - α) / α) ^ Fintype.card κ) ^ (-(1 : ℝ) / 2) * D) * E₂)
      = A * A * (D * D) * (((1 - α) / α) ^ Fintype.card κ) ^ (-(1 : ℝ) / 2) * (E₁ * E₂) := by ring
    _ = A * A * (D * D) * (((α⁻¹) ^ Fintype.card κ) ^ (-(1 : ℝ) / 2) *
          ((1 - α) ^ Fintype.card κ) ^ (-(1 : ℝ) / 2)) * (E₃ * E₄) := by rw [hpow, hE]
    _ = _ := by ring

private theorem matrixIntegral_vecOuter_sub_multivariateGaussian_general {κ : Type*}
    [Fintype κ] [DecidableEq κ] (m c : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ}
    (hS : S.PosSemidef) :
    matrixIntegral (multivariateGaussian m S) (fun y ↦ vecOuter (y - c) (y - c)) =
      S + vecOuter (m - c) (m - c) := by
  let μ := multivariateGaussian m S
  have hcoord : ∀ i : κ, MemLp (fun y : EuclideanSpace ℝ κ ↦ y i) 2 μ := fun i ↦
    IsGaussian.memLp_dual μ ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toContinuousLinearMap) 2 (by norm_num)
  ext i j
  simp only [matrixIntegral_apply, Matrix.add_apply, vecOuter_apply, PiLp.sub_apply]
  have hmi : ∫ y, y i ∂μ = m i := TauCeti.Probability.integral_eval_multivariateGaussian m S i
  have hmj : ∫ y, y j ∂μ = m j := TauCeti.Probability.integral_eval_multivariateGaussian m S j
  have hprod_int : ∫ y, y i * y j ∂μ = S i j + m i * m j := by
    have hc := covariance_eval_multivariateGaussian (μ := m) hS i j
    rw [covariance_eq_sub (hcoord i) (hcoord j)] at hc
    change (∫ y, y i * y j ∂μ) - (∫ y, y i ∂μ) * (∫ y, y j ∂μ) = S i j at hc
    rw [hmi, hmj] at hc; linarith
  have hi := (hcoord i).integrable one_le_two
  have hj := (hcoord j).integrable one_le_two
  have hij : Integrable (fun y : EuclideanSpace ℝ κ ↦ y i * y j) μ :=
    (hcoord i).integrable_mul (hcoord j)
  have hi1 : Integrable (fun y : EuclideanSpace ℝ κ ↦ y i * y j - y i * c j) μ :=
    hij.sub (hi.mul_const (c j))
  have hi2 : Integrable (fun y : EuclideanSpace ℝ κ ↦ c i * y j - c i * c j) μ :=
    (hj.const_mul (c i)).sub (integrable_const (c i * c j))
  have hsub1 : ∫ y, (y i * y j - y i * c j) ∂μ = (S i j + m i * m j) - m i * c j := by
    rw [integral_sub hij (hi.mul_const (c j)), hprod_int, integral_mul_const, hmi]
  have hsub2 : ∫ y, (c i * y j - c i * c j) ∂μ = c i * m j - c i * c j := by
    rw [integral_sub (hj.const_mul (c i)) (integrable_const (c i * c j)),
      integral_const_mul, hmj, integral_const, probReal_univ, smul_eq_mul, one_mul]
  calc ∫ y, (y i - c i) * (y j - c j) ∂μ
      = ∫ y, ((y i * y j - y i * c j) - (c i * y j - c i * c j)) ∂μ :=
        integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    _ = (∫ y, (y i * y j - y i * c j) ∂μ) - ∫ y, (c i * y j - c i * c j) ∂μ :=
        integral_sub hi1 hi2
    _ = S i j + (m i - c i) * (m j - c j) := by rw [hsub1, hsub2]; ring

/-- Quadratic expectation identity (`main.tex:1238-1243`): for $\alpha \in (0, 1)$ and
$\Gamma \succ 0$, $\mathbb{E}_{y \sim \mathcal{N}((1-\alpha)z + \alpha y^\dagger, (1-\alpha)\Gamma)}
[(y - z)(y - z)^\top] = M_\alpha(z)$. -/
theorem matrixIntegral_vecOuter_sub_multivariateGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (z y_dag : EuclideanSpace ℝ κ) :
    matrixIntegral (multivariateGaussian ((1 - α) • z + α • y_dag) ((1 - α) • Γ))
        (fun y ↦ vecOuter (y - z) (y - z)) =
      temperedKernelMatrix Γ y_dag z α := by
  rw [matrixIntegral_vecOuter_sub_multivariateGaussian_general _ z
    (hΓ.posSemidef.smul (sub_nonneg.mpr hα.2.le)), temperedKernelMatrix_def]
  congr 1; ext i j
  simp only [vecOuter_apply, Matrix.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply]; ring

/-- Boundary case $\alpha = 0$:
$\mathbb{E}_{y \sim \mathcal{N}(z, \Gamma)}[(y - z)(y - z)^\top] = \Gamma = M_0(z)$. -/
theorem matrixIntegral_vecOuter_sub_multivariateGaussian_zero {κ : Type*} [Fintype κ]
    [DecidableEq κ] {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) (z y_dag : EuclideanSpace ℝ κ) :
    matrixIntegral (multivariateGaussian z Γ) (fun y ↦ vecOuter (y - z) (y - z)) =
      temperedKernelMatrix Γ y_dag z 0 := by
  rw [matrixIntegral_vecOuter_sub_multivariateGaussian_general z z hΓ, temperedKernelMatrix_zero]
  ext i j; simp [vecOuter_apply]

/-- Boundary case $\alpha = 1$:
$\mathbb{E}_{y \sim \delta_{y^\dagger}}[(y - z)(y - z)^\top] = (y^\dagger - z)(y^\dagger - z)^\top
= M_1(z)$. -/
theorem matrixIntegral_vecOuter_sub_dirac_one {κ : Type*}
    (Γ : Matrix κ κ ℝ) (z y_dag : EuclideanSpace ℝ κ) :
    matrixIntegral (Measure.dirac y_dag) (fun y ↦ vecOuter (y - z) (y - z)) =
      temperedKernelMatrix Γ y_dag z 1 := by
  rw [temperedKernelMatrix_one]; ext i j
  simp only [matrixIntegral_apply, vecOuter_apply]
  have hm : Measurable (fun ω : EuclideanSpace ℝ κ ↦ (ω i - z i) * (ω j - z j)) :=
    (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (κ → ℝ))).sub_const _).mul
      (((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 (κ → ℝ))).sub_const _)
  exact integral_dirac' _ y_dag hm.stronglyMeasurable

private theorem multivariateGaussianPDFReal_eq_const_mul_likelihood {ι κ : Type*}
    [Fintype κ] [DecidableEq κ] (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal (G x) Γ y =
      (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
        anisotropicGaussianLikelihood Γ G y x := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, anisotropicGaussianLikelihood_apply,
    anisotropicGaussianPotential_apply]
  dsimp only; congr 1; congr 1; ring

private theorem multivariateGaussianPDFReal_tempered_eq_const_mul_exp {ι κ : Type*}
    [Fintype κ] [DecidableEq κ] {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal y_dag (α⁻¹ • Γ) (G x) =
      (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
        α ^ ((Fintype.card κ : ℝ) / 2) *
        Real.exp (-temperedPotential Γ G y_dag α x) := by
  have hdet : 0 < Γ.det := hΓ.det_pos
  have hαinv : 0 < α⁻¹ := inv_pos.mpr hα
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, temperedPotential_apply,
    anisotropicGaussianPotential_apply]
  dsimp only
  rw [smul_inv_of_posDef hΓ hαinv.ne', inv_inv, Matrix.det_smul,
    Real.mul_rpow (by positivity) hdet.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hαinv.le, Real.inv_rpow hα.le, ← Real.rpow_neg hα.le,
    map_smul, LinearMap.smul_apply, inner_smul_right,
    show G x - y_dag = -(y_dag - G x) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg,
    show -((Fintype.card κ : ℝ) * (-(1 : ℝ) / 2)) = (Fintype.card κ : ℝ) / 2 by ring,
    show -(α * ⟪y_dag - G x, Γ⁻¹.toEuclideanLin (y_dag - G x)⟫_ℝ) / 2 =
      -(α * (2⁻¹ * ⟪y_dag - G x, Γ⁻¹.toEuclideanLin (y_dag - G x)⟫_ℝ)) by ring]
  ring

/-- Lebesgue density of `evidenceMeasure π₀ Γ G`:
$\pi_Y(y) = (2\pi)^{-d_y/2} (\det\Gamma)^{-1/2} Z(y)$. -/
theorem evidenceMeasure_eq_withDensity {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) :
    evidenceMeasure π₀ Γ G =
      volume.withDensity fun y ↦
        ENNReal.ofReal ((2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
          gibbsPartition π₀ (anisotropicGaussianPotential Γ G y)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  set c : ℝ := (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2)
  have hc : 0 < c := by have := hΓ.det_pos; positivity
  ext s hs
  rw [evidenceMeasure_def, bayesianJointMeasure_def, Measure.map_map
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).continuous.measurable (by fun_prop),
    Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (measurableSet_preimage (by fun_prop) hs),
    withDensity_apply _ hs]
  have hinner : ∀ x : EuclideanSpace ℝ ι,
      multivariateGaussian (0 : EuclideanSpace ℝ κ) Γ
          (Prod.mk x ⁻¹' ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ G p.1 + p.2) ⁻¹' s)) =
        ∫⁻ y in s, ENNReal.ofReal (c * anisotropicGaussianLikelihood Γ G y x) ∂volume := fun x ↦ by
    have hpre : MeasurableSet ((fun η ↦ G x + η) ⁻¹' s) :=
      hs.preimage (measurable_const.add measurable_id)
    change multivariateGaussian (0 : EuclideanSpace ℝ κ) Γ ((fun η ↦ G x + η) ⁻¹' s) = _
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hΓ 0, withDensity_apply _ hpre,
      ← lintegral_indicator hpre, ← lintegral_indicator hs,
      ← MeasureTheory.lintegral_add_left_eq_self
        (fun y ↦ s.indicator (fun y ↦ ENNReal.ofReal (c * anisotropicGaussianLikelihood Γ G y x)) y)
        (G x)]
    refine lintegral_congr fun η ↦ ?_
    by_cases hmem : G x + η ∈ s
    · simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem (show η ∈ (fun η ↦ G x + η) ⁻¹' s
        from hmem), TauCeti.Probability.multivariateGaussianPDF_def]
      congr 1
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def, anisotropicGaussianLikelihood_apply,
        anisotropicGaussianPotential_apply]
      dsimp only [c]; rw [sub_zero, show G x + η - G x = η by abel]; congr 1; congr 1; ring
    · rw [Set.indicator_of_notMem (show η ∉ (fun η ↦ G x + η) ⁻¹' s from hmem),
        Set.indicator_of_notMem hmem]
  rw [show ∫⁻ x, multivariateGaussian (0 : EuclideanSpace ℝ κ) Γ
        (Prod.mk x ⁻¹' (((WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) ∘
          fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
            WithLp.toLp 2 (p.1, G p.1 + p.2)) ⁻¹' s))
        ∂π₀ =
      ∫⁻ x, ∫⁻ y in s, ENNReal.ofReal (c * anisotropicGaussianLikelihood Γ G y x) ∂volume ∂π₀ from
    lintegral_congr fun x ↦ hinner x]
  have hmeas : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      ENNReal.ofReal (c * anisotropicGaussianLikelihood Γ G p.2 p.1)) :=
    (measurable_const.mul ((measurable_uncurry_anisotropicGaussianLikelihood Γ hG).comp
      measurable_swap)).ennreal_ofReal
  rw [MeasureTheory.lintegral_lintegral_swap hmeas.aemeasurable]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_anisotropicGaussianLikelihood hΓ.posSemidef hG y).const_mul c)
    (ae_of_all _ fun x ↦ mul_nonneg hc.le (anisotropicGaussianLikelihood_pos Γ G y x).le),
    integral_const_mul, gibbsPartition_eq_integral]
  simp_rw [anisotropicGaussianLikelihood_apply]

private theorem lintegral_evidence_bayesianPosterior {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) {w : EuclideanSpace ℝ κ → ℝ} (hw : Measurable w) (hw_nn : ∀ y, 0 ≤ w y)
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ y, ENNReal.ofReal (w y) * (∫⁻ x, F x y ∂(bayesianPosterior π₀ Γ G y))
        ∂(evidenceMeasure π₀ Γ G) =
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal (G x) Γ y *
          w y) * F x y ∂volume) ∂π₀ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  set c : ℝ := (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2)
  have hc : 0 < c := by have := hΓ.det_pos; positivity
  have hFx : ∀ y, Measurable (fun x ↦ F x y) := fun y ↦
    hF.comp (measurable_id.prodMk measurable_const)
  have hinner_m : Measurable (fun y ↦ ∫⁻ x, F x y ∂(bayesianPosterior π₀ Γ G y)) :=
    measurable_lintegral_bayesianPosterior π₀ hΓ.posSemidef hG hF
  rw [evidenceMeasure_eq_withDensity π₀ hΓ hG]
  have hdens_m : Measurable (fun y ↦
      ENNReal.ofReal (c * gibbsPartition π₀ (anisotropicGaussianPotential Γ G y))) :=
    (measurable_const.mul (measurable_gibbsPartition_anisotropicGaussianPotential π₀ Γ hG)
      ).ennreal_ofReal
  have hprod_m0 : Measurable (fun y ↦ ENNReal.ofReal (w y) *
      ∫⁻ x, F x y ∂(bayesianPosterior π₀ Γ G y)) :=
    hw.ennreal_ofReal.mul hinner_m
  change ∫⁻ y, ENNReal.ofReal (w y) * ∫⁻ x, F x y ∂(bayesianPosterior π₀ Γ G y)
      ∂(volume.withDensity fun y ↦
        ENNReal.ofReal (c * gibbsPartition π₀ (anisotropicGaussianPotential Γ G y))) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume hdens_m hprod_m0]
  have hcongr : ∀ y, ENNReal.ofReal (c * gibbsPartition π₀ (anisotropicGaussianPotential Γ G y)) *
      (ENNReal.ofReal (w y) * ∫⁻ x, F x y ∂(bayesianPosterior π₀ Γ G y)) =
      ∫⁻ x, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal (G x) Γ y * w y) *
          F x y ∂π₀ := fun y ↦ by
    have hZ := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hΓ.posSemidef hG y
    have hlik_m : Measurable (fun x ↦
        ENNReal.ofReal (anisotropicGaussianLikelihood Γ G y x) * F x y) :=
      ((measurable_anisotropicGaussianLikelihood Γ hG y).ennreal_ofReal).mul (hFx y)
    rw [lintegral_bayesianPosterior_eq π₀ hΓ.posSemidef hG y (hFx y), ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg hc.le hZ.le), ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc.le hZ.le) (hw_nn y)),
      show c * gibbsPartition π₀ (anisotropicGaussianPotential Γ G y) * w y *
        (gibbsPartition π₀ (anisotropicGaussianPotential Γ G y))⁻¹ = c * w y by
        field_simp [hZ.ne'],
      ← lintegral_const_mul _ hlik_m]
    refine lintegral_congr fun x ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hc.le (hw_nn y)),
      multivariateGaussianPDFReal_eq_const_mul_likelihood]
    congr 1; congr 1; ring
  simp_rw [Pi.mul_apply, hcongr]
  have hprod_m : Measurable (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal (G p.2) Γ p.1 * w p.1) *
        F p.2 p.1) := by
    refine Measurable.mul ?_ (hF.comp measurable_swap)
    simp_rw [multivariateGaussianPDFReal_eq_const_mul_likelihood]
    exact ((measurable_const.mul (measurable_uncurry_anisotropicGaussianLikelihood Γ hG)
      ).mul (hw.comp measurable_fst)).ennreal_ofReal
  exact lintegral_lintegral_swap hprod_m.aemeasurable

/-- Exact normalization constant of $p_\alpha$ for $\alpha \in (0, 1)$:
$Z_{p_\alpha} = (2\pi)^{-d_y/2} (\det\Gamma)^{-1/2} \alpha^{d_y/2} Z_\alpha$,
so the prefactor between $p_\alpha(y)\pi(x\mid y)$ and $\pi^{(\alpha)}(x\mid y^\dagger)$
cancels identically to $1$. -/
theorem weightedGibbsPartition_pAlpha_eq {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) (y_dag : EuclideanSpace ℝ κ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    weightedGibbsPartition (evidenceMeasure π₀ Γ G)
        (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal y_dag (((1 - α) / α) • Γ) y)
        (fun _ ↦ 0) =
      (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
        α ^ ((Fintype.card κ : ℝ) / 2) *
        gibbsPartition π₀ (temperedPotential Γ G y_dag α) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hΓ1α : ((1 - α) • Γ).PosDef := hΓ.smul (sub_pos.mpr hα.2)
  set g : EuclideanSpace ℝ κ → ℝ :=
    fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal y_dag (((1 - α) / α) • Γ) y
  have hg_m : Measurable g := TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ y
  rw [weightedGibbsPartition_def]
  simp only [weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero, mul_one]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_m.aestronglyMeasurable]
  have h1 := lintegral_evidence_bayesianPosterior π₀ hΓ hG hg_m hg_nn (F := fun _ _ ↦ 1)
    measurable_const
  have hprob_post : ∀ y, ∫⁻ _x, (1 : ℝ≥0∞) ∂(bayesianPosterior π₀ Γ G y) = 1 := fun y ↦ by
    have : IsProbabilityMeasure (bayesianPosterior π₀ Γ G y) := by
      rw [bayesianPosterior_def]
      exact isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential hΓ.posSemidef hG y
    simp
  simp_rw [hprob_post, mul_one] at h1
  rw [h1]
  have hinner : ∀ x, ∫⁻ y, ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal (G x) Γ y * g y) ∂volume =
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal y_dag (α⁻¹ • Γ) (G x)) :=
    fun x ↦ by
      simp_rw [g, multivariateGaussianPDFReal_mul_tempered hΓ hα (G x) y_dag,
        ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
      rw [lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _
        ).ennreal_ofReal]
      have hu : (multivariateGaussian ((1 - α) • G x + α • y_dag) ((1 - α) • Γ)) univ = 1 :=
        measure_univ
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hΓ1α _,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
      have h1' : ∫⁻ y, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
          ((1 - α) • G x + α • y_dag) ((1 - α) • Γ) y) ∂volume = 1 := by
        simpa [TauCeti.Probability.multivariateGaussianPDF_def] using hu
      rw [h1', mul_one]
  simp_rw [hinner, multivariateGaussianPDFReal_tempered_eq_const_mul_exp hΓ G y_dag hα.1]
  have hc_nn : 0 ≤ (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
      α ^ ((Fintype.card κ : ℝ) / 2) := by have := hΓ.det_pos; have := hα.1; positivity
  have htexp_m : Measurable
      (fun x ↦ ENNReal.ofReal (Real.exp (-temperedPotential Γ G y_dag α x))) := by
    simp_rw [temperedPotential_apply]
    exact (measurable_const.mul (measurable_anisotropicGaussianPotential Γ hG y_dag)).neg.exp
      |>.ennreal_ofReal
  simp_rw [ENNReal.ofReal_mul hc_nn]
  rw [lintegral_const_mul _ htexp_m,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_temperedLikelihood hΓ.posSemidef hG y_dag
      hα.1.le) (ae_of_all _ fun x ↦ (Real.exp_pos _).le),
    ← gibbsPartition_eq_integral, ← ENNReal.ofReal_mul hc_nn, ENNReal.toReal_ofReal
      (mul_nonneg hc_nn (gibbsPartition_pos (integrable_temperedLikelihood hΓ.posSemidef
        hG y_dag hα.1.le)).le)]

/-- Proportionality and normalized density-level identities (`main.tex:1246`, clarifying the
`∝` vs `=` normalization typo at `main.tex:1271`):
1. Against unnormalized $\pi(y^\dagger\mid x)^\alpha$, integrating
   $(y - G(x))(y - G(x))^\top f_{\mathrm{gauss}}(y; G(x), \Gamma)
   f_{\mathrm{gauss}}(y; y^\dagger, \frac{1-\alpha}{\alpha}\Gamma)$ yields
   $c(\alpha, \Gamma)^{-1} f_{\mathrm{gauss}}(y^\dagger; G(x), \Gamma)^\alpha M_\alpha(x)$.
2. Dividing by $Z_{p_\alpha}$ cancels the prefactor identically and yields
   `gibbsDensity` of `temperedPosterior` times $M_\alpha(x)$ with constant `1`. -/
theorem matrixIntegral_vecOuter_mul_tempered {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) (y_dag : EuclideanSpace ℝ κ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (x : EuclideanSpace ℝ ι) :
    matrixIntegral volume (fun y ↦
        (TauCeti.Probability.multivariateGaussianPDFReal (G x) Γ y *
          TauCeti.Probability.multivariateGaussianPDFReal y_dag (((1 - α) / α) • Γ) y) •
          vecOuter (y - G x) (y - G x)) =
      (((2 * π) ^ ((1 - α) * (Fintype.card κ : ℝ) / 2) * Γ.det ^ ((1 - α) / 2) *
          α ^ (-(Fintype.card κ : ℝ) / 2))⁻¹ *
        TauCeti.Probability.multivariateGaussianPDFReal (G x) Γ y_dag ^ α) •
        temperedKernelMatrix Γ y_dag (G x) α ∧
    (weightedGibbsPartition (evidenceMeasure π₀ Γ G)
        (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal y_dag (((1 - α) / α) • Γ) y)
        (fun _ ↦ 0))⁻¹ •
      matrixIntegral volume (fun y ↦
        (TauCeti.Probability.multivariateGaussianPDFReal (G x) Γ y *
          TauCeti.Probability.multivariateGaussianPDFReal y_dag (((1 - α) / α) • Γ) y) •
          vecOuter (y - G x) (y - G x)) =
      gibbsDensity π₀ (temperedPotential Γ G y_dag α) x •
        temperedKernelMatrix Γ y_dag (G x) α := by
  have hΓ1α : ((1 - α) • Γ).PosDef := hΓ.smul (sub_pos.mpr hα.2)
  have hc_pos : 0 < (2 * π) ^ ((1 - α) * (Fintype.card κ : ℝ) / 2) * Γ.det ^ ((1 - α) / 2) *
      α ^ (-(Fintype.card κ : ℝ) / 2) := by have := hΓ.det_pos; have := hα.1; positivity
  have hsym : TauCeti.Probability.multivariateGaussianPDFReal y_dag (α⁻¹ • Γ) (G x) =
      TauCeti.Probability.multivariateGaussianPDFReal (G x) (α⁻¹ • Γ) y_dag := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [show G x - y_dag = -(y_dag - G x) by abel, map_neg, inner_neg_left, inner_neg_right,
      neg_neg]
  have hpdf : TauCeti.Probability.multivariateGaussianPDFReal y_dag (α⁻¹ • Γ) (G x) =
      ((2 * π) ^ ((1 - α) * (Fintype.card κ : ℝ) / 2) * Γ.det ^ ((1 - α) / 2) *
        α ^ (-(Fintype.card κ : ℝ) / 2))⁻¹ *
      TauCeti.Probability.multivariateGaussianPDFReal (G x) Γ y_dag ^ α := by
    rw [hsym, multivariateGaussianPDFReal_rpow_eq hΓ hα.1 (G x) y_dag,
      inv_mul_cancel_left₀ hc_pos.ne']
  have hunnorm : matrixIntegral volume (fun y ↦
      (TauCeti.Probability.multivariateGaussianPDFReal (G x) Γ y *
        TauCeti.Probability.multivariateGaussianPDFReal y_dag (((1 - α) / α) • Γ) y) •
        vecOuter (y - G x) (y - G x)) =
      (TauCeti.Probability.multivariateGaussianPDFReal y_dag (α⁻¹ • Γ) (G x)) •
        temperedKernelMatrix Γ y_dag (G x) α := by
    rw [← matrixIntegral_vecOuter_sub_multivariateGaussian hΓ hα (G x) y_dag]
    ext i j
    simp only [matrixIntegral_apply, Matrix.smul_apply, smul_eq_mul,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hΓ1α ((1 - α) • G x + α • y_dag)]
    rw [integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
      (ae_of_all _ fun y ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ y)]
    simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul,
      ← integral_const_mul, ← mul_assoc,
      ← multivariateGaussianPDFReal_mul_tempered hΓ hα (G x) y_dag]
  refine ⟨by rw [hunnorm, hpdf], ?_⟩
  rw [hunnorm, multivariateGaussianPDFReal_tempered_eq_const_mul_exp hΓ G y_dag hα.1 x,
    weightedGibbsPartition_pAlpha_eq π₀ hΓ hG y_dag hα, smul_smul, gibbsDensity_apply]
  congr 1
  have hne : (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
      α ^ ((Fintype.card κ : ℝ) / 2) ≠ 0 := by have := hΓ.det_pos; have := hα.1; positivity
  rw [mul_inv]
  calc ((2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
          α ^ ((Fintype.card κ : ℝ) / 2))⁻¹ *
        (gibbsPartition π₀ (temperedPotential Γ G y_dag α))⁻¹ *
        (((2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
          α ^ ((Fintype.card κ : ℝ) / 2)) *
          Real.exp (-temperedPotential Γ G y_dag α x))
      = (((2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
            α ^ ((Fintype.card κ : ℝ) / 2))⁻¹ *
          ((2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
            α ^ ((Fintype.card κ : ℝ) / 2))) *
        ((gibbsPartition π₀ (temperedPotential Γ G y_dag α))⁻¹ *
          Real.exp (-temperedPotential Γ G y_dag α x)) := by ring
    _ = (gibbsPartition π₀ (temperedPotential Γ G y_dag α))⁻¹ *
        Real.exp (-temperedPotential Γ G y_dag α x) := by rw [inv_mul_cancel₀ hne, one_mul]

/-- Master tilted-posterior Fubini identity for all $\alpha \in [0, 1]$: integrating any
measurable $F : \mathbb{R}^{d_x} \times \mathbb{R}^{d_y} \to [0, \infty]$ over
$\pi(x\mid y) p_\alpha(y)$ equals integrating $F(x, y)$ over
$y \sim \mathcal{N}((1-\alpha)G(x) + \alpha y^\dagger, (1-\alpha)\Gamma)$ and
$x \sim \pi^{(\alpha)}(x\mid y^\dagger)$. -/
theorem lintegral_bayesianPosterior_pAlpha_eq_temperedPosterior {ι κ : Type*} [Finite ι]
    [Fintype κ] [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) (y_dag : EuclideanSpace ℝ κ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ y, (∫⁻ x, F x y ∂(bayesianPosterior π₀ Γ G y)) ∂(pAlphaMeasure π₀ Γ G y_dag α) =
      ∫⁻ x, (∫⁻ y, F x y ∂(multivariateGaussian ((1 - α) • G x + α • y_dag) ((1 - α) • Γ)))
        ∂(temperedPosterior π₀ Γ G y_dag α) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hFx : ∀ y, Measurable (fun x ↦ F x y) := fun y ↦
    hF.comp (measurable_id.prodMk measurable_const)
  have hFy : ∀ x, Measurable (fun y ↦ F x y) := fun x ↦
    hF.comp (measurable_const.prodMk measurable_id)
  have hinner_m : Measurable (fun y ↦ ∫⁻ x, F x y ∂(bayesianPosterior π₀ Γ G y)) :=
    measurable_lintegral_bayesianPosterior π₀ hΓ.posSemidef hG hF
  by_cases hα0 : α = 0
  · subst hα0
    rw [pAlphaMeasure_zero, temperedPosterior_zero]
    have h1 := lintegral_evidence_bayesianPosterior π₀ hΓ hG (w := fun _ ↦ 1) measurable_const
      (fun _ ↦ zero_le_one) hF
    simp only [ENNReal.ofReal_one, one_mul, mul_one] at h1
    rw [h1]
    refine lintegral_congr fun x ↦ ?_
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hΓ (G x),
      lintegral_withDensity_eq_lintegral_mul _
        (TauCeti.Probability.measurable_multivariateGaussianPDF _ _) (hFy x)]
    simp [TauCeti.Probability.multivariateGaussianPDF_def]
  · by_cases hα1 : α = 1
    · subst hα1
      rw [pAlphaMeasure_one, temperedPosterior_one, lintegral_dirac' _ hinner_m]
      refine lintegral_congr fun x ↦ ?_
      simp only [sub_self, zero_smul, one_smul, zero_add,
        TauCeti.Probability.multivariateGaussian_zero_right]
      exact (lintegral_dirac' y_dag (hFy x)).symm
    · have hIoo : α ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hα.1 (Ne.symm hα0), lt_of_le_of_ne hα.2 hα1⟩
      have hΓ1α : ((1 - α) • Γ).PosDef := hΓ.smul (sub_pos.mpr hIoo.2)
      set g : EuclideanSpace ℝ κ → ℝ :=
        fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal y_dag (((1 - α) / α) • Γ) y
      have hg_m : Measurable g := TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _
      set Zp := weightedGibbsPartition (evidenceMeasure π₀ Γ G) g (fun _ ↦ 0)
      have hZp_eq := weightedGibbsPartition_pAlpha_eq π₀ hΓ hG y_dag hIoo
      have hZa_pos := gibbsPartition_pos
        (integrable_temperedLikelihood (π₀ := π₀) hΓ.posSemidef hG y_dag hIoo.1.le)
      have hZp_pos : 0 < Zp := by
        rw [show Zp = (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
          α ^ ((Fintype.card κ : ℝ) / 2) * gibbsPartition π₀ (temperedPotential Γ G y_dag α)
          from hZp_eq]
        have := hIoo.1; have := hΓ.det_pos; positivity
      have hwd : ∀ y, ENNReal.ofReal (weightedGibbsDensity (evidenceMeasure π₀ Γ G) g
          (fun _ ↦ 0) y) = ENNReal.ofReal (Zp⁻¹ * g y) := fun y ↦ by
        simp [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, Zp]
      have hwg_m : Measurable (fun y ↦ Zp⁻¹ * g y) := measurable_const.mul hg_m
      rw [pAlphaMeasure_of_mem_Ioo π₀ Γ G y_dag hIoo, weightedGibbsPosterior_def,
        lintegral_withDensity_eq_lintegral_mul _
          ((measurable_weightedGibbsDensity _ hg_m measurable_const).ennreal_ofReal) hinner_m]
      simp_rw [Pi.mul_apply, hwd]
      rw [lintegral_evidence_bayesianPosterior π₀ hΓ hG hwg_m
          (fun y ↦ mul_nonneg (inv_nonneg.mpr hZp_pos.le)
            (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ y)) hF]
      rw [temperedPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def]
      simp_rw [← gibbsDensity_def]
      have hkern_eq : ∀ x, ∫⁻ y, F x y
          ∂(multivariateGaussian ((1 - α) • G x + α • y_dag) ((1 - α) • Γ)) =
          ∫⁻ y, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
            ((1 - α) • G x + α • y_dag) ((1 - α) • Γ) y) * F x y ∂volume := fun x ↦ by
        rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hΓ1α _,
          lintegral_withDensity_eq_lintegral_mul _
            (TauCeti.Probability.measurable_multivariateGaussianPDF _ _) (hFy x)]
        simp [TauCeti.Probability.multivariateGaussianPDF_def]
      have hkern_m : Measurable (fun x : EuclideanSpace ℝ ι ↦
          ∫⁻ y, F x y ∂(multivariateGaussian ((1 - α) • G x + α • y_dag) ((1 - α) • Γ))) := by
        simp_rw [hkern_eq]
        have hsub_m : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
            p.2 - ((1 - α) • G p.1 + α • y_dag)) :=
          measurable_snd.sub
            (((hG.comp measurable_fst).const_smul (1 - α)).add_const (α • y_dag))
        have hpdf_m : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
            TauCeti.Probability.multivariateGaussianPDFReal
              ((1 - α) • G p.1 + α • y_dag) ((1 - α) • Γ) p.2) := by
          simp_rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
          have hquad_c : Continuous (fun v : EuclideanSpace ℝ κ ↦
              -⟪v, (((1 - α) • Γ)⁻¹).toEuclideanLin v⟫_ℝ / 2) :=
            (continuous_id.inner
              ((((1 - α) • Γ)⁻¹).toEuclideanLin.toContinuousLinearMap.continuous)
              ).neg.div_const 2
          exact ((Real.continuous_exp.comp hquad_c).measurable.comp hsub_m).const_mul _
        have hprod_m : Measurable (Function.uncurry fun x y ↦
            ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
              ((1 - α) • G x + α • y_dag) ((1 - α) • Γ) y) * F x y) :=
          hpdf_m.ennreal_ofReal.mul hF
        exact hprod_m.lintegral_prod_right
      have hpot_m : Measurable (temperedPotential Γ G y_dag α) := by
        rw [temperedPotential_def]
        exact (measurable_anisotropicGaussianPotential Γ hG y_dag).const_mul α
      rw [lintegral_withDensity_eq_lintegral_mul _
        ((measurable_gibbsDensity π₀ hpot_m).ennreal_ofReal) hkern_m]
      simp_rw [Pi.mul_apply]
      refine lintegral_congr fun x ↦ ?_
      have hpdf_y_m : Measurable (fun y ↦ ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal
            ((1 - α) • G x + α • y_dag) ((1 - α) • Γ) y) * F x y) :=
        ((TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).ennreal_ofReal).mul
          (hFy x)
      rw [hkern_eq x, ← lintegral_const_mul _ hpdf_y_m]
      refine lintegral_congr fun y ↦ ?_
      have hgd_nn : 0 ≤ gibbsDensity π₀ (temperedPotential Γ G y_dag α) x := by
        rw [gibbsDensity_apply]; exact mul_nonneg (inv_nonneg.mpr hZa_pos.le) (Real.exp_pos _).le
      rw [← mul_assoc (ENNReal.ofReal (gibbsDensity π₀ (temperedPotential Γ G y_dag α) x)),
        ← ENNReal.ofReal_mul hgd_nn]
      congr 2
      have hne : (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
          α ^ ((Fintype.card κ : ℝ) / 2) ≠ 0 := by have := hIoo.1; have := hΓ.det_pos; positivity
      calc TauCeti.Probability.multivariateGaussianPDFReal (G x) Γ y * (Zp⁻¹ * g y)
          = Zp⁻¹ * (TauCeti.Probability.multivariateGaussianPDFReal (G x) Γ y * g y) := by ring
        _ = Zp⁻¹ * (TauCeti.Probability.multivariateGaussianPDFReal y_dag (α⁻¹ • Γ) (G x) *
              TauCeti.Probability.multivariateGaussianPDFReal
                ((1 - α) • G x + α • y_dag) ((1 - α) • Γ) y) := by
            rw [multivariateGaussianPDFReal_mul_tempered hΓ hIoo (G x) y_dag y]
        _ = gibbsDensity π₀ (temperedPotential Γ G y_dag α) x *
              TauCeti.Probability.multivariateGaussianPDFReal
                ((1 - α) • G x + α • y_dag) ((1 - α) • Γ) y := by
            rw [multivariateGaussianPDFReal_tempered_eq_const_mul_exp hΓ G y_dag hIoo.1 x,
              gibbsDensity_apply, show Zp = (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) *
              Γ.det ^ (-(1 : ℝ) / 2) * α ^ ((Fintype.card κ : ℝ) / 2) *
              gibbsPartition π₀ (temperedPotential Γ G y_dag α) from hZp_eq]
            set C : ℝ := (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
              α ^ ((Fintype.card κ : ℝ) / 2)
            rw [mul_inv]
            calc C⁻¹ * (gibbsPartition π₀ (temperedPotential Γ G y_dag α))⁻¹ *
                  (C * Real.exp (-temperedPotential Γ G y_dag α x) *
                    TauCeti.Probability.multivariateGaussianPDFReal
                      ((1 - α) • G x + α • y_dag) ((1 - α) • Γ) y)
                = (C⁻¹ * C) * ((gibbsPartition π₀ (temperedPotential Γ G y_dag α))⁻¹ *
                    Real.exp (-temperedPotential Γ G y_dag α x) *
                    TauCeti.Probability.multivariateGaussianPDFReal
                      ((1 - α) • G x + α • y_dag) ((1 - α) • Γ) y) := by ring
              _ = _ := by rw [inv_mul_cancel₀ hne, one_mul]

/-- Joint continuity of `Tr(M(x) (y - G(x))(y - G(x))ᵀ M(x)ᵀ)` when `G` and `M` are continuous.
-/
theorem continuous_trace_quad {ι κ m : Type*} [Fintype κ] [Fintype m]
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Continuous G)
    (M : EuclideanSpace ℝ ι → Matrix m κ ℝ) (hM : ∀ i k, Continuous fun x ↦ M x i k) :
    Continuous (Function.uncurry fun x y ↦
      (M x * vecOuter (y - G x) (y - G x) * (M x)ᵀ).trace) := by
  have hexp : Function.uncurry (fun x y ↦ (M x * vecOuter (y - G x) (y - G x) * (M x)ᵀ).trace) =
      fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        ∑ i : m, ∑ k : κ, ∑ l : κ,
          M p.1 i k * ((p.2 k - G p.1 k) * (p.2 l - G p.1 l)) * M p.1 i l := by
    ext ⟨x, y⟩
    simp only [Function.uncurry, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply, vecOuter_apply, PiLp.sub_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hexp]
  refine continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun k _ ↦
    continuous_sum_finset _ fun l _ ↦ ?_
  have hc : ∀ q : κ, Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      p.2 q - G p.1 q) := fun q ↦
    ((PiLp.continuous_apply 2 _ q).comp continuous_snd).sub
      ((PiLp.continuous_apply 2 _ q).comp (hG.comp continuous_fst))
  exact (((hM i k).comp continuous_fst).mul ((hc k).mul (hc l))).mul ((hM i l).comp continuous_fst)

/-- Bochner trace-quadratic identity bridging `pAlphaMeasure` + `bayesianPosterior` expectations
to `temperedPosterior` expectations of `Tr(M(x) M_α(x) M(x)ᵀ)`. -/
theorem integral_trace_quad_bayesianPosterior_pAlpha_eq {ι κ m : Type*}
    [Finite ι] [Fintype κ] [DecidableEq κ] [Fintype m]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Continuous G) (y_dag : EuclideanSpace ℝ κ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (M : EuclideanSpace ℝ ι → Matrix m κ ℝ) (hM_cont : ∀ i k, Continuous fun x ↦ M x i k)
    (hInt_grad : ∀ y, Integrable (fun x ↦ (M x * vecOuter (y - G x) (y - G x) * (M x)ᵀ).trace)
      (bayesianPosterior π₀ Γ G y))
    (hInt_diag : Integrable (fun x ↦ (M x * temperedKernelMatrix Γ y_dag (G x) α * (M x)ᵀ).trace)
      (temperedPosterior π₀ Γ G y_dag α)) :
    let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ :=
      fun x y ↦ (M x * vecOuter (y - G x) (y - G x) * (M x)ᵀ).trace
    Integrable (fun y ↦ ∫ x, F x y ∂(bayesianPosterior π₀ Γ G y))
        (pAlphaMeasure π₀ Γ G y_dag α) ∧
      ∫ y, (∫ x, F x y ∂(bayesianPosterior π₀ Γ G y)) ∂(pAlphaMeasure π₀ Γ G y_dag α) =
        ∫ x, (M x * temperedKernelMatrix Γ y_dag (G x) α * (M x)ᵀ).trace
          ∂(temperedPosterior π₀ Γ G y_dag α) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro F
  have hF_nn : ∀ x y, 0 ≤ F x y := fun x y ↦ by
    rw [show F x y = ‖(M x).toEuclideanLin (y - G x)‖ ^ 2 from
      (trace_mul_vecOuter_mul_transpose (M x) (y - G x)).symm]
    exact sq_nonneg _
  have hF_meas : Measurable (Function.uncurry F) := (continuous_trace_quad hG M hM_cont).measurable
  have hinner : ∀ x, Integrable (fun y ↦ F x y)
      (multivariateGaussian ((1 - α) • G x + α • y_dag) ((1 - α) • Γ)) ∧
      ∫ y, F x y ∂(multivariateGaussian ((1 - α) • G x + α • y_dag) ((1 - α) • Γ)) =
        (M x * temperedKernelMatrix Γ y_dag (G x) α * (M x)ᵀ).trace := fun x ↦ by
    set μx := multivariateGaussian ((1 - α) • G x + α • y_dag) ((1 - α) • Γ)
    have hcoord : ∀ i : κ, MemLp (fun y : EuclideanSpace ℝ κ ↦ y i) 2 μx := fun i ↦
      IsGaussian.memLp_dual μx ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toContinuousLinearMap) 2 (by norm_num)
    have hvo : ∀ k l, Integrable (fun y ↦ vecOuter (y - G x) (y - G x) k l) μx := fun k l ↦ by
      have hm := ((hcoord k).sub (memLp_const (G x k))).integrable_mul
        ((hcoord l).sub (memLp_const (G x l)))
      exact hm.congr (ae_of_all _ fun y ↦ by simp [vecOuter_apply, PiLp.sub_apply])
    have hmat : ∀ i : m, Integrable (fun y ↦ (M x * vecOuter (y - G x) (y - G x) * (M x)ᵀ) i i)
        μx := fun i ↦ by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact (integrable_sum_finset Finset.univ fun l _ ↦
        (integrable_sum_finset Finset.univ fun k _ ↦
          ((hvo k l).const_mul (M x i k)).mul_const ((M x)ᵀ l i)).1).1
    refine ⟨(integrable_sum_finset Finset.univ fun i _ ↦ hmat i).1, ?_⟩
    rw [← trace_matrixIntegral μx hmat, ← mul_matrixIntegral_mul μx (M x) (M x)ᵀ hvo,
      matrixIntegral_vecOuter_sub_multivariateGaussian_general _ (G x)
        (hΓ.posSemidef.smul (sub_nonneg.mpr hα.2)), temperedKernelMatrix_def]
    congr 1; congr 1; congr 1; congr 1; ext i j
    simp only [vecOuter_apply, Matrix.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply]; ring
  have hF_enn : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (F x y)) :=
    hF_meas.ennreal_ofReal
  have hRHS_lint : ∫⁻ y, ENNReal.ofReal (∫ x, F x y ∂(bayesianPosterior π₀ Γ G y))
      ∂(pAlphaMeasure π₀ Γ G y_dag α) =
      ENNReal.ofReal (∫ x, (M x * temperedKernelMatrix Γ y_dag (G x) α * (M x)ᵀ).trace
        ∂(temperedPosterior π₀ Γ G y_dag α)) := by
    have h1 : ∀ y, ENNReal.ofReal (∫ x, F x y ∂(bayesianPosterior π₀ Γ G y)) =
        ∫⁻ x, ENNReal.ofReal (F x y) ∂(bayesianPosterior π₀ Γ G y) := fun y ↦
      ofReal_integral_eq_lintegral_ofReal (hInt_grad y) (ae_of_all _ fun x ↦ hF_nn x y)
    have h2 : ∀ x, ∫⁻ y, ENNReal.ofReal (F x y)
        ∂(multivariateGaussian ((1 - α) • G x + α • y_dag) ((1 - α) • Γ)) =
        ENNReal.ofReal ((M x * temperedKernelMatrix Γ y_dag (G x) α * (M x)ᵀ).trace) := fun x ↦ by
      rw [← (hinner x).2, ofReal_integral_eq_lintegral_ofReal (hinner x).1
        (ae_of_all _ fun y ↦ hF_nn x y)]
    simp_rw [h1]
    rw [lintegral_bayesianPosterior_pAlpha_eq_temperedPosterior π₀ hΓ hG.measurable y_dag hα
      (F := fun x y ↦ ENNReal.ofReal (F x y)) hF_enn]
    simp_rw [h2]
    exact (ofReal_integral_eq_lintegral_ofReal hInt_diag (ae_of_all _ fun x ↦ by
      dsimp only; rw [← (hinner x).2]; exact integral_nonneg fun y ↦ hF_nn x y)).symm
  have hmeas_y : Measurable (fun y ↦ ∫ x, F x y ∂(bayesianPosterior π₀ Γ G y)) := by
    rw [show (fun y ↦ ∫ x, F x y ∂(bayesianPosterior π₀ Γ G y)) =
        fun y ↦ (∫⁻ x, ENNReal.ofReal (F x y) ∂(bayesianPosterior π₀ Γ G y)).toReal by
        ext y; exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ hF_nn x y)
          (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable]
    exact (measurable_lintegral_bayesianPosterior π₀ hΓ.posSemidef hG.measurable hF_enn
      ).ennreal_toReal
  refine ⟨⟨hmeas_y.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ integral_nonneg fun x ↦ hF_nn x y),
      hRHS_lint]; exact ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ integral_nonneg fun x ↦ hF_nn x y)
    hmeas_y.aestronglyMeasurable, hRHS_lint, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x ↦ by rw [← (hinner x).2]; exact integral_nonneg fun y ↦ hF_nn x y

end GaussianIdentities

end Papers.arxiv_2605_21717
