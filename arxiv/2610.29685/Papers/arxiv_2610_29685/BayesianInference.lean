module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pratt, Oleh Savchuk, Eren Erdogan,
   Ekaksh Kataria, Christal Martin, Syed Afrid Jahan, Frederi Viens, "Optimally Emulating Smooth
   Functions for Bayesian Analyses", arXiv:2610.29685, https://arxiv.org/abs/2610.29685.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.UniversalKriging
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_29685.BasisAndKernel
public import Papers.arxiv_2610_29685.EmulatorAndTuning
public import Papers.arxiv_2610_29685.FourthMomentsAndKernel
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.HasLaw
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Bayesian Marginalization, Large-`Λ` Moment Scaling, and Hyperparameter Uncertainty Propagation

Formalization of the Bayesian linear-Gaussian marginalization, posterior conditioning, data-score
identities, MAP / minimum-norm optimality, large-`Λ` flat-prior moment scaling, and hyperparameter
uncertainty propagation from Sections 2.5–2.7 of Pratt, Savchuk, Erdogan, Kataria, Martin, Jahan,
and Viens, *Optimally Emulating Smooth Functions for Bayesian Analyses* (`arXiv:2610.29685`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `hasLaw_joint_linear_gaussian`, `hasLaw_data_marginal_gaussian`,
  `pdf_data_marginal_ae_eq_normalizedDataLikelihood`, `condDistrib_coeffs_given_data` — joint,
  marginal, and regular conditional Gaussian laws for `A` and `y = T A + ε` under `Δ.PosSemidef`
  (covering both exact noiseless `Δ = 0` and noisy `Δ ≻ 0` training).
* `posDef_mul_transpose_add_of_posDef`, `woodbury_precision_mul_cov_eq_one`,
  `det_mul_transpose_add_eq_det_mul_det`, `posDef_posteriorCovCoeffs`,
  `mahalanobis_prior_likelihood_completion_of_square`,
  `prior_mul_likelihood_pdf_eq_marginal_mul_posterior`,
  `integral_prior_mul_likelihood_eq_normalizedDataLikelihood`,
  `two_pi_rpow_mul_integral_prior_mul_likelihood_eq_marginalLikelihood`,
  `integral_posterior_first_moment_eq_posteriorMeanCoeffs`,
  `integral_posterior_cov_eq_posteriorCovCoeffs` — completion of the square for the prior-times-
  likelihood exponent, exact Bayes density factorization, and marginal/posterior moment integrals.
* `hasDerivAt_neg_logMarginalLikelihood_data`, `hasDerivAt_data_score_second_partial` — first and
  second data-score derivatives of `-ln Z` with respect to training values `y_a`.
* `posteriorMeanCoeffs_noisy_map_le`, `posteriorMeanCoeffs_noisy_map_lt_of_ne`,
  `posteriorMeanCoeffs_noisy_joint_pdf_le`, `posteriorMeanCoeffs_noisy_joint_pdf_lt_of_ne`,
  `mulVec_posteriorMeanCoeffs_noiseless`, `posteriorMeanCoeffs_noiseless_min_norm_le`,
  `posteriorMeanCoeffs_noiseless_min_norm_eq_iff`, `posteriorMeanCoeffs_noiseless_prior_pdf_le`,
  `posteriorMeanCoeffs_noiseless_prior_pdf_eq_iff`, `polyDesignMatrix`,
  `polyDesignMatrix_mul_transpose`, `tendsto_polyDesignMatrix_gram_add` — MAP and constrained
  minimum-norm optimality of `posteriorMeanCoeffs` plus convergence of the finite-degree polynomial
  design Gram matrix to `covMatrixB`.
* `onesMatrix`, `isSymm_onesMatrix`, `posSemidef_onesMatrix`, `posDef_onesMatrix_add_of_posDef`,
  `posDef_nuggetMatrix_onesMatrix`, `tendsto_marginalLikelihood_atTop`,
  `tendsto_normalizedDataLikelihood_atTop`, `marginalLikelihood_covMatrixB_le`,
  `tendsto_intervalIntegral_pow_mul_div_pow_atTop`, `tendsto_flatPrior_unnormalized_moment_scaling`,
  `tendsto_flatPrior_normalized_moment_scaling` — asymptotic constant limit of `Z(σ_A^2, Λ)` as
  `Λ → ∞` and exact `Λ_max^n / (n + 1)` moment scaling under a cutoff `[0, Λ_max]`.
* `cond_second_moment_around_ref_eq`, `integral_cond_second_moment_around_ref_eq`,
  `hyperparamMomentMatrix`, `isSymm_hyperparamMomentMatrix`, `delta_method_linearized_variance`,
  `totalEmulatorVarFull`, `totalEmulatorVarFull_eq_sum_quadForm`,
  `totalEmulatorVarFull_eq_totalEmulatorVar` — conditional second-moment decomposition around a
  reference mean `Ybar0`, linearized delta-method variance propagation, and reduction of the full
  `2 × 2` hyperparameter uncertainty formula to `totalEmulatorVar`.

## Source correspondence

* `smooth_theory.tex`:
  - Section 2.5 (`smooth_theory.tex:215-358, 610`, , ,
    , , ,
    ) — Bayesian marginalization, regular conditional Gaussian posterior,
    data-score derivatives (`smooth_theory.tex:345-349`), MAP / constrained minimum-norm optimality
    (`smooth_theory.tex:215-238, 610`), and polynomial design matrix `polyDesignMatrix`.
  - Section 2.6 (`smooth_theory.tex:406-422`, ,
    ) — nonzero constant limit of `Z(σ_A^2, Λ)` as `Λ → ∞` and
    `Λ_max^n` scaling of flat-prior moments.
  - Section 2.7 (`smooth_theory.tex:463-510`, , ) —
    conditional second-moment decomposition around `Ybar0`, linearized delta-method covariance
    propagation, and reduction of `totalEmulatorVarFull` via `∂_{σ_A} Y(θ) = 0`.

## Formalization Notes

* Line 465 of `smooth_theory.tex` writes `\Var(Y) = \int d\vec{h}\, P(\vec{h})\, \Var(Y|\vec{h})`
  before restoring `(\bar{Y}(\vec{h}) - \bar{Y}_0)^2` on lines 467–471; the exact second-moment
  identity around `\bar{Y}_0` proved here (`integral_cond_second_moment_around_ref_eq`) includes
  both the average conditional variance and `\int (\bar{Y}(\vec{h}) - \bar{Y}_0)^2 dP(\vec{h})`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2610_29685

private lemma ofLp_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    (L.toEuclideanLin x).ofLp = L *ᵥ x.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) L x

private lemma isSymm_of_posDef {ι : Type*} {S : Matrix ι ι ℝ} (hS : S.PosDef) : S.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian

private lemma inv_smul_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {c : ℝ} (hc : c ≠ 0) : (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv B hB.det_pos.ne'.isUnit]

/-! ### 1. Joint, Marginal, and Posterior Gaussian Laws (`Δ ≥ 0`) -/

section JointAndConditionalGaussian

private lemma posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) D).PosSemidef := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun z ↦ ?_⟩
  · have hA_tr : Aᵀ = A := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian
    have hD_tr : Dᵀ = D := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hD.isHermitian
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, hA_tr, hD_tr]
  · simp only [star_trivial, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    rw [show z ⬝ᵥ Sum.elim (A *ᵥ (z ∘ Sum.inl)) (D *ᵥ (z ∘ Sum.inr)) =
        (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inr) ⬝ᵥ (D *ᵥ (z ∘ Sum.inr)) by
      simp [dotProduct, Fintype.sum_sum_type]]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

private lemma posSemidef_joint_linear_blocks {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (T : Matrix (Fin M) ι ℝ) {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosSemidef) :
    (Matrix.fromBlocks (1 : Matrix ι ι ℝ) Tᵀ T (T * Tᵀ + Δ)).PosSemidef := by
  let L : Matrix (ι ⊕ Fin M) (ι ⊕ Fin M) ℝ := Matrix.fromBlocks 1 0 T 1
  let D : Matrix (ι ⊕ Fin M) (ι ⊕ Fin M) ℝ := Matrix.fromBlocks 1 0 0 Δ
  have hD : D.PosSemidef := posSemidef_fromBlocks_diag Matrix.PosSemidef.one hΔ
  have hcong : L * D * Lᴴ = Matrix.fromBlocks (1 : Matrix ι ι ℝ) Tᵀ T (T * Tᵀ + Δ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [L, D, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  exact hcong ▸ hD.mul_mul_conjTranspose_same L

private lemma hasLaw_sumEquivProd_symm_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hind : IndepFun X Y P) (hX : HasLaw X (multivariateGaussian 0 S₁) P)
    (hY : HasLaw Y (multivariateGaussian 0 S₂) P) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (X ω, Y ω))
      (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let S₀ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks S₁ 0 0 S₂
  have hS₀ : S₀.PosSemidef := posSemidef_fromBlocks_diag hS₁ hS₂
  let μ₀ : Measure (EuclideanSpace ℝ (ι ⊕ κ)) := multivariateGaussian 0 S₀
  have hind₀ := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hS₀).mpr rfl
  let L₁ : Matrix ι (ι ⊕ κ) ℝ := Matrix.fromCols 1 0
  have hL₁_app : (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).1) =
      fun z ↦ L₁.toEuclideanLin z + 0 := by
    ext z i; change z.ofLp (Sum.inl i) = (L₁.toEuclideanLin z + 0).ofLp i
    rw [add_zero, ofLp_toEuclideanLin]; simp [L₁, Matrix.fromCols_mulVec]
  have hfst : HasLaw (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
      (multivariateGaussian 0 S₁) μ₀ := by
    refine ⟨by fun_prop, ?_⟩
    rw [hL₁_app, TauCeti.Probability.map_affine_multivariateGaussian 0 hS₀ L₁ 0]
    simp [L₁, S₀, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows]
  let L₂ : Matrix κ (ι ⊕ κ) ℝ := Matrix.fromCols 0 1
  have hL₂_app : (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).2) =
      fun z ↦ L₂.toEuclideanLin z + 0 := by
    ext z j; change z.ofLp (Sum.inr j) = (L₂.toEuclideanLin z + 0).ofLp j
    rw [add_zero, ofLp_toEuclideanLin]; simp [L₂, Matrix.fromCols_mulVec]
  have hsnd : HasLaw (fun z ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian 0 S₂) μ₀ := by
    refine ⟨by fun_prop, ?_⟩
    rw [hL₂_app, TauCeti.Probability.map_affine_multivariateGaussian 0 hS₀ L₂ 0]
    simp [L₂, S₀, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows]
  have hprod₀ := (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mp hind₀
  have hprodP := (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hind
  have hmap_symm : ((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)).map
      EuclideanSpace.sumEquivProd.symm = μ₀ := by
    rw [← hprod₀.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : (EuclideanSpace.sumEquivProd.symm ∘ fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
        ((EuclideanSpace.sumEquivProd z).1, (EuclideanSpace.sumEquivProd z).2)) = id := by
      ext z k; rcases k with i | j <;> rfl
    rw [hid, Measure.map_id]
  exact HasLaw.comp (⟨by fun_prop, hmap_symm⟩ :
    HasLaw EuclideanSpace.sumEquivProd.symm μ₀ _) hprodP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

/-- Joint Gaussian law of the expansion coefficients `A` and linear noisy observations
`T A + ε` under independent Gaussian prior and noise with `Δ.PosSemidef`. -/
theorem hasLaw_joint_linear_gaussian {A : Ω → EuclideanSpace ℝ ι}
    {ε : Ω → EuclideanSpace ℝ (Fin M)} (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosSemidef) (σA : ℝ) (hind : IndepFun A ε P)
    (hA : HasLaw A (multivariateGaussian 0 (σA ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hε : HasLaw ε (multivariateGaussian 0 (σA ^ 2 • Δ)) P) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (A ω, T.toEuclideanLin (A ω) + ε ω))
      (multivariateGaussian 0 (σA ^ 2 • Matrix.fromBlocks 1 Tᵀ T (T * Tᵀ + Δ))) P := by
  have hS₁ : (σA ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σA)
  have hS₂ : (σA ^ 2 • Δ).PosSemidef := hΔ.smul (sq_nonneg σA)
  have hZ := hasLaw_sumEquivProd_symm_of_indep hS₁ hS₂ hind hA hε
  let S₀ : Matrix (ι ⊕ Fin M) (ι ⊕ Fin M) ℝ := Matrix.fromBlocks (σA ^ 2 • 1) 0 0 (σA ^ 2 • Δ)
  have hS₀ : S₀.PosSemidef := posSemidef_fromBlocks_diag hS₁ hS₂
  let L : Matrix (ι ⊕ Fin M) (ι ⊕ Fin M) ℝ := Matrix.fromBlocks 1 0 T 1
  have hcov : L * S₀ * Lᵀ = σA ^ 2 • Matrix.fromBlocks 1 Tᵀ T (T * Tᵀ + Δ) := by
    simp [L, S₀, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
      smul_add, Matrix.mul_smul, Matrix.smul_mul]
  have hlin : HasLaw (fun z ↦ L.toEuclideanLin z + 0)
      (multivariateGaussian 0 (σA ^ 2 • Matrix.fromBlocks 1 Tᵀ T (T * Tᵀ + Δ)))
      (multivariateGaussian 0 S₀) := by
    refine ⟨by fun_prop, ?_⟩
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 hS₀ L 0, map_zero, add_zero, hcov]
  refine (hlin.comp hZ).congr (.of_forall fun ω ↦ ?_)
  ext k
  let z0 := EuclideanSpace.sumEquivProd.symm (A ω, ε ω)
  change (EuclideanSpace.sumEquivProd.symm (A ω, T.toEuclideanLin (A ω) + ε ω)).ofLp k =
    (L.toEuclideanLin z0 + 0).ofLp k
  rw [add_zero, ofLp_toEuclideanLin]
  rcases k with i | a
  · change (A ω).ofLp i = (L.mulVec (Sum.elim (A ω).ofLp (ε ω).ofLp)) (Sum.inl i)
    simp [L, Matrix.fromBlocks_mulVec]
  · change (T.toEuclideanLin (A ω) + ε ω).ofLp a =
      (L.mulVec (Sum.elim (A ω).ofLp (ε ω).ofLp)) (Sum.inr a)
    rw [WithLp.ofLp_add, ofLp_toEuclideanLin]; simp [L, Matrix.fromBlocks_mulVec]

/-- Marginal Gaussian law `N(0, σ_A^2 (T Tᵀ + Δ))` of the noisy data vector `T A + ε`. -/
theorem hasLaw_data_marginal_gaussian {A : Ω → EuclideanSpace ℝ ι}
    {ε : Ω → EuclideanSpace ℝ (Fin M)} (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosSemidef) (σA : ℝ) (hind : IndepFun A ε P)
    (hA : HasLaw A (multivariateGaussian 0 (σA ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hε : HasLaw ε (multivariateGaussian 0 (σA ^ 2 • Δ)) P) :
    HasLaw (fun ω ↦ T.toEuclideanLin (A ω) + ε ω)
      (multivariateGaussian 0 (σA ^ 2 • (T * Tᵀ + Δ))) P := by
  have hjoint := hasLaw_joint_linear_gaussian T hΔ σA hind hA hε
  let S : Matrix (ι ⊕ Fin M) (ι ⊕ Fin M) ℝ := σA ^ 2 • Matrix.fromBlocks 1 Tᵀ T (T * Tᵀ + Δ)
  have hS : S.PosSemidef := (posSemidef_joint_linear_blocks T hΔ).smul (sq_nonneg σA)
  let L₂ : Matrix (Fin M) (ι ⊕ Fin M) ℝ := Matrix.fromCols 0 1
  have hcov : L₂ * S * L₂ᵀ = σA ^ 2 • (T * Tᵀ + Δ) := by
    simp [L₂, S, Matrix.mul_smul, Matrix.smul_mul, Matrix.fromCols_mul_fromBlocks,
      Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have hproj : HasLaw (fun z ↦ L₂.toEuclideanLin z + 0)
      (multivariateGaussian 0 (σA ^ 2 • (T * Tᵀ + Δ))) (multivariateGaussian 0 S) := by
    refine ⟨by fun_prop, ?_⟩
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 hS L₂ 0, map_zero, add_zero, hcov]
  refine (hproj.comp hjoint).congr (.of_forall fun ω ↦ ?_)
  ext a
  let z := EuclideanSpace.sumEquivProd.symm (A ω, T.toEuclideanLin (A ω) + ε ω)
  change (T.toEuclideanLin (A ω) + ε ω).ofLp a = (L₂.toEuclideanLin z + 0).ofLp a
  rw [add_zero, ofLp_toEuclideanLin]
  change _ = (L₂.mulVec (Sum.elim (A ω).ofLp (T.toEuclideanLin (A ω) + ε ω).ofLp)) a
  simp [L₂, Matrix.fromCols_mulVec]

/-- Almost-everywhere identification of the Lebesgue density of `T A + ε` with
`normalizedDataLikelihood M (T * Tᵀ + Δ) · (σA ^ 2)` when `T * Tᵀ + Δ` is positive definite
and `0 < σA`. -/
theorem pdf_data_marginal_ae_eq_normalizedDataLikelihood {A : Ω → EuclideanSpace ℝ ι}
    {ε : Ω → EuclideanSpace ℝ (Fin M)} (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosSemidef) (hB : (T * Tᵀ + Δ).PosDef)
    {σA : ℝ} (hσA : 0 < σA) (hind : IndepFun A ε P)
    (hA : HasLaw A (multivariateGaussian 0 (σA ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hε : HasLaw ε (multivariateGaussian 0 (σA ^ 2 • Δ)) P) :
    pdf (fun ω ↦ T.toEuclideanLin (A ω) + ε ω) P =ᵐ[volume]
      fun y_val ↦ ENNReal.ofReal (normalizedDataLikelihood M (T * Tᵀ + Δ) y_val.ofLp (σA ^ 2)) := by
  have hmarg := hasLaw_data_marginal_gaussian T hΔ σA hind hA hε
  have hσSq : 0 < σA ^ 2 := sq_pos_of_pos hσA
  have hpdf := TauCeti.Probability.pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian
    (hB.smul hσSq) hmarg
  refine hpdf.trans (Filter.Eventually.of_forall fun y_val ↦ ?_)
  rw [TauCeti.Probability.multivariateGaussianPDF_def]; dsimp only
  rw [normalizedDataLikelihood_eq_multivariateGaussianPDFReal hB y_val.ofLp hσSq]

/-- Regular conditional distribution `condDistrib A (T A + ε) P` equals the posterior Gaussian
`N(posteriorMeanCoeffs T B y, posteriorCovCoeffs T B (σ_A^2))` almost everywhere with respect to
the marginal data distribution, for both noiseless (`Δ = 0`) and noisy (`Δ ≥ 0`) positive-definite
training covariance `B = T * Tᵀ + Δ`. -/
theorem condDistrib_coeffs_given_data [IsFiniteMeasure P] {A : Ω → EuclideanSpace ℝ ι}
    {ε : Ω → EuclideanSpace ℝ (Fin M)} (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosSemidef) (hB : (T * Tᵀ + Δ).PosDef)
    {σA : ℝ} (hσA : σA ≠ 0) (hind : IndepFun A ε P)
    (hA : HasLaw A (multivariateGaussian 0 (σA ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hε : HasLaw ε (multivariateGaussian 0 (σA ^ 2 • Δ)) P) :
    condDistrib A (fun ω ↦ T.toEuclideanLin (A ω) + ε ω) P =ᵐ[
      P.map (fun ω ↦ T.toEuclideanLin (A ω) + ε ω)]
      fun y_val ↦ multivariateGaussian
        (WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ + Δ) y_val.ofLp))
        (posteriorCovCoeffs T (T * Tᵀ + Δ) (σA ^ 2)) := by
  let B := T * Tᵀ + Δ
  let X := fun ω ↦ EuclideanSpace.sumEquivProd.symm (A ω, T.toEuclideanLin (A ω) + ε ω)
  let S : Matrix (ι ⊕ Fin M) (ι ⊕ Fin M) ℝ := σA ^ 2 • Matrix.fromBlocks 1 Tᵀ T B
  have hX := hasLaw_joint_linear_gaussian T hΔ σA hind hA hε
  have hS : S.PosSemidef := (posSemidef_joint_linear_blocks T hΔ).smul (sq_nonneg σA)
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian X 0 hX hS
  have hfst : (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1) = A := by ext ω i; rfl
  have hsnd : (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) =
      fun ω ↦ T.toEuclideanLin (A ω) + ε ω := by ext ω a; rfl
  rw [hfst, hsnd] at hcond
  refine hcond.trans (Filter.Eventually.of_forall fun y_val ↦ ?_)
  rw [EuclideanSpace.gaussianCondKernel_apply]
  have hσSq_pos : 0 < σA ^ 2 := sq_pos_of_ne_zero hσA
  have hS₁₁ : S.submatrix Sum.inl Sum.inl = σA ^ 2 • (1 : Matrix ι ι ℝ) := by ext i j; rfl
  have hS₁₂ : S.submatrix Sum.inl Sum.inr = σA ^ 2 • Tᵀ := by ext i a; rfl
  have hS₂₁ : S.submatrix Sum.inr Sum.inl = σA ^ 2 • T := by ext a i; rfl
  have hS₂₂_eq : S.submatrix Sum.inr Sum.inr = σA ^ 2 • B := by ext a b; rfl
  have hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef := hS₂₂_eq ▸ hB.smul hσSq_pos
  have hmean : (0 : EuclideanSpace ℝ (ι ⊕ Fin M)).gaussianCondMean S y_val =
      WithLp.toLp 2 (posteriorMeanCoeffs T B y_val.ofLp) := by
    rw [EuclideanSpace.gaussianCondMean_of_posDef 0 hS₂₂ y_val, map_zero, Prod.fst_zero,
      Prod.snd_zero, zero_add, sub_zero, hS₁₂, hS₂₂_eq, inv_smul_posDef hB hσSq_pos.ne',
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hσSq_pos.ne', one_smul]
    ext i
    change ((Tᵀ * B⁻¹).toEuclideanLin y_val).ofLp i = posteriorMeanCoeffs T B y_val.ofLp i
    rw [ofLp_toEuclideanLin, ← Matrix.mulVec_mulVec, posteriorMeanCoeffs_def]
  have hcov : S.gaussianCondCov = posteriorCovCoeffs T B (σA ^ 2) := by
    rw [Matrix.gaussianCondCov_of_posDef hS₂₂, hS₁₁, hS₁₂, hS₂₁, hS₂₂_eq,
      inv_smul_posDef hB hσSq_pos.ne']
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hσSq_pos.ne',
      mul_one, posteriorCovCoeffs_def, smul_sub]
  rw [hmean, hcov]

end JointAndConditionalGaussian

/-! ### 2. Completion of the Square, Bayes Density Factorization, and Moment Integrals (`Δ ≻ 0`) -/

section DensityFactorizationAndMoments

private lemma posSemidef_mul_transpose {m n : Type*} [Finite m] [Fintype n] (T : Matrix m n ℝ) :
    (T * Tᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose T

private lemma posSemidef_transpose_mul_posSemidef_mul {m n : Type*} [Fintype m] [Finite n]
    (T : Matrix m n ℝ) {A : Matrix m m ℝ} (hA : A.PosSemidef) : (Tᵀ * A * T).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hA.mul_mul_conjTranspose_same Tᵀ

/-- Positive definiteness of `T * Tᵀ + Δ` whenever `Δ` is positive definite. -/
theorem posDef_mul_transpose_add_of_posDef {ι : Type*} [Fintype ι] {M : ℕ}
    (T : Matrix (Fin M) ι ℝ) {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) :
    (T * Tᵀ + Δ).PosDef :=
  add_comm (T * Tᵀ) Δ ▸ hΔ.add_posSemidef (posSemidef_mul_transpose T)

private lemma posDef_one_add_transpose_mul_inv_mul {ι : Type*} [Finite ι] [DecidableEq ι] {M : ℕ}
    (T : Matrix (Fin M) ι ℝ) {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) :
    (1 + Tᵀ * Δ⁻¹ * T).PosDef :=
  Matrix.PosDef.one.add_posSemidef (posSemidef_transpose_mul_posSemidef_mul T hΔ.inv.posSemidef)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

/-- Woodbury inverse identity `(1 + Tᵀ * Δ⁻¹ * T) * (1 - Tᵀ * (T * Tᵀ + Δ)⁻¹ * T) = 1`. -/
theorem woodbury_precision_mul_cov_eq_one (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) :
    (1 + Tᵀ * Δ⁻¹ * T) * (1 - Tᵀ * (T * Tᵀ + Δ)⁻¹ * T) = 1 := by
  let B := T * Tᵀ + Δ
  have hB : B.PosDef := posDef_mul_transpose_add_of_posDef T hΔ
  have hTT_Binv : T * Tᵀ * B⁻¹ = 1 - Δ * B⁻¹ := by
    have hsub : T * Tᵀ = B - Δ := by simp [B]
    rw [hsub, Matrix.sub_mul, Matrix.mul_nonsing_inv B hB.det_pos.ne'.isUnit]
  have hT_push : T * (1 - Tᵀ * B⁻¹ * T) = Δ * B⁻¹ * T := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTT_Binv,
      Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]
  have hΔ_cancel : Tᵀ * Δ⁻¹ * (Δ * B⁻¹ * T) = Tᵀ * B⁻¹ * T := by
    calc Tᵀ * Δ⁻¹ * (Δ * B⁻¹ * T)
        = Tᵀ * (Δ⁻¹ * Δ) * B⁻¹ * T := by simp only [Matrix.mul_assoc]
      _ = Tᵀ * B⁻¹ * T := by
          rw [Matrix.nonsing_inv_mul Δ hΔ.det_pos.ne'.isUnit, Matrix.mul_one]
  change (1 + Tᵀ * Δ⁻¹ * T) * (1 - Tᵀ * B⁻¹ * T) = 1
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (Tᵀ * Δ⁻¹) T _, hT_push, hΔ_cancel,
    sub_add_cancel]

private lemma inv_one_sub_transpose_mul_inv_mul (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) :
    (1 - Tᵀ * (T * Tᵀ + Δ)⁻¹ * T)⁻¹ = 1 + Tᵀ * Δ⁻¹ * T :=
  Matrix.inv_eq_left_inv (woodbury_precision_mul_cov_eq_one T hΔ)

private lemma one_sub_transpose_mul_inv_mul_eq_inv (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) :
    1 - Tᵀ * (T * Tᵀ + Δ)⁻¹ * T = (1 + Tᵀ * Δ⁻¹ * T)⁻¹ :=
  (Matrix.inv_eq_right_inv (woodbury_precision_mul_cov_eq_one T hΔ)).symm

/-- Positive definiteness of `posteriorCovCoeffs T (T * Tᵀ + Δ) σASq` for `Δ.PosDef` and
`0 < σASq`. -/
theorem posDef_posteriorCovCoeffs (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) {σASq : ℝ} (hσ : 0 < σASq) :
    (posteriorCovCoeffs T (T * Tᵀ + Δ) σASq).PosDef := by
  rw [posteriorCovCoeffs_def, one_sub_transpose_mul_inv_mul_eq_inv T hΔ]
  exact (posDef_one_add_transpose_mul_inv_mul T hΔ).inv.smul hσ

/-- Sylvester-Schur determinant factorization `(T * Tᵀ + Δ).det = Δ.det * (1 + Tᵀ * Δ⁻¹ * T).det`.
-/
theorem det_mul_transpose_add_eq_det_mul_det (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) :
    (T * Tᵀ + Δ).det = Δ.det * (1 + Tᵀ * Δ⁻¹ * T).det := by
  let _ : Invertible Δ := Matrix.invertibleOfIsUnitDet Δ hΔ.det_pos.ne'.isUnit
  have hinv : (⅟Δ : Matrix (Fin M) (Fin M) ℝ) = Δ⁻¹ := Matrix.invOf_eq_nonsing_inv Δ
  have h1 := Matrix.det_fromBlocks_one₁₁ (-Tᵀ) T Δ
  have h2 := Matrix.det_fromBlocks₂₂ (1 : Matrix ι ι ℝ) (-Tᵀ) T Δ
  rw [hinv, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add] at h2
  rw [Matrix.mul_neg, sub_neg_eq_add, add_comm Δ (T * Tᵀ)] at h1
  exact h1.symm.trans h2

private lemma det_cov_mul_det_posterior_eq_det_noise (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) :
    (T * Tᵀ + Δ).det * (1 - Tᵀ * (T * Tᵀ + Δ)⁻¹ * T).det = Δ.det := by
  rw [det_mul_transpose_add_eq_det_mul_det T hΔ, mul_assoc, ← Matrix.det_mul,
    woodbury_precision_mul_cov_eq_one T hΔ, Matrix.det_one, mul_one]

private lemma precision_mul_posteriorMeanCoeffs (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) (y : Fin M → ℝ) :
    (1 + Tᵀ * Δ⁻¹ * T) *ᵥ posteriorMeanCoeffs T (T * Tᵀ + Δ) y = Tᵀ *ᵥ (Δ⁻¹ *ᵥ y) := by
  let B := T * Tᵀ + Δ
  have hB : B.PosDef := posDef_mul_transpose_add_of_posDef T hΔ
  have hB_eq : (1 + Tᵀ * Δ⁻¹ * T) * Tᵀ = Tᵀ * Δ⁻¹ * B := by
    have hΔ1 : Tᵀ * Δ⁻¹ * Δ = Tᵀ := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Δ hΔ.det_pos.ne'.isUnit, Matrix.mul_one]
    dsimp only [B]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, hΔ1, add_comm Tᵀ]
    simp only [Matrix.mul_assoc]
  have hmat : (1 + Tᵀ * Δ⁻¹ * T) * Tᵀ * B⁻¹ = Tᵀ * Δ⁻¹ := by
    rw [hB_eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB.det_pos.ne'.isUnit, Matrix.mul_one]
  change (1 + Tᵀ * Δ⁻¹ * T) *ᵥ (Tᵀ *ᵥ (B⁻¹ *ᵥ y)) = Tᵀ *ᵥ (Δ⁻¹ *ᵥ y)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat, Matrix.mulVec_mulVec]

/-- Exact quadratic completion of the square for the prior-plus-likelihood Mahalanobis exponent. -/
theorem mahalanobis_prior_likelihood_completion_of_square (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) (y : Fin M → ℝ) (A : ι → ℝ) :
    let B := T * Tᵀ + Δ
    A ⬝ᵥ A + (y - T *ᵥ A) ⬝ᵥ (Δ⁻¹ *ᵥ (y - T *ᵥ A)) =
      y ⬝ᵥ (B⁻¹ *ᵥ y) +
        (A - posteriorMeanCoeffs T B y) ⬝ᵥ
          ((1 + Tᵀ * Δ⁻¹ * T) *ᵥ (A - posteriorMeanCoeffs T B y)) := by
  intro B
  have hB : B.PosDef := posDef_mul_transpose_add_of_posDef T hΔ
  let μ := posteriorMeanCoeffs T B y
  let Q : Matrix ι ι ℝ := 1 + Tᵀ * Δ⁻¹ * T
  have hΔ_symm : Δ.IsSymm := isSymm_of_posDef hΔ
  have hΔinv_symm : (Δ⁻¹).IsSymm := hΔ_symm.inv
  have hQ_symm : Q.IsSymm := isSymm_of_posDef (posDef_one_add_transpose_mul_inv_mul T hΔ)
  have hQμ : Q *ᵥ μ = Tᵀ *ᵥ (Δ⁻¹ *ᵥ y) := precision_mul_posteriorMeanCoeffs T hΔ y
  have hTμ : T *ᵥ μ = y - Δ *ᵥ (B⁻¹ *ᵥ y) := by
    have hsub : T * Tᵀ = B - Δ := by simp [B]
    calc T *ᵥ μ
        = (T * Tᵀ) *ᵥ (B⁻¹ *ᵥ y) := by
            change T *ᵥ (Tᵀ *ᵥ (B⁻¹ *ᵥ y)) = _; rw [Matrix.mulVec_mulVec]
      _ = B *ᵥ (B⁻¹ *ᵥ y) - Δ *ᵥ (B⁻¹ *ᵥ y) := by rw [hsub, Matrix.sub_mulVec]
      _ = y - Δ *ᵥ (B⁻¹ *ᵥ y) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB.det_pos.ne'.isUnit,
            Matrix.one_mulVec]
  have hμ_const : y ⬝ᵥ (B⁻¹ *ᵥ y) + μ ⬝ᵥ (Tᵀ *ᵥ (Δ⁻¹ *ᵥ y)) = y ⬝ᵥ (Δ⁻¹ *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec μ Tᵀ (Δ⁻¹ *ᵥ y), Matrix.vecMul_transpose, hTμ, sub_dotProduct]
    have hcancel : (Δ *ᵥ (B⁻¹ *ᵥ y)) ⬝ᵥ (Δ⁻¹ *ᵥ y) = y ⬝ᵥ (B⁻¹ *ᵥ y) := by
      calc (Δ *ᵥ (B⁻¹ *ᵥ y)) ⬝ᵥ (Δ⁻¹ *ᵥ y)
          = (B⁻¹ *ᵥ y) ⬝ᵥ (Δᵀ *ᵥ (Δ⁻¹ *ᵥ y)) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                dotProduct_comm]
        _ = (B⁻¹ *ᵥ y) ⬝ᵥ y := by
              rw [hΔ_symm.eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Δ hΔ.det_pos.ne'.isUnit,
                Matrix.one_mulVec]
        _ = y ⬝ᵥ (B⁻¹ *ᵥ y) := dotProduct_comm _ _
    rw [hcancel]; ring
  have hquad_A : A ⬝ᵥ A + (T *ᵥ A) ⬝ᵥ (Δ⁻¹ *ᵥ (T *ᵥ A)) = A ⬝ᵥ (Q *ᵥ A) := by
    rw [show Q *ᵥ A = A + (Tᵀ * Δ⁻¹ * T) *ᵥ A by simp [Q, Matrix.add_mulVec], dotProduct_add]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec A Tᵀ _, Matrix.vecMul_transpose]
  have hcross2 : (T *ᵥ A) ⬝ᵥ (Δ⁻¹ *ᵥ y) = A ⬝ᵥ (Tᵀ *ᵥ (Δ⁻¹ *ᵥ y)) := by
    rw [Matrix.dotProduct_mulVec A Tᵀ (Δ⁻¹ *ᵥ y), Matrix.vecMul_transpose]
  have hcross1 : y ⬝ᵥ (Δ⁻¹ *ᵥ (T *ᵥ A)) = A ⬝ᵥ (Tᵀ *ᵥ (Δ⁻¹ *ᵥ y)) := by
    rw [Matrix.dotProduct_mulVec y Δ⁻¹ (T *ᵥ A), ← Matrix.mulVec_transpose, dotProduct_comm,
      hΔinv_symm.eq, hcross2]
  have hQ_cross : μ ⬝ᵥ (Q *ᵥ A) = A ⬝ᵥ (Tᵀ *ᵥ (Δ⁻¹ *ᵥ y)) := by
    rw [Matrix.dotProduct_mulVec μ Q A, ← Matrix.mulVec_transpose, dotProduct_comm, hQ_symm.eq, hQμ]
  have hlhs : A ⬝ᵥ A + (y - T *ᵥ A) ⬝ᵥ (Δ⁻¹ *ᵥ (y - T *ᵥ A)) =
      A ⬝ᵥ (Q *ᵥ A) - 2 * (A ⬝ᵥ (Tᵀ *ᵥ (Δ⁻¹ *ᵥ y))) + y ⬝ᵥ (Δ⁻¹ *ᵥ y) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross1, hcross2]
    linarith [hquad_A]
  have hrhs : y ⬝ᵥ (B⁻¹ *ᵥ y) + (A - μ) ⬝ᵥ (Q *ᵥ (A - μ)) =
      A ⬝ᵥ (Q *ᵥ A) - 2 * (A ⬝ᵥ (Tᵀ *ᵥ (Δ⁻¹ *ᵥ y))) + y ⬝ᵥ (Δ⁻¹ *ᵥ y) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hQμ, hQ_cross]
    linarith [hμ_const]
  exact hlhs.trans hrhs.symm

private lemma inner_inv_smul_eq_div {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.PosDef) {σASq : ℝ} (hσ : 0 < σASq)
    (x m : EuclideanSpace ℝ κ) :
    ⟪x - m, (σASq • S)⁻¹.toEuclideanLin (x - m)⟫ =
      ((x.ofLp - m.ofLp) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - m.ofLp))) / σASq := by
  rw [inv_smul_posDef hS hσ.ne']
  have hmul : (σASq⁻¹ • S⁻¹).toEuclideanLin (x - m) =
      WithLp.toLp 2 ((σASq⁻¹ • S⁻¹) *ᵥ (x - m).ofLp) := by
    ext i; exact congrFun (ofLp_toEuclideanLin (σASq⁻¹ • S⁻¹) (x - m)) i
  rw [hmul, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, dotProduct]
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma inner_inv_smul_one_eq_div {σASq : ℝ} (hσ : 0 < σASq) (x : EuclideanSpace ℝ ι) :
    ⟪x - 0, (σASq • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - 0)⟫ =
      (x.ofLp ⬝ᵥ x.ofLp) / σASq := by
  have hone_inv : (1 : Matrix ι ι ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  rw [inner_inv_smul_eq_div Matrix.PosDef.one hσ, hone_inv]; simp

/-- Pointwise Bayes density factorization: the product of the Gaussian coefficient prior density
and noisy Gaussian data likelihood density equals `normalizedDataLikelihood` times the Gaussian
posterior density. -/
theorem prior_mul_likelihood_pdf_eq_marginal_mul_posterior (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq)
    (A : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) A *
        TauCeti.Probability.multivariateGaussianPDFReal (T.toEuclideanLin A) (σASq • Δ)
          (WithLp.toLp 2 y) =
      normalizedDataLikelihood M (T * Tᵀ + Δ) y σASq *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ + Δ) y))
          (posteriorCovCoeffs T (T * Tᵀ + Δ) σASq) A := by
  let B := T * Tᵀ + Δ
  let C := 1 - Tᵀ * B⁻¹ * T
  have hB : B.PosDef := posDef_mul_transpose_add_of_posDef T hΔ
  have hC : C.PosDef := by
    rw [show C = (1 + Tᵀ * Δ⁻¹ * T)⁻¹ from one_sub_transpose_mul_inv_mul_eq_inv T hΔ]
    exact (posDef_one_add_transpose_mul_inv_mul T hΔ).inv
  have hdet1 : (σASq • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2) =
      σASq ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hσ.le]
    congr 1; ring
  have hdetΔ : (σASq • Δ).det ^ (-(1 : ℝ) / 2) =
      σASq ^ (-(M : ℝ) / 2) * Δ.det ^ (-(1 / 2 : ℝ)) := by
    rw [Matrix.det_smul, Fintype.card_fin, Real.mul_rpow (pow_nonneg hσ.le _) hΔ.det_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hσ.le]; congr 2 <;> ring
  have hdetC : (posteriorCovCoeffs T (T * Tᵀ + Δ) σASq).det ^ (-(1 : ℝ) / 2) =
      σASq ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 / 2 : ℝ)) := by
    rw [posteriorCovCoeffs_def, Matrix.det_smul, Real.mul_rpow (pow_nonneg hσ.le _) hC.det_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hσ.le]; congr 2 <;> ring
  have hdet_prod : B.det ^ (-(1 / 2 : ℝ)) * C.det ^ (-(1 / 2 : ℝ)) = Δ.det ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.mul_rpow hB.det_pos.le hC.det_pos.le, det_cov_mul_det_posterior_eq_det_noise T hΔ]
  have hinner2 : ⟪WithLp.toLp 2 y - T.toEuclideanLin A,
      (σASq • Δ)⁻¹.toEuclideanLin (WithLp.toLp 2 y - T.toEuclideanLin A)⟫ =
      ((y - T *ᵥ A.ofLp) ⬝ᵥ (Δ⁻¹ *ᵥ (y - T *ᵥ A.ofLp))) / σASq := by
    rw [inner_inv_smul_eq_div hΔ hσ, ofLp_toEuclideanLin]
  have hinner3 : ⟪A - WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ + Δ) y),
      (posteriorCovCoeffs T (T * Tᵀ + Δ) σASq)⁻¹.toEuclideanLin
        (A - WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ + Δ) y))⟫ =
      ((A.ofLp - posteriorMeanCoeffs T B y) ⬝ᵥ
        ((1 + Tᵀ * Δ⁻¹ * T) *ᵥ (A.ofLp - posteriorMeanCoeffs T B y))) / σASq := by
    rw [posteriorCovCoeffs_def, inner_inv_smul_eq_div hC hσ,
      inv_one_sub_transpose_mul_inv_mul T hΔ]
  have hexp : Real.exp (-((A.ofLp ⬝ᵥ A.ofLp) / σASq) / 2) *
        Real.exp (-(((y - T *ᵥ A.ofLp) ⬝ᵥ (Δ⁻¹ *ᵥ (y - T *ᵥ A.ofLp))) / σASq) / 2) =
      Real.exp (-(y ⬝ᵥ (B⁻¹ *ᵥ y)) / (2 * σASq)) *
        Real.exp (-(((A.ofLp - posteriorMeanCoeffs T B y) ⬝ᵥ
          ((1 + Tᵀ * Δ⁻¹ * T) *ᵥ (A.ofLp - posteriorMeanCoeffs T B y))) / σASq) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hsq := mahalanobis_prior_likelihood_completion_of_square T hΔ y A.ofLp
    dsimp only [B] at hsq ⊢
    linear_combination -(1 / (2 * σASq)) * hsq
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    normalizedDataLikelihood_def, marginalLikelihood_def]
  dsimp only
  rw [Fintype.card_fin, hdet1, hdetΔ, hdetC, inner_inv_smul_one_eq_div hσ A, hinner2, hinner3]
  change (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * σASq ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-((A.ofLp ⬝ᵥ A.ofLp) / σASq) / 2) *
        ((2 * Real.pi) ^ (-(M : ℝ) / 2) * (σASq ^ (-(M : ℝ) / 2) * Δ.det ^ (-(1 / 2 : ℝ))) *
          Real.exp (-(((y - T *ᵥ A.ofLp) ⬝ᵥ (Δ⁻¹ *ᵥ (y - T *ᵥ A.ofLp))) / σASq) / 2)) =
      (2 * Real.pi) ^ (-(M : ℝ) / 2) *
        (σASq ^ (-(M : ℝ) / 2) * B.det ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(y ⬝ᵥ (B⁻¹ *ᵥ y)) / (2 * σASq))) *
        ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          (σASq ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 / 2 : ℝ))) *
          Real.exp (-(((A.ofLp - posteriorMeanCoeffs T B y) ⬝ᵥ
            ((1 + Tᵀ * Δ⁻¹ * T) *ᵥ (A.ofLp - posteriorMeanCoeffs T B y))) / σASq) / 2))
  rw [← hdet_prod]
  linear_combination
    (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (2 * Real.pi) ^ (-(M : ℝ) / 2) *
      σASq ^ (-(Fintype.card ι : ℝ) / 2) * σASq ^ (-(M : ℝ) / 2) *
      B.det ^ (-(1 / 2 : ℝ)) * C.det ^ (-(1 / 2 : ℝ)) * hexp

private lemma integral_mul_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (g : EuclideanSpace ℝ ι → ℝ) :
    ∫ A : EuclideanSpace ℝ ι, g A * TauCeti.Probability.multivariateGaussianPDFReal m S A =
      ∫ A, g A ∂multivariateGaussian m S := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF m S)
      (.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top m S)) g]
  refine integral_congr_ae (.of_forall fun A ↦ ?_)
  dsimp only; rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]

/-- Marginalizing the product of the Gaussian coefficient prior and Gaussian data likelihood over
`A : EuclideanSpace ℝ ι` yields `normalizedDataLikelihood M (T * Tᵀ + Δ) y σASq`. -/
theorem integral_prior_mul_likelihood_eq_normalizedDataLikelihood (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq) :
    ∫ A : EuclideanSpace ℝ ι,
        TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) A *
          TauCeti.Probability.multivariateGaussianPDFReal (T.toEuclideanLin A) (σASq • Δ)
            (WithLp.toLp 2 y) =
      normalizedDataLikelihood M (T * Tᵀ + Δ) y σASq := by
  let B := T * Tᵀ + Δ
  let m := WithLp.toLp 2 (posteriorMeanCoeffs T B y)
  let Spost := posteriorCovCoeffs T B σASq
  have hS : Spost.PosDef := posDef_posteriorCovCoeffs T hΔ hσ
  have hrew : (fun A : EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) A *
        TauCeti.Probability.multivariateGaussianPDFReal (T.toEuclideanLin A) (σASq • Δ)
          (WithLp.toLp 2 y)) =
      fun A ↦ normalizedDataLikelihood M B y σASq *
        (1 * TauCeti.Probability.multivariateGaussianPDFReal m Spost A) := by
    ext A; rw [one_mul]; exact prior_mul_likelihood_pdf_eq_marginal_mul_posterior T hΔ y hσ A
  rw [hrew, integral_const_mul, integral_mul_multivariateGaussianPDFReal m hS (fun _ ↦ 1),
    integral_const, probReal_univ, one_smul, mul_one]

/-- Scaling the marginalized prior-likelihood integral by `(2π)^{M/2}` recovers the paper's
unnormalized marginal likelihood `marginalLikelihood M (T * Tᵀ + Δ) y σASq`. -/
theorem two_pi_rpow_mul_integral_prior_mul_likelihood_eq_marginalLikelihood
    (T : Matrix (Fin M) ι ℝ) {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef)
    (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq) :
    (2 * Real.pi) ^ ((M : ℝ) / 2) *
      (∫ A : EuclideanSpace ℝ ι,
        TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) A *
          TauCeti.Probability.multivariateGaussianPDFReal (T.toEuclideanLin A) (σASq • Δ)
            (WithLp.toLp 2 y)) =
      marginalLikelihood M (T * Tᵀ + Δ) y σASq := by
  rw [integral_prior_mul_likelihood_eq_normalizedDataLikelihood T hΔ y hσ,
    normalizedDataLikelihood_def, ← mul_assoc, ← Real.rpow_add (by positivity),
    show (M : ℝ) / 2 + -(M : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]

/-- Normalized first posterior moment integral of `A i` against the prior-times-likelihood weight
equals `posteriorMeanCoeffs T (T * Tᵀ + Δ) y i`. -/
theorem integral_posterior_first_moment_eq_posteriorMeanCoeffs (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq)
    (i : ι) :
    (normalizedDataLikelihood M (T * Tᵀ + Δ) y σASq)⁻¹ *
      (∫ A : EuclideanSpace ℝ ι, A i *
        (TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) A *
          TauCeti.Probability.multivariateGaussianPDFReal (T.toEuclideanLin A) (σASq • Δ)
            (WithLp.toLp 2 y))) =
      posteriorMeanCoeffs T (T * Tᵀ + Δ) y i := by
  let B := T * Tᵀ + Δ
  have hB : B.PosDef := posDef_mul_transpose_add_of_posDef T hΔ
  let m := WithLp.toLp 2 (posteriorMeanCoeffs T B y)
  let Spost := posteriorCovCoeffs T B σASq
  have hS : Spost.PosDef := posDef_posteriorCovCoeffs T hΔ hσ
  have hZpos : 0 < normalizedDataLikelihood M B y σASq :=
    normalizedDataLikelihood_pos hB.det_pos y hσ
  have hrew : (fun A : EuclideanSpace ℝ ι ↦ A i *
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) A *
        TauCeti.Probability.multivariateGaussianPDFReal (T.toEuclideanLin A) (σASq • Δ)
          (WithLp.toLp 2 y))) =
      fun A ↦ normalizedDataLikelihood M B y σASq *
        (A i * TauCeti.Probability.multivariateGaussianPDFReal m Spost A) := by
    ext A; rw [prior_mul_likelihood_pdf_eq_marginal_mul_posterior T hΔ y hσ A]; ring
  rw [hrew, integral_const_mul, integral_mul_multivariateGaussianPDFReal m hS (fun A ↦ A i),
    TauCeti.Probability.integral_eval_multivariateGaussian, ← mul_assoc,
    inv_mul_cancel₀ hZpos.ne', one_mul]

/-- Normalized centered second posterior moment integral of `(A i - μ i) * (A j - μ j)` against
the prior-times-likelihood weight equals `posteriorCovCoeffs T (T * Tᵀ + Δ) σASq i j`. -/
theorem integral_posterior_cov_eq_posteriorCovCoeffs (T : Matrix (Fin M) ι ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq)
    (i j : ι) :
    let B := T * Tᵀ + Δ
    (normalizedDataLikelihood M B y σASq)⁻¹ *
      (∫ A : EuclideanSpace ℝ ι,
        (A i - posteriorMeanCoeffs T B y i) * (A j - posteriorMeanCoeffs T B y j) *
          (TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) A *
            TauCeti.Probability.multivariateGaussianPDFReal (T.toEuclideanLin A) (σASq • Δ)
              (WithLp.toLp 2 y))) =
      posteriorCovCoeffs T B σASq i j := by
  intro B
  have hB : B.PosDef := posDef_mul_transpose_add_of_posDef T hΔ
  let m := WithLp.toLp 2 (posteriorMeanCoeffs T B y)
  let Spost := posteriorCovCoeffs T B σASq
  have hS : Spost.PosDef := posDef_posteriorCovCoeffs T hΔ hσ
  have hZpos : 0 < normalizedDataLikelihood M B y σASq :=
    normalizedDataLikelihood_pos hB.det_pos y hσ
  have hrew : (fun A : EuclideanSpace ℝ ι ↦
      (A i - posteriorMeanCoeffs T B y i) * (A j - posteriorMeanCoeffs T B y j) *
        (TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) A *
          TauCeti.Probability.multivariateGaussianPDFReal (T.toEuclideanLin A) (σASq • Δ)
            (WithLp.toLp 2 y))) =
      fun A ↦ normalizedDataLikelihood M B y σASq *
        (((A i - m i) * (A j - m j)) *
          TauCeti.Probability.multivariateGaussianPDFReal m Spost A) := by
    ext A; rw [prior_mul_likelihood_pdf_eq_marginal_mul_posterior T hΔ y hσ A]
    dsimp only [B, m, Spost]; ring
  have hcov := ProbabilityTheory.covariance_eval_multivariateGaussian (μ := m) hS.posSemidef i j
  rw [ProbabilityTheory.covariance, TauCeti.Probability.integral_eval_multivariateGaussian,
    TauCeti.Probability.integral_eval_multivariateGaussian] at hcov
  rw [hrew, integral_const_mul, integral_mul_multivariateGaussianPDFReal m hS, hcov, ← mul_assoc,
    inv_mul_cancel₀ hZpos.ne', one_mul]

end DensityFactorizationAndMoments

/-! ### 3. Data-Score Derivatives, MAP & Minimum-Norm Optimality, and Design Matrix -/

section DataScoreAndMAP

private lemma hasDerivAt_update_coord {M : ℕ} (y : Fin M → ℝ) (a c : Fin M) :
    HasDerivAt (fun t : ℝ ↦ Function.update y a t c) (if c = a then (1 : ℝ) else 0) (y a) := by
  by_cases hca : c = a
  · subst hca; simpa only [Function.update_self, ↓reduceIte] using hasDerivAt_id' (y c)
  · simpa only [Function.update_of_ne hca, hca, ↓reduceIte] using hasDerivAt_const (y a) (y c)

/-- First partial derivative of `-logMarginalLikelihood` with respect to observation `y a` equals
the data score `(σ_A^2)⁻¹ * (B⁻¹ *ᵥ y) a` for symmetric `B`. -/
theorem hasDerivAt_neg_logMarginalLikelihood_data {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.IsSymm) (y : Fin M → ℝ) {σA : ℝ} (hσA : σA ≠ 0) (a : Fin M) :
    HasDerivAt (fun t ↦ -logMarginalLikelihood M B (Function.update y a t) σA)
      ((σA ^ 2)⁻¹ * (B⁻¹ *ᵥ y) a) (y a) := by
  let u : ℝ → Fin M → ℝ := fun t ↦ Function.update y a t
  let e : Fin M → ℝ := fun c ↦ if c = a then 1 else 0
  have hu0 : u (y a) = y := Function.update_eq_self a y
  have hv : ∀ c : Fin M, HasDerivAt (fun t ↦ (B⁻¹ *ᵥ u t) c) ((B⁻¹ *ᵥ e) c) (y a) := fun c ↦ by
    have hsum := HasDerivAt.sum fun d (_ : d ∈ Finset.univ) ↦
      (hasDerivAt_update_coord y a d).const_mul (B⁻¹ c d)
    convert hsum using 1 <;> [ext t; skip] <;> simp [u, e, Matrix.mulVec, dotProduct]
  have hquad : HasDerivAt (fun t ↦ u t ⬝ᵥ (B⁻¹ *ᵥ u t))
      (e ⬝ᵥ (B⁻¹ *ᵥ u (y a)) + u (y a) ⬝ᵥ (B⁻¹ *ᵥ e)) (y a) := by
    have hsum := HasDerivAt.sum fun c (_ : c ∈ Finset.univ) ↦
      (hasDerivAt_update_coord y a c).mul (hv c)
    convert hsum using 1
    · ext t; simp [u, Finset.sum_apply, dotProduct]
    · simp [u, e, dotProduct, Finset.sum_add_distrib]
  have hquad_val : e ⬝ᵥ (B⁻¹ *ᵥ u (y a)) + u (y a) ⬝ᵥ (B⁻¹ *ᵥ e) = 2 * (B⁻¹ *ᵥ y) a := by
    have he1 : e ⬝ᵥ (B⁻¹ *ᵥ y) = (B⁻¹ *ᵥ y) a := by simp [e, dotProduct]
    have he2 : y ⬝ᵥ (B⁻¹ *ᵥ e) = (B⁻¹ *ᵥ y) a := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.inv.eq]; simp [e, dotProduct]
    rw [hu0, he1, he2]; ring
  have hfun : (fun t ↦ -logMarginalLikelihood M B (u t) σA) =
      fun t ↦ ((M : ℝ) * Real.log σA + (1 / 2 : ℝ) * Real.log B.det) +
        (2 * σA ^ 2)⁻¹ * (u t ⬝ᵥ (B⁻¹ *ᵥ u t)) := by
    ext t; rw [logMarginalLikelihood_def]; ring
  rw [hfun]
  refine ((hasDerivAt_const (y a) _).add
    ((hquad.congr_deriv hquad_val).const_mul (2 * σA ^ 2)⁻¹)).congr_deriv ?_
  have hσ2 : σA ^ 2 ≠ 0 := pow_ne_zero 2 hσA
  field_simp [hσ2]; ring

/-- Second partial derivative of `-logMarginalLikelihood` with respect to observations `y b` and
`y a` equals `(σ_A^2)⁻¹ * B⁻¹ a b`. -/
theorem hasDerivAt_data_score_second_partial {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) (σA : ℝ) (a b : Fin M) :
    HasDerivAt (fun t ↦ (σA ^ 2)⁻¹ * (B⁻¹ *ᵥ Function.update y b t) a)
      ((σA ^ 2)⁻¹ * B⁻¹ a b) (y b) := by
  have hcoord : HasDerivAt (fun t ↦ (B⁻¹ *ᵥ Function.update y b t) a) (B⁻¹ a b) (y b) := by
    have hsum := HasDerivAt.sum fun d (_ : d ∈ Finset.univ) ↦
      (hasDerivAt_update_coord y b d).const_mul (B⁻¹ a d)
    have hval : (∑ d : Fin M, B⁻¹ a d * if d = b then (1 : ℝ) else 0) = B⁻¹ a b := by simp
    exact (by convert hsum using 1; ext t; simp [Matrix.mulVec, dotProduct] :
      HasDerivAt _ _ _).congr_deriv hval
  exact hcoord.const_mul (σA ^ 2)⁻¹

/-- Global minimization of the noisy regularized least-squares objective
`A ⬝ᵥ A + (y - T *ᵥ A) ⬝ᵥ (Δ⁻¹ *ᵥ (y - T *ᵥ A))` at `posteriorMeanCoeffs T (T * Tᵀ + Δ) y`. -/
theorem posteriorMeanCoeffs_noisy_map_le {ι : Type*} [Fintype ι] {M : ℕ}
    (T : Matrix (Fin M) ι ℝ) {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef)
    (y : Fin M → ℝ) (A : ι → ℝ) :
    let B := T * Tᵀ + Δ
    let μ := posteriorMeanCoeffs T B y
    μ ⬝ᵥ μ + (y - T *ᵥ μ) ⬝ᵥ (Δ⁻¹ *ᵥ (y - T *ᵥ μ)) ≤
      A ⬝ᵥ A + (y - T *ᵥ A) ⬝ᵥ (Δ⁻¹ *ᵥ (y - T *ᵥ A)) := by
  classical
  intro B μ
  have hA := mahalanobis_prior_likelihood_completion_of_square T hΔ y A
  have hμ := mahalanobis_prior_likelihood_completion_of_square T hΔ y μ
  dsimp only at hA hμ
  have hμ_zero : (μ - posteriorMeanCoeffs T B y) ⬝ᵥ
      ((1 + Tᵀ * Δ⁻¹ * T) *ᵥ (μ - posteriorMeanCoeffs T B y)) = 0 := by simp [μ]
  have hnn : 0 ≤ (A - posteriorMeanCoeffs T B y) ⬝ᵥ
      ((1 + Tᵀ * Δ⁻¹ * T) *ᵥ (A - posteriorMeanCoeffs T B y)) :=
    (posDef_one_add_transpose_mul_inv_mul T hΔ).posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-- Strict global minimization of the noisy regularized least-squares objective whenever
`A ≠ posteriorMeanCoeffs T (T * Tᵀ + Δ) y`. -/
theorem posteriorMeanCoeffs_noisy_map_lt_of_ne {ι : Type*} [Fintype ι] {M : ℕ}
    (T : Matrix (Fin M) ι ℝ) {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef)
    (y : Fin M → ℝ) {A : ι → ℝ} (hA : A ≠ posteriorMeanCoeffs T (T * Tᵀ + Δ) y) :
    let B := T * Tᵀ + Δ
    let μ := posteriorMeanCoeffs T B y
    μ ⬝ᵥ μ + (y - T *ᵥ μ) ⬝ᵥ (Δ⁻¹ *ᵥ (y - T *ᵥ μ)) <
      A ⬝ᵥ A + (y - T *ᵥ A) ⬝ᵥ (Δ⁻¹ *ᵥ (y - T *ᵥ A)) := by
  classical
  intro B μ
  have hsqA := mahalanobis_prior_likelihood_completion_of_square T hΔ y A
  have hsqμ := mahalanobis_prior_likelihood_completion_of_square T hΔ y μ
  dsimp only at hsqA hsqμ
  have hμ_zero : (μ - posteriorMeanCoeffs T B y) ⬝ᵥ
      ((1 + Tᵀ * Δ⁻¹ * T) *ᵥ (μ - posteriorMeanCoeffs T B y)) = 0 := by simp [μ]
  have hpos : 0 < (A - posteriorMeanCoeffs T B y) ⬝ᵥ
      ((1 + Tᵀ * Δ⁻¹ * T) *ᵥ (A - posteriorMeanCoeffs T B y)) :=
    (posDef_one_add_transpose_mul_inv_mul T hΔ).dotProduct_mulVec_pos (sub_ne_zero.mpr hA)
  linarith

private lemma multivariateGaussianPDFReal_le_at_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m S x ≤
      TauCeti.Probability.multivariateGaussianPDFReal m S m := by
  have hnn : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    have h := inner_inv_smul_eq_div (σASq := 1) hS one_pos x m
    rw [one_smul, div_one] at h; rw [h]; exact hS.inv.posSemidef.dotProduct_mulVec_nonneg _
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  simp only [sub_self, map_zero, inner_zero_left, neg_zero, zero_div, Real.exp_zero, mul_one]
  exact mul_le_of_le_one_right
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _))
    (Real.exp_le_one_iff.mpr (by linarith))

private lemma multivariateGaussianPDFReal_lt_at_mean_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {x : EuclideanSpace ℝ ι}
    (hx : x ≠ m) :
    TauCeti.Probability.multivariateGaussianPDFReal m S x <
      TauCeti.Probability.multivariateGaussianPDFReal m S m := by
  have hne : x.ofLp - m.ofLp ≠ 0 := fun h ↦ hx (by ext i; exact sub_eq_zero.mp (congrFun h i))
  have hpos : 0 < ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    have h := inner_inv_smul_eq_div (σASq := 1) hS one_pos x m
    rw [one_smul, div_one] at h; rw [h]; exact hS.inv.dotProduct_mulVec_pos hne
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  simp only [sub_self, map_zero, inner_zero_left, neg_zero, zero_div, Real.exp_zero, mul_one]
  exact mul_lt_of_lt_one_right
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hS.det_pos _))
    (Real.exp_lt_one_iff.mpr (by linarith))

/-- Maximum a posteriori (MAP) optimality of `posteriorMeanCoeffs T (T * Tᵀ + Δ) y` for the joint
prior-times-likelihood Gaussian density when `Δ.PosDef` and `0 < σASq`. -/
theorem posteriorMeanCoeffs_noisy_joint_pdf_le {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (T : Matrix (Fin M) ι ℝ) {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef)
    (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq) (A : EuclideanSpace ℝ ι) :
    let μ := WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ + Δ) y)
    TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) A *
        TauCeti.Probability.multivariateGaussianPDFReal (T.toEuclideanLin A) (σASq • Δ)
          (WithLp.toLp 2 y) ≤
      TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) μ *
        TauCeti.Probability.multivariateGaussianPDFReal (T.toEuclideanLin μ) (σASq • Δ)
          (WithLp.toLp 2 y) := by
  intro μ
  have hB := posDef_mul_transpose_add_of_posDef T hΔ
  have hS := posDef_posteriorCovCoeffs T hΔ hσ
  rw [prior_mul_likelihood_pdf_eq_marginal_mul_posterior T hΔ y hσ A,
    prior_mul_likelihood_pdf_eq_marginal_mul_posterior T hΔ y hσ μ]
  exact mul_le_mul_of_nonneg_left (multivariateGaussianPDFReal_le_at_mean μ hS A)
    (normalizedDataLikelihood_pos hB.det_pos y hσ).le

/-- Strict MAP optimality of `posteriorMeanCoeffs T (T * Tᵀ + Δ) y` for the joint prior-times-
likelihood Gaussian density whenever `A ≠ WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ + Δ) y)`. -/
theorem posteriorMeanCoeffs_noisy_joint_pdf_lt_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (T : Matrix (Fin M) ι ℝ) {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef)
    (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq) {A : EuclideanSpace ℝ ι}
    (hA : A ≠ WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ + Δ) y)) :
    let μ := WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ + Δ) y)
    TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) A *
        TauCeti.Probability.multivariateGaussianPDFReal (T.toEuclideanLin A) (σASq • Δ)
          (WithLp.toLp 2 y) <
      TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) μ *
        TauCeti.Probability.multivariateGaussianPDFReal (T.toEuclideanLin μ) (σASq • Δ)
          (WithLp.toLp 2 y) := by
  intro μ
  have hB := posDef_mul_transpose_add_of_posDef T hΔ
  have hS := posDef_posteriorCovCoeffs T hΔ hσ
  rw [prior_mul_likelihood_pdf_eq_marginal_mul_posterior T hΔ y hσ A,
    prior_mul_likelihood_pdf_eq_marginal_mul_posterior T hΔ y hσ μ]
  exact mul_lt_mul_of_pos_left (multivariateGaussianPDFReal_lt_at_mean_of_ne μ hS hA)
    (normalizedDataLikelihood_pos hB.det_pos y hσ)

/-- Exact noiseless constraint satisfaction `T *ᵥ posteriorMeanCoeffs T (T * Tᵀ) y = y` when
`T * Tᵀ` is positive definite. -/
theorem mulVec_posteriorMeanCoeffs_noiseless {ι : Type*} [Fintype ι] {M : ℕ}
    (T : Matrix (Fin M) ι ℝ) (hB : (T * Tᵀ).PosDef) (y : Fin M → ℝ) :
    T *ᵥ posteriorMeanCoeffs T (T * Tᵀ) y = y := by
  rw [posteriorMeanCoeffs_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (T * Tᵀ) hB.det_pos.ne'.isUnit, Matrix.one_mulVec]

private lemma noiseless_pythagorean_decomp {ι : Type*} [Fintype ι] {M : ℕ}
    (T : Matrix (Fin M) ι ℝ) (hB : (T * Tᵀ).PosDef) {y : Fin M → ℝ} {A : ι → ℝ}
    (hTA : T *ᵥ A = y) :
    A ⬝ᵥ A = posteriorMeanCoeffs T (T * Tᵀ) y ⬝ᵥ posteriorMeanCoeffs T (T * Tᵀ) y +
      (A - posteriorMeanCoeffs T (T * Tᵀ) y) ⬝ᵥ (A - posteriorMeanCoeffs T (T * Tᵀ) y) := by
  let μ := posteriorMeanCoeffs T (T * Tᵀ) y
  have horth : μ ⬝ᵥ (A - μ) = 0 := by
    rw [posteriorMeanCoeffs_dotProduct, Matrix.mulVec_sub, hTA,
      mulVec_posteriorMeanCoeffs_noiseless T hB y, sub_self, dotProduct_zero]
  have horth2 : (A - μ) ⬝ᵥ μ = 0 := by rw [dotProduct_comm, horth]
  calc A ⬝ᵥ A
      = (μ + (A - μ)) ⬝ᵥ (μ + (A - μ)) := by simp [μ]
    _ = μ ⬝ᵥ μ + μ ⬝ᵥ (A - μ) + ((A - μ) ⬝ᵥ μ + (A - μ) ⬝ᵥ (A - μ)) := by
          rw [add_dotProduct, dotProduct_add, dotProduct_add]
    _ = μ ⬝ᵥ μ + (A - μ) ⬝ᵥ (A - μ) := by rw [horth, horth2]; ring

/-- Minimum-norm optimality in the noiseless (`Δ = 0`) regime: among all coefficient vectors `A`
satisfying `T *ᵥ A = y`, `posteriorMeanCoeffs T (T * Tᵀ) y` minimizes `A ⬝ᵥ A`. -/
theorem posteriorMeanCoeffs_noiseless_min_norm_le {ι : Type*} [Fintype ι] {M : ℕ}
    (T : Matrix (Fin M) ι ℝ) (hB : (T * Tᵀ).PosDef) {y : Fin M → ℝ} {A : ι → ℝ}
    (hTA : T *ᵥ A = y) :
    posteriorMeanCoeffs T (T * Tᵀ) y ⬝ᵥ posteriorMeanCoeffs T (T * Tᵀ) y ≤ A ⬝ᵥ A := by
  rw [noiseless_pythagorean_decomp T hB hTA]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)

/-- Equality in the noiseless minimum-norm bound holds if and only if
`A = posteriorMeanCoeffs T (T * Tᵀ) y`. -/
theorem posteriorMeanCoeffs_noiseless_min_norm_eq_iff {ι : Type*} [Fintype ι] {M : ℕ}
    (T : Matrix (Fin M) ι ℝ) (hB : (T * Tᵀ).PosDef) {y : Fin M → ℝ} {A : ι → ℝ}
    (hTA : T *ᵥ A = y) :
    A ⬝ᵥ A = posteriorMeanCoeffs T (T * Tᵀ) y ⬝ᵥ posteriorMeanCoeffs T (T * Tᵀ) y ↔
      A = posteriorMeanCoeffs T (T * Tᵀ) y := by
  rw [noiseless_pythagorean_decomp T hB hTA]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  exact sub_eq_zero.mp (_root_.dotProduct_self_eq_zero.mp (by linarith))

/-- Constrained prior-density maximization in the noiseless (`Δ = 0`) regime: among all
`A : EuclideanSpace ℝ ι` satisfying `T.toEuclideanLin A = WithLp.toLp 2 y`,
`WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ) y)` maximizes the Gaussian prior density. -/
theorem posteriorMeanCoeffs_noiseless_prior_pdf_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (T : Matrix (Fin M) ι ℝ) (hB : (T * Tᵀ).PosDef) {y : Fin M → ℝ}
    {σASq : ℝ} (hσ : 0 < σASq) {A : EuclideanSpace ℝ ι}
    (hTA : T.toEuclideanLin A = WithLp.toLp 2 y) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) A ≤
      TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ))
        (WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ) y)) := by
  have hTA_vec : T *ᵥ A.ofLp = y := by rw [← ofLp_toEuclideanLin, hTA]
  have hmin := posteriorMeanCoeffs_noiseless_min_norm_le T hB hTA_vec
  let μ := WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ) y)
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [inner_inv_smul_one_eq_div hσ A, inner_inv_smul_one_eq_div hσ μ]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_
  · have hdiv := div_le_div_of_nonneg_right hmin hσ.le
    change -((A.ofLp ⬝ᵥ A.ofLp) / σASq) / 2 ≤
      -((posteriorMeanCoeffs T (T * Tᵀ) y ⬝ᵥ posteriorMeanCoeffs T (T * Tᵀ) y) / σASq) / 2
    linarith
  · exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg ((Matrix.PosDef.one.smul hσ).det_pos.le) _)

/-- Unique constrained prior-density maximization in the noiseless (`Δ = 0`) regime. -/
theorem posteriorMeanCoeffs_noiseless_prior_pdf_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (T : Matrix (Fin M) ι ℝ) (hB : (T * Tᵀ).PosDef) {y : Fin M → ℝ}
    {σASq : ℝ} (hσ : 0 < σASq) {A : EuclideanSpace ℝ ι}
    (hTA : T.toEuclideanLin A = WithLp.toLp 2 y) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ)) A =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • (1 : Matrix ι ι ℝ))
        (WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ) y)) ↔
      A = WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ) y) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hTA_vec : T *ᵥ A.ofLp = y := by rw [← ofLp_toEuclideanLin, hTA]
  let μ := WithLp.toLp 2 (posteriorMeanCoeffs T (T * Tᵀ) y)
  have hc_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (σASq • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (Matrix.PosDef.one.smul hσ).det_pos _)
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def] at heq; dsimp only at heq
  rw [inner_inv_smul_one_eq_div hσ A, inner_inv_smul_one_eq_div hσ μ,
    mul_right_inj' hc_pos.ne', Real.exp_eq_exp] at heq
  have hdot_eq : A.ofLp ⬝ᵥ A.ofLp =
      posteriorMeanCoeffs T (T * Tᵀ) y ⬝ᵥ posteriorMeanCoeffs T (T * Tᵀ) y := by
    refine (div_left_inj₀ hσ.ne').mp ?_
    change -((A.ofLp ⬝ᵥ A.ofLp) / σASq) / 2 =
      -((posteriorMeanCoeffs T (T * Tᵀ) y ⬝ᵥ posteriorMeanCoeffs T (T * Tᵀ) y) / σASq) / 2 at heq
    linarith
  have hvec_eq := (posteriorMeanCoeffs_noiseless_min_norm_eq_iff T hB hTA_vec).mp hdot_eq
  ext i; exact congrFun hvec_eq i

/-- Finite-degree polynomial design matrix `T_{a, n} = 𝒯_n(θ_a)` over multi-indices of degree
`≤ Kmax`. -/
noncomputable def polyDesignMatrix {M : ℕ} (N Kmax : ℕ) (Λ : ℝ)
    (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin M) (polyMultiIndices N Kmax) ℝ :=
  Matrix.of fun a n ↦ mathcalT N Λ n.1 (θtrain a)

/-- Definitional unfolding of `polyDesignMatrix`. -/
lemma polyDesignMatrix_def {M : ℕ} (N Kmax : ℕ) (Λ : ℝ)
    (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) :
    polyDesignMatrix N Kmax Λ θtrain = Matrix.of fun a n ↦ mathcalT N Λ n.1 (θtrain a) := rfl

/-- Entrywise evaluation of `polyDesignMatrix`. -/
@[simp, grind =] lemma polyDesignMatrix_apply {M : ℕ} (N Kmax : ℕ) (Λ : ℝ)
    (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (a : Fin M) (n : polyMultiIndices N Kmax) :
    polyDesignMatrix N Kmax Λ θtrain a n = mathcalT N Λ n.1 (θtrain a) := rfl

/-- Gram matrix identity `T * Tᵀ = truncatedCovKernel` for `polyDesignMatrix`. -/
theorem polyDesignMatrix_mul_transpose {M : ℕ} (N Kmax : ℕ) (Λ : ℝ)
    (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) :
    polyDesignMatrix N Kmax Λ θtrain * (polyDesignMatrix N Kmax Λ θtrain)ᵀ =
      Matrix.of fun a b ↦ truncatedCovKernel N Kmax Λ (θtrain a) (θtrain b) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.of_apply, truncatedCovKernel_def]
  simp only [polyDesignMatrix_apply, Matrix.transpose_apply]
  exact Finset.sum_coe_sort (polyMultiIndices N Kmax)
    (fun n ↦ mathcalT N Λ n (θtrain a) * mathcalT N Λ n (θtrain b))

/-- Convergence of the finite-degree noisy Gram matrix `T_{Kmax} T_{Kmax}ᵀ + Δ` to
`covMatrixB θtrain Λ Δ` as `Kmax → ∞` for `Λ ≠ 0`. -/
theorem tendsto_polyDesignMatrix_gram_add {M : ℕ} (N : ℕ) {Λ : ℝ} (hΛ : Λ ≠ 0)
    (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Δ : Matrix (Fin M) (Fin M) ℝ) :
    Tendsto (fun Kmax ↦ polyDesignMatrix N Kmax Λ θtrain *
        (polyDesignMatrix N Kmax Λ θtrain)ᵀ + Δ)
      atTop (𝓝 (covMatrixB θtrain Λ Δ)) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  simp only [polyDesignMatrix_mul_transpose, Matrix.add_apply, Matrix.of_apply, covMatrixB_apply,
    covMatrixC0_apply]
  exact (tendsto_truncatedCovKernel N hΛ (θtrain a) (θtrain b)).add_const (Δ a b)

end DataScoreAndMAP

/-! ### 4. Large-`Λ` Limit of `Z` and Flat-Prior `Λ_max^n` Moment Scaling -/

section LargeLambdaScaling

/-- Rank-one all-ones correlation matrix `(onesMatrix M)_{ab} = 1`, representing the `Λ → ∞`
limit of `covMatrixC0`. -/
def onesMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `onesMatrix`. -/
lemma onesMatrix_def (M : ℕ) : onesMatrix M = Matrix.of fun _ _ ↦ 1 := rfl

/-- Entrywise evaluation of `onesMatrix`. -/
@[simp, grind =] lemma onesMatrix_apply (M : ℕ) (a b : Fin M) : onesMatrix M a b = 1 := rfl

/-- Symmetry of `onesMatrix`. -/
theorem isSymm_onesMatrix (M : ℕ) : (onesMatrix M).IsSymm := by
  ext a b; simp [onesMatrix_apply]

/-- Positive semidefiniteness of `onesMatrix`. -/
theorem posSemidef_onesMatrix (M : ℕ) : (onesMatrix M).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_onesMatrix M
  · simp only [star_trivial, dotProduct, Matrix.mulVec, onesMatrix_apply, one_mul]
    rw [← Finset.sum_mul, ← sq]; exact sq_nonneg _

/-- Positive definiteness of `onesMatrix M + Δ` whenever `Δ` is positive definite. -/
theorem posDef_onesMatrix_add_of_posDef {M : ℕ} {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) :
    (onesMatrix M + Δ).PosDef :=
  add_comm (onesMatrix M) Δ ▸ hΔ.add_posSemidef (posSemidef_onesMatrix M)

/-- Positive definiteness of `ProbabilityTheory.nuggetMatrix (onesMatrix M) (α ^ 2)` for any
nonzero nugget `α ≠ 0`. -/
theorem posDef_nuggetMatrix_onesMatrix (M : ℕ) {α : ℝ} (hα : α ≠ 0) :
    (ProbabilityTheory.nuggetMatrix (onesMatrix M) (α ^ 2)).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef (posSemidef_onesMatrix M)
    (sq_pos_of_ne_zero hα)

private lemma tendsto_matrix_inv_of_det_ne_zero {α : Type*} {l : Filter α} {M : ℕ}
    {F : α → Matrix (Fin M) (Fin M) ℝ} {B₀ : Matrix (Fin M) (Fin M) ℝ}
    (hF : Tendsto F l (𝓝 B₀)) (hdet : B₀.det ≠ 0) :
    Tendsto (fun x ↦ (F x)⁻¹) l (𝓝 B₀⁻¹) := by
  have hdetF := (continuous_id.matrix_det.tendsto B₀).comp hF
  have hadjF := (continuous_id.matrix_adjugate.tendsto B₀).comp hF
  have hrew : ∀ A : Matrix (Fin M) (Fin M) ℝ, A⁻¹ = A.det⁻¹ • A.adjugate := fun A ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  simp_rw [hrew]; exact (hdetF.inv₀ hdet).smul hadjF

/-- As `Λ → ∞`, `marginalLikelihood M (covMatrixB θ Λ Δ) y σASq` converges to the strictly
positive constant `marginalLikelihood M (onesMatrix M + Δ) y σASq` whenever
`(onesMatrix M + Δ).PosDef` and `0 < σASq`. -/
theorem tendsto_marginalLikelihood_atTop {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N))
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hPos : (onesMatrix M + Δ).PosDef)
    (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq) :
    Tendsto (fun Λ : ℝ ↦ marginalLikelihood M (covMatrixB θ Λ Δ) y σASq)
      atTop (𝓝 (marginalLikelihood M (onesMatrix M + Δ) y σASq)) ∧
      0 < marginalLikelihood M (onesMatrix M + Δ) y σASq := by
  let B_inf := onesMatrix M + Δ
  have hB_lim : Tendsto (fun Λ : ℝ ↦ covMatrixB θ Λ Δ) atTop (𝓝 B_inf) :=
    (covMatrixC0_tendsto_ones_atTop θ).add tendsto_const_nhds
  have hdet_lim := (continuous_id.matrix_det.tendsto B_inf).comp hB_lim
  have hrpow_lim := (Real.continuousAt_rpow_const B_inf.det (-(1 / 2 : ℝ))
    (Or.inl hPos.det_pos.ne')).tendsto.comp hdet_lim
  have hinv_lim := tendsto_matrix_inv_of_det_ne_zero hB_lim hPos.det_pos.ne'
  have hquad_cont : Continuous (fun A : Matrix (Fin M) (Fin M) ℝ ↦ y ⬝ᵥ (A *ᵥ y)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hquad_lim := (hquad_cont.tendsto B_inf⁻¹).comp hinv_lim
  have hexp_lim := (Real.continuous_exp.tendsto _).comp ((hquad_lim.neg).div_const (2 * σASq))
  refine ⟨?_, marginalLikelihood_pos hPos.det_pos y hσ⟩
  simp_rw [marginalLikelihood_def]
  exact (tendsto_const_nhds.mul hrpow_lim).mul hexp_lim

/-- As `Λ → ∞`, `normalizedDataLikelihood M (covMatrixB θ Λ Δ) y σASq` converges to the strictly
positive constant `normalizedDataLikelihood M (onesMatrix M + Δ) y σASq`. -/
theorem tendsto_normalizedDataLikelihood_atTop {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N))
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hPos : (onesMatrix M + Δ).PosDef)
    (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq) :
    Tendsto (fun Λ : ℝ ↦ normalizedDataLikelihood M (covMatrixB θ Λ Δ) y σASq)
      atTop (𝓝 (normalizedDataLikelihood M (onesMatrix M + Δ) y σASq)) ∧
      0 < normalizedDataLikelihood M (onesMatrix M + Δ) y σASq :=
  ⟨tendsto_const_nhds.mul (tendsto_marginalLikelihood_atTop θ hPos y hσ).1,
   normalizedDataLikelihood_pos hPos.det_pos y hσ⟩

private lemma posDef_covMatrixB_of_posDef_noise {N M : ℕ}
    (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) :
    (covMatrixB θ Λ Δ).PosDef := by
  rw [covMatrixB_def, add_comm]; exact hΔ.add_posSemidef (posSemidef_covMatrixC0 θ Λ)

/-- Uniform upper bound on `marginalLikelihood M (covMatrixB θ Λ Δ) y σASq` across all `Λ : ℝ`
when `Δ` is positive definite and `0 < σASq`. -/
theorem marginalLikelihood_covMatrixB_le {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef) (y : Fin M → ℝ)
    {σASq : ℝ} (hσ : 0 < σASq) :
    marginalLikelihood M (covMatrixB θ Λ Δ) y σASq ≤
      σASq ^ (-(M : ℝ) / 2) * Δ.det ^ (-(1 / 2 : ℝ)) := by
  let B := covMatrixB θ Λ Δ
  have hB : B.PosDef := posDef_covMatrixB_of_posDef_noise θ Λ hΔ
  have hdet_le : Δ.det ≤ B.det := by
    have hBeq : B = Δ + covMatrixC0 θ Λ := by dsimp only [B]; rw [covMatrixB_def, add_comm]
    rw [hBeq]; exact hΔ.posSemidef.det_le_det_add (posSemidef_covMatrixC0 θ Λ)
  have hrpow_le : B.det ^ (-(1 / 2 : ℝ)) ≤ Δ.det ^ (-(1 / 2 : ℝ)) := by
    rw [show (-(1 / 2 : ℝ)) = -((1 / 2 : ℝ)) by ring, Real.rpow_neg hB.det_pos.le,
      Real.rpow_neg hΔ.det_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hΔ.det_pos _)
      (Real.rpow_le_rpow hΔ.det_pos.le hdet_le (by norm_num))
  have hexp_le : Real.exp (-(y ⬝ᵥ (B⁻¹ *ᵥ y)) / (2 * σASq)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hq_nn : 0 ≤ y ⬝ᵥ (B⁻¹ *ᵥ y) := hB.inv.posSemidef.dotProduct_mulVec_nonneg y
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq_nn) (by positivity)
  rw [marginalLikelihood_def]
  have hpre_nn : 0 ≤ σASq ^ (-(M : ℝ) / 2) := Real.rpow_nonneg hσ.le _
  calc σASq ^ (-(M : ℝ) / 2) * B.det ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(y ⬝ᵥ (B⁻¹ *ᵥ y)) / (2 * σASq))
      ≤ σASq ^ (-(M : ℝ) / 2) * B.det ^ (-(1 / 2 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le
          (mul_nonneg hpre_nn (Real.rpow_nonneg hB.det_pos.le _))
    _ = σASq ^ (-(M : ℝ) / 2) * B.det ^ (-(1 / 2 : ℝ)) := mul_one _
    _ ≤ σASq ^ (-(M : ℝ) / 2) * Δ.det ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow_le hpre_nn

private lemma continuousOn_marginalLikelihood_Ioi {N M : ℕ}
    (θ : Fin M → EuclideanSpace ℝ (Fin N)) {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef)
    (y : Fin M → ℝ) (σASq : ℝ) :
    ContinuousOn (fun Λ : ℝ ↦ marginalLikelihood M (covMatrixB θ Λ Δ) y σASq) (Set.Ioi 0) := by
  have hB_cont : ContinuousOn (fun Λ : ℝ ↦ covMatrixB θ Λ Δ) (Set.Ioi 0) := by
    refine continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ ?_
    simp only [covMatrixB_apply, covMatrixC0_apply, gaussianKernel_def]
    refine (Real.continuous_exp.comp_continuousOn ?_).add continuousOn_const
    exact continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2))
      fun Λ hΛ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (Set.mem_Ioi.mp hΛ).ne')
  have hdet_pos : ∀ Λ : ℝ, 0 < (covMatrixB θ Λ Δ).det := fun Λ ↦
    (posDef_covMatrixB_of_posDef_noise θ Λ hΔ).det_pos
  have hdet_cont : ContinuousOn (fun Λ : ℝ ↦ (covMatrixB θ Λ Δ).det) (Set.Ioi 0) :=
    continuous_id.matrix_det.comp_continuousOn hB_cont
  have hrpow_Ioi : ContinuousOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) := fun x hx ↦
    (Real.continuousAt_rpow_const x _ (Or.inl (Set.mem_Ioi.mp hx).ne')).continuousWithinAt
  have hrpow_cont : ContinuousOn (fun Λ : ℝ ↦ (covMatrixB θ Λ Δ).det ^ (-(1 / 2 : ℝ)))
      (Set.Ioi 0) := hrpow_Ioi.comp hdet_cont fun Λ _ ↦ hdet_pos Λ
  have hadj_cont : ContinuousOn (fun Λ : ℝ ↦ (covMatrixB θ Λ Δ).adjugate) (Set.Ioi 0) :=
    continuous_id.matrix_adjugate.comp_continuousOn hB_cont
  have hinv_cont : ContinuousOn (fun Λ : ℝ ↦ (covMatrixB θ Λ Δ)⁻¹) (Set.Ioi 0) := by
    have hrew : (fun Λ : ℝ ↦ (covMatrixB θ Λ Δ)⁻¹) =
        fun Λ ↦ ((covMatrixB θ Λ Δ).det)⁻¹ • (covMatrixB θ Λ Δ).adjugate := by
      ext Λ a b; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [hrew]; exact (hdet_cont.inv₀ fun Λ _ ↦ (hdet_pos Λ).ne').smul hadj_cont
  have hquad_cont : Continuous (fun A : Matrix (Fin M) (Fin M) ℝ ↦ y ⬝ᵥ (A *ᵥ y)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hexp_cont : ContinuousOn
      (fun Λ : ℝ ↦ Real.exp (-(y ⬝ᵥ ((covMatrixB θ Λ Δ)⁻¹ *ᵥ y)) / (2 * σASq))) (Set.Ioi 0) :=
    Real.continuous_exp.comp_continuousOn
      (((hquad_cont.comp_continuousOn hinv_cont).neg).div_const (2 * σASq))
  simp_rw [marginalLikelihood_def]
  exact (continuousOn_const.mul hrpow_cont).mul hexp_cont

private lemma intervalIntegrable_pow_mul_of_bdd_Ioi {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) {C : ℝ} (hf_bdd : ∀ x > 0, |f x| ≤ C)
    (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ n * f x) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn]
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_le_of_lt ha hx.1
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ n * f x) (Set.Ioc a b) :=
    (continuousOn_pow n).mul (hf_cont.mono hsub)
  have : Fact (volume (Set.Ioc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
  refine (integrable_const (b ^ n * max C 0)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
  have hx_pos : 0 < x := hsub hx
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx_pos]
  exact mul_le_mul (pow_le_pow_left₀ hx_pos.le hx.2 n)
    ((hf_bdd x hx_pos).trans (le_max_left C 0)) (abs_nonneg _) (pow_nonneg (ha.trans hab) n)

/-- General asymptotic moment-scaling theorem: for any function `f` continuous and bounded on
`(0, ∞)` with `f(x) → L` as `x → ∞`, `(∫_0^R x^n f(x) dx) / R^{n+1} → L / (n + 1)` as `R → ∞`. -/
theorem tendsto_intervalIntegral_pow_mul_div_pow_atTop {f : ℝ → ℝ} {L : ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_bdd : ∃ C : ℝ, ∀ x > 0, |f x| ≤ C)
    (hf_lim : Tendsto f atTop (𝓝 L)) (n : ℕ) :
    Tendsto (fun R : ℝ ↦ (∫ x in (0 : ℝ)..R, x ^ n * f x) / R ^ (n + 1))
      atTop (𝓝 (L / ((n : ℝ) + 1))) := by
  rcases hf_bdd with ⟨C, hC⟩
  have hg_cont : ContinuousOn (fun x ↦ f x - L) (Set.Ioi 0) := hf_cont.sub continuousOn_const
  have hg_bdd : ∀ x > 0, |f x - L| ≤ C + |L| := fun x hx ↦
    (abs_sub _ _).trans (add_le_add (hC x hx) le_rfl)
  rw [Metric.tendsto_atTop]; intro ε hε
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let δ : ℝ := (ε / 2) * ((n : ℝ) + 1)
  have hδ : 0 < δ := mul_pos (half_pos hε) hn1_pos
  rcases (Metric.tendsto_atTop.mp hf_lim) δ hδ with ⟨B₀, hB₀⟩
  let B : ℝ := max B₀ 1
  have hB_ge_one : 1 ≤ B := le_max_right B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge_one
  let KB : ℝ := ‖∫ x in (0 : ℝ)..B, x ^ n * (f x - L)‖
  refine ⟨max B (2 * KB / ε + 1), fun R hR ↦ ?_⟩
  have hRB : B ≤ R := (le_max_left _ _).trans hR
  have hR_ge_one : 1 ≤ R := hB_ge_one.trans hRB
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  have hRn1_pos : 0 < R ^ (n + 1) := pow_pos hR_pos (n + 1)
  have hint_f := intervalIntegrable_pow_mul_of_bdd_Ioi hf_cont hC n le_rfl hR_pos.le
  have hint_L : IntervalIntegrable (fun x : ℝ ↦ x ^ n * L) volume 0 R :=
    ((continuous_pow n).mul continuous_const).intervalIntegrable 0 R
  have hint_0B := intervalIntegrable_pow_mul_of_bdd_Ioi hg_cont hg_bdd n le_rfl hB_pos.le
  have hint_BR := intervalIntegrable_pow_mul_of_bdd_Ioi hg_cont hg_bdd n hB_pos.le hRB
  have hL_int : (∫ x in (0 : ℝ)..R, x ^ n * L) / R ^ (n + 1) = L / ((n : ℝ) + 1) := by
    rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    field_simp [hRn1_pos.ne', hn1_pos.ne']
  have hdiff : (∫ x in (0 : ℝ)..R, x ^ n * f x) / R ^ (n + 1) - L / ((n : ℝ) + 1) =
      (∫ x in (0 : ℝ)..R, x ^ n * (f x - L)) / R ^ (n + 1) := by
    rw [← hL_int, ← sub_div, ← intervalIntegral.integral_sub hint_f hint_L]
    congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hRn1_pos, ← Real.norm_eq_abs,
    ← intervalIntegral.integral_add_adjacent_intervals hint_0B hint_BR]
  have htail : ‖∫ x in B..R, x ^ n * (f x - L)‖ ≤ (ε / 2) * R ^ (n + 1) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun x : ℝ ↦ x ^ n * (f x - L)) (g := fun x ↦ δ * x ^ n) hRB
      (.of_forall fun x hx ↦ by
        have hx_pos : 0 < x := lt_of_lt_of_le hB_pos hx.1.le
        have hxB₀ : B₀ ≤ x := (le_max_left B₀ 1).trans hx.1.le
        have hfx : |f x - L| ≤ δ := (Real.dist_eq (f x) L ▸ hB₀ x hxB₀).le
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx_pos]
        nlinarith [pow_nonneg hx_pos.le n])
      ((continuous_const.mul (continuous_pow n)).intervalIntegrable B R)
    have hint_g : ∫ x in B..R, δ * x ^ n =
        δ * ((R ^ (n + 1) - B ^ (n + 1)) / ((n : ℝ) + 1)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
    have hBn1_nn : 0 ≤ B ^ (n + 1) := pow_nonneg hB_pos.le (n + 1)
    calc ‖∫ x in B..R, x ^ n * (f x - L)‖
        ≤ δ * ((R ^ (n + 1) - B ^ (n + 1)) / ((n : ℝ) + 1)) := hle.trans_eq hint_g
      _ ≤ δ * (R ^ (n + 1) / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hn1_pos.le) hδ.le
      _ = (ε / 2) * R ^ (n + 1) := by dsimp [δ]; field_simp [hn1_pos.ne']
  have hhead : KB / R ^ (n + 1) < ε / 2 := by
    have hR_gt : 2 * KB / ε < R := by linarith [(le_max_right B (2 * KB / ε + 1)).trans hR]
    have hR_le_pow : R ≤ R ^ (n + 1) := le_self_pow₀ hR_ge_one (Nat.succ_ne_zero n)
    have h1 : 2 * KB < R * ε := (div_lt_iff₀ hε).mp hR_gt
    have h2 : ε * R ≤ ε * R ^ (n + 1) := mul_le_mul_of_nonneg_left hR_le_pow hε.le
    rw [div_lt_iff₀ hRn1_pos]; linarith
  calc ‖(∫ x in (0 : ℝ)..B, x ^ n * (f x - L)) + ∫ x in B..R, x ^ n * (f x - L)‖ / R ^ (n + 1)
      ≤ (KB + ‖∫ x in B..R, x ^ n * (f x - L)‖) / R ^ (n + 1) :=
        div_le_div_of_nonneg_right (norm_add_le _ _) hRn1_pos.le
    _ = KB / R ^ (n + 1) + ‖∫ x in B..R, x ^ n * (f x - L)‖ / R ^ (n + 1) := add_div _ _ _
    _ ≤ KB / R ^ (n + 1) + ((ε / 2) * R ^ (n + 1)) / R ^ (n + 1) :=
        add_le_add le_rfl (div_le_div_of_nonneg_right htail hRn1_pos.le)
    _ = KB / R ^ (n + 1) + ε / 2 := by rw [mul_div_cancel_right₀ _ hRn1_pos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Unnormalized flat-prior `n`-th moment scaling of `marginalLikelihood` on `[0, Λmax]`:
`(∫_0^{Λmax} Λ^n Z(σ_A^2, Λ) dΛ) / Λmax^{n+1} → Z_∞ / (n + 1)` as `Λmax → ∞` for `Δ.PosDef`
and `0 < σASq`. -/
theorem tendsto_flatPrior_unnormalized_moment_scaling {N M : ℕ}
    (θ : Fin M → EuclideanSpace ℝ (Fin N)) {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef)
    (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq) (n : ℕ) :
    Tendsto
      (fun Λmax : ℝ ↦
        (∫ Λ in (0 : ℝ)..Λmax, Λ ^ n * marginalLikelihood M (covMatrixB θ Λ Δ) y σASq) /
          Λmax ^ (n + 1))
      atTop (𝓝 (marginalLikelihood M (onesMatrix M + Δ) y σASq / ((n : ℝ) + 1))) := by
  refine tendsto_intervalIntegral_pow_mul_div_pow_atTop
    (continuousOn_marginalLikelihood_Ioi θ hΔ y σASq)
    ⟨σASq ^ (-(M : ℝ) / 2) * Δ.det ^ (-(1 / 2 : ℝ)), fun Λ _ ↦ ?_⟩
    (tendsto_marginalLikelihood_atTop θ (posDef_onesMatrix_add_of_posDef hΔ) y hσ).1 n
  have hB := posDef_covMatrixB_of_posDef_noise θ Λ hΔ
  rw [abs_of_pos (marginalLikelihood_pos hB.det_pos y hσ)]
  exact marginalLikelihood_covMatrixB_le θ Λ hΔ y hσ

/-- Normalized flat-prior `n`-th moment scaling of `marginalLikelihood` on `[0, Λmax]`: the
normalized `n`-th moment divided by `Λmax ^ n` converges to `(n + 1)⁻¹` as `Λmax → ∞`, proving
that every flat-prior moment of `Λ` scales asymptotically as `Λmax ^ n / (n + 1)`. -/
theorem tendsto_flatPrior_normalized_moment_scaling {N M : ℕ}
    (θ : Fin M → EuclideanSpace ℝ (Fin N)) {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.PosDef)
    (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq) (n : ℕ) :
    Tendsto
      (fun Λmax : ℝ ↦
        ((∫ Λ in (0 : ℝ)..Λmax, Λ ^ n * marginalLikelihood M (covMatrixB θ Λ Δ) y σASq) /
          (∫ Λ in (0 : ℝ)..Λmax, marginalLikelihood M (covMatrixB θ Λ Δ) y σASq)) / Λmax ^ n)
      atTop (𝓝 (((n : ℝ) + 1)⁻¹)) := by
  let L := marginalLikelihood M (onesMatrix M + Δ) y σASq
  have hL_pos : 0 < L :=
    (tendsto_marginalLikelihood_atTop θ (posDef_onesMatrix_add_of_posDef hΔ) y hσ).2
  have hnum := tendsto_flatPrior_unnormalized_moment_scaling θ hΔ y hσ n
  have hden : Tendsto
      (fun Λmax : ℝ ↦ (∫ Λ in (0 : ℝ)..Λmax, marginalLikelihood M (covMatrixB θ Λ Δ) y σASq) /
        Λmax) atTop (𝓝 L) := by
    simpa [pow_zero, one_mul, pow_one, zero_add, div_one] using
      tendsto_flatPrior_unnormalized_moment_scaling θ hΔ y hσ 0
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlim_eq : (L / ((n : ℝ) + 1)) / L = ((n : ℝ) + 1)⁻¹ := by
    field_simp [hL_pos.ne', hn1_pos.ne']
  refine (hlim_eq ▸ hnum.div hden hL_pos.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λmax hΛmax
  dsimp only [Pi.div_apply]
  rw [pow_succ]; field_simp [hΛmax.ne', (pow_pos hΛmax n).ne']

end LargeLambdaScaling

/-! ### 5. Hyperparameter Uncertainty Propagation and Delta-Method Reduction -/

section HyperparameterUncertainty

private lemma integrable_id_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsq : Integrable (fun y : ℝ ↦ y ^ 2) μ) : Integrable (fun y : ℝ ↦ y) μ := by
  refine (hsq.add (integrable_const 1)).mono' measurable_id.aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  nlinarith [sq_abs y, sq_nonneg (|y| - 1)]

/-- Pointwise conditional second-moment decomposition around any reference point `Ybar0`:
`E[(Y - Ybar0)^2 | h] = Var(Y | h) + (E[Y | h] - Ybar0)^2`. -/
theorem cond_second_moment_around_ref_eq {H : Type*} {κ : H → Measure ℝ}
    [∀ h, IsProbabilityMeasure (κ h)] (h : H) (Ybar0 : ℝ)
    (hsq : Integrable (fun y : ℝ ↦ y ^ 2) (κ h)) :
    ∫ y, (y - Ybar0) ^ 2 ∂(κ h) =
      (∫ y, (y - ∫ z, z ∂(κ h)) ^ 2 ∂(κ h)) + ((∫ z, z ∂(κ h)) - Ybar0) ^ 2 := by
  let Ybar : ℝ := ∫ z, z ∂(κ h)
  have hid : Integrable (fun y : ℝ ↦ y) (κ h) := integrable_id_of_integrable_sq hsq
  have hsub_int : Integrable (fun y : ℝ ↦ y - Ybar) (κ h) := hid.sub (integrable_const Ybar)
  have hvar_int : Integrable (fun y : ℝ ↦ (y - Ybar) ^ 2) (κ h) := by
    have heq : (fun y : ℝ ↦ (y - Ybar) ^ 2) = fun y ↦ y ^ 2 - 2 * Ybar * y + Ybar ^ 2 := by
      ext y; ring
    rw [heq]; exact (hsq.sub (hid.const_mul (2 * Ybar))).add (integrable_const (Ybar ^ 2))
  have hcross_int : Integrable (fun y : ℝ ↦ 2 * (Ybar - Ybar0) * (y - Ybar)) (κ h) :=
    hsub_int.const_mul (2 * (Ybar - Ybar0))
  have h12_int : Integrable (fun y : ℝ ↦ (y - Ybar) ^ 2 + 2 * (Ybar - Ybar0) * (y - Ybar))
      (κ h) := hvar_int.add hcross_int
  have hexpand : (fun y : ℝ ↦ (y - Ybar0) ^ 2) =
      fun y ↦ ((y - Ybar) ^ 2 + 2 * (Ybar - Ybar0) * (y - Ybar)) + (Ybar - Ybar0) ^ 2 := by
    ext y; ring
  have hmean_zero : ∫ y, (y - Ybar) ∂(κ h) = 0 := by
    rw [integral_sub hid (integrable_const Ybar), integral_const, probReal_univ, one_smul]
    exact sub_self Ybar
  rw [hexpand, integral_add h12_int (integrable_const _), integral_add hvar_int hcross_int,
    integral_const_mul, hmean_zero, mul_zero, add_zero, integral_const, probReal_univ, one_smul]

/-- Hyperparameter-averaged second-moment decomposition around `Ybar0`:
`∫ E[(Y - Ybar0)^2 | h] dP(h) = ∫ Var(Y | h) dP(h) + ∫ (E[Y | h] - Ybar0)^2 dP(h)`. -/
theorem integral_cond_second_moment_around_ref_eq {H : Type*} [MeasurableSpace H]
    {P : Measure H} {κ : H → Measure ℝ} [∀ h, IsProbabilityMeasure (κ h)] (Ybar0 : ℝ)
    (hsq : ∀ h, Integrable (fun y : ℝ ↦ y ^ 2) (κ h))
    (hvar : Integrable (fun h ↦ ∫ y, (y - ∫ z, z ∂(κ h)) ^ 2 ∂(κ h)) P)
    (hmean : Integrable (fun h ↦ ((∫ z, z ∂(κ h)) - Ybar0) ^ 2) P) :
    ∫ h, (∫ y, (y - Ybar0) ^ 2 ∂(κ h)) ∂P =
      (∫ h, (∫ y, (y - ∫ z, z ∂(κ h)) ^ 2 ∂(κ h)) ∂P) +
        ∫ h, ((∫ z, z ∂(κ h)) - Ybar0) ^ 2 ∂P := by
  have hpt : (fun h ↦ ∫ y, (y - Ybar0) ^ 2 ∂(κ h)) =
      fun h ↦ (∫ y, (y - ∫ z, z ∂(κ h)) ^ 2 ∂(κ h)) + ((∫ z, z ∂(κ h)) - Ybar0) ^ 2 :=
    funext fun h ↦ cond_second_moment_around_ref_eq h Ybar0 (hsq h)
  rw [hpt, integral_add hvar hmean]

/-- Second-moment / covariance matrix `W_{ij} = ∫ (h_i - h_{0i}) (h_j - h_{0j}) dP(h)` of
hyperparameter fluctuations around a reference point `h0`. -/
noncomputable def hyperparamMomentMatrix {d : ℕ} (P : Measure (Fin d → ℝ)) (h0 : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ h, (h i - h0 i) * (h j - h0 j) ∂P

/-- Definitional unfolding of `hyperparamMomentMatrix`. -/
lemma hyperparamMomentMatrix_def {d : ℕ} (P : Measure (Fin d → ℝ)) (h0 : Fin d → ℝ) :
    hyperparamMomentMatrix P h0 = Matrix.of fun i j ↦ ∫ h, (h i - h0 i) * (h j - h0 j) ∂P := rfl

/-- Entrywise evaluation of `hyperparamMomentMatrix`. -/
@[simp, grind =] lemma hyperparamMomentMatrix_apply {d : ℕ} (P : Measure (Fin d → ℝ))
    (h0 : Fin d → ℝ) (i j : Fin d) :
    hyperparamMomentMatrix P h0 i j = ∫ h, (h i - h0 i) * (h j - h0 j) ∂P := rfl

/-- Symmetry of `hyperparamMomentMatrix`. -/
theorem isSymm_hyperparamMomentMatrix {d : ℕ} (P : Measure (Fin d → ℝ)) (h0 : Fin d → ℝ) :
    (hyperparamMomentMatrix P h0).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, hyperparamMomentMatrix_apply]
  exact integral_congr_ae (.of_forall fun h ↦ mul_comm _ _)

/-- Linearized delta-method variance propagation: integrating the first-order Taylor expansion of
`Ybar(h)` around `h0` with constant base variance `var0` yields
`var0 + ∑_{i, j} g_i g_j W_{ij}`. -/
theorem delta_method_linearized_variance {d : ℕ} {P : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure P] (h0 g : Fin d → ℝ) (var0 Ybar0 : ℝ)
    (hint : ∀ i j : Fin d, Integrable (fun h : Fin d → ℝ ↦ (h i - h0 i) * (h j - h0 j)) P) :
    let W : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ ∫ h, (h i - h0 i) * (h j - h0 j) ∂P
    ∫ h : Fin d → ℝ, (var0 + ((Ybar0 + ∑ i : Fin d, g i * (h i - h0 i)) - Ybar0) ^ 2) ∂P =
      var0 + ∑ i : Fin d, ∑ j : Fin d, g i * g j * W i j := by
  intro W
  have hrew : (fun h : Fin d → ℝ ↦
      var0 + ((Ybar0 + ∑ i : Fin d, g i * (h i - h0 i)) - Ybar0) ^ 2) =
      fun h ↦ var0 + ∑ i : Fin d, ∑ j : Fin d, (g i * g j) * ((h i - h0 i) * (h j - h0 j)) := by
    ext h; rw [add_sub_cancel_left, sq, Finset.sum_mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_int : Integrable
      (fun h : Fin d → ℝ ↦ ∑ i : Fin d, ∑ j : Fin d,
        (g i * g j) * ((h i - h0 i) * (h j - h0 j))) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (g i * g j)
  rw [hrew, integral_add (integrable_const var0) hsum_int, integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (g i * g j)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (g i * g j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]; dsimp only [W]; rw [Matrix.of_apply]

/-- Full `2 × 2` hyperparameter-propagated emulator variance including `(σ_A, Λ)` covariance
terms `W 0 0`, `W 0 1`, and `W 1 1`. -/
noncomputable def totalEmulatorVarFull {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) (B B' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (σA : ℝ)
    (W : Matrix (Fin 2) (Fin 2) ℝ) (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  emulatorCoeffVar θtrain Λ B (σA ^ 2) θ +
    W 0 0 * (deriv (fun _ : ℝ ↦ emulatorMean θtrain Λ B y θ) σA) ^ 2 +
    2 * W 0 1 * (deriv (fun _ : ℝ ↦ emulatorMean θtrain Λ B y θ) σA) *
      dEmulatorMeanDLambda θtrain Λ B B' y θ +
    W 1 1 * (dEmulatorMeanDLambda θtrain Λ B B' y θ) ^ 2

/-- Definitional unfolding of `totalEmulatorVarFull`. -/
lemma totalEmulatorVarFull_def {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) (B B' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (σA : ℝ)
    (W : Matrix (Fin 2) (Fin 2) ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    totalEmulatorVarFull θtrain Λ B B' y σA W θ =
      emulatorCoeffVar θtrain Λ B (σA ^ 2) θ +
        W 0 0 * (deriv (fun _ : ℝ ↦ emulatorMean θtrain Λ B y θ) σA) ^ 2 +
        2 * W 0 1 * (deriv (fun _ : ℝ ↦ emulatorMean θtrain Λ B y θ) σA) *
          dEmulatorMeanDLambda θtrain Λ B B' y θ +
        W 1 1 * (dEmulatorMeanDLambda θtrain Λ B B' y θ) ^ 2 := rfl

/-- Equivalence between `totalEmulatorVarFull` and the `2 × 2` symmetric delta-method quadratic
form `emulatorCoeffVar + ∑_{i, j : Fin 2} g_i g_j W_{ij}`. -/
theorem totalEmulatorVarFull_eq_sum_quadForm {N M : ℕ}
    (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (B B' : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) (σA : ℝ) {W : Matrix (Fin 2) (Fin 2) ℝ} (hW : W.IsSymm)
    (θ : EuclideanSpace ℝ (Fin N)) :
    let g : Fin 2 → ℝ := ![deriv (fun _ : ℝ ↦ emulatorMean θtrain Λ B y θ) σA,
      dEmulatorMeanDLambda θtrain Λ B B' y θ]
    totalEmulatorVarFull θtrain Λ B B' y σA W θ =
      emulatorCoeffVar θtrain Λ B (σA ^ 2) θ +
        ∑ i : Fin 2, ∑ j : Fin 2, g i * g j * W i j := by
  intro g
  have h10 : W 1 0 = W 0 1 := by simpa using congrFun (congrFun hW.eq 0) 1
  rw [totalEmulatorVarFull_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h10]
  simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Because `emulatorMean` is independent of `σ_A` (`∂_{σ_A} Y(θ) = 0`), the full `2 × 2`
hyperparameter-propagated variance `totalEmulatorVarFull` reduces identically to
`totalEmulatorVar θtrain Λ B B' y (σA ^ 2) (W 1 1) θ`. -/
theorem totalEmulatorVarFull_eq_totalEmulatorVar {N M : ℕ}
    (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (B B' : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) (σA : ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) :
    totalEmulatorVarFull θtrain Λ B B' y σA W θ =
      totalEmulatorVar θtrain Λ B B' y (σA ^ 2) (W 1 1) θ := by
  rw [totalEmulatorVarFull_def, (hasDerivAt_emulatorMean_sigmaA θtrain Λ B y θ σA).deriv,
    totalEmulatorVar_def]
  ring

end HyperparameterUncertainty

end Papers.arxiv_2610_29685
