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

public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import Papers.arxiv_2605_21717.Defs
public import Papers.arxiv_2605_21717.InformationBounds

import PaperLib.Probability.LogSobolev.SubspaceGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Linear-Gaussian Inverse Problem, Closed-Form Posteriors, and Witnesses

Formalizes the linear-Gaussian model theory and counterexample witnesses of Arne Bouillon and
Oliver R. A. Dunbar, *Likelihood-informed dimension reduction across tempered Bayesian posteriors*
(`arXiv:2605.21717v1`) under standard Lean axioms:

1. **Full linear-Gaussian posterior** (`sec:results`): closed-form precision, covariance
   `linearGaussianFullCov`, mean `linearGaussianFullMean`, and exact posterior law
   `bayesianPosterior_linearGaussian`.
2. **Accumulated vs. midpoint diagnostic non-equivalence** (`sec:tempered:acc`): explicit 1D
   linear-Gaussian proof that `accumulatedInputDiagnostic ... 0 1 ≠ alphaInputDiagnostic ... (1/2)`.
3. **Conditional prior split `X_⊥ | X_r`** (`sec:results`): Schur-complement covariance
   `linearGaussianCondCov`, regression operator `linearGaussianCondMeanMat`, positive definiteness,
   and regular conditional distribution `condDistrib_linearGaussian_split`.
4. **Reduced marginal likelihood & reduced posterior** (`sec:results`): exact Gaussian convolution
   yielding `reducedMarginalLikelihood_linearGaussian` and `reducedPosterior_linearGaussian`.
5. **Bures–Wasserstein closed form & unsquared-`W_2` erratum** (`sec:results`): squared
   Bures–Wasserstein identity `wasserstein_linearGaussian_sq_eq` and an explicit nontrivial
   linear-Gaussian counterexample `wasserstein_linearGaussian_unsquared_erratum` to the unsquared
   left-hand side.
6. **Joint non-vacuity witness** (`ass:prior`, `ass:joint`): explicit correlated `Fin 2`
   linear-Gaussian inverse problem satisfying both `JointSubspaceLSI` and `PriorSubspaceLSI`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace

namespace Papers.arxiv_2605_21717

/-! ### Private matrix and Gaussian conjugate-update helpers -/

section PrivateHelpers

private lemma isSymm_of_posSemidef {α : Type*} {M : Matrix α α ℝ} (hM : M.PosSemidef) :
    M.IsSymm := by
  simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq

private lemma posSemidef_inv_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.PosSemidef) : M⁻¹.PosSemidef := by
  by_cases hdet : M.det = 0
  · rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]
    exact Matrix.PosSemidef.zero
  · have hpos : M.PosDef := hM.posDef_iff_det_ne_zero.mpr hdet
    exact hpos.inv.posSemidef

private lemma inner_toEuclideanLin_mul_adj {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix β α ℝ)
    (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) :
    ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, Mᵀ.toEuclideanLin v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change v.ofLp ⬝ᵥ (M *ᵥ u.ofLp) = (Mᵀ *ᵥ v.ofLp) ⬝ᵥ u.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma inner_toEuclideanLin_symm {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsSymm) (u v : EuclideanSpace ℝ α) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin u⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_mul_adj, hM.eq]

private lemma quad_complete_square {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef)
    {P : Matrix κ κ ℝ} (hP : P.PosSemidef) (A : Matrix κ ι ℝ) (y : EuclideanSpace ℝ κ) :
    let Q : Matrix ι ι ℝ := Γ₀⁻¹ + Aᵀ * P * A
    let S : Matrix ι ι ℝ := Q⁻¹
    let μ : EuclideanSpace ℝ ι := (S * Aᵀ * P).toEuclideanLin y
    ∀ x : EuclideanSpace ℝ ι,
      ⟪x, Γ₀⁻¹.toEuclideanLin x⟫_ℝ +
          ⟪y - A.toEuclideanLin x, P.toEuclideanLin (y - A.toEuclideanLin x)⟫_ℝ =
        ⟪x - μ, Q.toEuclideanLin (x - μ)⟫_ℝ +
          (⟪y, P.toEuclideanLin y⟫_ℝ - ⟪μ, Q.toEuclideanLin μ⟫_ℝ) := by
  intro Q S μ x
  have hP_symm : P.IsSymm := isSymm_of_posSemidef hP
  have hQ_pos : Q.PosDef := by
    have hAPA : (Aᵀ * P * A).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        hP.conjTranspose_mul_mul_same A
    exact hΓ₀.inv.add_posSemidef hAPA
  have hQ_symm : Q.IsSymm := isSymm_of_posSemidef hQ_pos.posSemidef
  have hQS : Q * S = 1 :=
    Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_pos.det_pos.ne')
  have hQμ : Q.toEuclideanLin μ = (Aᵀ * P).toEuclideanLin y := by
    change Q.toEuclideanLin ((S * Aᵀ * P).toEuclideanLin y) = (Aᵀ * P).toEuclideanLin y
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same (p := 2)]
    have hmul : Q * (S * Aᵀ * P) = Aᵀ * P := by
      calc Q * (S * Aᵀ * P) = (Q * S) * (Aᵀ * P) := by simp [Matrix.mul_assoc]
        _ = (1 : Matrix ι ι ℝ) * (Aᵀ * P) := by rw [hQS]
        _ = Aᵀ * P := Matrix.one_mul (Aᵀ * P)
    rw [hmul]
  have h1 : ⟪y - A.toEuclideanLin x, P.toEuclideanLin (y - A.toEuclideanLin x)⟫_ℝ =
      ⟪y, P.toEuclideanLin y⟫_ℝ - 2 * ⟪x, (Aᵀ * P).toEuclideanLin y⟫_ℝ +
        ⟪x, (Aᵀ * P * A).toEuclideanLin x⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    have hcross1 : ⟪y, P.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ =
        ⟪x, (Aᵀ * P).toEuclideanLin y⟫_ℝ := by
      rw [inner_toEuclideanLin_symm hP_symm, inner_toEuclideanLin_mul_adj,
        ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same (p := 2)]
    have hcross2 : ⟪A.toEuclideanLin x, P.toEuclideanLin y⟫_ℝ =
        ⟪x, (Aᵀ * P).toEuclideanLin y⟫_ℝ := by
      rw [inner_toEuclideanLin_mul_adj, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same (p := 2)]
    have hquad : ⟪A.toEuclideanLin x, P.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ =
        ⟪x, (Aᵀ * P * A).toEuclideanLin x⟫_ℝ := by
      rw [inner_toEuclideanLin_mul_adj, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same (p := 2), ← Matrix.toLpLin_mul_same (p := 2),
        Matrix.mul_assoc]
    rw [hcross1, hcross2, hquad]
    ring
  have h2 : ⟪x - μ, Q.toEuclideanLin (x - μ)⟫_ℝ =
      ⟪x, Q.toEuclideanLin x⟫_ℝ - 2 * ⟪x, Q.toEuclideanLin μ⟫_ℝ + ⟪μ, Q.toEuclideanLin μ⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_toEuclideanLin_symm hQ_symm μ x]
    ring
  have hQ_add : ⟪x, Q.toEuclideanLin x⟫_ℝ =
      ⟪x, Γ₀⁻¹.toEuclideanLin x⟫_ℝ + ⟪x, (Aᵀ * P * A).toEuclideanLin x⟫_ℝ := by
    change ⟪x, (Γ₀⁻¹ + Aᵀ * P * A).toEuclideanLin x⟫_ℝ = _
    rw [map_add, LinearMap.add_apply, inner_add_right]
  rw [h1, h2, hQμ, hQ_add]
  ring

private lemma gibbsPosterior_quad_gaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef)
    {P : Matrix κ κ ℝ} (hP : P.PosSemidef) (A : Matrix κ ι ℝ) (y : EuclideanSpace ℝ κ) :
    let Q : Matrix ι ι ℝ := Γ₀⁻¹ + Aᵀ * P * A
    let S : Matrix ι ι ℝ := Q⁻¹
    let μ : EuclideanSpace ℝ ι := (S * Aᵀ * P).toEuclideanLin y
    let Φ : EuclideanSpace ℝ ι → ℝ := fun x ↦
      ⟪y - A.toEuclideanLin x, P.toEuclideanLin (y - A.toEuclideanLin x)⟫_ℝ / 2
    gibbsPosterior (multivariateGaussian (0 : EuclideanSpace ℝ ι) Γ₀) Φ =
      multivariateGaussian μ S := by
  intro Q S μ Φ
  let π₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian (0 : EuclideanSpace ℝ ι) Γ₀
  have hQ_pos : Q.PosDef := by
    have hAPA : (Aᵀ * P * A).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        hP.conjTranspose_mul_mul_same A
    exact hΓ₀.inv.add_posSemidef hAPA
  have hS_pos : S.PosDef := hQ_pos.inv
  have hS_inv : S⁻¹ = Q := Matrix.nonsing_inv_nonsing_inv Q
    (isUnit_iff_ne_zero.mpr hQ_pos.det_pos.ne')
  have hΦ_meas : Measurable Φ := by
    have hlin : Continuous fun x : EuclideanSpace ℝ ι ↦ y - A.toEuclideanLin x :=
      continuous_const.sub A.toEuclideanLin.toContinuousLinearMap.continuous
    have hPlin : Continuous fun x : EuclideanSpace ℝ ι ↦
        P.toEuclideanLin (y - A.toEuclideanLin x) :=
      P.toEuclideanLin.toContinuousLinearMap.continuous.comp hlin
    exact ((hlin.inner hPlin).div_const 2).measurable
  have hΦ_nn : ∀ x, 0 ≤ Φ x := fun x ↦ by
    apply div_nonneg _ (by norm_num)
    have hq : ⟪y - A.toEuclideanLin x, P.toEuclideanLin (y - A.toEuclideanLin x)⟫_ℝ =
        star (y - A.toEuclideanLin x).ofLp ⬝ᵥ (P *ᵥ (y - A.toEuclideanLin x).ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    rw [hq]
    exact hP.dotProduct_mulVec_nonneg _
  have hL_int : Integrable (fun x ↦ Real.exp (-Φ x)) π₀ := by
    refine (integrable_const (1 : ℝ)).mono' hΦ_meas.neg.exp.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact hΦ_nn x
  have : IsProbabilityMeasure (gibbsPosterior π₀ Φ) := isProbabilityMeasure_gibbsPosterior hL_int
  have hZ_pos : 0 < gibbsPartition π₀ Φ := gibbsPartition_pos hL_int
  let c₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Γ₀.det ^ (-(1 : ℝ) / 2)
  let c₁ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hdet0 : 0 < Γ₀.det := hΓ₀.det_pos
  have hdet1 : 0 < S.det := hS_pos.det_pos
  have hc₁_pos : 0 < c₁ := by positivity
  let cQuad : ℝ := (⟪y, P.toEuclideanLin y⟫_ℝ - ⟪μ, Q.toEuclideanLin μ⟫_ℝ) / 2
  let α : ℝ := (gibbsPartition π₀ Φ)⁻¹ * c₀ * Real.exp (-cQuad) / c₁
  have hα_nn : 0 ≤ α := by positivity
  have hdens_eq : ∀ x : EuclideanSpace ℝ ι,
      multivariateGaussianPDF (0 : EuclideanSpace ℝ ι) Γ₀ x *
          ENNReal.ofReal (gibbsDensity π₀ Φ x) =
        ENNReal.ofReal α * multivariateGaussianPDF μ S x := fun x ↦ by
    have hp_nn : 0 ≤ multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) Γ₀ x :=
      multivariateGaussianPDFReal_nonneg _ _ _
    have hg_nn : 0 ≤ gibbsDensity π₀ Φ x := by
      rw [gibbsDensity_apply]
      exact mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_nonneg _)
    rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def]
    dsimp only
    rw [← ENNReal.ofReal_mul hp_nn, ← ENNReal.ofReal_mul hα_nn]
    congr 1
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def, gibbsDensity_apply]
    dsimp only
    rw [sub_zero, hS_inv]
    have hexp : Real.exp (-⟪x, Γ₀⁻¹.toEuclideanLin x⟫_ℝ / 2) * Real.exp (-Φ x) =
        Real.exp (-cQuad) * Real.exp (-⟪x - μ, Q.toEuclideanLin (x - μ)⟫_ℝ / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hsq := quad_complete_square hΓ₀ hP A y x
      dsimp only [Q, S, μ, Φ, cQuad] at hsq ⊢
      linarith
    calc c₀ * Real.exp (-⟪x, Γ₀⁻¹.toEuclideanLin x⟫_ℝ / 2) *
          ((gibbsPartition π₀ Φ)⁻¹ * Real.exp (-Φ x))
        = (gibbsPartition π₀ Φ)⁻¹ * c₀ *
            (Real.exp (-⟪x, Γ₀⁻¹.toEuclideanLin x⟫_ℝ / 2) * Real.exp (-Φ x)) := by ring
      _ = (gibbsPartition π₀ Φ)⁻¹ * c₀ *
            (Real.exp (-cQuad) * Real.exp (-⟪x - μ, Q.toEuclideanLin (x - μ)⟫_ℝ / 2)) := by
          rw [hexp]
      _ = α * (c₁ * Real.exp (-⟪x - μ, Q.toEuclideanLin (x - μ)⟫_ℝ / 2)) := by
          dsimp only [α]; field_simp [hc₁_pos.ne']
  have hmeas_eq : gibbsPosterior π₀ Φ = ENNReal.ofReal α • multivariateGaussian μ S := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    simp_rw [← gibbsDensity_def]
    calc π₀.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity π₀ Φ x))
        = (volume.withDensity (multivariateGaussianPDF 0 Γ₀)).withDensity
            (fun x ↦ ENNReal.ofReal (gibbsDensity π₀ Φ x)) :=
          congrArg (·.withDensity fun x ↦ ENNReal.ofReal (gibbsDensity π₀ Φ x))
            (multivariateGaussian_eq_withDensity hΓ₀ 0)
      _ = volume.withDensity (fun x ↦
            multivariateGaussianPDF 0 Γ₀ x * ENNReal.ofReal (gibbsDensity π₀ Φ x)) :=
          (withDensity_mul _ (measurable_multivariateGaussianPDF _ _)
            (measurable_gibbsDensity π₀ hΦ_meas).ennreal_ofReal).symm
      _ = volume.withDensity (fun x ↦ ENNReal.ofReal α * multivariateGaussianPDF μ S x) :=
          withDensity_congr_ae (ae_of_all _ hdens_eq)
      _ = ENNReal.ofReal α • multivariateGaussian μ S := by
          rw [multivariateGaussian_eq_withDensity hS_pos μ]
          ext s hs
          rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
            lintegral_const_mul _ (measurable_multivariateGaussianPDF μ S)]
  have huniv : ENNReal.ofReal α = 1 := by
    have h1 := congrArg (fun ν : Measure (EuclideanSpace ℝ ι) ↦ ν univ) hmeas_eq
    simpa only [measure_univ, smul_apply, smul_eq_mul, mul_one] using h1.symm
  rw [hmeas_eq, huniv, one_smul]

end PrivateHelpers

/-! ### 1. Linear-Gaussian closed-form full posterior -/

section FullPosterior

/-- Closed-form full posterior covariance $\Sigma = (\Gamma_0^{-1} + A^\top \Gamma^{-1} A)^{-1}$
for the linear-Gaussian model $G(x) = Ax$, $\pi_X = \mathcal{N}(0, \Gamma_0)$,
$\eta \sim \mathcal{N}(0, \Gamma)$. -/
def linearGaussianFullCov {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Γ₀ : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ)
    (A : Matrix κ ι ℝ) : Matrix ι ι ℝ :=
  (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A)⁻¹

theorem linearGaussianFullCov_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Γ₀ : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ) (A : Matrix κ ι ℝ) :
    linearGaussianFullCov Γ₀ Γ A = (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A)⁻¹ := by rfl

/-- Closed-form full posterior mean $\mu = \Sigma A^\top \Gamma^{-1} y^\dagger$. -/
def linearGaussianFullMean {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Γ₀ : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ)
    (A : Matrix κ ι ℝ) (y_dag : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  (linearGaussianFullCov Γ₀ Γ A * Aᵀ * Γ⁻¹).toEuclideanLin y_dag

theorem linearGaussianFullMean_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Γ₀ : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ)
    (A : Matrix κ ι ℝ) (y_dag : EuclideanSpace ℝ κ) :
    linearGaussianFullMean Γ₀ Γ A y_dag =
      (linearGaussianFullCov Γ₀ Γ A * Aᵀ * Γ⁻¹).toEuclideanLin y_dag := by rfl

/-- The linear-Gaussian posterior precision matrix $\Gamma_0^{-1} + A^\top \Gamma^{-1} A$ is
positive definite whenever $\Gamma_0 \succ 0$ and $\Gamma \succeq 0$. -/
theorem posDef_linearGaussianFullPrec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) (A : Matrix κ ι ℝ) :
    (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A).PosDef := by
  have hP : Γ⁻¹.PosSemidef := posSemidef_inv_of_posSemidef hΓ
  have hAPA : (Aᵀ * Γ⁻¹ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hP.conjTranspose_mul_mul_same A
  exact hΓ₀.inv.add_posSemidef hAPA

/-- The linear-Gaussian full posterior covariance `linearGaussianFullCov Γ₀ Γ A` is positive
definite whenever $\Gamma_0 \succ 0$ and $\Gamma \succeq 0$. -/
theorem posDef_linearGaussianFullCov {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) (A : Matrix κ ι ℝ) :
    (linearGaussianFullCov Γ₀ Γ A).PosDef := by
  rw [linearGaussianFullCov_def]
  exact (posDef_linearGaussianFullPrec hΓ₀ hΓ A).inv

/-- Closed-form full Bayesian posterior (`sec:results`) for a linear-Gaussian inverse problem:
$\pi_{X\mid Y}(\cdot\mid y^\dagger) = \mathcal{N}(\mu, \Sigma)$. -/
theorem bayesianPosterior_linearGaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) (A : Matrix κ ι ℝ)
    (y_dag : EuclideanSpace ℝ κ) :
    bayesianPosterior (multivariateGaussian (0 : EuclideanSpace ℝ ι) Γ₀) Γ
        A.toEuclideanLin y_dag =
      multivariateGaussian (linearGaussianFullMean Γ₀ Γ A y_dag)
        (linearGaussianFullCov Γ₀ Γ A) := by
  have hP : Γ⁻¹.PosSemidef := posSemidef_inv_of_posSemidef hΓ
  have hΦ : anisotropicGaussianPotential Γ A.toEuclideanLin y_dag =
      fun x ↦ ⟪y_dag - A.toEuclideanLin x,
        Γ⁻¹.toEuclideanLin (y_dag - A.toEuclideanLin x)⟫_ℝ / 2 := by
    ext x
    rw [anisotropicGaussianPotential_apply]
    ring
  rw [bayesianPosterior_def, hΦ, linearGaussianFullMean_def, linearGaussianFullCov_def]
  exact gibbsPosterior_quad_gaussian hΓ₀ hP A y_dag

end FullPosterior

/-! ### 2. Accumulated posterior information non-equivalence -/

section AccumulatedNonEquivalence

private lemma temperedPosterior_unit_1d {α : ℝ} (hα : 0 ≤ α) :
    let π₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let y_dag : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    temperedPosterior π₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) id y_dag α =
      multivariateGaussian ((α / (1 + α)) • y_dag)
        (((1 + α)⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro π₀ y_dag
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hP : (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := h1.posSemidef.smul hα
  have hden : 0 < 1 + α := by linarith
  have hQ : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ +
      (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * 1 =
      (1 + α) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [add_comm]
  have hinv : ((1 + α) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (1 + α)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [inv_mul_cancel₀ hden.ne']
  have hΦ : temperedPotential (1 : Matrix (Fin 1) (Fin 1) ℝ) id y_dag α =
      fun x ↦ ⟪y_dag - (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x,
        (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin
          (y_dag - (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x)⟫_ℝ / 2 := by
    ext x
    rw [temperedPotential_apply, anisotropicGaussianPotential_one]
    simp only [id_eq, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [temperedPosterior_def, hΦ]
  have hmain := gibbsPosterior_quad_gaussian h1 hP (1 : Matrix (Fin 1) (Fin 1) ℝ) y_dag
  dsimp only at hmain
  rw [hQ, hinv] at hmain
  rw [hmain]
  congr 1
  ext i
  fin_cases i
  simp [div_eq_inv_mul]
  ring

private lemma alphaInputDiagnostic_unit_1d_apply {α : ℝ} (hα : 0 ≤ α) :
    let π₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let y_dag : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    alphaInputDiagnostic π₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) id y_dag (fun _ ↦ 1) α 0 0 =
      1 - (1 + α)⁻¹ + ((1 + α) ^ 2)⁻¹ := by
  intro π₀ y_dag
  have hden : 0 < 1 + α := by linarith
  let m : EuclideanSpace ℝ (Fin 1) := (α / (1 + α)) • y_dag
  let S : Matrix (Fin 1) (Fin 1) ℝ := (1 + α)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hS : S.PosSemidef := Matrix.PosDef.one.posSemidef.smul (inv_nonneg.mpr hden.le)
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian m S
  rw [alphaInputDiagnostic_def, matrixIntegral_apply, temperedPosterior_unit_1d hα]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 1),
      ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
        temperedKernelMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) y_dag (id x) α *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 =
        (1 - α) + α ^ 2 *
          ((x 0 - m 0) ^ 2 + 2 * (m 0 - 1) * (x 0 - m 0) + (m 0 - 1) ^ 2) := by
    intro x
    rw [temperedKernelMatrix_def]
    simp only [Matrix.transpose_one, inv_one, Matrix.one_mul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, vecOuter_apply, id_eq,
      PiLp.sub_apply]
    have hy0 : y_dag 0 = 1 := rfl
    rw [hy0]
    ring
  change ∫ x, _ ∂ν = _
  simp_rw [hpt]
  have hX2 : MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 2 ν :=
    IsGaussian.memLp_dual ν (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) 2 (by simp)
  have hX1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ν :=
    hX2.integrable one_le_two
  have hsub2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - m 0) ^ 2) ν := by
    have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - m 0) 2 ν :=
      hX2.sub (memLp_const _)
    simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_sq
  have hsub1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - m 0) ν :=
    hX1.sub (integrable_const _)
  have hmean : ∫ x, (x 0 - m 0) ∂ν = 0 := by
    rw [integral_sub hX1 (integrable_const _), integral_eval_multivariateGaussian,
      integral_const, probReal_univ, one_smul, sub_self]
  have hvar : ∫ x, (x 0 - m 0) ^ 2 ∂ν = (1 + α)⁻¹ := by
    have hv := variance_eval_multivariateGaussian (μ := m) hS (0 : Fin 1)
    rw [variance_eq_integral hX2.aemeasurable, integral_eval_multivariateGaussian] at hv
    simpa [ν, S] using hv
  have hmul1_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      2 * (m 0 - 1) * (x 0 - m 0)) ν :=
    hsub1.const_mul _
  have hsum12_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (x 0 - m 0) ^ 2 + 2 * (m 0 - 1) * (x 0 - m 0)) ν :=
    hsub2.add hmul1_int
  have hlin_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (x 0 - m 0) ^ 2 + 2 * (m 0 - 1) * (x 0 - m 0) + (m 0 - 1) ^ 2) ν :=
    hsum12_int.add (integrable_const _)
  rw [integral_add (integrable_const _) (hlin_int.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_add hsum12_int (integrable_const _),
    integral_add hsub2 hmul1_int, integral_const_mul, hvar, hmean, integral_const,
    probReal_univ, one_smul]
  have hm0 : m 0 = α / (1 + α) := by simp [m, y_dag]
  rw [hm0]
  field_simp [hden.ne']
  ring

/-- Non-equivalence of accumulated and midpoint input diagnostics (`sec:tempered:acc`):
even for the 1D linear-Gaussian problem with $\Gamma_0 = \Gamma = 1$, $G = \mathrm{id}$, and
$y^\dagger = 1$, $H^{[0,1]}_{X\mid y^\dagger} = \frac{3}{2} - \log 2 \neq \frac{7}{9} =
H^{1/2}_{X\mid y^\dagger}$. -/
theorem accumulatedInputDiagnostic_ne_half :
    let π₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y_dag : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    accumulatedInputDiagnostic π₀ Γ id y_dag (fun _ ↦ 1) 0 1 ≠
      alphaInputDiagnostic π₀ Γ id y_dag (fun _ ↦ 1) (1 / 2) := by
  intro π₀ Γ y_dag heq
  have hentry := congrFun (congrFun heq 0) 0
  rw [accumulatedInputDiagnostic_def, matrixIntervalIntegral_apply] at hentry
  have hhalf : alphaInputDiagnostic π₀ Γ id y_dag (fun _ ↦ 1) (1 / 2) 0 0 = 7 / 9 := by
    rw [alphaInputDiagnostic_unit_1d_apply (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  let f : ℝ → ℝ := fun α ↦ 1 - (1 + α)⁻¹ + ((1 + α) ^ 2)⁻¹
  let F : ℝ → ℝ := fun α ↦ α - Real.log (1 + α) - (1 + α)⁻¹
  have hcongr : ∫ α in (0 : ℝ)..1,
      alphaInputDiagnostic π₀ Γ id y_dag (fun _ ↦ 1) α 0 0 = ∫ α in (0 : ℝ)..1, f α := by
    refine intervalIntegral.integral_congr fun α hα ↦ ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
    exact alphaInputDiagnostic_unit_1d_apply hα.1
  have hderiv : ∀ α ∈ uIcc (0 : ℝ) 1, HasDerivAt F (f α) α := by
    intro α hα
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
    have hpos : 0 < 1 + α := by linarith [hα.1]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 α :=
      (hasDerivAt_id α).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + α)) α :=
      h1.log hpos.ne'
    have hinv : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-(1 : ℝ) / (1 + α) ^ 2) α :=
      h1.inv hpos.ne'
    have hall := ((hasDerivAt_id α).sub hlog).sub hinv
    convert hall using 1
    · ext t; rfl
    · dsimp only [f]
      field_simp [hpos.ne']
      ring
  have hcont : ContinuousOn f (uIcc (0 : ℝ) 1) := by
    intro α hα
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
    have hpos : 1 + α ≠ 0 := by linarith [hα.1]
    exact ((continuousAt_const.sub ((continuousAt_const.add continuousAt_id).inv₀ hpos)).add
      (((continuousAt_const.add continuousAt_id).pow 2).inv₀ (pow_ne_zero 2 hpos))
      ).continuousWithinAt
  have hint : ∫ α in (0 : ℝ)..1, f α = 3 / 2 - Real.log 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable)]
    dsimp only [F]
    norm_num
    ring
  rw [hcongr, hint, hhalf] at hentry
  linarith [Real.log_two_lt_d9]

end AccumulatedNonEquivalence

/-! ### 3. Linear-Gaussian conditional prior split `X_⊥ | X_r` -/

section ConditionalSplit

/-- Conditional regression matrix
$(U_\perp^\top \Gamma_0 U_r)(U_r^\top \Gamma_0 U_r)^{-1}$ mapping $x_r$ to $\mu_\perp$. -/
def linearGaussianCondMeanMat {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [DecidableEq ι₁]
    (Γ₀ : Matrix ι ι ℝ) (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) : Matrix ι₂ ι₁ ℝ :=
  (U_perpᵀ * Γ₀ * U_r) * (U_rᵀ * Γ₀ * U_r)⁻¹

theorem linearGaussianCondMeanMat_def {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [DecidableEq ι₁]
    (Γ₀ : Matrix ι ι ℝ) (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) :
    linearGaussianCondMeanMat Γ₀ U_r U_perp =
      (U_perpᵀ * Γ₀ * U_r) * (U_rᵀ * Γ₀ * U_r)⁻¹ := by rfl

/-- Conditional Schur-complement covariance
$S = U_\perp^\top \Gamma_0 U_\perp - (U_\perp^\top \Gamma_0 U_r)(U_r^\top \Gamma_0 U_r)^{-1}
(U_r^\top \Gamma_0 U_\perp)$. -/
def linearGaussianCondCov {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [DecidableEq ι₁]
    (Γ₀ : Matrix ι ι ℝ) (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) : Matrix ι₂ ι₂ ℝ :=
  U_perpᵀ * Γ₀ * U_perp -
    (U_perpᵀ * Γ₀ * U_r) * (U_rᵀ * Γ₀ * U_r)⁻¹ * (U_rᵀ * Γ₀ * U_perp)

theorem linearGaussianCondCov_def {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [DecidableEq ι₁]
    (Γ₀ : Matrix ι ι ℝ) (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) :
    linearGaussianCondCov Γ₀ U_r U_perp =
      U_perpᵀ * Γ₀ * U_perp -
        (U_perpᵀ * Γ₀ * U_r) * (U_rᵀ * Γ₀ * U_r)⁻¹ * (U_rᵀ * Γ₀ * U_perp) := by rfl

private def splitJointCov {ι ι₁ ι₂ : Type*} [Fintype ι]
    (Γ₀ : Matrix ι ι ℝ) (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) :
    Matrix (ι₂ ⊕ ι₁) (ι₂ ⊕ ι₁) ℝ :=
  Matrix.fromBlocks (U_perpᵀ * Γ₀ * U_perp) (U_perpᵀ * Γ₀ * U_r)
    (U_rᵀ * Γ₀ * U_perp) (U_rᵀ * Γ₀ * U_r)

private lemma splitJointCov_eq_fromRows {ι ι₁ ι₂ : Type*} [Fintype ι]
    (Γ₀ : Matrix ι ι ℝ) (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) :
    splitJointCov Γ₀ U_r U_perp =
      Matrix.fromRows U_perpᵀ U_rᵀ * Γ₀ * (Matrix.fromRows U_perpᵀ U_rᵀ)ᵀ := by
  ext (a | b) (c | d) <;>
    simp [splitJointCov, Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Finset.sum_mul, mul_assoc]

private lemma posDef_splitJointCov {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp) :
    (splitJointCov Γ₀ U_r U_perp).PosDef := by
  have hsplit := (isOrthogonalSplit_iff U_r U_perp).mp hU
  have h21 : U_perpᵀ * U_r = 0 := hU.transpose_mul_symm
  let L : Matrix (ι₂ ⊕ ι₁) ι ℝ := Matrix.fromRows U_perpᵀ U_rᵀ
  have hLt_half : IsHalfOrthogonal Lᵀ := by
    rw [isHalfOrthogonal_iff, Matrix.transpose_transpose]
    ext (a | b) (c | d)
    · simpa [L, Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun hsplit.2.1 a) c
    · simpa [L, Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun h21 a) d
    · simpa [L, Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun hsplit.2.2.1 b) c
    · simpa [L, Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun hsplit.1 b) d
  rw [splitJointCov_eq_fromRows]
  simpa [L, Matrix.transpose_transpose] using hLt_half.posDef_conj hΓ₀

/-- Positive definiteness of the conditional Schur-complement covariance
`linearGaussianCondCov Γ₀ U_r U_perp`. -/
theorem posDef_linearGaussianCondCov {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp) :
    (linearGaussianCondCov Γ₀ U_r U_perp).PosDef := by
  have hSJ : (splitJointCov Γ₀ U_r U_perp).PosDef := posDef_splitJointCov hΓ₀ hU
  have h11 : (splitJointCov Γ₀ U_r U_perp).submatrix Sum.inl Sum.inl =
      U_perpᵀ * Γ₀ * U_perp := by ext i j; simp [splitJointCov]
  have h12 : (splitJointCov Γ₀ U_r U_perp).submatrix Sum.inl Sum.inr =
      U_perpᵀ * Γ₀ * U_r := by ext i j; simp [splitJointCov]
  have h21 : (splitJointCov Γ₀ U_r U_perp).submatrix Sum.inr Sum.inl =
      U_rᵀ * Γ₀ * U_perp := by ext i j; simp [splitJointCov]
  have h22 : (splitJointCov Γ₀ U_r U_perp).submatrix Sum.inr Sum.inr =
      U_rᵀ * Γ₀ * U_r := by ext i j; simp [splitJointCov]
  have hS22 : ((splitJointCov Γ₀ U_r U_perp).submatrix Sum.inr Sum.inr).PosDef := by
    rw [h22]; exact hU.halfOrthogonal_left.posDef_conj hΓ₀
  have hcond := hSJ.gaussianCondCov
  rw [Matrix.gaussianCondCov_of_posDef hS22, h11, h12, h21, h22] at hcond
  simpa [linearGaussianCondCov_def] using hcond

/-- Regular conditional distribution of $X_\perp = U_\perp^\top X$ given $X_r = U_r^\top X$
under $X \sim \mathcal{N}(0, \Gamma_0)$ (`sec:results`). -/
theorem condDistrib_linearGaussian_split {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp) :
    condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) Γ₀) =ᵐ[
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) Γ₀).map U_rᵀ.toEuclideanLin]
      fun x_r ↦ multivariateGaussian
        ((linearGaussianCondMeanMat Γ₀ U_r U_perp).toEuclideanLin x_r)
        (linearGaussianCondCov Γ₀ U_r U_perp) := by
  let π₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian (0 : EuclideanSpace ℝ ι) Γ₀
  let L : Matrix (ι₂ ⊕ ι₁) ι ℝ := Matrix.fromRows U_perpᵀ U_rᵀ
  let S_J : Matrix (ι₂ ⊕ ι₁) (ι₂ ⊕ ι₁) ℝ := splitJointCov Γ₀ U_r U_perp
  have hSJ_pos : S_J.PosDef := posDef_splitJointCov hΓ₀ hU
  have h22 : S_J.submatrix Sum.inr Sum.inr = U_rᵀ * Γ₀ * U_r := by
    ext i j; simp [S_J, splitJointCov]
  have hS22 : (S_J.submatrix Sum.inr Sum.inr).PosDef := by
    rw [h22]; exact hU.halfOrthogonal_left.posDef_conj hΓ₀
  have hmap : π₀.map L.toEuclideanLin = multivariateGaussian 0 S_J := by
    have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) hΓ₀.posSemidef L 0
    simp only [add_zero, map_zero] at haff
    rw [← splitJointCov_eq_fromRows] at haff
    exact haff
  have hX : HasLaw L.toEuclideanLin (multivariateGaussian 0 S_J) π₀ :=
    ⟨L.toEuclideanLin.toContinuousLinearMap.continuous.measurable.aemeasurable, hmap⟩
  have hfst : (fun x : EuclideanSpace ℝ ι ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin x)).1) =
      U_perpᵀ.toEuclideanLin := by
    funext x; ext a
    simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hsnd : (fun x : EuclideanSpace ℝ ι ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin x)).2) =
      U_rᵀ.toEuclideanLin := by
    funext x; ext b
    simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian L.toEuclideanLin 0 hX
    hSJ_pos.posSemidef
  rw [hfst, hsnd] at hcd
  filter_upwards [hcd] with x_r hx_r
  rw [hx_r, EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.gaussianCondMean_of_posDef _ hS22,
    Matrix.gaussianCondCov_of_posDef hS22]
  simp only [map_zero, Prod.fst_zero, Prod.snd_zero, zero_add, sub_zero]
  rfl

end ConditionalSplit

/-! ### 4. Reduced marginal likelihood and reduced posterior -/

section ReducedPosterior

/-- Linear-Gaussian reduced forward operator
$B = V_s^\top A [U_r + U_\perp (U_\perp^\top \Gamma_0 U_r)(U_r^\top \Gamma_0 U_r)^{-1}]$. -/
def linearGaussianReducedOp {ι ι₁ ι₂ κ κ₁ : Type*} [Fintype ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [Fintype κ] (Γ₀ : Matrix ι ι ℝ) (A : Matrix κ ι ℝ)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) (V_s : Matrix κ κ₁ ℝ) : Matrix κ₁ ι₁ ℝ :=
  V_sᵀ * A * (U_r + U_perp * linearGaussianCondMeanMat Γ₀ U_r U_perp)

theorem linearGaussianReducedOp_def {ι ι₁ ι₂ κ κ₁ : Type*} [Fintype ι] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [Fintype κ] (Γ₀ : Matrix ι ι ℝ) (A : Matrix κ ι ℝ)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) (V_s : Matrix κ κ₁ ℝ) :
    linearGaussianReducedOp Γ₀ A U_r U_perp V_s =
      V_sᵀ * A * (U_r + U_perp * linearGaussianCondMeanMat Γ₀ U_r U_perp) := by rfl

/-- Linear-Gaussian reduced noise covariance
$C = V_s^\top \Gamma V_s + (V_s^\top A U_\perp) S (U_\perp^\top A^\top V_s)$. -/
def linearGaussianReducedNoiseCov {ι ι₁ ι₂ κ κ₁ : Type*} [Fintype ι] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [Fintype κ] (Γ₀ : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ)
    (A : Matrix κ ι ℝ) (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ)
    (V_s : Matrix κ κ₁ ℝ) : Matrix κ₁ κ₁ ℝ :=
  V_sᵀ * Γ * V_s +
    (V_sᵀ * A * U_perp) * linearGaussianCondCov Γ₀ U_r U_perp * (U_perpᵀ * Aᵀ * V_s)

theorem linearGaussianReducedNoiseCov_def {ι ι₁ ι₂ κ κ₁ : Type*} [Fintype ι] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [Fintype κ] (Γ₀ : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ)
    (A : Matrix κ ι ℝ) (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ)
    (V_s : Matrix κ κ₁ ℝ) :
    linearGaussianReducedNoiseCov Γ₀ Γ A U_r U_perp V_s =
      V_sᵀ * Γ * V_s +
        (V_sᵀ * A * U_perp) * linearGaussianCondCov Γ₀ U_r U_perp * (U_perpᵀ * Aᵀ * V_s) := by rfl

/-- Positive definiteness of the reduced noise covariance `linearGaussianReducedNoiseCov`. -/
theorem posDef_linearGaussianReducedNoiseCov {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [Finite κ₁] [DecidableEq κ₁]
    {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (A : Matrix κ ι ℝ) {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ}
    (hU : IsOrthogonalSplit U_r U_perp) {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) :
    (linearGaussianReducedNoiseCov Γ₀ Γ A U_r U_perp V_s).PosDef := by
  classical
  rw [linearGaussianReducedNoiseCov_def]
  have h1 : (V_sᵀ * Γ * V_s).PosDef := hV.posDef_conj hΓ
  have hS : (linearGaussianCondCov Γ₀ U_r U_perp).PosDef := posDef_linearGaussianCondCov hΓ₀ hU
  have htr : (V_sᵀ * A * U_perp)ᴴ = U_perpᵀ * Aᵀ * V_s := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← htr]
  exact h1.add_posSemidef (hS.posSemidef.mul_mul_conjTranspose_same (V_sᵀ * A * U_perp))

private lemma continuous_multivariateGaussianPDFReal_affine {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (M : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (R : Matrix κ κ ℝ) :
    Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      multivariateGaussianPDFReal (b + M.toEuclideanLin p.1) R p.2 := by
  have hdef : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        multivariateGaussianPDFReal (b + M.toEuclideanLin p.1) R p.2) =
      fun p ↦ (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪p.2 - (b + M.toEuclideanLin p.1),
          R⁻¹.toEuclideanLin (p.2 - (b + M.toEuclideanLin p.1))⟫_ℝ / 2) := by
    ext p; rw [multivariateGaussianPDFReal_def]
  rw [hdef]
  have hdiff : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      p.2 - (b + M.toEuclideanLin p.1) :=
    continuous_snd.sub (continuous_const.add
      (M.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst))
  exact continuous_const.mul
    (((hdiff.inner (R⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp hdiff)
      ).neg.div_const (2 : ℝ)).rexp)

private lemma norm_multivariateGaussianPDFReal_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {R : Matrix κ κ ℝ} (hR : R.PosDef) (m w : EuclideanSpace ℝ κ) :
    ‖multivariateGaussianPDFReal m R w‖ ≤
      (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2) := by
  rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _),
    multivariateGaussianPDFReal_def]
  dsimp only
  have hdet : 0 < R.det := hR.det_pos
  have hexp : Real.exp (-⟪w - m, R⁻¹.toEuclideanLin (w - m)⟫_ℝ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hq : ⟪w - m, R⁻¹.toEuclideanLin (w - m)⟫_ℝ =
        star (w - m).ofLp ⬝ᵥ (R⁻¹ *ᵥ (w - m).ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    linarith [hq ▸ hR.inv.posSemidef.dotProduct_mulVec_nonneg (w - m).ofLp]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma map_affine_sum_multivariateGaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (M : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) {R : Matrix κ κ ℝ} (hR : R.PosDef) :
    ((multivariateGaussian m S).prod (multivariateGaussian (0 : EuclideanSpace ℝ κ) R)).map
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ b + M.toEuclideanLin p.1 + p.2) =
      multivariateGaussian (b + M.toEuclideanLin m) (R + M * S * Mᵀ) := by
  let covJ := Matrix.fromBlocks S (S * Mᵀ) (M * S) (M * S * Mᵀ + R)
  have hbj := bayesianJointMeasure_linear_gaussian m hS hR.posSemidef M b
  have hmap_snd :
      (bayesianJointMeasure (multivariateGaussian m S) R
        (fun z ↦ M.toEuclideanLin z + b)).map
          (WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) =
        ((multivariateGaussian m S).prod (multivariateGaussian (0 : EuclideanSpace ℝ κ) R)).map
          (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
            b + M.toEuclideanLin p.1 + p.2) := by
    rw [bayesianJointMeasure_def, Measure.map_map
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).continuous.measurable
      (by fun_prop)]
    congr 1; funext p; simp [add_comm]
  rw [← hmap_snd, hbj, Measure.map_map
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).continuous.measurable
    sumEquivWithLp.continuous.measurable]
  have hcovJ : covJ.PosSemidef := by
    let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 M 1
    have hdiag : (Matrix.fromBlocks S (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) R).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero,
          (isSymm_of_posSemidef hS).eq, (isSymm_of_posSemidef hR.posSemidef).eq]
      · have hq : star x ⬝ᵥ ((Matrix.fromBlocks S 0 0 R) *ᵥ x) =
            star (x ∘ Sum.inl) ⬝ᵥ (S *ᵥ (x ∘ Sum.inl)) +
              star (x ∘ Sum.inr) ⬝ᵥ (R *ᵥ (x ∘ Sum.inr)) := by
          simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
        rw [hq]
        exact add_nonneg (hS.dotProduct_mulVec_nonneg _)
          (hR.posSemidef.dotProduct_mulVec_nonneg _)
    rw [show covJ = L * Matrix.fromBlocks S 0 0 R * Lᴴ by
      simp [covJ, L, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]]
    exact hdiag.mul_mul_conjTranspose_same L
  have hcomp := map_comp_multivariateGaussian
    (EuclideanSpace.sumEquivProd.symm (m, M.toEuclideanLin m + b)) hcovJ (Sum.inr : κ → ι ⊕ κ)
  have hfun : (⇑(WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) ∘
        ⇑(sumEquivWithLp : EuclideanSpace ℝ (ι ⊕ κ) ≃ₗᵢ[ℝ] _)) =
      fun z ↦ WithLp.toLp 2 fun k ↦ z.ofLp (Sum.inr k) := by
    funext z; ext k; simp [sumEquivWithLp_apply, EuclideanSpace.sumEquivProd]
  have hmean : WithLp.toLp 2 (fun k ↦
        (EuclideanSpace.sumEquivProd.symm (m, M.toEuclideanLin m + b)).ofLp (Sum.inr k)) =
      b + M.toEuclideanLin m := by
    ext k; simp [add_comm]
  have hcov : covJ.submatrix Sum.inr Sum.inr = R + M * S * Mᵀ := by
    ext i j; simp [covJ, add_comm]
  rw [hfun, hcomp, hmean, hcov]

private lemma continuous_multivariateGaussianPDFReal_right {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) (R : Matrix κ κ ℝ) :
    Continuous fun w : EuclideanSpace ℝ κ ↦ multivariateGaussianPDFReal m R w := by
  have hdef : (fun w : EuclideanSpace ℝ κ ↦ multivariateGaussianPDFReal m R w) =
      fun w ↦ (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪w - m, R⁻¹.toEuclideanLin (w - m)⟫_ℝ / 2) := by
    ext w; rw [multivariateGaussianPDFReal_def]
  rw [hdef]
  have hdiff : Continuous fun w : EuclideanSpace ℝ κ ↦ w - m :=
    continuous_id.sub continuous_const
  exact continuous_const.mul
    (((hdiff.inner (R⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp hdiff)
      ).neg.div_const (2 : ℝ)).rexp)

private lemma continuous_multivariateGaussianPDFReal_left {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (M : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (R : Matrix κ κ ℝ) (w : EuclideanSpace ℝ κ) :
    Continuous fun z : EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal (b + M.toEuclideanLin z) R w := by
  have hdef : (fun z : EuclideanSpace ℝ ι ↦
        multivariateGaussianPDFReal (b + M.toEuclideanLin z) R w) =
      fun z ↦ (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪w - (b + M.toEuclideanLin z),
          R⁻¹.toEuclideanLin (w - (b + M.toEuclideanLin z))⟫_ℝ / 2) := by
    ext z; rw [multivariateGaussianPDFReal_def]
  rw [hdef]
  have hdiff : Continuous fun z : EuclideanSpace ℝ ι ↦ w - (b + M.toEuclideanLin z) :=
    continuous_const.sub (continuous_const.add
      M.toEuclideanLin.toContinuousLinearMap.continuous)
  exact continuous_const.mul
    (((hdiff.inner (R⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp hdiff)
      ).neg.div_const (2 : ℝ)).rexp)

private lemma continuous_integral_multivariateGaussianPDFReal_affine {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (M : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) {R : Matrix κ κ ℝ} (hR : R.PosDef) :
    Continuous fun w : EuclideanSpace ℝ κ ↦
      ∫ z, multivariateGaussianPDFReal (b + M.toEuclideanLin z) R w
        ∂(multivariateGaussian m S) := by
  have hF_meas : ∀ w : EuclideanSpace ℝ κ,
      AEStronglyMeasurable (fun z ↦ multivariateGaussianPDFReal (b + M.toEuclideanLin z) R w)
        (multivariateGaussian m S) := fun w ↦
    (continuous_multivariateGaussianPDFReal_left M b R w).aestronglyMeasurable
  have hF_bound : ∀ w : EuclideanSpace ℝ κ, ∀ᵐ z ∂(multivariateGaussian m S),
      ‖multivariateGaussianPDFReal (b + M.toEuclideanLin z) R w‖ ≤
        (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2) := fun w ↦
    ae_of_all _ fun z ↦ norm_multivariateGaussianPDFReal_le hR (b + M.toEuclideanLin z) w
  have hbound_int : Integrable (fun _ : EuclideanSpace ℝ ι ↦
      (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2))
      (multivariateGaussian m S) :=
    integrable_const _
  have hF_cont : ∀ᵐ z ∂(multivariateGaussian m S),
      Continuous fun w : EuclideanSpace ℝ κ ↦
        multivariateGaussianPDFReal (b + M.toEuclideanLin z) R w :=
    ae_of_all _ fun z ↦ continuous_multivariateGaussianPDFReal_right (b + M.toEuclideanLin z) R
  exact continuous_of_dominated hF_meas hF_bound hbound_int hF_cont

private lemma gaussian_affine_convolution_pdf {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (M : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) {R : Matrix κ κ ℝ} (hR : R.PosDef)
    (y : EuclideanSpace ℝ κ) :
    ∫ z, multivariateGaussianPDFReal (b + M.toEuclideanLin z) R y ∂(multivariateGaussian m S) =
      multivariateGaussianPDFReal (b + M.toEuclideanLin m) (R + M * S * Mᵀ) y := by
  let μZ := multivariateGaussian m S
  let μN := multivariateGaussian (0 : EuclideanSpace ℝ κ) R
  let C : Matrix κ κ ℝ := R + M * S * Mᵀ
  have hC : C.PosDef := by
    have hMSM : (M * S * Mᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS.mul_mul_conjTranspose_same M
    exact hR.add_posSemidef hMSM
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ := fun z w ↦
    multivariateGaussianPDFReal (b + M.toEuclideanLin z) R w
  have hf_cont : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ f p.1 p.2 :=
    continuous_multivariateGaussianPDFReal_affine M b R
  let bound : ℝ := (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2)
  have hlaw : (μZ.prod μN).map (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      b + M.toEuclideanLin p.1 + p.2) = multivariateGaussian (b + M.toEuclideanLin m) C :=
    map_affine_sum_multivariateGaussian m hS M b hR
  have hwd_lhs : (μZ.prod μN).map (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      b + M.toEuclideanLin p.1 + p.2) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (∫ z, f z w ∂μZ)) := by
    ext E hE
    rw [Measure.map_apply (by fun_prop) hE,
      Measure.prod_apply (measurableSet_preimage (by fun_prop) hE), withDensity_apply _ hE]
    have hshift : ∀ z : EuclideanSpace ℝ ι,
        μN (Prod.mk z ⁻¹' ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
          b + M.toEuclideanLin p.1 + p.2) ⁻¹' E)) =
        ∫⁻ w in E, ENNReal.ofReal (f z w) ∂volume := fun z ↦ by
      have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ κ) hR.posSemidef
        (1 : Matrix κ κ ℝ) (b + M.toEuclideanLin z)
      simp only [Matrix.toLpLin_one, LinearMap.id_apply, map_zero, zero_add, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one] at haff
      have hmeas_add : Measurable fun η : EuclideanSpace ℝ κ ↦ η + (b + M.toEuclideanLin z) :=
        measurable_id.add measurable_const
      have hpre : Prod.mk z ⁻¹' ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
            b + M.toEuclideanLin p.1 + p.2) ⁻¹' E) =
          (fun η : EuclideanSpace ℝ κ ↦ η + (b + M.toEuclideanLin z)) ⁻¹' E := by
        ext η; simp [add_comm]
      rw [hpre, ← Measure.map_apply hmeas_add hE, haff,
        multivariateGaussian_eq_withDensity hR (b + M.toEuclideanLin z),
        withDensity_apply _ hE]
      simp only [multivariateGaussianPDF_def, f]
    simp_rw [hshift]
    rw [lintegral_lintegral_swap (hf_cont.measurable.ennreal_ofReal.aemeasurable)]
    refine setLIntegral_congr_fun hE fun w _ ↦ ?_
    have hf_w : Integrable (fun z ↦ f z w) μZ :=
      (integrable_const bound).mono'
        (continuous_multivariateGaussianPDFReal_left M b R w).aestronglyMeasurable
        (ae_of_all _ fun z ↦ norm_multivariateGaussianPDFReal_le hR _ _)
    exact (ofReal_integral_eq_lintegral_ofReal hf_w
      (ae_of_all _ fun z ↦ multivariateGaussianPDFReal_nonneg _ _ _)).symm
  have hcont_lhs : Continuous fun w : EuclideanSpace ℝ κ ↦ ∫ z, f z w ∂μZ :=
    continuous_integral_multivariateGaussianPDFReal_affine m S M b hR
  have hae_enn : (fun w ↦ ENNReal.ofReal (∫ z, f z w ∂μZ)) =ᵐ[volume]
      multivariateGaussianPDF (b + M.toEuclideanLin m) C := by
    have hwd_eq : volume.withDensity (fun w ↦ ENNReal.ofReal (∫ z, f z w ∂μZ)) =
        volume.withDensity (multivariateGaussianPDF (b + M.toEuclideanLin m) C) := by
      rw [← hwd_lhs, hlaw, multivariateGaussian_eq_withDensity hC]
    have hm1 : Measurable fun w ↦ ENNReal.ofReal (∫ z, f z w ∂μZ) :=
      hcont_lhs.measurable.ennreal_ofReal
    exact (withDensity_eq_iff_of_sigmaFinite hm1.aemeasurable
      (measurable_multivariateGaussianPDF _ _).aemeasurable).mp hwd_eq
  have hae_real : (fun w ↦ ∫ z, f z w ∂μZ) =ᵐ[volume]
      multivariateGaussianPDFReal (b + M.toEuclideanLin m) C := by
    filter_upwards [hae_enn] with w hw
    have hnn : 0 ≤ ∫ z, f z w ∂μZ :=
      integral_nonneg fun z ↦ multivariateGaussianPDFReal_nonneg _ _ _
    have hnn2 : 0 ≤ multivariateGaussianPDFReal (b + M.toEuclideanLin m) C w :=
      multivariateGaussianPDFReal_nonneg _ _ _
    rw [multivariateGaussianPDF_def] at hw
    exact (ENNReal.ofReal_eq_ofReal_iff hnn hnn2).mp hw
  have hcont_rhs : Continuous (multivariateGaussianPDFReal (b + M.toEuclideanLin m) C) :=
    continuous_multivariateGaussianPDFReal_right (b + M.toEuclideanLin m) C
  exact congrFun (hcont_lhs.ae_eq_iff_eq volume hcont_rhs |>.mp hae_real) y

/-- Closed-form reduced marginal likelihood (`sec:results`):
$\pi_{Y_s\mid X_r}(y_s\mid x_r) = f_{\mathrm{gauss}}(y_s; B x_r, C)$ for
$\pi_{X_r}$-almost every $x_r$. -/
theorem reducedMarginalLikelihood_linearGaussian {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (A : Matrix κ ι ℝ) {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ}
    (hU : IsOrthogonalSplit U_r U_perp) {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    (y_s : EuclideanSpace ℝ κ₁) :
    ∀ᵐ x_r ∂((multivariateGaussian (0 : EuclideanSpace ℝ ι) Γ₀).map U_rᵀ.toEuclideanLin),
      reducedMarginalLikelihood A.toEuclideanLin Γ U_r U_perp V_s
          (multivariateGaussian (0 : EuclideanSpace ℝ ι) Γ₀) y_s x_r =
        multivariateGaussianPDFReal
          ((linearGaussianReducedOp Γ₀ A U_r U_perp V_s).toEuclideanLin x_r)
          (linearGaussianReducedNoiseCov Γ₀ Γ A U_r U_perp V_s) y_s := by
  have hS : (linearGaussianCondCov Γ₀ U_r U_perp).PosDef := posDef_linearGaussianCondCov hΓ₀ hU
  have hR : (V_sᵀ * Γ * V_s).PosDef := hV.posDef_conj hΓ
  filter_upwards [condDistrib_linearGaussian_split hΓ₀ hU] with x_r hx_r
  rw [reducedMarginalLikelihood_def, hx_r]
  have hlin : ∀ x_perp : EuclideanSpace ℝ ι₂,
      V_sᵀ.toEuclideanLin (A.toEuclideanLin
        (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin x_perp)) =
      (V_sᵀ * A * U_r).toEuclideanLin x_r + (V_sᵀ * A * U_perp).toEuclideanLin x_perp := by
    intro x_perp
    rw [map_add, map_add]
    simp only [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same (p := 2), Matrix.mul_assoc]
  simp_rw [hlin]
  rw [gaussian_affine_convolution_pdf _ hS.posSemidef (V_sᵀ * A * U_perp)
    ((V_sᵀ * A * U_r).toEuclideanLin x_r) hR y_s]
  congr 1
  · rw [linearGaussianReducedOp_def, Matrix.mul_add, map_add, LinearMap.add_apply]
    simp only [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same (p := 2), Matrix.mul_assoc]
  · rw [linearGaussianReducedNoiseCov_def]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Closed-form reduced posterior covariance
$\Sigma^* = (\Gamma_0^{-1} + U_r B^\top C^{-1} B U_r^\top)^{-1}$. -/
def linearGaussianReducedCov {ι ι₁ ι₂ κ κ₁ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [Fintype κ] [Fintype κ₁] [DecidableEq κ₁]
    (Γ₀ : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ) (A : Matrix κ ι ℝ)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) (V_s : Matrix κ κ₁ ℝ) : Matrix ι ι ℝ :=
  let B := linearGaussianReducedOp Γ₀ A U_r U_perp V_s
  let C := linearGaussianReducedNoiseCov Γ₀ Γ A U_r U_perp V_s
  (Γ₀⁻¹ + U_r * Bᵀ * C⁻¹ * B * U_rᵀ)⁻¹

theorem linearGaussianReducedCov_def {ι ι₁ ι₂ κ κ₁ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [Fintype κ] [Fintype κ₁] [DecidableEq κ₁]
    (Γ₀ : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ) (A : Matrix κ ι ℝ)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) (V_s : Matrix κ κ₁ ℝ) :
    linearGaussianReducedCov Γ₀ Γ A U_r U_perp V_s =
      (Γ₀⁻¹ + U_r * (linearGaussianReducedOp Γ₀ A U_r U_perp V_s)ᵀ *
        (linearGaussianReducedNoiseCov Γ₀ Γ A U_r U_perp V_s)⁻¹ *
        linearGaussianReducedOp Γ₀ A U_r U_perp V_s * U_rᵀ)⁻¹ := by rfl

/-- Closed-form reduced posterior mean
$\mu^* = \Sigma^* U_r B^\top C^{-1} V_s^\top y^\dagger$. -/
def linearGaussianReducedMean {ι ι₁ ι₂ κ κ₁ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁]
    [DecidableEq κ₁] (Γ₀ : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ) (A : Matrix κ ι ℝ)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) (V_s : Matrix κ κ₁ ℝ)
    (y_dag : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  let B := linearGaussianReducedOp Γ₀ A U_r U_perp V_s
  let C := linearGaussianReducedNoiseCov Γ₀ Γ A U_r U_perp V_s
  (linearGaussianReducedCov Γ₀ Γ A U_r U_perp V_s * U_r * Bᵀ * C⁻¹ * V_sᵀ).toEuclideanLin y_dag

theorem linearGaussianReducedMean_def {ι ι₁ ι₂ κ κ₁ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁]
    [DecidableEq κ₁] (Γ₀ : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ) (A : Matrix κ ι ℝ)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) (V_s : Matrix κ κ₁ ℝ)
    (y_dag : EuclideanSpace ℝ κ) :
    linearGaussianReducedMean Γ₀ Γ A U_r U_perp V_s y_dag =
      (linearGaussianReducedCov Γ₀ Γ A U_r U_perp V_s * U_r *
        (linearGaussianReducedOp Γ₀ A U_r U_perp V_s)ᵀ *
        (linearGaussianReducedNoiseCov Γ₀ Γ A U_r U_perp V_s)⁻¹ * V_sᵀ).toEuclideanLin y_dag := by
  rfl

/-- Positive definiteness of the reduced posterior covariance `linearGaussianReducedCov`. -/
theorem posDef_linearGaussianReducedCov {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [Fintype κ₁] [DecidableEq κ₁]
    {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (A : Matrix κ ι ℝ) {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ}
    (hU : IsOrthogonalSplit U_r U_perp) {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) :
    (linearGaussianReducedCov Γ₀ Γ A U_r U_perp V_s).PosDef := by
  classical
  rw [linearGaussianReducedCov_def]
  let B := linearGaussianReducedOp Γ₀ A U_r U_perp V_s
  let C := linearGaussianReducedNoiseCov Γ₀ Γ A U_r U_perp V_s
  have hC : C.PosDef := posDef_linearGaussianReducedNoiseCov hΓ₀ hΓ A hU hV
  have hprec : (Γ₀⁻¹ + (B * U_rᵀ)ᵀ * C⁻¹ * (B * U_rᵀ)).PosDef :=
    posDef_linearGaussianFullPrec hΓ₀ hC.posSemidef (B * U_rᵀ)
  have hrew : (B * U_rᵀ)ᵀ * C⁻¹ * (B * U_rᵀ) = U_r * Bᵀ * C⁻¹ * B * U_rᵀ := by
    simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hrew] at hprec
  exact hprec.inv

/-- Closed-form reduced Bayesian posterior (`sec:results`) for a linear-Gaussian inverse problem:
$\pi^*_{X\mid Y}(\cdot\mid y^\dagger) = \mathcal{N}(\mu^*, \Sigma^*)$. -/
theorem reducedPosterior_linearGaussian {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (A : Matrix κ ι ℝ) {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ}
    (hU : IsOrthogonalSplit U_r U_perp) {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    (y_dag : EuclideanSpace ℝ κ) :
    reducedPosterior (multivariateGaussian (0 : EuclideanSpace ℝ ι) Γ₀) Γ
        A.toEuclideanLin U_r U_perp V_s y_dag =
      multivariateGaussian (linearGaussianReducedMean Γ₀ Γ A U_r U_perp V_s y_dag)
        (linearGaussianReducedCov Γ₀ Γ A U_r U_perp V_s) := by
  let π₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian (0 : EuclideanSpace ℝ ι) Γ₀
  let B := linearGaussianReducedOp Γ₀ A U_r U_perp V_s
  let C := linearGaussianReducedNoiseCov Γ₀ Γ A U_r U_perp V_s
  have hC : C.PosDef := posDef_linearGaussianReducedNoiseCov hΓ₀ hΓ A hU hV
  let y_s : EuclideanSpace ℝ κ₁ := V_sᵀ.toEuclideanLin y_dag
  let w₁ : EuclideanSpace ℝ ι → ℝ := fun x ↦
    reducedMarginalLikelihood A.toEuclideanLin Γ U_r U_perp V_s π₀ y_s (U_rᵀ.toEuclideanLin x)
  let w₂ : EuclideanSpace ℝ ι → ℝ := fun x ↦
    multivariateGaussianPDFReal (B.toEuclideanLin (U_rᵀ.toEuclideanLin x)) C y_s
  have hUr_m : Measurable U_rᵀ.toEuclideanLin :=
    U_rᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hae_w : w₁ =ᵐ[π₀] w₂ :=
    ae_of_ae_map hUr_m.aemeasurable
      (reducedMarginalLikelihood_linearGaussian hΓ₀ hΓ A hU hV y_s)
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card κ₁ : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2)
  have hdetC : 0 < C.det := hC.det_pos
  have hc_pos : 0 < c := by positivity
  let Φ : EuclideanSpace ℝ ι → ℝ := fun x ↦
    ⟪y_s - (B * U_rᵀ).toEuclideanLin x,
      C⁻¹.toEuclideanLin (y_s - (B * U_rᵀ).toEuclideanLin x)⟫_ℝ / 2
  have hw₂_eq : ∀ x, w₂ x = c * Real.exp (-Φ x) := fun x ↦ by
    simp only [w₂, multivariateGaussianPDFReal_def, c, Φ]
    have hcomp : B.toEuclideanLin (U_rᵀ.toEuclideanLin x) = (B * U_rᵀ).toEuclideanLin x := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same (p := 2)]
    rw [hcomp]
    ring_nf
  have hZ : weightedGibbsPartition π₀ w₁ (fun _ ↦ 0) = c * gibbsPartition π₀ Φ := by
    rw [weightedGibbsPartition_def, gibbsPartition_eq_integral]
    have hcongr : ∫ x, weightedGibbsLikelihood w₁ (fun _ ↦ 0) x ∂π₀ =
        ∫ x, c * Real.exp (-Φ x) ∂π₀ := by
      refine integral_congr_ae ?_
      filter_upwards [hae_w] with x hx
      rw [weightedGibbsLikelihood_apply, hx, hw₂_eq, neg_zero, Real.exp_zero, mul_one]
    rw [hcongr, integral_const_mul]
  have hred_eq_gibbs : reducedPosterior π₀ Γ A.toEuclideanLin U_r U_perp V_s y_dag =
      gibbsPosterior π₀ Φ := by
    rw [reducedPosterior_def, weightedGibbsPosterior_def, gibbsPosterior_def,
      weightedGibbsPosterior_def]
    refine withDensity_congr_ae ?_
    filter_upwards [hae_w] with x hx
    congr 1
    rw [weightedGibbsDensity_apply, weightedGibbsDensity_apply, weightedGibbsLikelihood_apply,
      weightedGibbsLikelihood_apply]
    change (weightedGibbsPartition π₀ w₁ fun _ ↦ 0)⁻¹ * (w₁ x * Real.exp (-0)) =
      (weightedGibbsPartition π₀ (fun _ ↦ 1) Φ)⁻¹ * (1 * Real.exp (-Φ x))
    rw [hx, hw₂_eq, neg_zero, Real.exp_zero, mul_one, one_mul, ← gibbsPartition_def, hZ, mul_inv]
    field_simp [hc_pos.ne']
  rw [hred_eq_gibbs]
  have hmain := gibbsPosterior_quad_gaussian hΓ₀ hC.inv.posSemidef (B * U_rᵀ) y_s
  rw [hmain]
  congr 1
  · rw [linearGaussianReducedMean_def, linearGaussianReducedCov_def]
    have hprec : (B * U_rᵀ)ᵀ * C⁻¹ * (B * U_rᵀ) = U_r * Bᵀ * C⁻¹ * B * U_rᵀ := by
      simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hprec]
    simp only [y_s, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same (p := 2),
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    dsimp only [B, C]
  · rw [linearGaussianReducedCov_def]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    dsimp only [B, C]

end ReducedPosterior

/-! ### 5. Bures–Wasserstein closed form and unsquared-`W_2` erratum witness -/

section BuresWasserstein

/-- Closed-form squared 2-Wasserstein distance between multivariate Gaussians (`sec:results`):
$W_2(\mathcal{N}(\mu, \Sigma), \mathcal{N}(\mu^*, \Sigma^*))^2 = \|\mu - \mu^*\|^2 +
\mathrm{Tr}[\Sigma + \Sigma^* - 2\sqrt{\sqrt{\Sigma}\Sigma^*\sqrt{\Sigma}}]$. -/
theorem wasserstein_linearGaussian_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef)
    (μ μ' : EuclideanSpace ℝ ι) :
    (TauCeti.wassersteinEDist 2 (multivariateGaussian μ S)
        (multivariateGaussian μ' S')).toReal ^ 2 =
      ‖μ - μ'‖ ^ 2 + (S + S' - 2 • CFC.sqrt (CFC.sqrt S * S' * CFC.sqrt S)).trace := by
  rw [MeasureTheory.wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hS hS' μ μ',
    TauCeti.gaussianWassersteinSq_def, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

private def fin2Basis0 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
private def fin2Basis1 : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

private lemma isOrthogonalSplit_fin2Basis : IsOrthogonalSplit fin2Basis0 fin2Basis1 := by
  rw [isOrthogonalSplit_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; norm_num [fin2Basis0, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; norm_num [fin2Basis1, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; norm_num [fin2Basis0, fin2Basis1, Matrix.mul_apply]
  · ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [fin2Basis0, fin2Basis1]

/-- Counterexample to the literal unsquared `W_2` identity in `sec:results`:
on the nontrivial 2D linear-Gaussian inverse problem ($\Gamma_0 = \Gamma = A = I_2$,
$r = s = 1$, $y^\dagger = (0, 4)$), the squared Bures–Wasserstein expression satisfies
$W_2(\pi, \pi^*)^2 \ge 4 > 1$, hence $W_2(\pi, \pi^*) \neq \|\mu - \mu^*\|^2 +
\mathrm{Tr}[\Sigma + \Sigma^* - 2\sqrt{\sqrt{\Sigma}\Sigma^*\sqrt{\Sigma}}]$. -/
theorem wasserstein_linearGaussian_unsquared_erratum :
    let Γ₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U_r : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let U_perp : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let V_s : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let y_dag : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 4]
    let piFull := bayesianPosterior (multivariateGaussian 0 Γ₀) Γ A.toEuclideanLin y_dag
    let piRed :=
      reducedPosterior (multivariateGaussian 0 Γ₀) Γ A.toEuclideanLin U_r U_perp V_s y_dag
    let μ := linearGaussianFullMean Γ₀ Γ A y_dag
    let S := linearGaussianFullCov Γ₀ Γ A
    let μ' := linearGaussianReducedMean Γ₀ Γ A U_r U_perp V_s y_dag
    let S' := linearGaussianReducedCov Γ₀ Γ A U_r U_perp V_s
    Γ₀.PosDef ∧ Γ.PosDef ∧ IsOrthogonalSplit U_r U_perp ∧ IsHalfOrthogonal V_s ∧
      (TauCeti.wassersteinEDist 2 piFull piRed).toReal ≠
        ‖μ - μ'‖ ^ 2 + (S + S' - 2 • CFC.sqrt (CFC.sqrt S * S' * CFC.sqrt S)).trace := by
  intro Γ₀ Γ A U_r U_perp V_s y_dag piFull piRed μ S μ' S'
  have hΓ₀ : Γ₀.PosDef := Matrix.PosDef.one
  have hΓ : Γ.PosDef := Matrix.PosDef.one
  have hU : IsOrthogonalSplit U_r U_perp := isOrthogonalSplit_fin2Basis
  have hV : IsHalfOrthogonal V_s := hU.halfOrthogonal_left
  refine ⟨hΓ₀, hΓ, hU, hV, ?_⟩
  have hpiFull : piFull = multivariateGaussian μ S :=
    bayesianPosterior_linearGaussian hΓ₀ hΓ.posSemidef A y_dag
  have hpiRed : piRed = multivariateGaussian μ' S' :=
    reducedPosterior_linearGaussian hΓ₀ hΓ A hU hV y_dag
  have hS : S.PosDef := posDef_linearGaussianFullCov hΓ₀ hΓ.posSemidef A
  have hS' : S'.PosDef := posDef_linearGaussianReducedCov hΓ₀ hΓ A hU hV
  have hsq : (TauCeti.wassersteinEDist 2 piFull piRed).toReal ^ 2 =
      ‖μ - μ'‖ ^ 2 + (S + S' - 2 • CFC.sqrt (CFC.sqrt S * S' * CFC.sqrt S)).trace := by
    rw [hpiFull, hpiRed]
    exact wasserstein_linearGaussian_sq_eq hS.posSemidef hS'.posSemidef μ μ'
  have htr_nn : 0 ≤ (S + S' - 2 • CFC.sqrt (CFC.sqrt S * S' * CFC.sqrt S)).trace := by
    have hnn := MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef
      hS.posSemidef hS'.posSemidef (0 : EuclideanSpace ℝ (Fin 2)) 0
    rw [TauCeti.gaussianWassersteinSq_def] at hnn
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, nsmul_eq_mul, Nat.cast_ofNat]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add] at hnn
    linarith
  have hS_eq : S = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show S = (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A)⁻¹ from linearGaussianFullCov_def Γ₀ Γ A]
    have hprec : Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [Γ₀, Γ, A, two_smul]
    rw [hprec]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hμ_1 : μ 1 = 2 := by
    rw [show μ = (S * Aᵀ * Γ⁻¹).toEuclideanLin y_dag from linearGaussianFullMean_def Γ₀ Γ A y_dag,
      hS_eq]
    simp [A, Γ, y_dag]
    norm_num
  have hμ'_1 : μ' 1 = 0 := by
    have hB : linearGaussianReducedOp Γ₀ A U_r U_perp V_s = 1 := by
      rw [linearGaussianReducedOp_def, linearGaussianCondMeanMat_def]
      have hcross : U_perpᵀ * Γ₀ * U_r = 0 := by
        ext i j; fin_cases i; fin_cases j; norm_num [U_perp, Γ₀, U_r, Matrix.mul_apply]
      rw [hcross, Matrix.zero_mul, Matrix.mul_zero, add_zero]
      ext i j; fin_cases i; fin_cases j; norm_num [V_s, A, U_r, Matrix.mul_apply]
    have hC : linearGaussianReducedNoiseCov Γ₀ Γ A U_r U_perp V_s = 1 := by
      rw [linearGaussianReducedNoiseCov_def]
      have h0 : V_sᵀ * A * U_perp = 0 := by
        ext i j; fin_cases i; fin_cases j; norm_num [V_s, A, U_perp, Matrix.mul_apply]
      rw [h0, Matrix.zero_mul, Matrix.zero_mul, add_zero]
      ext i j; fin_cases i; fin_cases j; norm_num [V_s, Γ, Matrix.mul_apply]
    have hVy : V_sᵀ.toEuclideanLin y_dag = 0 := by
      ext i; fin_cases i
      norm_num [V_s, y_dag, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [show μ' = (S' * U_r * (linearGaussianReducedOp Γ₀ A U_r U_perp V_s)ᵀ *
        (linearGaussianReducedNoiseCov Γ₀ Γ A U_r U_perp V_s)⁻¹ * V_sᵀ).toEuclideanLin y_dag
      from linearGaussianReducedMean_def Γ₀ Γ A U_r U_perp V_s y_dag,
      Matrix.toLpLin_mul_same (p := 2), LinearMap.comp_apply, hVy, map_zero]
    rfl
  have hnorm_ge : 4 ≤ ‖μ - μ'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h1 : ‖(μ - μ') 1‖ ^ 2 = 4 := by
      simp only [PiLp.sub_apply, hμ_1, hμ'_1, sub_zero,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith [sq_nonneg ‖(μ - μ') 0‖]
  intro hbad
  rw [← hsq] at hbad
  have hd_ge : 4 ≤ (TauCeti.wassersteinEDist 2 piFull piRed).toReal ^ 2 := by linarith
  have h01 : (TauCeti.wassersteinEDist 2 piFull piRed).toReal *
      ((TauCeti.wassersteinEDist 2 piFull piRed).toReal - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h01 with h0 | h1
  · rw [h0] at hd_ge; norm_num at hd_ge
  · have heq1 : (TauCeti.wassersteinEDist 2 piFull piRed).toReal = 1 := sub_eq_zero.mp h1
    rw [heq1] at hd_ge; norm_num at hd_ge

end BuresWasserstein

/-! ### 6. Joint non-vacuity witness for standing assumptions (`ass:prior`, `ass:joint`) -/

section NonVacuityWitness

/-- Explicit correlated 2D linear-Gaussian inverse problem simultaneously inhabiting
`Γ₀.PosDef` (with nonzero off-diagonal correlation), `Γ.PosDef`, `A ≠ 0`, nontrivial orthogonal
splittings `[U_r, U_perp]` and `[V_s, V_perp]`, `JointSubspaceLSI`, and `PriorSubspaceLSI`. -/
theorem exists_jointSubspaceLSI_linearGaussian_witness :
    ∃ (Γ₀ Γ A : Matrix (Fin 2) (Fin 2) ℝ)
      (U_r U_perp V_s V_perp : Matrix (Fin 2) (Fin 1) ℝ) (C : ℝ),
      Γ₀.PosDef ∧ Γ₀ 0 1 ≠ 0 ∧ Γ.PosDef ∧ A ≠ 0 ∧
        IsOrthogonalSplit U_r U_perp ∧ IsOrthogonalSplit V_s V_perp ∧ 0 < C ∧
        let _ : IsFiniteMeasure
            (bayesianJointMeasure (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) Γ₀) Γ
              A.toEuclideanLin) :=
          let _ : IsProbabilityMeasure
              (bayesianJointMeasure (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) Γ₀) Γ
                A.toEuclideanLin) :=
            isProbabilityMeasure_bayesianJointMeasure
              (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) Γ₀) Γ
              A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
          inferInstance
        JointSubspaceLSI (multivariateGaussian 0 Γ₀) Γ A.toEuclideanLin C ∧
          PriorSubspaceLSI (multivariateGaussian 0 Γ₀) C := by
  let Γ₀ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hΓ₀ : Γ₀.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Γ₀]
    · have hq : star x ⬝ᵥ (Γ₀ *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Γ₀,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      rw [hq]
      by_contra hle
      push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hcorr : Γ₀ 0 1 ≠ 0 := by norm_num [Γ₀]
  have hΓ : Γ.PosDef := Matrix.PosDef.one
  have hA : A ≠ 0 := one_ne_zero
  let covJ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks Γ₀ (Γ₀ * Aᵀ) (A * Γ₀) (A * Γ₀ * Aᵀ + Γ)
  have hC_pos : 0 < ‖covJ‖ := by
    rw [norm_pos_iff]
    intro h0
    have h00 := congrFun (congrFun h0 (Sum.inl 0)) (Sum.inl 0)
    norm_num [covJ, Γ₀] at h00
  have hA_meas : Measurable A.toEuclideanLin :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  let _ : IsFiniteMeasure (bayesianJointMeasure (multivariateGaussian 0 Γ₀) Γ A.toEuclideanLin) :=
    let _ : IsProbabilityMeasure
        (bayesianJointMeasure (multivariateGaussian 0 Γ₀) Γ A.toEuclideanLin) :=
      isProbabilityMeasure_bayesianJointMeasure (multivariateGaussian 0 Γ₀) Γ hA_meas
    inferInstance
  have hjoint : JointSubspaceLSI (multivariateGaussian 0 Γ₀) Γ A.toEuclideanLin ‖covJ‖ := by
    have hA0_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ A.toEuclideanLin x + 0) := by
      fun_prop
    let _ : IsFiniteMeasure
        (bayesianJointMeasure (multivariateGaussian 0 Γ₀) Γ (fun x ↦ A.toEuclideanLin x + 0)) :=
      let _ : IsProbabilityMeasure
          (bayesianJointMeasure (multivariateGaussian 0 Γ₀) Γ (fun x ↦ A.toEuclideanLin x + 0)) :=
        isProbabilityMeasure_bayesianJointMeasure (multivariateGaussian 0 Γ₀) Γ hA0_meas
      inferInstance
    have h := jointSubspaceLSI_linear_gaussian (0 : EuclideanSpace ℝ (Fin 2))
      hΓ₀.posSemidef hΓ.posSemidef A 0
    simpa only [add_zero] using h
  have hprior : PriorSubspaceLSI (multivariateGaussian 0 Γ₀) ‖covJ‖ :=
    hjoint.priorSubspaceLSI hA_meas
  exact ⟨Γ₀, Γ, A, fin2Basis0, fin2Basis1, fin2Basis0, fin2Basis1, ‖covJ‖,
    hΓ₀, hcorr, hΓ, hA, isOrthogonalSplit_fin2Basis, isOrthogonalSplit_fin2Basis,
    hC_pos, hjoint, hprior⟩

end NonVacuityWitness

end Papers.arxiv_2605_21717
