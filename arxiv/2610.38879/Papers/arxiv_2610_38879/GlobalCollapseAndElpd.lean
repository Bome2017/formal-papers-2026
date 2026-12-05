module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, David Kohns,
   Eric Yanchenko, Shonosuke Sugasawa, Kaoru Irie, Aki Vehtari, and Paul-Christian Bürkner,
   "Proximal R2 Priors for Structured Variance Allocation", arXiv:2610.38879 (v1),
   https://arxiv.org/abs/2610.38879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38879.ConstraintsAndPrior
public import PaperLib.Statistics.Bayesian.RidgePrecision
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Global-Scale Collapse, Predictive Loss, and Interaction Witnesses

Formalizes Section 4.3 (`prop:collapse`) and Appendix C.5 (`app:predictive-loss`) of
*Proximal R2 Priors for Structured Variance Allocation* (`arXiv:2610.38879v1`), together with
concrete intended-domain interaction collapse and block-diagonal predictive-loss witnesses:

- `condRegPosterior_eq_multivariateGaussian`: conjugate Gaussian conditional posterior law and
  `\sigma^2`-independence of `condPostMean`;
- `norm_condPostMean_le`, `norm_olsBeta_sub_condPostMean_ge`, and
  `globalScaleCollapse_uniform_threshold`: uniform global-scale collapse inequalities;
- `integral_sq_sub_inner_eq`, `elpd_eq`, `deltaElpd_eq`, `deltaElpd_eq_sum_blocks`: held-out
  prediction error, exact ELPD, and additive block-diagonal decomposition;
- `collapseWitness_interaction_collapse` and `elpdWitness_block_decomposition`: concrete witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2610_38879

private lemma empSecondMoment_eq {n : ℕ} {ι : Type*} (Z : Matrix (Fin n) ι ℝ) (j : ι) :
    empSecondMoment Z j = (n : ℝ)⁻¹ * ∑ i : Fin n, Z i j ^ 2 := rfl

private lemma deltaElpd_unfold (elpdModel elpdBaseline : ℝ) :
    deltaElpd elpdModel elpdBaseline = elpdModel - elpdBaseline := rfl

private lemma mem_heredityConstraintSet_eq {p : ℕ} {η : EuclideanSpace ℝ (MainOrInter p)} :
    η ∈ heredityConstraintSet p ↔ ∀ jk : {jk : Fin p × Fin p // jk.1 < jk.2},
      η (Sum.inr jk) ≤ (1 / 2 : ℝ) * (η (Sum.inl jk.1.1) + η (Sum.inl jk.1.2)) := Iff.rfl

private lemma toEuclideanLin_inner_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ⟪x, A.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _hi ↦ mul_comm _ _

private lemma toEuclideanLin_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Z : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) (β : EuclideanSpace ℝ κ) :
    ‖y - Z.toEuclideanLin β‖ ^ 2 = (y.ofLp - Z *ᵥ β.ofLp) ⬝ᵥ (y.ofLp - Z *ᵥ β.ofLp) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    Matrix.toLpLin_apply, dotProduct, Pi.sub_apply]

private lemma smul_inv_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Matrix κ κ ℝ}
    (hP : IsUnit P.det) {c : ℝ} (hc : c ≠ 0) : (c • P⁻¹)⁻¹ = c⁻¹ • P :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul P hP]

section GlobalScaleCollapse

/-- Diagonal ridge precision weights `\psi_j^{-2} = \rho_j / (\phi_j \omega^2)` (`prop:collapse`).
-/
def ridgeWeights {κ : Type*} (ωSq : ℝ) (ρ : κ → ℝ) (φ : EuclideanSpace ℝ κ) (j : κ) : ℝ :=
  ρ j / (φ j * ωSq)

@[simp]
lemma ridgeWeights_apply {κ : Type*} (ωSq : ℝ) (ρ : κ → ℝ) (φ : EuclideanSpace ℝ κ) (j : κ) :
    ridgeWeights ωSq ρ φ j = ρ j / (φ j * ωSq) := rfl

lemma ridgeWeights_pos {κ : Type*} {ωSq : ℝ} {ρ : κ → ℝ} {φ : EuclideanSpace ℝ κ}
    (hω : 0 < ωSq) (hρ : ∀ j, 0 < ρ j) (hφ : ∀ j, 0 < φ j) (j : κ) :
    0 < ridgeWeights ωSq ρ φ j := div_pos (hρ j) (mul_pos (hφ j) hω)

/-- Conditional posterior mean `\bar{\beta} = (Z^\top Z + D^{-1})^{-1} Z^\top y` (`prop:collapse`).
-/
def condPostMean {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Z : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) (ωSq : ℝ) (ρ : κ → ℝ)
    (φ : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (ridgeMean Z (ridgeWeights ωSq ρ φ) y)

/-- Ordinary least-squares estimator `\hat{\beta}^{\mathrm{ols}} = (Z^\top Z)^{-1} Z^\top y`
(`prop:collapse`). -/
def olsBeta {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Z : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (multipleOlsEstimate Z y)

/-- Conditional posterior of `\beta` given `(y, \omega^2, \phi, \sigma^2)` under Gaussian
likelihood `y \mid \beta, \sigma^2 \sim \mathsf{Normal}(Z\beta, \sigma^2 I)` and normal
scale-mixture prior `normalScaleMixtureMeasure \sigma^2 (\phi_j \omega^2 / \rho_j)`
(`prop:collapse`). -/
def condRegPosterior {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Z : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) (σSq ωSq : ℝ) (ρ : κ → ℝ)
    (φ : EuclideanSpace ℝ κ) : Measure (EuclideanSpace ℝ κ) :=
  let prior := normalScaleMixtureMeasure σSq (fun j ↦ φ j * ωSq / ρ j)
  let lik : EuclideanSpace ℝ κ → ℝ≥0∞ :=
    fun β ↦ ENNReal.ofReal (Real.exp (-‖y - Z.toEuclideanLin β‖ ^ 2 / (2 * σSq)))
  (∫⁻ β, lik β ∂prior)⁻¹ • prior.withDensity lik

/-- Exact conjugate conditional posterior law (`prop:collapse`):
`\beta \mid y, \omega^2, \phi, \sigma^2 \sim \mathsf{Normal}(\bar{\beta},`
`\sigma^2 (Z^\top Z + D^{-1})^{-1})`, so `\bar{\beta}` is independent of `\sigma^2`. -/
theorem condRegPosterior_eq_multivariateGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (Z : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) {σSq ωSq : ℝ}
    (hσ : 0 < σSq) (hω : 0 < ωSq) {ρ : κ → ℝ} (hρ : ∀ j, 0 < ρ j)
    {φ : EuclideanSpace ℝ κ} (hφ : ∀ j, 0 < φ j) :
    condRegPosterior Z y σSq ωSq ρ φ =
        multivariateGaussian (condPostMean Z y ωSq ρ φ)
          (σSq • (ridgePrecision Z (ridgeWeights ωSq ρ φ))⁻¹) ∧
      ∫ β, β ∂condRegPosterior Z y σSq ωSq ρ φ = condPostMean Z y ωSq ρ φ := by
  let ψ : κ → ℝ := fun j ↦ φ j * ωSq / ρ j
  let w : κ → ℝ := ridgeWeights ωSq ρ φ
  have hw := ridgeWeights_pos hω hρ hφ
  let S0 : Matrix κ κ ℝ := normalScaleMixtureCov σSq ψ
  have hS0 := normalScaleMixtureCov_posDef hσ fun j ↦ div_pos (mul_pos (hφ j) hω) (hρ j)
  let A : Matrix κ κ ℝ := ridgePrecision Z w
  have hA := posDef_ridgePrecision Z hw
  let SPost : Matrix κ κ ℝ := σSq • A⁻¹
  have hSPost := hA.inv.smul hσ
  have hS0_inv : S0⁻¹ = σSq⁻¹ • Matrix.diagonal w := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [S0]; rw [normalScaleMixtureCov_def, Matrix.mul_smul, Matrix.diagonal_mul_diagonal]
    ext j k; by_cases hjk : j = k
    · subst hjk; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        smul_eq_mul, w, ψ, ridgeWeights_apply]
      field_simp [hσ.ne', (hφ j).ne', hω.ne', (hρ j).ne']
    · simp [hjk]
  have hSPost_inv : SPost⁻¹ = σSq⁻¹ • A :=
    smul_inv_eq (isUnit_iff_ne_zero.mpr hA.det_pos.ne') hσ.ne'
  let μPost : EuclideanSpace ℝ κ := condPostMean Z y ωSq ρ φ
  let rss : ℝ := ridgeRss Z w y
  let C0 : ℝ := (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * S0.det ^ (-(1 : ℝ) / 2)
  let C1 : ℝ := (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * SPost.det ^ (-(1 : ℝ) / 2)
  have hC1_pos : 0 < C1 := mul_pos (by positivity) (Real.rpow_pos_of_pos hSPost.det_pos _)
  let K : ℝ := C0 / C1 * Real.exp (-rss / (2 * σSq))
  have hK_pos : 0 < K := mul_pos (div_pos
    (mul_pos (by positivity) (Real.rpow_pos_of_pos hS0.det_pos _)) hC1_pos) (Real.exp_pos _)
  let lik : EuclideanSpace ℝ κ → ℝ≥0∞ :=
    fun β ↦ ENNReal.ofReal (Real.exp (-‖y - Z.toEuclideanLin β‖ ^ 2 / (2 * σSq)))
  have hlik_meas : Measurable lik := Measurable.ennreal_ofReal <|
    Real.continuous_exp.measurable.comp
      (((continuous_const.sub Z.toEuclideanLin.continuous_of_finiteDimensional).norm.pow
        2).measurable.neg.div_const (2 * σSq))
  have hdens_eq : ∀ β : EuclideanSpace ℝ κ, multivariateGaussianPDF 0 S0 β * lik β =
      ENNReal.ofReal K * multivariateGaussianPDF μPost SPost β := fun β ↦ by
    rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def]; dsimp only [lik]
    rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg 0 S0 β), ← ENNReal.ofReal_mul
      hK_pos.le]
    refine congrArg ENNReal.ofReal ?_
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
    have hq0 : ⟪β - 0, S0⁻¹.toEuclideanLin (β - 0)⟫ =
        σSq⁻¹ * (β.ofLp ⬝ᵥ (Matrix.diagonal w *ᵥ β.ofLp)) := by
      rw [sub_zero, hS0_inv, toEuclideanLin_inner_apply, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    have hq1 : ⟪β - μPost, SPost⁻¹.toEuclideanLin (β - μPost)⟫ =
        σSq⁻¹ * ((β.ofLp - ridgeMean Z w y) ⬝ᵥ (A *ᵥ (β.ofLp - ridgeMean Z w y))) := by
      rw [hSPost_inv, toEuclideanLin_inner_apply, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]; rfl
    have hdiv : ∀ a : ℝ, -(σSq⁻¹ * a) / 2 = (-a) / (2 * σSq) := fun a ↦ by field_simp [hσ.ne']
    have hnum : -(β.ofLp ⬝ᵥ (Matrix.diagonal w *ᵥ β.ofLp)) +
          -((y.ofLp - Z *ᵥ β.ofLp) ⬝ᵥ (y.ofLp - Z *ᵥ β.ofLp)) =
        -rss + -((β.ofLp - ridgeMean Z w y) ⬝ᵥ (A *ᵥ (β.ofLp - ridgeMean Z w y))) := by
      linarith [ridge_completion_of_square Z hw y β.ofLp]
    have hexp : -⟪β - 0, S0⁻¹.toEuclideanLin (β - 0)⟫ / 2 +
          (-‖y - Z.toEuclideanLin β‖ ^ 2 / (2 * σSq)) =
        (-rss / (2 * σSq)) + (-⟪β - μPost, SPost⁻¹.toEuclideanLin (β - μPost)⟫ / 2) := by
      rw [hq0, hq1, toEuclideanLin_norm_sq, hdiv, hdiv, ← add_div, ← add_div, hnum]
    have hK : K * C1 = C0 * Real.exp (-rss / (2 * σSq)) := by
      dsimp only [K]; rw [mul_right_comm, div_mul_cancel₀ _ hC1_pos.ne']
    rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add, ← mul_assoc]
    dsimp only
    change C0 * Real.exp (-rss / (2 * σSq)) *
        Real.exp (-⟪β - μPost, SPost⁻¹.toEuclideanLin (β - μPost)⟫ / 2) =
      K * (C1 * Real.exp (-⟪β - μPost, SPost⁻¹.toEuclideanLin (β - μPost)⟫ / 2))
    rw [← hK, mul_assoc]
  have hwd : (normalScaleMixtureMeasure σSq ψ).withDensity lik =
      ENNReal.ofReal K • multivariateGaussian μPost SPost := by
    rw [normalScaleMixtureMeasure_def, multivariateGaussian_eq_withDensity hS0,
      ← withDensity_mul volume (measurable_multivariateGaussianPDF 0 S0) hlik_meas,
      show multivariateGaussianPDF 0 S0 * lik =
        ENNReal.ofReal K • multivariateGaussianPDF μPost SPost from funext hdens_eq,
      withDensity_smul (ENNReal.ofReal K) (measurable_multivariateGaussianPDF μPost SPost),
      multivariateGaussian_eq_withDensity hSPost μPost]
  have hmass : ∫⁻ β, lik β ∂normalScaleMixtureMeasure σSq ψ = ENNReal.ofReal K := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwd, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
  have hpost : condRegPosterior Z y σSq ωSq ρ φ = multivariateGaussian μPost SPost := by
    change (∫⁻ β, lik β ∂normalScaleMixtureMeasure σSq ψ)⁻¹ •
      (normalScaleMixtureMeasure σSq ψ).withDensity lik = multivariateGaussian μPost SPost
    rw [hmass, hwd, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hK_pos).ne' ENNReal.ofReal_ne_top, one_smul]
  exact ⟨hpost, by rw [hpost, integral_id_multivariateGaussian]⟩

/-- Any matrix over a nonempty domain with injective `mulVec` has strictly positive Euclidean
operator norm. -/
theorem l2_opNorm_pos_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [DecidableEq κ] {Z : Matrix ι κ ℝ} (hZ : Function.Injective Z.mulVec) : 0 < ‖Z‖ := by
  obtain ⟨j0⟩ := ‹Nonempty κ›
  let e : EuclideanSpace ℝ κ := EuclideanSpace.single j0 (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  have hZe_ne : Z.toEuclideanLin e ≠ 0 := fun h0 ↦ by
    have he0 : e = 0 := WithLp.ofLp_injective 2 <| hZ <| by
      simpa [Matrix.mulVec_zero] using congrArg WithLp.ofLp h0
    rw [he0, norm_zero] at he_norm; exact zero_ne_one he_norm
  have hle : ‖Z.toEuclideanLin e‖ ≤ ‖Z‖ * ‖e‖ := by
    simpa [Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec Z e
  exact (norm_pos_iff.mpr hZe_ne).trans_le (by rwa [he_norm, mul_one] at hle)

private lemma inv_le_ridgeWeights {κ : Type*} [Fintype κ] [Nonempty κ] {ωSq : ℝ}
    (hω : 0 < ωSq) {ρ : κ → ℝ} (hρ : ∀ j, 0 < ρ j) {φ : EuclideanSpace ℝ κ}
    (hφ_pos : ∀ j, 0 < φ j) (hφ_sum : ∑ j, φ j = 1) (j : κ) :
    (ωSq / Finset.univ.inf' Finset.univ_nonempty ρ)⁻¹ ≤ ridgeWeights ωSq ρ φ j := by
  have hφ_le : φ j ≤ 1 := hφ_sum ▸
    Finset.single_le_sum (fun k _hk ↦ (hφ_pos k).le) (Finset.mem_univ j)
  rw [inv_div, ridgeWeights_apply]
  exact div_le_div₀ (hρ j).le (Finset.inf'_le ρ (Finset.mem_univ j))
    (mul_pos (hφ_pos j) hω) (mul_le_of_le_one_left hω.le hφ_le)

private lemma gramMatrix_norm_eq_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Z : Matrix ι κ ℝ) : ‖gramMatrix Z‖ = ‖Z‖ ^ 2 := by
  rw [gramMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial Z,
    Matrix.l2_opNorm_conjTranspose_mul_self, sq]

private lemma norm_gramMatrix_toEuclideanLin_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (Z : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ‖(gramMatrix Z).toEuclideanLin x‖ ≤ ‖Z‖ ^ 2 * ‖x‖ := by
  rw [← gramMatrix_norm_eq_sq Z]
  simpa [Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec (gramMatrix Z) x

private lemma ridgePrecision_mulVec_condPostMean {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {Z : Matrix ι κ ℝ} (hZ : Function.Injective Z.mulVec)
    (y : EuclideanSpace ℝ ι) {ωSq : ℝ} (hω : 0 < ωSq) {ρ : κ → ℝ} (hρ : ∀ j, 0 < ρ j)
    {φ : EuclideanSpace ℝ κ} (hφ : ∀ j, 0 < φ j) :
    ridgePrecision Z (ridgeWeights ωSq ρ φ) *ᵥ (condPostMean Z y ωSq ρ φ).ofLp =
      gramMatrix Z *ᵥ (olsBeta Z y).ofLp := by
  have hA := posDef_ridgePrecision Z (ridgeWeights_pos hω hρ hφ)
  have hAA : ridgePrecision Z (ridgeWeights ωSq ρ φ) *
      (ridgePrecision Z (ridgeWeights ωSq ρ φ))⁻¹ = 1 :=
    (ridgePrecision Z (ridgeWeights ωSq ρ φ)).mul_nonsing_inv
      (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hG := (isUnit_det_gramMatrix_iff_injective Z).mpr hZ
  rw [condPostMean, WithLp.ofLp_toLp, ridgeMean_def, Matrix.mulVec_mulVec, hAA,
    Matrix.one_mulVec, olsBeta, WithLp.ofLp_toLp]
  exact (gramMatrix_mulVec_multipleOlsEstimate hG y).symm

/-- Global-scale collapse upper bound on `‖\bar{\beta}‖_2` (`prop:collapse`), uniformly over `\phi`
in the open simplex. -/
theorem norm_condPostMean_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]
    {Z : Matrix ι κ ℝ} (hZ : Function.Injective Z.mulVec) (y : EuclideanSpace ℝ ι)
    {ωSq : ℝ} (hω : 0 < ωSq) {ρ : κ → ℝ} (hρ : ∀ j, 0 < ρ j)
    {φ : EuclideanSpace ℝ κ} (hφ_pos : ∀ j, 0 < φ j) (hφ_sum : ∑ j, φ j = 1) :
    ‖condPostMean Z y ωSq ρ φ‖ ≤
      ‖Z‖ ^ 2 * (ωSq / Finset.univ.inf' Finset.univ_nonempty ρ) * ‖olsBeta Z y‖ := by
  let c : ℝ := ωSq / Finset.univ.inf' Finset.univ_nonempty ρ
  have hc : 0 < c := div_pos hω ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _hj ↦ hρ j)
  let u := condPostMean Z y ωSq ρ φ
  let v := (gramMatrix Z).toEuclideanLin (olsBeta Z y)
  have hPu : (ridgePrecision Z (ridgeWeights ωSq ρ φ)).toEuclideanLin u = v := by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toLpLin_apply, u, v] using ridgePrecision_mulVec_condPostMean hZ y hω hρ hφ_pos
  have hray : c⁻¹ * ‖u‖ ^ 2 ≤ ⟪u, v⟫ := by
    rw [← hPu, toEuclideanLin_inner_apply, ridgePrecision_def, Matrix.add_mulVec, dotProduct_add,
      ← gramMatrix_def]
    have hgram_nn := dotProduct_gramMatrix_mulVec_nonneg Z u.ofLp
    have hdiag_ge : c⁻¹ * ‖u‖ ^ 2 ≤
        u.ofLp ⬝ᵥ (Matrix.diagonal (ridgeWeights ωSq ρ φ) *ᵥ u.ofLp) := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_le_sum fun j _hj ↦ ?_
      have hw_ge := inv_le_ridgeWeights hω hρ hφ_pos hφ_sum j
      nlinarith [sq_nonneg (u j)]
    linarith
  have hu_le_cv : ‖u‖ ≤ c * ‖v‖ := by
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
    · rw [← hu0]; exact mul_nonneg hc.le (norm_nonneg v)
    · have hinv_le : c⁻¹ * ‖u‖ ≤ ‖v‖ := (mul_le_mul_iff_right₀ hu_pos).mp <|
        (show ‖u‖ * (c⁻¹ * ‖u‖) = c⁻¹ * ‖u‖ ^ 2 by ring).symm ▸
          hray.trans (real_inner_le_norm u v)
      calc ‖u‖ = c * (c⁻¹ * ‖u‖) := by field_simp [hc.ne']
        _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_left hinv_le hc.le
  calc ‖u‖ ≤ c * ‖v‖ := hu_le_cv
    _ ≤ c * (‖Z‖ ^ 2 * ‖olsBeta Z y‖) :=
        mul_le_mul_of_nonneg_left (norm_gramMatrix_toEuclideanLin_le Z (olsBeta Z y)) hc.le
    _ = ‖Z‖ ^ 2 * c * ‖olsBeta Z y‖ := by ring

/-- Global-scale collapse lower bound on `‖\hat{\beta}^{\mathrm{ols}} - \bar{\beta}‖_2`
(`prop:collapse`), uniformly over `\phi` in the open simplex. -/
theorem norm_olsBeta_sub_condPostMean_ge {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [DecidableEq κ] {Z : Matrix ι κ ℝ} (hZ : Function.Injective Z.mulVec)
    (y : EuclideanSpace ℝ ι) {ωSq : ℝ} (hω : 0 < ωSq) {ρ : κ → ℝ} (hρ : ∀ j, 0 < ρ j)
    {φ : EuclideanSpace ℝ κ} (hφ_pos : ∀ j, 0 < φ j) (hφ_sum : ∑ j, φ j = 1) :
    ‖olsBeta Z y‖ / (1 + ‖Z‖ ^ 2 * ωSq / Finset.univ.inf' Finset.univ_nonempty ρ) ≤
      ‖olsBeta Z y - condPostMean Z y ωSq ρ φ‖ := by
  let ρMin := Finset.univ.inf' Finset.univ_nonempty ρ
  have hρMin : 0 < ρMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _hj ↦ hρ j
  let c : ℝ := ωSq / ρMin
  have hc : 0 < c := div_pos hω hρMin
  let u := condPostMean Z y ωSq ρ φ
  let b := olsBeta Z y
  let r := b - u
  let D : Matrix κ κ ℝ := Matrix.diagonal fun j ↦ (ridgeWeights ωSq ρ φ j)⁻¹
  have hPu := ridgePrecision_mulVec_condPostMean hZ y hω hρ hφ_pos
  have hdiag_u : Matrix.diagonal (ridgeWeights ωSq ρ φ) *ᵥ u.ofLp = gramMatrix Z *ᵥ r.ofLp := by
    rw [ridgePrecision_def, Matrix.add_mulVec, ← gramMatrix_def] at hPu
    change _ = gramMatrix Z *ᵥ (b.ofLp - u.ofLp); rw [Matrix.mulVec_sub]; ext j
    have hj := congrFun hPu j; simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢; linarith
  have hu_eq : u = D.toEuclideanLin ((gramMatrix Z).toEuclideanLin r) := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, ← hdiag_u, Matrix.mulVec_mulVec,
      Matrix.diagonal_mul_diagonal]
    have hD_id : (Matrix.diagonal fun j ↦ (ridgeWeights ωSq ρ φ j)⁻¹ * ridgeWeights ωSq ρ φ j) =
        1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext j
      exact inv_mul_cancel₀ (ridgeWeights_pos hω hρ hφ_pos j).ne'
    rw [hD_id, Matrix.one_mulVec]
  have hD_norm : ‖D‖ ≤ c := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hc.le]; intro j
    rw [Real.norm_of_nonneg (inv_pos.mpr (ridgeWeights_pos hω hρ hφ_pos j)).le]
    exact (inv_anti₀ (inv_pos.mpr hc) (inv_le_ridgeWeights hω hρ hφ_pos hφ_sum j)).trans_eq
      (inv_inv c)
  have hu_le : ‖u‖ ≤ c * (‖Z‖ ^ 2 * ‖r‖) := by
    rw [hu_eq]
    have h1 : ‖D.toEuclideanLin ((gramMatrix Z).toEuclideanLin r)‖ ≤
        ‖D‖ * ‖(gramMatrix Z).toEuclideanLin r‖ := by
      simpa [Matrix.toLpLin_apply] using
        Matrix.l2_opNorm_mulVec D ((gramMatrix Z).toEuclideanLin r)
    exact h1.trans
      (mul_le_mul hD_norm (norm_gramMatrix_toEuclideanLin_le Z r) (norm_nonneg _) hc.le)
  have htri : ‖b‖ ≤ ‖r‖ + ‖u‖ := by simpa only [r, sub_add_cancel] using norm_add_le (b - u) u
  have hb_le : ‖b‖ ≤ (1 + ‖Z‖ ^ 2 * ωSq / ρMin) * ‖r‖ := by
    nlinarith [show c * (‖Z‖ ^ 2 * ‖r‖) = (‖Z‖ ^ 2 * ωSq / ρMin) * ‖r‖ by dsimp only [c]; ring]
  exact (div_le_iff₀' (by positivity : 0 < 1 + ‖Z‖ ^ 2 * ωSq / ρMin)).mpr hb_le

/-- Uniform global-scale collapse threshold (`prop:collapse`): for `\varepsilon \in (0, 1)`,
`\omega^2 \le (1 - \varepsilon)\rho_{\min} / (\varepsilon \Lambda_{\max}^2(Z))` implies
`‖\hat{\beta}^{\mathrm{ols}} - \bar{\beta}‖_2 \ge \varepsilon ‖\hat{\beta}^{\mathrm{ols}}‖_2`
uniformly over `\phi` in the open simplex. -/
theorem globalScaleCollapse_uniform_threshold {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [DecidableEq κ] {Z : Matrix ι κ ℝ} (hZ : Function.Injective Z.mulVec)
    (y : EuclideanSpace ℝ ι) {ωSq : ℝ} (hω : 0 < ωSq) {ρ : κ → ℝ} (hρ : ∀ j, 0 < ρ j)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hω_le : ωSq ≤ (1 - ε) * Finset.univ.inf' Finset.univ_nonempty ρ / (ε * ‖Z‖ ^ 2)) :
    ∀ φ : EuclideanSpace ℝ κ, (∀ j, 0 < φ j) → ∑ j, φ j = 1 →
      ε * ‖olsBeta Z y‖ ≤ ‖olsBeta Z y - condPostMean Z y ωSq ρ φ‖ := by
  intro φ hφ_pos hφ_sum
  let ρMin := Finset.univ.inf' Finset.univ_nonempty ρ
  have hρMin : 0 < ρMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _hj ↦ hρ j
  have hZpos := l2_opNorm_pos_of_injective hZ
  have hden_le : 1 + ‖Z‖ ^ 2 * ωSq / ρMin ≤ ε⁻¹ := by
    have hratio : ‖Z‖ ^ 2 * ωSq / ρMin ≤ (1 - ε) / ε := by
      calc ‖Z‖ ^ 2 * ωSq / ρMin
          ≤ ‖Z‖ ^ 2 * ((1 - ε) * ρMin / (ε * ‖Z‖ ^ 2)) / ρMin := by gcongr
        _ = (1 - ε) / ε := by field_simp [hε.1.ne', hZpos.ne', hρMin.ne']
    linarith [show 1 + (1 - ε) / ε = ε⁻¹ by field_simp [hε.1.ne']; ring]
  have hinv_le : ε ≤ (1 + ‖Z‖ ^ 2 * ωSq / ρMin)⁻¹ :=
    (inv_inv ε).symm ▸ inv_anti₀ (by positivity) hden_le
  have hmul : ε * ‖olsBeta Z y‖ ≤ ‖olsBeta Z y‖ / (1 + ‖Z‖ ^ 2 * ωSq / ρMin) := by
    rw [div_eq_mul_inv, mul_comm _ (1 + ‖Z‖ ^ 2 * ωSq / ρMin)⁻¹]
    exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
  exact hmul.trans (norm_olsBeta_sub_condPostMean_ge hZ y hω hρ hφ_pos hφ_sum)

end GlobalScaleCollapse

section PredictiveLossAndElpd

/-- Population second-moment matrix `\Sigma_{ij} = \mathbb{E}[\tilde{z}_i \tilde{z}_j]`
(`app:predictive-loss`). -/
def secondMomentMatrix {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (zTilde : Ω → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, zTilde ω i * zTilde ω j ∂P

@[simp]
lemma secondMomentMatrix_apply {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (zTilde : Ω → EuclideanSpace ℝ ι) (i j : ι) :
    secondMomentMatrix P zTilde i j = ∫ ω, zTilde ω i * zTilde ω j ∂P := rfl

/-- Expected log predictive density `\mathrm{ELPD}(\hat{\beta})` (`app:predictive-loss`). -/
def elpd {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω)
    (zTilde : Ω → EuclideanSpace ℝ ι) (yTilde : Ω → ℝ) (σSq : ℝ≥0)
    (βHat : EuclideanSpace ℝ ι) : ℝ :=
  ∫ ω, Real.log (gaussianPDFReal ⟪zTilde ω, βHat⟫ σSq (yTilde ω)) ∂P

/-- Coordinate restriction of `v : EuclideanSpace ℝ ι` to block `S : Finset ι`. -/
def blockVec {ι : Type*} (S : Finset ι) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun i : S ↦ v i.1

@[simp]
lemma blockVec_apply {ι : Type*} (S : Finset ι) (v : EuclideanSpace ℝ ι) (i : S) :
    blockVec S v i = v i.1 := rfl

/-- Principal submatrix `M_{S, S}` of `M : Matrix ι ι ℝ` on block `S : Finset ι`. -/
def blockMatrix {ι : Type*} (S : Finset ι) (M : Matrix ι ι ℝ) : Matrix S S ℝ :=
  M.submatrix Subtype.val Subtype.val

@[simp]
lemma blockMatrix_apply {ι : Type*} (S : Finset ι) (M : Matrix ι ι ℝ) (i j : S) :
    blockMatrix S M i j = M i.1 j.1 := rfl

private lemma memLp_inner_const_of_memLp {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {zTilde : Ω → EuclideanSpace ℝ ι} (hZ : MemLp zTilde 2 P)
    (v : EuclideanSpace ℝ ι) : MemLp (fun ω ↦ ⟪zTilde ω, v⟫) 2 P := by
  rw [show (fun ω ↦ ⟪zTilde ω, v⟫) = ∑ i : ι, (fun ω ↦ v i * zTilde ω i) from
    funext fun ω ↦ by simp [PiLp.inner_apply, Finset.sum_apply]]
  exact memLp_finsetSum' Finset.univ fun i _hi ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hZ).const_mul (v i)

private lemma integral_inner_sq_eq_secondMoment {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {zTilde : Ω → EuclideanSpace ℝ ι}
    (hZ : MemLp zTilde 2 P) (v : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪zTilde ω, v⟫ ^ 2 ∂P = ⟪v, (secondMomentMatrix P zTilde).toEuclideanLin v⟫ := by
  have hint : ∀ i j : ι, Integrable (fun ω ↦ v i * v j * (zTilde ω i * zTilde ω j)) P :=
    fun i j ↦ (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hZ).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hZ)).const_mul _
  have hexp : (fun ω ↦ ⟪zTilde ω, v⟫ ^ 2) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, v i * v j * (zTilde ω i * zTilde ω j) := by
    ext ω
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _hi ↦ Finset.sum_congr rfl fun j _hj ↦ by ring
  rw [hexp, integral_finsetSum _ fun i _hi ↦ integrable_finsetSum _ fun j _hj ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _hj ↦ hint _ j, integral_const_mul]
  rw [toEuclideanLin_inner_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, secondMomentMatrix_apply]
  refine Finset.sum_congr rfl fun i _hi ↦ Finset.sum_congr rfl fun j _hj ↦ ?_
  change v i * v j * (∫ ω, zTilde ω i * zTilde ω j ∂P) =
    v.ofLp i * ((∫ ω, zTilde ω i * zTilde ω j ∂P) * v.ofLp j); ring

/-- Held-out expected squared prediction error (`app:predictive-loss`):
`\mathbb{E}[(\tilde{y} - \tilde{z}^\top \hat{\beta})^2] = \delta^\top \Sigma \delta + \sigma^2`,
where `\delta = \hat{\beta} - \beta^*`. -/
theorem integral_sq_sub_inner_eq {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {zTilde : Ω → EuclideanSpace ℝ ι}
    {yTilde εTilde : Ω → ℝ} {σSq : ℝ≥0} (hZ : MemLp zTilde 2 P)
    (hε : HasLaw εTilde (gaussianReal 0 σSq) P) (hindep : IndepFun zTilde εTilde P)
    (βStar βHat : EuclideanSpace ℝ ι) (hy : ∀ ω, yTilde ω = ⟪zTilde ω, βStar⟫ + εTilde ω) :
    ∫ ω, (yTilde ω - ⟪zTilde ω, βHat⟫) ^ 2 ∂P =
      ⟪βHat - βStar, (secondMomentMatrix P zTilde).toEuclideanLin (βHat - βStar)⟫ + (σSq : ℝ) := by
  let δ : EuclideanSpace ℝ ι := βHat - βStar
  have hε_mem := hε.memLp (memLp_id_gaussianReal 2)
  have hδ_mem := memLp_inner_const_of_memLp hZ δ
  have hind_δ : IndepFun (fun ω ↦ ⟪zTilde ω, δ⟫) εTilde P :=
    hindep.comp (continuous_id.inner continuous_const).measurable measurable_id
  have hcross_int : Integrable (fun ω ↦ 2 * (⟪zTilde ω, δ⟫ * εTilde ω)) P :=
    (hind_δ.integrable_mul (hδ_mem.integrable one_le_two)
      (hε_mem.integrable one_le_two)).const_mul 2
  have hε_mean : ∫ ω, εTilde ω ∂P = 0 := by rw [hε.integral_eq, integral_id_gaussianReal]
  have hcross_zero : ∫ ω, 2 * (⟪zTilde ω, δ⟫ * εTilde ω) ∂P = 0 := by
    rw [integral_const_mul]
    change 2 * ∫ ω, ((fun ω' ↦ ⟪zTilde ω', δ⟫) * εTilde) ω ∂P = 0
    rw [hind_δ.integral_mul_eq_mul_integral hδ_mem.aestronglyMeasurable hε_mem.aestronglyMeasurable,
      hε_mean, mul_zero, mul_zero]
  have hε_sq : ∫ ω, εTilde ω ^ 2 ∂P = (σSq : ℝ) := by
    have hvar : Var[εTilde; P] = (σSq : ℝ) := by rw [hε.variance_eq, variance_id_gaussianReal]
    rwa [variance_of_integral_eq_zero hε_mem.aemeasurable hε_mean] at hvar
  have hint_sum := hδ_mem.integrable_sq.add hε_mem.integrable_sq
  calc ∫ ω, (yTilde ω - ⟪zTilde ω, βHat⟫) ^ 2 ∂P
      = ∫ ω, (⟪zTilde ω, δ⟫ ^ 2 + εTilde ω ^ 2) - 2 * (⟪zTilde ω, δ⟫ * εTilde ω) ∂P := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_); dsimp only
        rw [hy ω, show ⟪zTilde ω, δ⟫ = ⟪zTilde ω, βHat⟫ - ⟪zTilde ω, βStar⟫ from
          inner_sub_right _ _ _]; ring
    _ = ∫ ω, (⟪zTilde ω, δ⟫ ^ 2 + εTilde ω ^ 2) ∂P -
          ∫ ω, 2 * (⟪zTilde ω, δ⟫ * εTilde ω) ∂P := integral_sub hint_sum hcross_int
    _ = ⟪δ, (secondMomentMatrix P zTilde).toEuclideanLin δ⟫ + (σSq : ℝ) := by
        rw [integral_add hδ_mem.integrable_sq hε_mem.integrable_sq, hcross_zero, sub_zero,
          integral_inner_sq_eq_secondMoment hZ δ, hε_sq]

/-- Exact ELPD formula (`app:predictive-loss`):
`\mathrm{ELPD}(\hat{\beta}) = -\frac{1}{2}\log(2\pi\sigma^2) - \frac{1}{2} -`
`\frac{1}{2\sigma^2}\delta^\top\Sigma\delta`, where `\delta = \hat{\beta} - \beta^*`. -/
theorem elpd_eq {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {zTilde : Ω → EuclideanSpace ℝ ι}
    {yTilde εTilde : Ω → ℝ} {σSq : ℝ≥0} (hZ : MemLp zTilde 2 P)
    (hε : HasLaw εTilde (gaussianReal 0 σSq) P) (hindep : IndepFun zTilde εTilde P)
    (hσ : 0 < σSq) (βStar βHat : EuclideanSpace ℝ ι)
    (hy : ∀ ω, yTilde ω = ⟪zTilde ω, βStar⟫ + εTilde ω) :
    elpd P zTilde yTilde σSq βHat =
      -(1 / 2 : ℝ) * Real.log (2 * π * (σSq : ℝ)) - 1 / 2 -
        (2 * (σSq : ℝ))⁻¹ *
          ⟪βHat - βStar, (secondMomentMatrix P zTilde).toEuclideanLin (βHat - βStar)⟫ := by
  have hσ_pos : (0 : ℝ) < (σSq : ℝ) := NNReal.coe_pos.mpr hσ
  have hlog_pdf : ∀ ω : Ω, Real.log (gaussianPDFReal ⟪zTilde ω, βHat⟫ σSq (yTilde ω)) =
      -(1 / 2 : ℝ) * Real.log (2 * π * (σSq : ℝ)) -
        (2 * (σSq : ℝ))⁻¹ * (yTilde ω - ⟪zTilde ω, βHat⟫) ^ 2 := fun ω ↦ by
    rw [gaussianPDFReal_def, Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
        (Real.exp_ne_zero _), Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]; ring
  have hint_sq : Integrable (fun ω ↦ (yTilde ω - ⟪zTilde ω, βHat⟫) ^ 2) P := by
    have heq : (fun ω ↦ yTilde ω - ⟪zTilde ω, βHat⟫) =
        fun ω ↦ εTilde ω - ⟪zTilde ω, βHat - βStar⟫ := by
      ext ω; rw [hy ω, inner_sub_right]; ring
    have hdiff : MemLp (fun ω ↦ yTilde ω - ⟪zTilde ω, βHat⟫) 2 P := by
      rw [heq]; exact (hε.memLp (memLp_id_gaussianReal 2)).sub (memLp_inner_const_of_memLp hZ _)
    exact hdiff.integrable_sq
  rw [elpd]; simp_rw [hlog_pdf]
  rw [integral_sub (integrable_const _) (hint_sq.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_sq_sub_inner_eq hZ hε hindep βStar βHat hy]
  have hcancel : (2 * (σSq : ℝ))⁻¹ * (σSq : ℝ) = 1 / 2 := by field_simp [hσ_pos.ne']
  linarith

/-- Exact ELPD difference identity (`app:predictive-loss`):
`\Delta\mathrm{ELPD}_m =`
`\frac{1}{2\sigma^2}(\delta_0^\top \Sigma \delta_0 - \delta_m^\top \Sigma \delta_m)`. -/
theorem deltaElpd_eq {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {zTilde : Ω → EuclideanSpace ℝ ι}
    {yTilde εTilde : Ω → ℝ} {σSq : ℝ≥0} (hZ : MemLp zTilde 2 P)
    (hε : HasLaw εTilde (gaussianReal 0 σSq) P) (hindep : IndepFun zTilde εTilde P)
    (hσ : 0 < σSq) (βStar βHatM βHat0 : EuclideanSpace ℝ ι)
    (hy : ∀ ω, yTilde ω = ⟪zTilde ω, βStar⟫ + εTilde ω) :
    deltaElpd (elpd P zTilde yTilde σSq βHatM) (elpd P zTilde yTilde σSq βHat0) =
      (2 * (σSq : ℝ))⁻¹ *
        (⟪βHat0 - βStar, (secondMomentMatrix P zTilde).toEuclideanLin (βHat0 - βStar)⟫ -
          ⟪βHatM - βStar, (secondMomentMatrix P zTilde).toEuclideanLin (βHatM - βStar)⟫) := by
  rw [deltaElpd_unfold, elpd_eq hZ hε hindep hσ βStar βHatM hy,
    elpd_eq hZ hε hindep hσ βStar βHat0 hy]; ring

private lemma inner_toEuclideanLin_eq_sum_blocks {ι γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype γ] (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι)
    (blocks : γ → Finset ι) (hdisj : ∀ g1 g2, g1 ≠ g2 → Disjoint (blocks g1) (blocks g2))
    (huniv : Finset.univ.biUnion blocks = Finset.univ)
    (hblock : ∀ g1 g2, g1 ≠ g2 → ∀ i ∈ blocks g1, ∀ j ∈ blocks g2, M i j = 0) :
    ⟪v, M.toEuclideanLin v⟫ = ∑ g : γ, ⟪blockVec (blocks g) v,
      (blockMatrix (blocks g) M).toEuclideanLin (blockVec (blocks g) v)⟫ := by
  have hsum_eq : ∀ f : ι → ℝ, ∑ i : ι, f i = ∑ g : γ, ∑ i ∈ blocks g, f i := fun f ↦ by
    rw [← Finset.sum_biUnion fun g1 _h1 g2 _h2 hne ↦ hdisj g1 g2 hne, huniv]
  rw [toEuclideanLin_inner_apply]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hsum_eq fun i ↦ ∑ j : ι, v.ofLp i * (M i j * v.ofLp j)]
  refine Finset.sum_congr rfl fun g _hg ↦ ?_
  have hinner : ∑ i ∈ blocks g, ∑ j : ι, v.ofLp i * (M i j * v.ofLp j) =
      ∑ i ∈ blocks g, ∑ j ∈ blocks g, v.ofLp i * (M i j * v.ofLp j) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hsum_eq fun j ↦ v.ofLp i * (M i j * v.ofLp j), Finset.sum_eq_single g]
    · exact fun g2 _hg2 hne ↦
        Finset.sum_eq_zero fun j hj ↦ by rw [hblock g g2 hne.symm i hi j hj, zero_mul, mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ g) hmem
  rw [hinner, toEuclideanLin_inner_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, blockMatrix_apply, blockVec_apply]
  rw [← Finset.sum_coe_sort (blocks g)
    (fun i ↦ ∑ j ∈ blocks g, v.ofLp i * (M i j * v.ofLp j))]
  exact Finset.sum_congr rfl fun i _hi ↦
    (Finset.sum_coe_sort (blocks g) (fun j ↦ v.ofLp i.1 * (M i.1 j * v.ofLp j))).symm

/-- Exact block-diagonal decomposition of `\Delta\mathrm{ELPD}` across a disjoint block partition
when `\Sigma` has zero cross-block entries (`app:predictive-loss`). -/
theorem deltaElpd_eq_sum_blocks {ι γ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {zTilde : Ω → EuclideanSpace ℝ ι} {yTilde εTilde : Ω → ℝ} {σSq : ℝ≥0}
    (hZ : MemLp zTilde 2 P) (hε : HasLaw εTilde (gaussianReal 0 σSq) P)
    (hindep : IndepFun zTilde εTilde P) (hσ : 0 < σSq)
    (βStar βHatM βHat0 : EuclideanSpace ℝ ι)
    (hy : ∀ ω, yTilde ω = ⟪zTilde ω, βStar⟫ + εTilde ω)
    (blocks : γ → Finset ι) (hdisj : ∀ g1 g2, g1 ≠ g2 → Disjoint (blocks g1) (blocks g2))
    (huniv : Finset.univ.biUnion blocks = Finset.univ)
    (hblock : ∀ g1 g2, g1 ≠ g2 → ∀ i ∈ blocks g1, ∀ j ∈ blocks g2,
      secondMomentMatrix P zTilde i j = 0) :
    deltaElpd (elpd P zTilde yTilde σSq βHatM) (elpd P zTilde yTilde σSq βHat0) =
      (2 * (σSq : ℝ))⁻¹ * ∑ g : γ,
        (⟪blockVec (blocks g) (βHat0 - βStar),
            (blockMatrix (blocks g) (secondMomentMatrix P zTilde)).toEuclideanLin
              (blockVec (blocks g) (βHat0 - βStar))⟫ -
          ⟪blockVec (blocks g) (βHatM - βStar),
            (blockMatrix (blocks g) (secondMomentMatrix P zTilde)).toEuclideanLin
              (blockVec (blocks g) (βHatM - βStar))⟫) := by
  rw [deltaElpd_eq hZ hε hindep hσ βStar βHatM βHat0 hy,
    inner_toEuclideanLin_eq_sum_blocks _ (βHat0 - βStar) blocks hdisj huniv hblock,
    inner_toEuclideanLin_eq_sum_blocks _ (βHatM - βStar) blocks hdisj huniv hblock,
    Finset.sum_sub_distrib]

end PredictiveLossAndElpd

section CollapseAndElpdWitnesses

/-- Concrete `2^2` factorial `p = 2` interaction design matrix (`Fin 4 × Fin 3`) with rows
`(x_1, x_2, x_1 x_2)`. -/
def collapseWitnessZ : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- Nonzero response vector `y = (4, 4, 0, 0)` for the `2^2` interaction design witness. -/
def collapseWitnessY : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![4, 4, 0, 0]

/-- Concrete intended-domain witness for `prop:collapse` on `collapseWitnessZ` with
`gramMatrix = 4 I_3`, `\rho_{\min} = 1`, `‖Z‖^2 = 4`, `‖\hat{\beta}^{\mathrm{ols}}‖ = 2`,
heredity-set membership on `MainOrInter 2`, and uniform collapse for `\varepsilon = 1/2` at
`\omega^2 = 1/4`. -/
theorem collapseWitness_interaction_collapse :
    Function.Injective collapseWitnessZ.mulVec ∧
      (∀ j : Fin 3, empSecondMoment collapseWitnessZ j = 1) ∧
      Finset.univ.inf' Finset.univ_nonempty (empSecondMoment collapseWitnessZ) = 1 ∧
      ‖collapseWitnessZ‖ ^ 2 = 4 ∧
      ‖olsBeta collapseWitnessZ collapseWitnessY‖ = 2 ∧
      (WithLp.toLp 2 (Sum.elim (fun _j ↦ (0 : ℝ)) (fun _jk ↦ (-1 : ℝ))) :
        EuclideanSpace ℝ (MainOrInter 2)) ∈ heredityConstraintSet 2 ∧
      ∀ φ : EuclideanSpace ℝ (Fin 3), (∀ j, 0 < φ j) → ∑ j, φ j = 1 →
        ‖condPostMean collapseWitnessZ collapseWitnessY (1 / 4)
            (empSecondMoment collapseWitnessZ) φ‖ ≤ 2 ∧
          (1 : ℝ) ≤ ‖olsBeta collapseWitnessZ collapseWitnessY -
            condPostMean collapseWitnessZ collapseWitnessY (1 / 4)
              (empSecondMoment collapseWitnessZ) φ‖ := by
  have hgram : gramMatrix collapseWitnessZ = Matrix.diagonal fun _j : Fin 3 ↦ (4 : ℝ) := by
    ext j k; rw [gramMatrix_apply, Matrix.diagonal_apply]
    fin_cases j <;> fin_cases k <;> norm_num [collapseWitnessZ, Fin.sum_univ_four]
  have hinj := (posDef_gramMatrix_iff_injective collapseWitnessZ).mp
    (hgram ▸ Matrix.PosDef.diagonal fun _j ↦ by norm_num)
  have hρ : ∀ j : Fin 3, empSecondMoment collapseWitnessZ j = 1 := fun j ↦ by
    rw [empSecondMoment_eq]; fin_cases j <;> norm_num [collapseWitnessZ, Fin.sum_univ_four]
  have hρMin : Finset.univ.inf' Finset.univ_nonempty (empSecondMoment collapseWitnessZ) = 1 := by
    rw [show empSecondMoment collapseWitnessZ = fun _j : Fin 3 ↦ (1 : ℝ) from funext hρ,
      Finset.inf'_const]
  have hZsq : ‖collapseWitnessZ‖ ^ 2 = 4 := by
    rw [← gramMatrix_norm_eq_sq collapseWitnessZ, hgram, Matrix.l2_opNorm_diagonal, pi_norm_const]
    norm_num
  have hβ_eq : olsBeta collapseWitnessZ collapseWitnessY = WithLp.toLp 2 ![2, 0, 0] := by
    apply WithLp.ofLp_injective 2
    rw [olsBeta, WithLp.ofLp_toLp, multipleOlsEstimate_def, hgram]
    have hdiag_inv : (Matrix.diagonal fun _j : Fin 3 ↦ (4 : ℝ))⁻¹ =
        Matrix.diagonal fun _j : Fin 3 ↦ (4 : ℝ)⁻¹ :=
      Matrix.inv_eq_right_inv <| by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext j; norm_num
    rw [hdiag_inv]; ext j
    fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, collapseWitnessZ, collapseWitnessY,
      Fin.sum_univ_three, Fin.sum_univ_four]
  have hβ_norm : ‖olsBeta collapseWitnessZ collapseWitnessY‖ = 2 := by
    rw [hβ_eq, EuclideanSpace.norm_eq]; norm_num [Fin.sum_univ_three]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  have hhered : (WithLp.toLp 2 (Sum.elim (fun _j ↦ (0 : ℝ)) (fun _jk ↦ (-1 : ℝ))) :
        EuclideanSpace ℝ (MainOrInter 2)) ∈ heredityConstraintSet 2 := by
    rw [mem_heredityConstraintSet_eq]; intro jk; change (-1 : ℝ) ≤ (1 / 2 : ℝ) * (0 + 0); norm_num
  refine ⟨hinj, hρ, hρMin, hZsq, hβ_norm, hhered, fun φ hφ_pos hφ_sum ↦ ?_⟩
  have hρ_pos : ∀ j, 0 < empSecondMoment collapseWitnessZ j := fun j ↦ by rw [hρ j]; exact one_pos
  have h1 := norm_condPostMean_le hinj collapseWitnessY (by norm_num : (0 : ℝ) < 1 / 4)
    hρ_pos hφ_pos hφ_sum
  have hω_le : (1 / 4 : ℝ) ≤ (1 - 1 / 2) *
      Finset.univ.inf' Finset.univ_nonempty (empSecondMoment collapseWitnessZ) /
        ((1 / 2) * ‖collapseWitnessZ‖ ^ 2) := by rw [hρMin, hZsq]; norm_num
  have h2 := globalScaleCollapse_uniform_threshold hinj collapseWitnessY
    (by norm_num : (0 : ℝ) < 1 / 4) hρ_pos
    (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) hω_le φ hφ_pos hφ_sum
  rw [hZsq, hρMin, hβ_norm] at h1; rw [hβ_norm] at h2
  exact ⟨by linarith, by linarith⟩

/-- Concrete two-block predictive-loss and `\Delta\mathrm{ELPD}` witness (`app:predictive-loss`)
on `Normal(0, I_3) × Normal(0, 1)` yielding `\Delta\mathrm{ELPD} = 3/8 > 0`. -/
theorem elpdWitness_block_decomposition :
    let P : Measure (EuclideanSpace ℝ (Fin 3) × ℝ) :=
      (stdGaussian (EuclideanSpace ℝ (Fin 3))).prod (gaussianReal 0 1)
    let zTilde : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) := Prod.fst
    let εTilde : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := Prod.snd
    let βStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
    let βHatM : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1 / 2, 1]
    let βHat0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let yTilde : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun ω ↦ ⟪zTilde ω, βStar⟫ + εTilde ω
    secondMomentMatrix P zTilde = 1 ∧
      deltaElpd (elpd P zTilde yTilde 1 βHatM) (elpd P zTilde yTilde 1 βHat0) = 3 / 8 := by
  intro P zTilde εTilde βStar βHatM βHat0 yTilde
  have hZlaw : HasLaw zTilde (stdGaussian (EuclideanSpace ℝ (Fin 3))) P :=
    measurePreserving_fst.hasLaw
  have hεlaw : HasLaw εTilde (gaussianReal 0 1) P := measurePreserving_snd.hasLaw
  have hZmem : MemLp zTilde 2 P := hZlaw.memLp IsGaussian.memLp_two_id
  have hindep : IndepFun zTilde εTilde P := indepFun_prod measurable_id measurable_id
  have hSig : secondMomentMatrix P zTilde = 1 := by
    ext i j; rw [secondMomentMatrix_apply]
    have hcoord : ∀ k : Fin 3, MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) 2
        (stdGaussian (EuclideanSpace ℝ (Fin 3))) :=
      fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' IsGaussian.memLp_two_id
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i * x j) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable)
    have hzero : ∀ k : Fin 3,
        ∫ x : EuclideanSpace ℝ (Fin 3), x k ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) = 0 := by
      intro k; rw [← multivariateGaussian_zero_one]
      simpa using integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 1 k
    have hcomp : ∫ ω, zTilde ω i * zTilde ω j ∂P =
        cov[fun x ↦ x i, fun x ↦ x j; stdGaussian (EuclideanSpace ℝ (Fin 3))] := by
      change ∫ ω, ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x i * x j) ∘ zTilde) ω ∂P = _
      rw [hZlaw.integral_comp hm.aestronglyMeasurable, covariance_eq_sub (hcoord i) (hcoord j),
        hzero i, hzero j, mul_zero, sub_zero]; rfl
    have hev := covariance_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 3))) Matrix.PosSemidef.one i j
    rw [multivariateGaussian_zero_one] at hev; rw [hcomp, hev]
  let blocks : Fin 2 → Finset (Fin 3) := fun g ↦ if g = 0 then {0, 1} else {2}
  have hdisj : ∀ g1 g2 : Fin 2, g1 ≠ g2 → Disjoint (blocks g1) (blocks g2) := by
    intro g1 g2 hne; fin_cases g1 <;> fin_cases g2 <;> simp [blocks, Finset.disjoint_left] at hne ⊢
  have huniv : Finset.univ.biUnion blocks = Finset.univ := by
    ext i; fin_cases i <;> simp [blocks, Fin.exists_fin_two]
  have hblock : ∀ g1 g2 : Fin 2, g1 ≠ g2 → ∀ i ∈ blocks g1, ∀ j ∈ blocks g2,
      secondMomentMatrix P zTilde i j = 0 := fun g1 g2 hne i hi j hj ↦ by
    rw [hSig, Matrix.one_apply_ne]
    rintro rfl
    exact Finset.disjoint_left.mp (hdisj g1 g2 hne) hi hj
  have hdel := deltaElpd_eq_sum_blocks hZmem hεlaw hindep one_pos βStar βHatM βHat0
    (fun _ω ↦ rfl) blocks hdisj huniv hblock
  have hbm_one : ∀ S : Finset (Fin 3), blockMatrix S (secondMomentMatrix P zTilde) = 1 := fun S ↦ by
    rw [hSig]; ext ⟨i, hi⟩ ⟨j, hj⟩; simp [Matrix.one_apply]
  have hinner_one : ∀ (S : Finset (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)),
      ⟪blockVec S v, (blockMatrix S (secondMomentMatrix P zTilde)).toEuclideanLin
        (blockVec S v)⟫ = ∑ i ∈ S, v i ^ 2 := fun S v ↦ by
    rw [hbm_one S, toEuclideanLin_inner_apply, Matrix.one_mulVec]
    simp only [dotProduct, blockVec_apply, ← sq]; exact Finset.sum_coe_sort S (fun i ↦ v i ^ 2)
  refine ⟨hSig, ?_⟩
  rw [hdel, Fin.sum_univ_two, hinner_one, hinner_one, hinner_one, hinner_one,
    show blocks 0 = {0, 1} from rfl, show blocks 1 = {2} from rfl]
  simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton,
    PiLp.sub_apply, βStar, βHatM, βHat0]
  norm_num

end CollapseAndElpdWitnesses

end Papers.arxiv_2610_38879
