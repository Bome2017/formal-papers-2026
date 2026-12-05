module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songyan Luo, Yunxin Zhang, "Minkowski-Type
   Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
   Adaptation", arXiv:2606.26482v1, https://arxiv.org/abs/2606.26482. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26482.AffineTransportSufficiency
public import Papers.arxiv_2606_26482.WeightedProductMetrics

import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.MatkowskiMinkowski.Generators
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Duality.SchachermayerTeichmann
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.PosDefMap

/-!
# Affine Gaussian Substitution, Theorem 5.6, and Optimality Errata

This module formalizes the affine Gaussian change of variables, Theorem 5.6 (repaired for
diagonal positive-definite transport matrices and for quadratic generators on arbitrary
positive-definite covariances), and two compiling errata counterexamples from Section 5.2 of Luo
and Zhang (*Minkowski-Type Wasserstein Metrics and Barycenters for Location-Scale Mixtures with
Application to Domain Adaptation*, `arXiv:2606.26482v1`), all proved under standard Lean axioms
inside `namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- **Affine Gaussian residual law and quadratic substitution** (`eq:map can shu`):
  `Papers.«arxiv-2606.26482».map_sub_affineGeometricMean_multivariateGaussian`,
  `Papers.«arxiv-2606.26482».map_eval_sub_affineGeometricMean_multivariateGaussian`,
  `Papers.«arxiv-2606.26482».quadForm_sub_affineGeometricMean`.
- **Source discrepancy counterexamples** (`ex_article_my.tex`, lines 1060 & 1085):
  `Papers.«arxiv-2606.26482».erratum_thm56_gaussian_density_constant`,
  `Papers.«arxiv-2606.26482».erratum_thm56_nondiagonal_not_optimal`.
- **Repaired Theorem 5.6** (`\label{thm:W_phi general}`):
  `Papers.«arxiv-2606.26482».integrable_phi_abs_gaussianReal`,
  `Papers.«arxiv-2606.26482».isBddBelowOptimalTransportMap_weightedPhi_of_diag`,
  `Papers.«arxiv-2606.26482».weightedPhiWasserstein_gaussian_diagonal_eq`,
  `Papers.«arxiv-2606.26482».weightedPhiWasserstein_gaussian_diagonal_eq_conv`,
  `Papers.«arxiv-2606.26482».weightedPhiWasserstein_gaussian_sq_eq`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`), Section 5.2
  (lines 1033–1090): `\label{eq:map can shu}`, `\label{eq:g_j}`, and Theorem 5.6
  (`\label{thm:W_phi general}`).

## Statement discrepancies and repairs

- **Erratum 1 (normalization constant of $\tilde{g}_i$, line 1060)**: the paper defines
  $\tilde{g}_i(t) = \sqrt{2\pi} s_i^{-1} e^{-t^2 / (2 s_i^2)}$ instead of
  $(\sqrt{2\pi} s_i)^{-1} e^{-t^2 / (2 s_i^2)}$; its integral over $\mathbb{R}$ is $2\pi \neq 1$,
  invalidating `\label{eq:g_j}` by a factor of $2\pi$ (`erratum_thm56_gaussian_density_constant`).
- **Erratum 2 (non-diagonal optimality claim in Theorem 5.6, line 1085)**: Theorem 5.6 asserts
  that $T(\mathbf{x}) = A\mathbf{x} + \mathbf{b}$ is optimal for $\varphi \circ d_{\eta}^{\lambda}$
  when $A \notin \mathbb{D}_{>0}^n$ provided $\lambda_j = 1/n$ and $\eta_j = 1$ for arbitrary
  $\varphi \in \mathrm{MI} \cap C^2$. For $\varphi(t) = t^4$ on $\mathbb{R}^2$ with $\Sigma_0 = I$,
  $\Sigma_1 = \bigl(\begin{smallmatrix} 10 & 6 \\ 6 & 10 \end{smallmatrix}\bigr)$, and
  $A = \bigl(\begin{smallmatrix} 3 & 1 \\ 1 & 3 \end{smallmatrix}\bigr)$, the graph of $T$
  violates 3-point cyclical monotonicity (`erratum_thm56_nondiagonal_not_optimal`). Optimality and
  the convolution formula hold for all diagonal positive-definite $A$ with arbitrary
  $\varphi \in \mathrm{MI}$ (`isBddBelowOptimalTransportMap_weightedPhi_of_diag`,
  `weightedPhiWasserstein_gaussian_diagonal_eq`), and for all $\Sigma_0, \Sigma_1 \in
  \mathbb{S}_{>0}^n$ when $\varphi(t) = \kappa t^2$ with uniform weights
  (`weightedPhiWasserstein_gaussian_sq_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Real Ring Set TauCeti
open scoped ENNReal InnerProductSpace RealInnerProductSpace MatrixOrder NNReal Pointwise Topology

section GaussianTheorem56

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma phi_nonneg_of_nonneg' {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ φ t :=
  hφ.bijOn.mapsTo (Set.mem_Ici.mpr ht)

private def nonnegCostLowerBound {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {c : E × F → ℝ} (hc_nn : ∀ z, 0 ≤ c z) (μ₀ : Measure E) (μ₁ : Measure F) :
    IntegrableSplitLowerBound (fun z ↦ (c z : EReal)) μ₀ μ₁ where
  fst := 0
  snd := 0
  integrable_fst := integrable_zero _ _ _
  integrable_snd := integrable_zero _ _ _
  le_cost := fun x y ↦ by simpa using hc_nn (x, y)

private lemma nonnegCostLowerBound_residual {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {c : E × F → ℝ} (hc_nn : ∀ z, 0 ≤ c z) (μ₀ : Measure E) (μ₁ : Measure F) (z : E × F) :
    (nonnegCostLowerBound hc_nn μ₀ μ₁).residual z = ENNReal.ofReal (c z) := by
  rw [IntegrableSplitLowerBound.residual_def]
  change ((c z : EReal) - ((0 + 0 : ℝ) : EReal)).toENNReal = ENNReal.ofReal (c z)
  simp

private lemma planCostBddBelow_nonnegCostLowerBound {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] {c : E × F → ℝ} (hc_nn : ∀ z, 0 ≤ c z) {μ₀ : Measure E}
    {μ₁ : Measure F} {γ : Measure (E × F)} (hγ : IsCoupling γ μ₀ μ₁) :
    planCostBddBelow γ hγ (nonnegCostLowerBound hc_nn μ₀ μ₁) =
      ((∫⁻ z, ENNReal.ofReal (c z) ∂γ : ℝ≥0∞) : EReal) := by
  rw [planCostBddBelow_def]
  simp_rw [nonnegCostLowerBound_residual hc_nn μ₀ μ₁]
  simp [nonnegCostLowerBound]

private lemma iInf_planCostBddBelow_nonnegCostLowerBound {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] {c : E × F → ℝ} (hc_nn : ∀ z, 0 ≤ c z) (μ₀ : Measure E)
    (μ₁ : Measure F) :
    (⨅ γ : Measure (E × F), ⨅ (hγ : IsCoupling γ μ₀ μ₁),
        planCostBddBelow γ hγ (nonnegCostLowerBound hc_nn μ₀ μ₁)) =
      ((⨅ γ : Measure (E × F), ⨅ (_ : IsCoupling γ μ₀ μ₁),
        ∫⁻ z, ENNReal.ofReal (c z) ∂γ : ℝ≥0∞) : EReal) := by
  rw [EReal.coe_ennreal_iInf]
  refine iInf_congr fun γ ↦ ?_
  by_cases hγ : IsCoupling γ μ₀ μ₁
  · simp [hγ, planCostBddBelow_nonnegCostLowerBound hc_nn hγ]
  · simp [hγ]

private lemma toEuclideanLin_one_sub_apply (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (1 - A).toEuclideanLin v = v - A.toEuclideanLin v := by
  ext i
  simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_mul_apply (M N : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma isHermitian_geometricMean_transpose (S₀ S₁ : Matrix ι ι ℝ) :
    (TauCeti.geometricMean S₀⁻¹ʳ S₁)ᵀ = TauCeti.geometricMean S₀⁻¹ʳ S₁ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isHermitian_geometricMean (a := S₀⁻¹ʳ) (b := S₁)).eq

private lemma posDef_geometricMean_ringInverse {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) : (TauCeti.geometricMean S₀⁻¹ʳ S₁).PosDef := by
  rw [hS₀.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt]
  have hQ_unit : IsUnit (CFC.sqrt S₀) := hS₀.isStrictlyPositive.isUnit_cfcSqrt S₀
  have hQ_det : (CFC.sqrt S₀).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hQ_unit)
  have hQ_t : (CFC.sqrt S₀)ᵀ = CFC.sqrt S₀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S₀)).isHermitian.eq
  have hsand_pd : (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀).PosDef := by
    simpa only [hQ_t] using posDef_mul_mul_transpose hS₁ hQ_det
  have hsqrt_sand_pd : (CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀)).PosDef := by
    have hsp := hsand_pd.isStrictlyPositive
    have hnn : (CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hdet : (CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀)).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hsp.isUnit_cfcSqrt _))
    exact hnn.posDef_iff_det_ne_zero.mpr hdet
  have hinv_t : ((CFC.sqrt S₀)⁻¹)ᵀ = (CFC.sqrt S₀)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hQ_t]
  have hinv_det : (CFC.sqrt S₀)⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hQ_det
  simpa only [hinv_t] using posDef_mul_mul_transpose hsqrt_sand_pd hinv_det

/-- **Affine Gaussian residual law** (`eq:map can shu`): under `A = geometricMean S₀⁻¹ʳ S₁` and
`b = m₁ - A m₀`, pushing `N(m₀, S₀)` forward by `x ↦ (1 - A) x - b` produces
`N(m₀ - m₁, (1 - A) * S₀ * (1 - A))`. -/
theorem map_sub_affineGeometricMean_multivariateGaussian
    (m₀ m₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    let A := TauCeti.geometricMean S₀⁻¹ʳ S₁
    let b := m₁ - A.toEuclideanLin m₀
    (multivariateGaussian m₀ S₀).map (fun x ↦ (1 - A).toEuclideanLin x - b) =
      multivariateGaussian (m₀ - m₁) ((1 - A) * S₀ * (1 - A)) := by
  intro A b
  have hAt : Aᵀ = A := isHermitian_geometricMean_transpose S₀ S₁
  have h1At : (1 - A)ᵀ = 1 - A := by rw [Matrix.transpose_sub, Matrix.transpose_one, hAt]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian m₀ hS₀.posSemidef (1 - A) (-b)
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ (1 - A).toEuclideanLin x + -b) =
      fun x ↦ (1 - A).toEuclideanLin x - b := funext fun x ↦ sub_eq_add_neg _ _
  have hm : (1 - A).toEuclideanLin m₀ + -b = m₀ - m₁ := by
    dsimp only [b]; rw [toEuclideanLin_one_sub_apply]; abel
  rwa [hfun, hm, h1At] at hmap

/-- Coordinate marginal law of the residual `x ↦ (1 - A) x - b` under `N(m₀, S₀)`. -/
theorem map_eval_sub_affineGeometricMean_multivariateGaussian
    (m₀ m₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (i : ι) :
    let A := TauCeti.geometricMean S₀⁻¹ʳ S₁
    let b := m₁ - A.toEuclideanLin m₀
    let S := (1 - A) * S₀ * (1 - A)
    (multivariateGaussian m₀ S₀).map (fun x ↦ ((1 - A).toEuclideanLin x - b) i) =
      gaussianReal (m₀ i - m₁ i) (S i i).toNNReal := by
  intro A b S
  have hAt : Aᵀ = A := isHermitian_geometricMean_transpose S₀ S₁
  have h1At : (1 - A)ᵀ = 1 - A := by rw [Matrix.transpose_sub, Matrix.transpose_one, hAt]
  have hS_psd : S.PosSemidef := by
    have h1 := hS₀.posSemidef.mul_mul_conjTranspose_same (1 - A)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, h1At] at h1
    exact h1
  have hmeas_aff : Measurable (fun x : EuclideanSpace ℝ ι ↦ (1 - A).toEuclideanLin x - b) := by
    fun_prop
  have hmeas_ev : Measurable (fun z : EuclideanSpace ℝ ι ↦ z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  rw [show (fun x : EuclideanSpace ℝ ι ↦ ((1 - A).toEuclideanLin x - b) i) =
        (fun z : EuclideanSpace ℝ ι ↦ z i) ∘ (fun x ↦ (1 - A).toEuclideanLin x - b) from rfl,
    ← Measure.map_map hmeas_ev hmeas_aff,
    map_sub_affineGeometricMean_multivariateGaussian m₀ m₁ hS₀,
    (ProbabilityTheory.measurePreserving_eval_multivariateGaussian hS_psd (i := i)).map_eq]
  rfl

/-- **Quadratic form substitution** (`ex_article_my.tex`, line 1046): when `1 - A` is invertible
and `S₀` is positive definite, `(x - m₀)ᵀ S₀⁻¹ (x - m₀) = (z - m)ᵀ S⁻¹ (z - m)` where
`z = (1 - A) x - b`, `m = m₀ - m₁`, and `S = (1 - A) S₀ (1 - A)`. -/
theorem quadForm_sub_affineGeometricMean (m₀ m₁ x : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (hinv : IsUnit (1 - TauCeti.geometricMean S₀⁻¹ʳ S₁)) :
    let A := TauCeti.geometricMean S₀⁻¹ʳ S₁
    let b := m₁ - A.toEuclideanLin m₀
    let z := (1 - A).toEuclideanLin x - b
    let m := m₀ - m₁
    let S := (1 - A) * S₀ * (1 - A)
    ⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫_ℝ = ⟪z - m, S⁻¹.toEuclideanLin (z - m)⟫_ℝ := by
  intro A b z m S
  let _ : Invertible (1 - A) := hinv.invertible
  have hS₀_unit : IsUnit S₀ :=
    (Matrix.isUnit_iff_isUnit_det S₀).mpr (isUnit_iff_ne_zero.mpr hS₀.det_pos.ne')
  let _ : Invertible S₀ := hS₀_unit.invertible
  have hAt : Aᵀ = A := isHermitian_geometricMean_transpose S₀ S₁
  have h1At : (1 - A)ᵀ = 1 - A := by rw [Matrix.transpose_sub, Matrix.transpose_one, hAt]
  have hz : z - m = (1 - A).toEuclideanLin (x - m₀) := by
    ext i
    simp [z, m, b, Matrix.toLpLin_apply, Matrix.mulVec_sub]
    ring
  have hS_inv : S⁻¹ = (1 - A)⁻¹ * S₀⁻¹ * (1 - A)⁻¹ := by
    dsimp only [S]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hsym_apply : ∀ (M : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι),
      Mᵀ = M → ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, M.toEuclideanLin v⟫_ℝ := fun M u v hM ↦ by
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hM] at hadj
    calc ⟪M.toEuclideanLin u, v⟫_ℝ
        = ⟪u, (LinearMap.adjoint M.toEuclideanLin) v⟫_ℝ :=
          (LinearMap.adjoint_inner_right M.toEuclideanLin u v).symm
      _ = ⟪u, M.toEuclideanLin v⟫_ℝ := by rw [← hadj]
  have hmat : (1 - A) * ((1 - A)⁻¹ * S₀⁻¹ * (1 - A)⁻¹) * (1 - A) = S₀⁻¹ := by
    calc (1 - A) * ((1 - A)⁻¹ * S₀⁻¹ * (1 - A)⁻¹) * (1 - A)
        = ((1 - A) * (1 - A)⁻¹) * S₀⁻¹ * ((1 - A)⁻¹ * (1 - A)) := by
          simp only [Matrix.mul_assoc]
      _ = S₀⁻¹ := by
          rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.one_mul,
            Matrix.mul_one]
  rw [hz, hS_inv, hsym_apply (1 - A) _ _ h1At, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, hmat]

/-- **Erratum 1 (`ex_article_my.tex`, line 1060)**: the paper defines
$\tilde{g}_i(t) = \sqrt{2\pi} s_i^{-1} e^{-t^2 / (2 s_i^2)}$ instead of the normalized Gaussian
density $(\sqrt{2\pi} s_i)^{-1} e^{-t^2 / (2 s_i^2)}$. Its integral over $\mathbb{R}$ is $2\pi
\neq 1$, and its second moment is $2\pi s^2$ rather than $s^2$. -/
theorem erratum_thm56_gaussian_density_constant {s : ℝ} (hs : 0 < s) :
    let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
    let g_lit : ℝ → ℝ := fun t ↦ √(2 * π) * s⁻¹ * Real.exp (-(t ^ 2) / (2 * s ^ 2))
    let g_corr : ℝ → ℝ := gaussianPDFReal 0 v
    (∫ t : ℝ, g_lit t = 2 * π) ∧
      (∫ t : ℝ, g_lit t ≠ 1) ∧
      (∫ t : ℝ, g_corr t = 1) ∧
      (∫ t : ℝ, t ^ 2 * g_lit t = 2 * π * s ^ 2) ∧
      (∫ t : ℝ, t ^ 2 * g_corr t = s ^ 2) := by
  intro v g_lit g_corr
  have hv_coe : (v : ℝ) = s ^ 2 := rfl
  have hv_ne : v ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; exact (sq_pos_of_pos hs).ne' this
  have hg_corr_eq : ∀ t : ℝ,
      g_corr t = (√(2 * π) * s)⁻¹ * Real.exp (-(t ^ 2) / (2 * s ^ 2)) := fun t ↦ by
    dsimp only [g_corr]
    rw [gaussianPDFReal_def]
    simp only [sub_zero, hv_coe]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), Real.sqrt_sq hs.le]
  have hratio : ∀ t : ℝ, g_lit t = (2 * π) * g_corr t := fun t ↦ by
    rw [hg_corr_eq t]
    dsimp only [g_lit]
    have hsqrt_ne : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
    field_simp [hs.ne', hsqrt_ne]
    nlinarith [hsq]
  have hint_corr : ∫ t : ℝ, g_corr t = 1 :=
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv_ne
  have hint_lit : ∫ t : ℝ, g_lit t = 2 * π := by
    simp_rw [hratio, integral_const_mul, hint_corr, mul_one]
  have hvar_corr : ∫ t : ℝ, t ^ 2 * g_corr t = s ^ 2 := by
    have h1 := ProbabilityTheory.integral_gaussianReal_eq_integral_smul (μ := 0) (v := v)
      (f := fun t : ℝ ↦ t ^ 2) hv_ne
    have h2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 v = s ^ 2 := by
      have hv := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := v)
      rw [variance_eq_integral aemeasurable_id] at hv
      have hid : ∫ x : ℝ, x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
      simpa only [id_eq, hid, sub_zero, hv_coe] using hv
    rw [h2] at h1
    simpa only [g_corr, smul_eq_mul, mul_comm] using h1.symm
  have hvar_lit : ∫ t : ℝ, t ^ 2 * g_lit t = 2 * π * s ^ 2 := by
    have heq : (fun t : ℝ ↦ t ^ 2 * g_lit t) = fun t ↦ (2 * π) * (t ^ 2 * g_corr t) :=
      funext fun t ↦ by rw [hratio t]; ring
    rw [heq, integral_const_mul, hvar_corr]
  refine ⟨hint_lit, ?_, hint_corr, hvar_lit, hvar_corr⟩
  linarith [Real.pi_gt_three]

/-- **Erratum 2 (`ex_article_my.tex`, Theorem 5.6, line 1085)**: Theorem 5.6 falsely asserts that
$T(\mathbf{x}) = A\mathbf{x} + \mathbf{b}$ is optimal for $\varphi \circ d_{\eta}^{\lambda}$
when $A \notin \mathbb{D}_{>0}^n$ whenever $\lambda_j = 1/n$ and $\eta_j = 1$ for arbitrary
$\varphi \in \mathrm{MI} \cap C^2$. On `EuclideanSpace ℝ (Fin 2)` with $\varphi(t) = t^4$,
$\lambda = (1/2, 1/2)$, $\eta = (1, 1)$, $\Sigma_0 = I$, $\Sigma_1 =
\bigl(\begin{smallmatrix} 10 & 6 \\ 6 & 10 \end{smallmatrix}\bigr)$, and $m_0 = m_1 = 0$, we have
$A = \bigl(\begin{smallmatrix} 3 & 1 \\ 1 & 3 \end{smallmatrix}\bigr) \notin \mathbb{D}_{>0}^2$,
yet $T$ is **not** a bounded-below optimal transport map for $\varphi \circ d_\eta^\lambda$. -/
theorem erratum_thm56_nondiagonal_not_optimal :
    let φ : ℝ → ℝ := fun t ↦ t ^ 4
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let eta : Fin 2 → ℝ := ![1, 1]
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := !![10, 6; 6, 10]
    let A := TauCeti.geometricMean S₀⁻¹ʳ S₁
    let T := affineMap A 0
    let c : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ φ (weightedPhiDist φ lam eta z.1 z.2)
    Real.IsMatkowskiMinkowski φ ∧
      ContDiff ℝ 2 φ ∧
      IsPosWeightVec lam ∧
      (∀ i, 0 < eta i) ∧
      S₀.PosDef ∧ S₁.PosDef ∧
      A = !![3, 1; 1, 3] ∧
      ¬ Matrix.IsDiag A ∧
      ¬ IsBddBelowOptimalTransportMap c
          (multivariateGaussian 0 S₀) (multivariateGaussian 0 S₁) T := by
  intro φ lam eta S₀ S₁ A T c
  have hφ_mi : Real.IsMatkowskiMinkowski φ := by
    have h4 := Real.isMatkowskiMinkowski_rpow (p := (4 : ℝ)) (by norm_num)
    have hfun : (fun t : ℝ ↦ t ^ (4 : ℝ)) = φ := funext fun t ↦ Real.rpow_ofNat t 4
    rwa [hfun] at h4
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_id.pow 4
  have hlam : IsPosWeightVec lam :=
    (isPosWeightVec_iff lam).mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num [lam], by norm_num [lam, Fin.sum_univ_two]⟩
  have heta : ∀ i, 0 < eta i := fun i ↦ by fin_cases i <;> norm_num [eta]
  have hS₀ : S₀.PosDef := Matrix.PosDef.one
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, 3]
  have hB_pd : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [B], fun x hx ↦ ?_⟩
    simp only [B, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with hx0 | hx1
    · nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 0 + x 1)]
  have hB_sq : B ^ 2 = S₁ := by
    rw [sq]; ext i j
    fin_cases i <;> fin_cases j <;> simp [B, S₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS₁ : S₁.PosDef := by
    have hBt : Bᵀ = B := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
    have hB_det : B.det ≠ 0 := by norm_num [B, Matrix.det_fin_two]
    have h1 : B * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Bᵀ = S₁ := by
      rw [Matrix.mul_one, hBt, ← sq, hB_sq]
    rw [← h1]; exact posDef_mul_mul_transpose Matrix.PosDef.one hB_det
  have hA_eq : A = B := by
    dsimp only [A]
    rw [hS₀.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt]
    have hinv1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.one_mul 1)
    simp only [S₀, CFC.sqrt_one, hinv1, Matrix.one_mul, Matrix.mul_one]
    rw [← hB_sq, CFC.sqrt_sq B (Matrix.nonneg_iff_posSemidef.mpr hB_pd.posSemidef)]
  have hA_nondiag : ¬ Matrix.IsDiag A := by
    rw [hA_eq]; intro hd
    have h01 := hd (show (0 : Fin 2) ≠ 1 by decide)
    norm_num [B] at h01
  have hc_formula : ∀ x y : EuclideanSpace ℝ (Fin 2),
      c (x, y) = (1 / 2 : ℝ) * (x 0 - y 0) ^ 4 + (1 / 2 : ℝ) * (x 1 - y 1) ^ 4 := fun x y ↦ by
    dsimp only [c]
    rw [weightedPhiDist_apply]
    have hnn : 0 ≤ ∑ j, lam j * φ (eta j * |x.ofLp j - y.ofLp j|) :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hlam.pos j).le
          (phi_nonneg_of_nonneg' hφ_mi (mul_nonneg (heta j).le (abs_nonneg _)))
    rw [Real.apply_invNonneg hφ_mi.bijOn hnn, Fin.sum_univ_two]
    simp only [lam, eta, φ, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      show ∀ r : ℝ, |r| ^ 4 = r ^ 4 from fun r ↦ by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]]
  refine ⟨hφ_mi, hφ_c2, hlam, heta, hS₀, hS₁, hA_eq, hA_nondiag, ?_⟩
  intro hopt
  let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S₀
  let μ₁ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S₁
  have hc_nn : ∀ z, 0 ≤ c z := fun z ↦ by
    rw [hc_formula z.1 z.2]; positivity
  let h0 := nonnegCostLowerBound hc_nn μ₀ μ₁
  have hplan_eq := hopt.planCostBddBelow_eq h0
  have hc_cont_real : Continuous c := by
    have hfun : c = fun z ↦ (1 / 2 : ℝ) * (z.1 0 - z.2 0) ^ 4 + (1 / 2 : ℝ) * (z.1 1 - z.2 1) ^ 4 :=
      funext fun z ↦ hc_formula z.1 z.2
    rw [hfun]; fun_prop
  have hc_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (c z)) := ENNReal.continuous_ofReal.comp hc_cont_real
  have hT_cont : Continuous T := by dsimp only [T]; rw [affineMap_def]; fun_prop
  have hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ₀ μ₁ ≠ ⊤ := by
    have hle : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ₀ μ₁ ≤
        ∫⁻ z, ENNReal.ofReal (c z) ∂(graphPlan T μ₀) :=
      TauCeti.transportCost_le_lintegral (isCoupling_graphPlan hopt.hasLaw) _
    refine ne_top_of_le_ne_top ?_ hle
    have hg_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, T x)) :=
      measurable_id.prodMk hT_cont.measurable
    rw [graphPlan_def, lintegral_map hc_cont.measurable hg_meas]
    have hmem4 : MemLp id 4 μ₀ :=
      ProbabilityTheory.IsGaussian.memLp_id μ₀ 4 (by norm_num)
    have hcoord4 (i : Fin 2) : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i ^ 4) μ₀ := by
      have h1 : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) 4 μ₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hmem4
      have h2 := h1.integrable_norm_rpow (by norm_num) (by norm_num)
      refine h2.congr (Eventually.of_forall fun x ↦ ?_)
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs,
        show ∀ r : ℝ, |r| ^ 4 = r ^ 4 from fun r ↦ by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]]
    have hint_c : Integrable (fun x ↦ c (x, T x)) μ₀ := by
      have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
          256 * (x 0 ^ 4 + x 1 ^ 4)) μ₀ := ((hcoord4 0).add (hcoord4 1)).const_mul 256
      refine hdom.mono' (hc_cont_real.comp (continuous_id.prodMk hT_cont)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hc_nn (x, T x)), hc_formula x (T x)]
      have hT0 : (T x) 0 = 3 * x 0 + x 1 := by
        simp [T, hA_eq, B, affineMap_apply, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      have hT1 : (T x) 1 = x 0 + 3 * x 1 := by
        simp [T, hA_eq, B, affineMap_apply, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      rw [hT0, hT1]
      have h4 (u v : ℝ) : (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
        nlinarith [sq_nonneg (u - v), sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg (u + v)]
      have h16 (u : ℝ) : (2 * u) ^ 4 = 16 * u ^ 4 := by ring
      have h1 : (x 0 - (3 * x 0 + x 1)) ^ 4 ≤ 8 * (16 * x 0 ^ 4 + x 1 ^ 4) := by
        rw [← h16]; have := h4 (-(2 * x 0)) (-x 1); linarith
      have h2 : (x 1 - (x 0 + 3 * x 1)) ^ 4 ≤ 8 * (x 0 ^ 4 + 16 * x 1 ^ 4) := by
        rw [← h16]; have := h4 (-x 0) (-(2 * x 1)); linarith
      have hx0 : 0 ≤ x 0 ^ 4 := by positivity
      have hx1 : 0 ≤ x 1 ^ 4 := by positivity
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_c (Eventually.of_forall fun x ↦ hc_nn (x, T x))]
    exact ENNReal.ofReal_ne_top
  have hopt_coup : TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z))
      (graphPlan T μ₀) μ₀ μ₁ := by
    refine ⟨isCoupling_graphPlan hopt.hasLaw, ?_⟩
    rw [planCostBddBelow_nonnegCostLowerBound hc_nn (isCoupling_graphPlan hopt.hasLaw),
      transportCostBddBelow_def] at hplan_eq
    have htr_rw :
        (⨅ γ, ⨅ (hγ : IsCoupling γ μ₀ μ₁), planCostBddBelow γ hγ h0) =
        ((TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ₀ μ₁ : ℝ≥0∞) : EReal) := by
      rw [TauCeti.transportCost_def]
      exact iInf_planCostBddBelow_nonnegCostLowerBound hc_nn μ₀ μ₁
    rw [htr_rw] at hplan_eq
    exact EReal.coe_ennreal_injective hplan_eq
  have hcm : TauCeti.IsCyclicallyMonotone c (graphPlan T μ₀).support :=
    (TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn).mp
      (hopt_coup.isCyclicallyMonotone_support hc_cont hfin)
  have hmem_supp : ∀ x : EuclideanSpace ℝ (Fin 2), (x, T x) ∈ (graphPlan T μ₀).support := by
    intro x
    have hx_supp : x ∈ μ₀.support := by
      rw [TauCeti.Probability.support_multivariateGaussian hS₀.posSemidef 0]
      change x ∈ AffineSubspace.mk' (0 : EuclideanSpace ℝ (Fin 2))
        (LinearMap.range (Matrix.toEuclideanLin S₀))
      rw [AffineSubspace.mem_mk']
      refine ⟨x, ?_⟩
      ext i; simp [S₀]
    rw [graphPlan_def]
    exact MeasureTheory.Measure.mem_support_map_of_continuousAt
      (measurable_id.prodMk hT_cont.measurable).aemeasurable
      (continuous_id.prodMk hT_cont).continuousAt hx_supp
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-20 / 3, 10 / 3]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-20 / 3 + 1 / 100, 10 / 3]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-20 / 3, 10 / 3 + 4 / 100]
  let xs : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁, x₂]
  let ys : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ↦ T (xs k)
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 0 := by decide
  have hineq := (TauCeti.isCyclicallyMonotone_iff.mp hcm) 3 xs ys (fun k ↦ hmem_supp (xs k)) σ
  simp only [Fin.sum_univ_three, hσ0, hσ1, hσ2, xs, ys, hc_formula, T, hA_eq, B, affineMap_apply,
    Matrix.toLpLin_apply, x₀, x₁, x₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, WithLp.ofLp_toLp] at hineq
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hineq

/-! ### 4. Repaired Theorem 5.6 (Diagonal Positive Definite `A` & Quadratic Case) -/

private lemma convex_two_point_swap {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {a₁ a₂ y₁ y₂ : ℝ} (ha : a₁ ≤ a₂) (hy : y₁ ≤ y₂) :
    g (a₁ - y₁) + g (a₂ - y₂) ≤ g (a₁ - y₂) + g (a₂ - y₁) := by
  by_cases h : a₁ - y₂ = a₂ - y₁
  · have ha' : a₁ = a₂ := by linarith
    have hy' : y₁ = y₂ := by linarith
    rw [ha', hy']
  · have hlt : a₁ - y₂ < a₂ - y₁ := lt_of_le_of_ne (by linarith) h
    have hden : 0 < (a₂ - y₁) - (a₁ - y₂) := sub_pos.mpr hlt
    let t : ℝ := ((a₁ - y₁) - (a₁ - y₂)) / ((a₂ - y₁) - (a₁ - y₂))
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have h1 : (1 - t) • (a₁ - y₂) + t • (a₂ - y₁) = a₁ - y₁ := by
      simp only [smul_eq_mul, t]; field_simp [hden.ne']; ring
    have h2 : t • (a₁ - y₂) + (1 - t) • (a₂ - y₁) = a₂ - y₂ := by
      simp only [smul_eq_mul, t]; field_simp [hden.ne']; ring
    have hc1 := hg.2 (Set.mem_univ (a₁ - y₂)) (Set.mem_univ (a₂ - y₁)) (sub_nonneg.mpr ht1) ht0
      (by ring)
    have hc2 := hg.2 (Set.mem_univ (a₁ - y₂)) (Set.mem_univ (a₂ - y₁)) ht0 (sub_nonneg.mpr ht1)
      (by ring)
    rw [h1] at hc1; rw [h2] at hc2
    simp only [smul_eq_mul] at hc1 hc2
    linarith

private lemma strictMono_fin_le_self {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) :
    ∀ k : Fin m, k.val ≤ (f k).val := by
  intro k
  have hval : ∀ n (hn : n < m), n ≤ (f ⟨n, hn⟩).val := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hn' : n < m := by omega
      have hlt : (f ⟨n, hn'⟩).val < (f ⟨n + 1, hn⟩).val := hf (Nat.lt_succ_self n)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn') hlt)
  exact hval k.val k.isLt

private lemma convex_rearrangement_monotone {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ∀ {m : ℕ} (a y : Fin m → ℝ), Monotone a → Monotone y → ∀ σ : Equiv.Perm (Fin m),
      ∑ k, g (a k - y k) ≤ ∑ k, g (a k - y (σ k)) := by
  intro m a y ha hy σ
  let inv : Equiv.Perm (Fin m) → ℕ := fun τ ↦
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ τ p.2 < τ p.1).card
  suffices h : ∀ N (τ : Equiv.Perm (Fin m)), inv τ = N →
      ∑ k, g (a k - y k) ≤ ∑ k, g (a k - y (τ k)) from h (inv σ) σ rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro τ hN
    by_cases hmono : Monotone τ
    · have hτ1 : τ = 1 := by
        have hinj : StrictMono τ := hmono.strictMono_of_injective τ.injective
        have hinv_mono : Monotone τ.symm := fun u v huv ↦ by
          by_contra hlt; push Not at hlt
          exact not_le.mpr (hinj hlt) (by simpa using huv)
        have hinj' : StrictMono τ.symm := hinv_mono.strictMono_of_injective τ.symm.injective
        ext k
        have hle := strictMono_fin_le_self hinj k
        have hge : (τ k).val ≤ k.val := by
          have := strictMono_fin_le_self hinj' (τ k)
          simpa using this
        exact le_antisymm hge hle
      simp [hτ1]
    · have hex : ∃ i : Fin m, ∃ hi : i.val + 1 < m, τ ⟨i.val + 1, hi⟩ < τ i := by
        by_contra hall
        push Not at hall
        apply hmono
        intro u v huv
        have hstep : ∀ d : ℕ, ∀ (w : Fin m) (hw : w.val + d < m), τ w ≤ τ ⟨w.val + d, hw⟩ := by
          intro d
          induction d with
          | zero => intro w _; exact le_rfl
          | succ d ihd =>
            intro w hw
            have hw' : w.val + d < m := by omega
            exact (ihd w hw').trans (hall ⟨w.val + d, hw'⟩ hw)
        have hd : u.val + (v.val - u.val) = v.val := by omega
        have h1 := hstep (v.val - u.val) u (by omega)
        convert h1 using 2
        exact Fin.ext hd.symm
      rcases hex with ⟨i, hi, hinv_i⟩
      let j : Fin m := ⟨i.val + 1, hi⟩
      have hij : i < j := Nat.lt_succ_self i.val
      let τ' : Equiv.Perm (Fin m) := τ * Equiv.swap i j
      have hτ'_inv : inv τ' < inv τ := by
        let S : Finset (Fin m × Fin m) :=
          (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2 ∧ τ p.2 < τ p.1
        let S' : Finset (Fin m × Fin m) :=
          (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2 ∧ τ' p.2 < τ' p.1
        let f : Fin m × Fin m → Fin m × Fin m := fun p ↦
          (Equiv.swap i j p.1, Equiv.swap i j p.2)
        have hf_inj : Function.Injective f := fun p q hpq ↦ by
          have h1 := (Equiv.swap i j).injective (congrArg Prod.fst hpq)
          have h2 := (Equiv.swap i j).injective (congrArg Prod.snd hpq)
          exact Prod.ext h1 h2
        have hf_img : S'.image f ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun q hq ↦ ?_, fun heq ↦ ?_⟩
          · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
            simp only [S', Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, f]
            have hval : τ (Equiv.swap i j p.2) < τ (Equiv.swap i j p.1) := hp.2
            refine ⟨?_, hval⟩
            by_cases hp1i : p.1 = i
            · rw [hp1i, Equiv.swap_apply_left]
              by_cases hp2j : p.2 = j
              · rw [hp1i, hp2j] at hp
                simp only [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                  Equiv.swap_apply_right] at hp
                exact absurd hp.2 (not_lt.mpr (show τ j ≤ τ i from hinv_i.le))
              · have hp2_ne_i : p.2 ≠ i := ne_of_gt (hp1i ▸ hp.1)
                rw [Equiv.swap_apply_of_ne_of_ne hp2_ne_i hp2j]
                exact Fin.lt_def.mpr (by
                  have h1 : i.val < p.2.val := hp1i ▸ hp.1
                  have h2 : p.2.val ≠ i.val + 1 := fun h ↦ hp2j (Fin.ext h)
                  change i.val + 1 < p.2.val; omega)
            · by_cases hp1j : p.1 = j
              · rw [hp1j, Equiv.swap_apply_right]
                have hp2_gt_j : j < p.2 := hp1j ▸ hp.1
                have hp2_ne_i : p.2 ≠ i := ne_of_gt (hij.trans hp2_gt_j)
                have hp2_ne_j : p.2 ≠ j := ne_of_gt hp2_gt_j
                rw [Equiv.swap_apply_of_ne_of_ne hp2_ne_i hp2_ne_j]
                exact hij.trans hp2_gt_j
              · rw [Equiv.swap_apply_of_ne_of_ne hp1i hp1j]
                by_cases hp2i : p.2 = i
                · rw [hp2i, Equiv.swap_apply_left]; exact (hp2i ▸ hp.1).trans hij
                · by_cases hp2j : p.2 = j
                  · rw [hp2j, Equiv.swap_apply_right]
                    exact Fin.lt_def.mpr (by
                      have h1 : p.1.val < j.val := hp2j ▸ hp.1
                      have h2 : p.1.val ≠ i.val := fun h ↦ hp1i (Fin.ext h)
                      have hjv : j.val = i.val + 1 := rfl
                      omega)
                  · rw [Equiv.swap_apply_of_ne_of_ne hp2i hp2j]; exact hp.1
          · have hij_mem : (i, j) ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
              exact ⟨hij, hinv_i⟩
            rw [← heq] at hij_mem
            rcases Finset.mem_image.mp hij_mem with ⟨p, hp, hfp⟩
            have hp1 : p.1 = j := by
              have := congrArg Prod.fst hfp; dsimp only [f] at this
              exact (Equiv.swap i j).injective (by simpa using this)
            have hp2 : p.2 = i := by
              have := congrArg Prod.snd hfp; dsimp only [f] at this
              exact (Equiv.swap i j).injective (by simpa using this)
            simp only [S', Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
            rw [hp1, hp2] at hp
            exact not_lt.mpr hij.le hp.1
        calc inv τ' = S'.card := rfl
          _ = (S'.image f).card := (Finset.card_image_of_injective S' hf_inj).symm
          _ < S.card := Finset.card_lt_card hf_img
          _ = inv τ := rfl
      have hstep_le : ∑ k, g (a k - y (τ' k)) ≤ ∑ k, g (a k - y (τ k)) := by
        have hdiff : ∑ k, g (a k - y (τ' k)) - ∑ k, g (a k - y (τ k)) =
            (g (a i - y (τ j)) + g (a j - y (τ i))) -
              (g (a i - y (τ i)) + g (a j - y (τ j))) := by
          rw [← Finset.sum_sub_distrib]
          have hpair : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hpair fun k _ hk ↦ ?_]
          · rw [Finset.sum_pair hij.ne]
            simp only [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
            ring
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp only [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self]
        have h2 := convex_two_point_swap hg (ha hij.le) (hy hinv_i.le)
        linarith
      exact (ih (inv τ') (hN ▸ hτ'_inv) τ' rfl).trans hstep_le

private lemma isCyclicallyMonotone_weightedPhi_of_diag {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam)
    (heta : ∀ i, 0 < eta i) {A : Matrix ι ι ℝ} (hdiag : Matrix.IsDiag A) (hA_pd : A.PosDef)
    (b : EuclideanSpace ℝ ι) :
    TauCeti.IsCyclicallyMonotone
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        φ (weightedPhiDist φ lam eta z.1 z.2))
      (Set.range fun x : EuclideanSpace ℝ ι ↦ (x, affineMap A b x)) := by
  rw [TauCeti.isCyclicallyMonotone_iff]
  intro m xs ys hmem σ
  have hys : ∀ k, ys k = affineMap A b (xs k) := fun k ↦ by
    rcases hmem k with ⟨x, hx⟩
    have hx1 := congrArg Prod.fst hx
    have hx2 := congrArg Prod.snd hx
    exact hx2.symm.trans (congrArg (affineMap A b) hx1)
  have hc_eq (x y : EuclideanSpace ℝ ι) :
      φ (weightedPhiDist φ lam eta x y) = ∑ i, lam i * φ (eta i * |x.ofLp i - y.ofLp i|) := by
    rw [weightedPhiDist_apply, Real.apply_invNonneg hφ.bijOn
      (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hlam.pos i).le
          (phi_nonneg_of_nonneg' hφ (mul_nonneg (heta i).le (abs_nonneg _))))]
  simp_rw [hc_eq]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hlam.pos i).le
  let g : ℝ → ℝ := fun t ↦ φ (eta i * |t|)
  have hg : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    dsimp only [g]
    have htri : eta i * |a * u + b * v| ≤ a * (eta i * |u|) + b * (eta i * |v|) := by
      have h1 : |a * u + b * v| ≤ a * |u| + b * |v| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      calc eta i * |a * u + b * v| ≤ eta i * (a * |u| + b * |v|) :=
            mul_le_mul_of_nonneg_left h1 (heta i).le
        _ = a * (eta i * |u|) + b * (eta i * |v|) := by ring
    have hnn1 : 0 ≤ eta i * |a * u + b * v| := mul_nonneg (heta i).le (abs_nonneg _)
    have hnn_u : 0 ≤ eta i * |u| := mul_nonneg (heta i).le (abs_nonneg _)
    have hnn_v : 0 ≤ eta i * |v| := mul_nonneg (heta i).le (abs_nonneg _)
    exact (hφ.monotoneOn (Set.mem_Ici.mpr hnn1)
      (Set.mem_Ici.mpr (add_nonneg (mul_nonneg ha hnn_u) (mul_nonneg hb hnn_v))) htri).trans
      (hφ.convexOn_Ici.2 (Set.mem_Ici.mpr hnn_u) (Set.mem_Ici.mpr hnn_v) ha hb hab)
  have hdiag_pos : 0 < A i i := by
    have h1 := hA_pd.2 (x := Finsupp.single i (1 : ℝ)) (Finsupp.single_ne_zero.mpr one_ne_zero)
    simpa using h1
  have hy_coord : ∀ k, (ys k).ofLp i = A i i * (xs k).ofLp i + b.ofLp i := fun k ↦ by
    rw [hys k, affineMap_apply]
    simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hdiag (Ne.symm hji), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
  let τ : Equiv.Perm (Fin m) := Tuple.sort (fun k ↦ (xs k).ofLp i)
  have ha_mono : Monotone (fun k ↦ (xs (τ k)).ofLp i) :=
    fun u v huv ↦ Tuple.monotone_sort (fun k ↦ (xs k).ofLp i) huv
  have hy_mono : Monotone (fun k ↦ (ys (τ k)).ofLp i) := fun u v huv ↦ by
    dsimp only
    rw [hy_coord, hy_coord]
    linarith [mul_le_mul_of_nonneg_left (ha_mono huv) hdiag_pos.le]
  let σ' : Equiv.Perm (Fin m) := τ.symm * σ * τ
  have hrearr := convex_rearrangement_monotone hg
    (fun k ↦ (xs (τ k)).ofLp i) (fun k ↦ (ys (τ k)).ofLp i) ha_mono hy_mono σ'
  have hlhs : ∑ k, g ((xs (τ k)).ofLp i - (ys (τ k)).ofLp i) =
      ∑ k, g ((xs k).ofLp i - (ys k).ofLp i) :=
    Equiv.sum_comp τ (fun k ↦ g ((xs k).ofLp i - (ys k).ofLp i))
  have hrhs : ∑ k, g ((xs (τ k)).ofLp i - (ys (τ (σ' k))).ofLp i) =
      ∑ k, g ((xs k).ofLp i - (ys (σ k)).ofLp i) := by
    have hcomp : ∀ k, τ (σ' k) = σ (τ k) := fun k ↦ by simp [σ']
    simp_rw [hcomp]
    exact Equiv.sum_comp τ (fun k ↦ g ((xs k).ofLp i - (ys (σ k)).ofLp i))
  simpa only [g, hlhs, hrhs] using hrearr

/-- Exponential-tail integrability transfers from `Ioi 0` to `gaussianReal m v` for any `η > 0`. -/
theorem integrable_phi_abs_gaussianReal {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hgrow : ∀ ε > 0, IntegrableOn (fun t : ℝ ↦ φ t * Real.exp (-ε * t ^ 2)) (Ioi 0) volume)
    {η : ℝ} (hη : 0 < η) (m : ℝ) (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ φ (η * |z|)) (gaussianReal m v) := by
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var]; exact integrable_dirac eNorm_lt_top
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hcont : Continuous (fun z : ℝ ↦ φ (η * |z|)) :=
      hφ.continuousOn_Ici.comp_continuous (continuous_const.mul continuous_abs)
        (fun _ ↦ mul_nonneg hη.le (abs_nonneg _))
    rw [gaussianReal_of_var_ne_zero m hv,
      integrable_withDensity_iff (measurable_gaussianPDF m v)
        (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
    let ε : ℝ := (4 * (v : ℝ) * η ^ 2)⁻¹
    have hε : 0 < ε := by positivity
    have hIoi : IntegrableOn (fun t : ℝ ↦ φ t * Real.exp (-ε * t ^ 2)) (Ioi 0) volume := hgrow ε hε
    have hhalf_pos : IntegrableOn (fun z : ℝ ↦ φ (η * z) * Real.exp (-ε * (η * z) ^ 2))
        (Ioi 0) volume := by
      have hind := (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
      have hcomp := hind.comp_mul_left' hη.ne'
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine hcomp.congr (Eventually.of_forall fun z ↦ ?_)
      simp only [Set.indicator_apply, mem_Ioi]
      by_cases hz : 0 < z
      · simp [hz, mul_pos hη hz]
      · have hnot : ¬ 0 < η * z := fun h ↦ hz (pos_of_mul_pos_right h hη.le)
        simp [hz, hnot]
    have hhalf_neg : IntegrableOn (fun z : ℝ ↦ φ (η * (-z)) * Real.exp (-ε * (η * (-z)) ^ 2))
        (Iio 0) volume := by
      have h1 := hhalf_pos.comp_neg
      have himg : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext z; simp
      rwa [himg] at h1
    have hdom_all : Integrable
        (fun z : ℝ ↦ φ (η * |z|) * Real.exp (-ε * (η * |z|) ^ 2)) volume := by
      rw [← integrableOn_univ]
      have huniv : (Set.univ : Set ℝ) =ᵐ[volume] (Iio 0 ∪ Ioi 0 : Set ℝ) := by
        rw [MeasureTheory.ae_eq_set]
        simp
      rw [MeasureTheory.integrableOn_congr_set_ae huniv, integrableOn_union]
      refine ⟨hhalf_neg.congr_fun (fun z hz ↦ ?_) measurableSet_Iio,
        hhalf_pos.congr_fun (fun z hz ↦ ?_) measurableSet_Ioi⟩
      · rw [abs_of_neg (mem_Iio.mp hz)]
      · rw [abs_of_pos (mem_Ioi.mp hz)]
    let C : ℝ := (√(2 * π * (v : ℝ)))⁻¹ * Real.exp (m ^ 2 / (2 * (v : ℝ)))
    have hpdf_aesm : AEStronglyMeasurable
        (fun x ↦ (gaussianPDF m v x).toReal) volume :=
      (measurable_gaussianPDF m v).ennreal_toReal.aestronglyMeasurable
    refine (hdom_all.const_mul C).mono' (hcont.aestronglyMeasurable.mul hpdf_aesm)
      (Eventually.of_forall fun z ↦ ?_)
    have hnn_phi : 0 ≤ φ (η * |z|) := phi_nonneg_of_nonneg' hφ (mul_nonneg hη.le (abs_nonneg z))
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg m v z),
      Real.norm_of_nonneg (mul_nonneg hnn_phi (gaussianPDFReal_nonneg m v z)),
      gaussianPDFReal_def]
    dsimp only [C, ε]
    have hexp_le : Real.exp (-(z - m) ^ 2 / (2 * (v : ℝ))) ≤
        Real.exp (m ^ 2 / (2 * (v : ℝ))) * Real.exp (-(4 * (v : ℝ) * η ^ 2)⁻¹ * (η * |z|) ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq_abs : (η * |z|) ^ 2 = η ^ 2 * z ^ 2 := by rw [mul_pow, sq_abs]
      rw [hsq_abs]
      have hsimp : -(4 * (v : ℝ) * η ^ 2)⁻¹ * (η ^ 2 * z ^ 2) = -(z ^ 2) / (4 * (v : ℝ)) := by
        field_simp [hv_pos.ne', hη.ne']
      rw [hsimp]
      have hnum : -(z - m) ^ 2 * 2 ≤ 2 * m ^ 2 - z ^ 2 := by nlinarith [sq_nonneg (z - 2 * m)]
      have hdiv : (-(z - m) ^ 2 * 2) / (4 * (v : ℝ)) ≤ (2 * m ^ 2 - z ^ 2) / (4 * (v : ℝ)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      have hl : -(z - m) ^ 2 / (2 * (v : ℝ)) = (-(z - m) ^ 2 * 2) / (4 * (v : ℝ)) := by
        field_simp [hv_pos.ne']; ring
      have hr : m ^ 2 / (2 * (v : ℝ)) + -(z ^ 2) / (4 * (v : ℝ)) =
          (2 * m ^ 2 - z ^ 2) / (4 * (v : ℝ)) := by field_simp [hv_pos.ne']; ring
      linarith
    calc φ (η * |z|) * ((√(2 * π * (v : ℝ)))⁻¹ * Real.exp (-(z - m) ^ 2 / (2 * (v : ℝ))))
        ≤ φ (η * |z|) * ((√(2 * π * (v : ℝ)))⁻¹ *
            (Real.exp (m ^ 2 / (2 * (v : ℝ))) *
              Real.exp (-(4 * (v : ℝ) * η ^ 2)⁻¹ * (η * |z|) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hnn_phi
      _ = (√(2 * π * (v : ℝ)))⁻¹ * Real.exp (m ^ 2 / (2 * (v : ℝ))) *
            (φ (η * |z|) * Real.exp (-(4 * (v : ℝ) * η ^ 2)⁻¹ * (η * |z|) ^ 2)) := by ring

/-- **Repaired Theorem 5.6 (optimality for diagonal positive-definite `A`)**: for EVERY
`φ ∈ MI`, `lam ∈ Δ_+^ι`, `η > 0`, and positive-definite Gaussians `μ₀ = N(m₀, S₀)`,
`μ₁ = N(m₁, S₁)` whose affine transport matrix `A = geometricMean S₀⁻¹ʳ S₁` is diagonal,
`T(x) = A x + (m₁ - A m₀)` is a bounded-below optimal transport map for
`φ ∘ weightedPhiDist φ lam eta`. -/
theorem isBddBelowOptimalTransportMap_weightedPhi_of_diag
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam) (heta : ∀ i, 0 < eta i)
    (m₀ m₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (hdiag : Matrix.IsDiag (TauCeti.geometricMean S₀⁻¹ʳ S₁)) :
    let A := TauCeti.geometricMean S₀⁻¹ʳ S₁
    let T := affineMap A (m₁ - A.toEuclideanLin m₀)
    IsBddBelowOptimalTransportMap
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        φ (weightedPhiDist φ lam eta z.1 z.2))
      (multivariateGaussian m₀ S₀) (multivariateGaussian m₁ S₁) T := by
  intro A T
  let μ₀ := multivariateGaussian m₀ S₀
  let μ₁ := multivariateGaussian m₁ S₁
  let c : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ φ (weightedPhiDist φ lam eta z.1 z.2)
  have hT_eq : T = TauCeti.Probability.affineGeometricMean S₀ S₁ m₀ m₁ := funext fun x ↦ by
    dsimp only [T, A]
    rw [affineMap_apply, TauCeti.Probability.affineGeometricMean_sub, map_sub]
    abel
  have hT_meas : Measurable T := by dsimp only [T]; rw [affineMap_def]; fun_prop
  have hT_law : HasLaw T μ₁ μ₀ := by
    refine ⟨hT_meas.aemeasurable, ?_⟩
    rw [hT_eq]
    exact TauCeti.Probability.map_affineGeometricMean_multivariateGaussian m₀ m₁ hS₀ hS₁.posSemidef
  have hπ : IsCoupling (graphPlan T μ₀) μ₀ μ₁ := isCoupling_graphPlan hT_law
  have hc_nn : ∀ z, 0 ≤ c z := fun z ↦ by
    dsimp only [c]; rw [weightedPhiDist_apply]
    exact phi_nonneg_of_nonneg' hφ (Real.invNonneg_nonneg hφ.bijOn _)
  have hc_cont : Continuous c := by
    have hfun : c = fun z ↦ ∑ i, lam i * φ (eta i * |z.1.ofLp i - z.2.ofLp i|) :=
      funext fun z ↦ by
        dsimp only [c]; rw [weightedPhiDist_apply, Real.apply_invNonneg hφ.bijOn
          (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (hlam.pos i).le
              (phi_nonneg_of_nonneg' hφ (mul_nonneg (heta i).le (abs_nonneg _))))]
    rw [hfun]
    refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
    have harg : Continuous (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        eta i * |z.1.ofLp i - z.2.ofLp i|) :=
      continuous_const.mul
        ((((EuclideanSpace.proj i).continuous.comp continuous_fst).sub
          ((EuclideanSpace.proj i).continuous.comp continuous_snd)).abs)
    exact hφ.continuousOn_Ici.comp_continuous harg (fun _ ↦ mul_nonneg (heta i).le (abs_nonneg _))
  have hA_pd : A.PosDef := posDef_geometricMean_ringInverse hS₀ hS₁
  have hcm_real := isCyclicallyMonotone_weightedPhi_of_diag hφ hlam heta hdiag hA_pd
    (m₁ - A.toEuclideanLin m₀)
  have hcm_enn : TauCeti.IsCyclicallyMonotone (fun z ↦ ENNReal.ofReal (c z))
      (Set.range fun x : EuclideanSpace ℝ ι ↦ (x, T x)) :=
    (TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn).mpr hcm_real
  have hae : ∀ᵐ z ∂(graphPlan T μ₀),
      z ∈ Set.range (fun x : EuclideanSpace ℝ ι ↦ (x, T x)) := by
    have hg_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ (x, T x)) :=
      measurable_id.prodMk hT_meas
    have hclosed : IsClosed (Set.range (fun x : EuclideanSpace ℝ ι ↦ (x, T x))) := by
      have hT_cont : Continuous T := by dsimp only [T]; rw [affineMap_def]; fun_prop
      have heq : Set.range (fun x : EuclideanSpace ℝ ι ↦ (x, T x)) =
          {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | T z.1 = z.2} := by
        ext ⟨x, y⟩; simp only [Set.mem_range, Prod.mk.injEq, Set.mem_ofPred_eq]
        exact ⟨fun ⟨a, ha1, ha2⟩ ↦ ha1 ▸ ha2, fun h ↦ ⟨x, rfl, h⟩⟩
      rw [heq]
      exact isClosed_eq (hT_cont.comp continuous_fst) continuous_snd
    rw [graphPlan_def]
    exact (MeasureTheory.ae_map_iff hg_meas.aemeasurable hclosed.measurableSet).mpr
      (Eventually.of_forall fun x ↦ ⟨x, rfl⟩)
  have hopt_coup : TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z))
      (graphPlan T μ₀) μ₀ μ₁ :=
    hπ.isOptimalCoupling_of_isCyclicallyMonotone
      (ENNReal.continuous_ofReal.comp hc_cont).measurable (fun _ ↦ ENNReal.ofReal_ne_top)
      hcm_enn hae
  let h0 := nonnegCostLowerBound hc_nn μ₀ μ₁
  rw [isBddBelowOptimalTransportMap_iff_of_lowerBound h0]
  refine ⟨hT_law, ?_⟩
  rw [planCostBddBelow_nonnegCostLowerBound hc_nn (isCoupling_graphPlan hT_law),
    transportCostBddBelow_def, hopt_coup.lintegral_eq, TauCeti.transportCost_def]
  exact (iInf_planCostBddBelow_nonnegCostLowerBound hc_nn μ₀ μ₁).symm

/-- **Repaired Theorem 5.6 (exact $\varphi(W_\varphi^{\boldsymbol{\lambda}, \boldsymbol{\eta}})$
formula for diagonal `A`)**: under diagonal `A` and integrability of the coordinate costs,
`φ (weightedPhiWassersteinDist hφ hlam heta μ₀ μ₁) =
  ∑ i, lam i * ∫ z, φ (eta i * |z|) ∂gaussianReal (m₀ i - m₁ i) (S i i).toNNReal`. -/
theorem weightedPhiWasserstein_gaussian_diagonal_eq
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam) (heta : ∀ i, 0 < eta i)
    (m₀ m₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (hdiag : Matrix.IsDiag (TauCeti.geometricMean S₀⁻¹ʳ S₁))
    (hint : ∀ i : ι, Integrable (fun z : ℝ ↦ φ (eta i * |z|))
      (gaussianReal (m₀ i - m₁ i)
        (((1 - TauCeti.geometricMean S₀⁻¹ʳ S₁) * S₀ *
          (1 - TauCeti.geometricMean S₀⁻¹ʳ S₁)) i i).toNNReal)) :
    let A := TauCeti.geometricMean S₀⁻¹ʳ S₁
    let S := (1 - A) * S₀ * (1 - A)
    φ (weightedPhiWassersteinDist hφ hlam heta
        (multivariateGaussian m₀ S₀) (multivariateGaussian m₁ S₁)) =
      ∑ i : ι, lam i * ∫ z : ℝ, φ (eta i * |z|)
        ∂gaussianReal (m₀ i - m₁ i) (S i i).toNNReal := by
  intro A S
  let μ₀ := multivariateGaussian m₀ S₀
  let μ₁ := multivariateGaussian m₁ S₁
  let b := m₁ - A.toEuclideanLin m₀
  let T := affineMap A b
  let c : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ φ (weightedPhiDist φ lam eta z.1 z.2)
  have hopt := isBddBelowOptimalTransportMap_weightedPhi_of_diag hφ hlam heta m₀ m₁ hS₀ hS₁ hdiag
  have hc_nn : ∀ z, 0 ≤ c z := fun z ↦ by
    dsimp only [c]; rw [weightedPhiDist_apply]
    exact phi_nonneg_of_nonneg' hφ (Real.invNonneg_nonneg hφ.bijOn _)
  let h0 := nonnegCostLowerBound hc_nn μ₀ μ₁
  have hplan_eq := hopt.planCostBddBelow_eq h0
  rw [planCostBddBelow_nonnegCostLowerBound hc_nn (isCoupling_graphPlan hopt.hasLaw),
    transportCostBddBelow_def] at hplan_eq
  have hcost_eq :
      @phiTransportCost (EuclideanSpace ℝ ι) _
          (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace φ μ₀ μ₁ =
        ∫⁻ z, ENNReal.ofReal (c z) ∂(graphPlan T μ₀) := by
    have hed : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        Real.applyENNReal φ
            (@edist (EuclideanSpace ℝ ι)
              (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace.toEDist z.1 z.2) =
          ENNReal.ofReal (c z) := fun z ↦ by
      rw [@edist_dist (EuclideanSpace ℝ ι)
          (weightedPhiMetricSpace hφ hlam heta).toPseudoMetricSpace,
        weightedPhiMetricSpace_dist_eq]
      dsimp only [c]
      rw [weightedPhiDist_apply,
        Real.applyENNReal_ofReal φ (Real.invNonneg_nonneg hφ.bijOn _)]
    rw [@phiTransportCost_def (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace]
    simp_rw [hed]
    have htr_rw :
        (⨅ γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
          ⨅ (hγ : IsCoupling γ μ₀ μ₁), planCostBddBelow γ hγ h0) =
        ((⨅ γ, ⨅ (_ : IsCoupling γ μ₀ μ₁), ∫⁻ z, ENNReal.ofReal (c z) ∂γ : ℝ≥0∞) : EReal) :=
      iInf_planCostBddBelow_nonnegCostLowerBound hc_nn μ₀ μ₁
    rw [htr_rw] at hplan_eq
    exact (EReal.coe_ennreal_injective hplan_eq).symm
  have hT_meas : Measurable T := by dsimp only [T]; rw [affineMap_def]; fun_prop
  have hc_cont : Continuous c := by
    have hfun : c = fun z ↦ ∑ i, lam i * φ (eta i * |z.1.ofLp i - z.2.ofLp i|) :=
      funext fun z ↦ by
        dsimp only [c]; rw [weightedPhiDist_apply, Real.apply_invNonneg hφ.bijOn
          (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (hlam.pos i).le
              (phi_nonneg_of_nonneg' hφ (mul_nonneg (heta i).le (abs_nonneg _))))]
    rw [hfun]
    refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
    have harg : Continuous (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        eta i * |z.1.ofLp i - z.2.ofLp i|) :=
      continuous_const.mul
        ((((EuclideanSpace.proj i).continuous.comp continuous_fst).sub
          ((EuclideanSpace.proj i).continuous.comp continuous_snd)).abs)
    exact hφ.continuousOn_Ici.comp_continuous harg (fun _ ↦ mul_nonneg (heta i).le (abs_nonneg _))
  have hcoord_int : ∀ i : ι,
      Integrable (fun x : EuclideanSpace ℝ ι ↦ φ (eta i * |((1 - A).toEuclideanLin x - b) i|))
        μ₀ := fun i ↦ by
    have hmeas_c : Measurable (fun x : EuclideanSpace ℝ ι ↦ ((1 - A).toEuclideanLin x - b) i) := by
      fun_prop
    have hmap := map_eval_sub_affineGeometricMean_multivariateGaussian m₀ m₁ hS₀ (S₁ := S₁) i
    exact (integrable_map_measure
      (hφ.continuousOn_Ici.comp_continuous (continuous_const.mul continuous_abs)
        (fun _ ↦ mul_nonneg (heta i).le (abs_nonneg _))).aestronglyMeasurable
      hmeas_c.aemeasurable).mp (hmap.symm ▸ hint i)
  have hsub_eq : ∀ x : EuclideanSpace ℝ ι, x - T x = (1 - A).toEuclideanLin x - b := fun x ↦ by
    dsimp only [T]
    rw [affineMap_apply, toEuclideanLin_one_sub_apply]
    abel
  have hc_graph : ∀ x : EuclideanSpace ℝ ι,
      c (x, T x) = ∑ i : ι, lam i * φ (eta i * |((1 - A).toEuclideanLin x - b) i|) := fun x ↦ by
    dsimp only [c]
    rw [weightedPhiDist_apply, Real.apply_invNonneg hφ.bijOn
      (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hlam.pos i).le
          (phi_nonneg_of_nonneg' hφ (mul_nonneg (heta i).le (abs_nonneg _))))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hxi : x.ofLp i - (T x).ofLp i = ((1 - A).toEuclideanLin x - b) i := by
      rw [← hsub_eq x]; rfl
    rw [hxi]
  have hint_graph : Integrable (fun x : EuclideanSpace ℝ ι ↦ c (x, T x)) μ₀ := by
    simp_rw [hc_graph]
    exact integrable_finsetSum _ fun i _ ↦ (hcoord_int i).const_mul (lam i)
  have hgraph_val : ∫⁻ z, ENNReal.ofReal (c z) ∂(graphPlan T μ₀) =
      ENNReal.ofReal (∑ i : ι, lam i * ∫ z : ℝ, φ (eta i * |z|)
        ∂gaussianReal (m₀ i - m₁ i) (S i i).toNNReal) := by
    have hg_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ (x, T x)) :=
      measurable_id.prodMk hT_meas
    have hce_meas : Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ENNReal.ofReal (c z)) := ENNReal.continuous_ofReal.measurable.comp hc_cont.measurable
    rw [graphPlan_def, lintegral_map hce_meas hg_meas,
      ← ofReal_integral_eq_lintegral_ofReal hint_graph
        (Eventually.of_forall fun x ↦ hc_nn (x, T x))]
    congr 1
    simp_rw [hc_graph]
    rw [integral_finsetSum _ fun i _ ↦ (hcoord_int i).const_mul (lam i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hmeas_c : Measurable (fun x : EuclideanSpace ℝ ι ↦ ((1 - A).toEuclideanLin x - b) i) := by
      fun_prop
    have hmap := map_eval_sub_affineGeometricMean_multivariateGaussian m₀ m₁ hS₀ (S₁ := S₁) i
    rw [← hmap]
    exact (integral_map hmeas_c.aemeasurable
      (hφ.continuousOn_Ici.comp_continuous (continuous_const.mul continuous_abs)
        (fun _ ↦ mul_nonneg (heta i).le (abs_nonneg _))).aestronglyMeasurable).symm
  have hsum_nn : 0 ≤ ∑ i : ι, lam i * ∫ z : ℝ, φ (eta i * |z|)
      ∂gaussianReal (m₀ i - m₁ i) (S i i).toNNReal :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam.pos i).le
      (integral_nonneg fun z ↦ phi_nonneg_of_nonneg' hφ (mul_nonneg (heta i).le (abs_nonneg z)))
  rw [weightedPhiWassersteinDist_def,
    @phiWassersteinDist_def (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace,
    @phiWassersteinEDist_def (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace,
    hcost_eq, hgraph_val, Real.invENNReal_ofReal φ hsum_nn,
    ENNReal.toReal_ofReal (Real.invNonneg_nonneg hφ.bijOn _),
    Real.apply_invNonneg hφ.bijOn hsum_nn]

/-- **Repaired Theorem 5.6 (convolution form with corrected Gaussian density)**: when additionally
`0 < S i i` for every `i`, each coordinate integral equals the convolution
`∫ t, φ (eta i * |m i - t|) * gaussianPDFReal 0 (S i i).toNNReal t`. -/
theorem weightedPhiWasserstein_gaussian_diagonal_eq_conv
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam) (heta : ∀ i, 0 < eta i)
    (m₀ m₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (hdiag : Matrix.IsDiag (TauCeti.geometricMean S₀⁻¹ʳ S₁))
    (hS_pos : ∀ i : ι, 0 < ((1 - TauCeti.geometricMean S₀⁻¹ʳ S₁) * S₀ *
      (1 - TauCeti.geometricMean S₀⁻¹ʳ S₁)) i i)
    (hint : ∀ i : ι, Integrable (fun z : ℝ ↦ φ (eta i * |z|))
      (gaussianReal (m₀ i - m₁ i)
        (((1 - TauCeti.geometricMean S₀⁻¹ʳ S₁) * S₀ *
          (1 - TauCeti.geometricMean S₀⁻¹ʳ S₁)) i i).toNNReal)) :
    let A := TauCeti.geometricMean S₀⁻¹ʳ S₁
    let S := (1 - A) * S₀ * (1 - A)
    φ (weightedPhiWassersteinDist hφ hlam heta
        (multivariateGaussian m₀ S₀) (multivariateGaussian m₁ S₁)) =
      ∑ i : ι, lam i * ∫ t : ℝ, φ (eta i * |(m₀ i - m₁ i) - t|) *
        gaussianPDFReal 0 (S i i).toNNReal t := by
  intro A S
  rw [weightedPhiWasserstein_gaussian_diagonal_eq hφ hlam heta m₀ m₁ hS₀ hS₁ hdiag hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hv_ne : (S i i).toNNReal ≠ 0 := by
    intro h
    have h0 : (S i i).toNNReal.toReal = 0 := by rw [h]; rfl
    rw [Real.coe_toNNReal _ (hS_pos i).le] at h0
    exact (hS_pos i).ne' h0
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv_ne]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun t : ℝ ↦ gaussianPDFReal (m₀ i - m₁ i) (S i i).toNNReal t • φ (eta i * |t|))
    volume (m₀ i - m₁ i)
  rw [← hsub]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul, mul_comm (φ _)]
  congr 1
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [sub_zero, show (m₀ i - m₁ i) - t - (m₀ i - m₁ i) = -t by ring, neg_sq]

/-- **Quadratic case of Theorem 5.6 (all `S₀, S₁ ∈ S_{>0}^n`, not necessarily diagonal)**: for
`φ(t) = κ * t ^ 2` (`0 < κ`), uniform weights `lam i = (card ι)⁻¹`, and `eta i = 1`, the affine
map `T(x) = A x + b` is optimal and the coordinate-marginal formula holds for ALL positive-definite
covariances `S₀, S₁`. -/
theorem weightedPhiWasserstein_gaussian_sq_eq [Nonempty ι] {κ : ℝ} (hκ : 0 < κ)
    (m₀ m₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    let φ : ℝ → ℝ := fun t ↦ κ * t ^ 2
    let lam : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
    let eta : ι → ℝ := fun _ ↦ 1
    let hφ : Real.IsMatkowskiMinkowski φ := by
      have h2 := Real.isMatkowskiMinkowski_rpow (p := (2 : ℝ)) (by norm_num)
      have hsq : Real.IsMatkowskiMinkowski (fun t : ℝ ↦ t ^ 2) := by
        simpa only [Real.rpow_two] using h2
      exact Real.isMatkowskiMinkowski_smul hsq hκ
    let hlam : IsPosWeightVec lam := isPosWeightVec_uniform
    let heta : ∀ i, 0 < eta i := fun _ ↦ one_pos
    let A := TauCeti.geometricMean S₀⁻¹ʳ S₁
    let S := (1 - A) * S₀ * (1 - A)
    φ (weightedPhiWassersteinDist hφ hlam heta
        (multivariateGaussian m₀ S₀) (multivariateGaussian m₁ S₁)) =
      ∑ i : ι, lam i * ∫ z : ℝ, φ (eta i * |z|)
        ∂gaussianReal (m₀ i - m₁ i) (S i i).toNNReal := by
  intro φ lam eta hφ hlam heta A S
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let μ₀ := multivariateGaussian m₀ S₀
  let μ₁ := multivariateGaussian m₁ S₁
  have hc_eq : ∀ x y : EuclideanSpace ℝ ι,
      φ (weightedPhiDist φ lam eta x y) = (κ / Fintype.card ι) * ‖x - y‖ ^ 2 := fun x y ↦ by
    rw [weightedPhiDist_apply, Real.apply_invNonneg hφ.bijOn
      (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hlam.pos i).le
          (phi_nonneg_of_nonneg' hφ (mul_nonneg (heta i).le (abs_nonneg _))))]
    simp only [lam, eta, φ, one_mul, sq_abs, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    change (Fintype.card ι : ℝ)⁻¹ * (κ * ∑ i, (x.ofLp i - y.ofLp i) ^ 2) =
      κ / (Fintype.card ι : ℝ) * ∑ i, (x.ofLp i - y.ofLp i) ^ 2
    ring
  have hcost_eq :
      @phiTransportCost (EuclideanSpace ℝ ι) _
          (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace φ μ₀ μ₁ =
        ENNReal.ofReal (κ / Fintype.card ι) *
          TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) := by
    have hed : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        Real.applyENNReal φ
            (@edist (EuclideanSpace ℝ ι)
              (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace.toEDist z.1 z.2) =
          ENNReal.ofReal (κ / Fintype.card ι) * edist z.1 z.2 ^ (2 : ℝ) := fun z ↦ by
      rw [@edist_dist (EuclideanSpace ℝ ι)
          (weightedPhiMetricSpace hφ hlam heta).toPseudoMetricSpace,
        weightedPhiMetricSpace_dist_eq]
      have hnn : 0 ≤ weightedPhiDist φ lam eta z.1 z.2 := by
        rw [weightedPhiDist_apply]; exact Real.invNonneg_nonneg hφ.bijOn _
      rw [Real.applyENNReal_ofReal φ hnn, hc_eq z.1 z.2,
        ENNReal.ofReal_mul (by positivity), edist_dist, dist_eq_norm,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hc_ne0 : ENNReal.ofReal (κ / Fintype.card ι) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hc_top : ENNReal.ofReal (κ / Fintype.card ι) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hinf_eq :
        (⨅ γ, ⨅ (_ : IsCoupling γ μ₀ μ₁),
          ENNReal.ofReal (κ / Fintype.card ι) * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ) =
        ENNReal.ofReal (κ / Fintype.card ι) *
          (⨅ γ, ⨅ (_ : IsCoupling γ μ₀ μ₁), ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ) := by
      refine le_antisymm ?_ ?_
      · have hle_inv :
            (ENNReal.ofReal (κ / Fintype.card ι))⁻¹ *
              (⨅ γ, ⨅ (_ : IsCoupling γ μ₀ μ₁),
                ENNReal.ofReal (κ / Fintype.card ι) * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ) ≤
              ⨅ γ, ⨅ (_ : IsCoupling γ μ₀ μ₁), ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ := by
          refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
          have h1 := mul_le_mul_of_nonneg_left
            (iInf₂_le
              (f := fun γ (_ : IsCoupling γ μ₀ μ₁) ↦
                ENNReal.ofReal (κ / Fintype.card ι) * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ) γ hγ)
            (zero_le : (0 : ℝ≥0∞) ≤ (ENNReal.ofReal (κ / Fintype.card ι))⁻¹)
          rwa [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_top, one_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left hle_inv
          (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (κ / Fintype.card ι))
        rwa [← mul_assoc, ENNReal.mul_inv_cancel hc_ne0 hc_top, one_mul] at h2
      · refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
        exact mul_le_mul_of_nonneg_left (iInf₂_le γ hγ) zero_le
    have hw2 : (⨅ γ, ⨅ (_ : IsCoupling γ μ₀ μ₁), ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ) =
        TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) := by
      have h1 := TauCeti.wassersteinEDist_rpow_eq_transportCost (μ := μ₀) (ν := μ₁)
        (p := (2 : ℝ≥0∞)) measurable_edist two_ne_zero ENNReal.ofNat_ne_top
      simp only [ENNReal.toReal_ofNat, TauCeti.transportCost_def] at h1
      exact h1.symm
    rw [@phiTransportCost_def (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace]
    simp_rw [hed, lintegral_const_mul' _ _ hc_top]
    rw [hinf_eq, hw2]
  have hbw := MeasureTheory.wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef
    hS₀.posSemidef hS₁.posSemidef m₀ m₁
  have hAt : Aᵀ = A := isHermitian_geometricMean_transpose S₀ S₁
  have h1At : (1 - A)ᵀ = 1 - A := by rw [Matrix.transpose_sub, Matrix.transpose_one, hAt]
  have hS_psd : S.PosSemidef := by
    have h1 := hS₀.posSemidef.mul_mul_conjTranspose_same (1 - A)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, h1At] at h1
    exact h1
  have hS_tr : S.trace =
      S₀.trace + S₁.trace - 2 * (CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀)).trace := by
    have hASA : A * S₀ * A = S₁ := by
      have h1 := hS₀.mul_mul_conjTranspose_geometricMean hS₁.posSemidef
      simpa only [A, Matrix.conjTranspose_eq_transpose_of_trivial, hAt] using h1
    have hAS : (A * S₀).trace = (CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀)).trace :=
      hS₀.trace_geometricMean_ringInverse_mul
    have hSA : (S₀ * A).trace = (CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀)).trace := by
      rw [Matrix.trace_mul_comm, hAS]
    have hexp : S = S₀ - A * S₀ - S₀ * A + A * S₀ * A := by
      dsimp only [S]; noncomm_ring
    rw [hexp, hASA]
    simp only [Matrix.trace_add, Matrix.trace_sub, hAS, hSA]
    ring
  have hrhs_eval :
      ∑ i : ι, lam i * ∫ z : ℝ, φ (eta i * |z|)
          ∂gaussianReal (m₀ i - m₁ i) (S i i).toNNReal =
        (κ / Fintype.card ι) * TauCeti.gaussianWassersteinSq m₀ m₁ S₀ S₁ := by
    have hcoord (i : ι) :
        ∫ z : ℝ, φ (eta i * |z|) ∂gaussianReal (m₀ i - m₁ i) (S i i).toNNReal =
          κ * ((m₀ i - m₁ i) ^ 2 + S i i) := by
      simp only [φ, eta, one_mul, sq_abs]
      rw [integral_const_mul]
      congr 1
      let mi : ℝ := m₀ i - m₁ i
      let vi : ℝ≥0 := (S i i).toNNReal
      have hSii_nn : 0 ≤ S i i := hS_psd.diag_nonneg
      have hv := ProbabilityTheory.variance_id_gaussianReal (μ := mi) (v := vi)
      rw [variance_eq_integral aemeasurable_id] at hv
      have hid : ∫ x : ℝ, x ∂gaussianReal mi vi = mi := integral_id_gaussianReal
      have hmem : MemLp id 2 (gaussianReal mi vi) :=
        ProbabilityTheory.memLp_id_gaussianReal (2 : ℝ≥0)
      have hint1 : Integrable (fun x : ℝ ↦ x) (gaussianReal mi vi) := hmem.integrable one_le_two
      have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal mi vi) :=
        ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem).congr
          (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
      have hexpand : ∫ x : ℝ, (x - mi) ^ 2 ∂gaussianReal mi vi =
          (∫ x : ℝ, x ^ 2 ∂gaussianReal mi vi) - mi ^ 2 := by
        have hfun : (fun x : ℝ ↦ (x - mi) ^ 2) =
            fun x ↦ ((fun y : ℝ ↦ y ^ 2) x - (fun y : ℝ ↦ 2 * mi * y) x) + mi ^ 2 :=
          funext fun x ↦ by ring
        rw [hfun,
          integral_add (f := fun x : ℝ ↦ x ^ 2 - 2 * mi * x) (g := fun _ : ℝ ↦ mi ^ 2)
            (hint2.sub (hint1.const_mul (2 * mi))) (integrable_const (mi ^ 2)),
          integral_sub (f := fun x : ℝ ↦ x ^ 2) (g := fun x : ℝ ↦ 2 * mi * x)
            hint2 (hint1.const_mul (2 * mi)),
          integral_const_mul, hid, integral_const, probReal_univ, one_smul]
        ring
      simp only [id_eq, hid] at hv
      rw [hexpand] at hv
      have hvi : (vi : ℝ) = S i i := Real.coe_toNNReal _ hSii_nn
      linarith
    simp_rw [hcoord, lam]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hnorm : ∑ i : ι, (m₀ i - m₁ i) ^ 2 = ‖m₀ - m₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    have htr : ∑ i : ι, S i i = S.trace := rfl
    rw [hnorm, htr, hS_tr, TauCeti.gaussianWassersteinSq_def]
    ring
  have hbw_nn : 0 ≤ TauCeti.gaussianWassersteinSq m₀ m₁ S₀ S₁ := by
    rw [← MeasureTheory.wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef
      hS₀.posSemidef hS₁.posSemidef m₀ m₁]
    exact sq_nonneg _
  rw [weightedPhiWassersteinDist_def,
    @phiWassersteinDist_def (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace,
    @phiWassersteinEDist_def (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace,
    hcost_eq, hbw, ← ENNReal.ofReal_mul (by positivity),
    Real.invENNReal_ofReal φ (mul_nonneg (by positivity) hbw_nn),
    ENNReal.toReal_ofReal (Real.invNonneg_nonneg hφ.bijOn _),
    Real.apply_invNonneg hφ.bijOn (mul_nonneg (by positivity) hbw_nn), hrhs_eval]

end GaussianTheorem56

end Papers.arxiv_2606_26482

end
