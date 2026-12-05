module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhexiao Lin, Peter J. Bickel, Peng Ding,
   "Introducing the b-value: combining unbiased and biased estimators from a sensitivity
   analysis perspective", arXiv:2602.16310 (v1), https://arxiv.org/abs/2602.16310v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16310.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Matrix.Block
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder

/-!
# Multivariate Setup, Orthogonal Decomposition, and Noncentral Chi-Squared Helpers

This module provides the foundational multivariate definitions and analytical infrastructure for
Section 4 (`sec:multivariate`) of `arXiv:2602.16310v1`, shared by `MultivariateBasic.lean` and
`MultivariateST.lean`.

## Main declarations

- `precisionSum`, `multiPWWeight`, `quadForm`, `sqrt_mul_inv`, `toEuclideanLin_mul_apply`,
  `sqrt_toEuclideanLin_inv_sqrt`, `inv_sqrt_toEuclideanLin_sqrt`: precision sum
  $\Sigma_0^{-1} + \Sigma_1^{-1}$, precision weight matrix
  $(\Sigma_0^{-1} + \Sigma_1^{-1})^{-1} \Sigma_1^{-1}$, quadratic form, and shared matrix
  square-root action identities.
- `multiBivariateLaw`, `inBiasBox`, `IsValidMultiCI`, `IsMonotoneMultiCI`, `multiBValue`:
  multivariate normal model (`ass:normal_multi`), uniform bias-aware confidence region validity
  (`def:CI_multi`), monotonicity (`asp:monotonicity_multi`), and multivariate b-value boundary
  (`def:b_multi`).
- `multiPWEstimator`, `multiPTEstimator`, `multiSTEstimator`: multivariate precision-weighted,
  pretest, and generic soft-thresholding estimators (`sec:point_multi`).
- `hasLaw_multiStdPW_diff_pair`: multivariate orthogonal Gaussian decomposition of the
  standardized precision-weighted error and standardized estimator difference.
- `noncentralChiSqCdf`, `continuous_noncentralChiSqCdf`, `measureReal_prod_stdGaussian_shift_sq_le`,
  `multivariateGaussianPDFReal_le_of_norm_le`: noncentral chi-squared CDF API, Gaussian
  conditioning identity, and uniform Gaussian PDF domination bound.
- `isCompact_stdBiasBox`, `continuous_sInf_compact`, `sInf_Ici_eq_unique_root`: shared compactness
  and unique-root helpers for worst-case coverage equations.

## Source correspondence

Corresponds to Section 4.1–4.2 (`ass:normal_multi`, `def:CI_multi`, `eq:coverage_multi`,
`asp:monotonicity_multi`, `def:b_multi`, `eq:b_multi`, `sec:point_multi`) and the shared
orthogonal decomposition of Appendices `prop:CI_multi`, `prop:CI_multi_PT`, and `prop:CI_multi_ST`
of `arXiv:2602.16310v1`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_16310

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

variable {d : ℕ}

/-! ### Matrix Square-Root, Precision Sum, and Quadratic Form Helpers -/

/-- Precision sum $P = \Sigma_0^{-1} + \Sigma_1^{-1}$. -/
noncomputable def precisionSum (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  S₀⁻¹ + S₁⁻¹

/-- Precision weight matrix $W = (\Sigma_0^{-1} + \Sigma_1^{-1})^{-1} \Sigma_1^{-1}$. -/
noncomputable def multiPWWeight (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (precisionSum S₀ S₁)⁻¹ * S₁⁻¹

/-- Quadratic form $v^\top A v = \langle v, A v \rangle$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def quadForm (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪v, A.toEuclideanLin v⟫

/-- Defining equation for `precisionSum`. -/
theorem precisionSum_def (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) :
    precisionSum S₀ S₁ = S₀⁻¹ + S₁⁻¹ := by rfl

/-- Defining equation for `multiPWWeight`. -/
theorem multiPWWeight_def (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) :
    multiPWWeight S₀ S₁ = (precisionSum S₀ S₁)⁻¹ * S₁⁻¹ := by rfl

/-- Defining equation for `quadForm`. -/
theorem quadForm_def (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    quadForm A v = ⟪v, A.toEuclideanLin v⟫ := by rfl

/-- The sum of two positive-definite covariance matrices is positive definite. -/
theorem posDef_add_cov {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) : (S₀ + S₁).PosDef :=
  h₀.add h₁

/-- The precision sum $\Sigma_0^{-1} + \Sigma_1^{-1}$ of positive-definite matrices is positive
definite. -/
theorem posDef_precisionSum {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) : (precisionSum S₀ S₁).PosDef :=
  (Matrix.posDef_inv_iff.mpr h₀).add (Matrix.posDef_inv_iff.mpr h₁)

/-- For a real matrix `S`, its continuous-functional-calculus square root `CFC.sqrt S` is
symmetric. -/
theorem transpose_sqrt (S : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  have hpsd : (CFC.sqrt S).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hpsd.isHermitian.eq

private theorem sqrt_mul_sqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * CFC.sqrt S = S :=
  CFC.sqrt_mul_sqrt_self S hS.nonneg

/-- For a real positive-semidefinite matrix `S`, `(CFC.sqrt S)⁻¹ = CFC.sqrt S⁻¹`. -/
theorem inv_sqrt_eq_sqrt_inv {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    (CFC.sqrt S)⁻¹ = CFC.sqrt S⁻¹ :=
  hS.inv_sqrt

/-- The square root of a real positive-definite matrix is positive definite. -/
theorem posDef_sqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).PosDef := by
  have hpsd : (CFC.sqrt S).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  refine hpsd.posDef_iff_det_ne_zero.mpr ?_
  have hdet : (CFC.sqrt S).det = √S.det := by simpa using hS.posSemidef.det_sqrt
  rw [hdet]
  exact (Real.sqrt_pos.mpr hS.det_pos).ne'

private theorem transpose_of_posDef {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    Sᵀ = S := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq

/-- Symmetry of `(CFC.sqrt S)⁻¹` for positive-definite `S`. -/
theorem transpose_inv_sqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ᵀ = (CFC.sqrt S)⁻¹ :=
  transpose_of_posDef (Matrix.posDef_inv_iff.mpr (posDef_sqrt hS))

private theorem inv_sqrt_mul_sqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_sqrt hS).det_pos.ne')

private theorem sqrt_mul_inv_sqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (posDef_sqrt hS).det_pos.ne')

/-- `(CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹` for positive-definite `S`. -/
theorem inv_sqrt_mul_inv_sqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
  rw [inv_sqrt_eq_sqrt_inv hS.posSemidef,
    sqrt_mul_sqrt (Matrix.posDef_inv_iff.mpr hS).posSemidef]

/-- `(CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹ = 1` for positive-definite `S`. -/
theorem inv_sqrt_mul_self_mul_inv_sqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹ = 1 := by
  calc
    (CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹
      = (CFC.sqrt S)⁻¹ * (CFC.sqrt S * CFC.sqrt S) * (CFC.sqrt S)⁻¹ := by
        rw [sqrt_mul_sqrt hS.posSemidef]
    _ = ((CFC.sqrt S)⁻¹ * CFC.sqrt S) * (CFC.sqrt S * (CFC.sqrt S)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [inv_sqrt_mul_sqrt hS, sqrt_mul_inv_sqrt hS, Matrix.one_mul]

/-- `CFC.sqrt S * S⁻¹ = (CFC.sqrt S)⁻¹` for positive-definite `S`. -/
theorem sqrt_mul_inv {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    CFC.sqrt S * S⁻¹ = (CFC.sqrt S)⁻¹ := by
  rw [← inv_sqrt_mul_inv_sqrt hS, ← Matrix.mul_assoc, sqrt_mul_inv_sqrt hS, Matrix.one_mul]

/-- `(CFC.sqrt S)⁻¹ * S = CFC.sqrt S` for positive-definite `S`. -/
theorem inv_sqrt_mul_self {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * S = CFC.sqrt S := by
  calc
    (CFC.sqrt S)⁻¹ * S = (CFC.sqrt S)⁻¹ * (CFC.sqrt S * CFC.sqrt S) := by
      rw [sqrt_mul_sqrt hS.posSemidef]
    _ = ((CFC.sqrt S)⁻¹ * CFC.sqrt S) * CFC.sqrt S := by rw [Matrix.mul_assoc]
    _ = CFC.sqrt S := by rw [inv_sqrt_mul_sqrt hS, Matrix.one_mul]

/-- The identity matrix acts as the identity on `EuclideanSpace ℝ (Fin d)`. -/
theorem toEuclideanLin_one_apply (v : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
  ext i
  simp

/-- `(A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v)`. -/
theorem toEuclideanLin_mul_apply (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Applying `CFC.sqrt S` after `(CFC.sqrt S)⁻¹` is the identity. -/
theorem sqrt_toEuclideanLin_inv_sqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    (CFC.sqrt S).toEuclideanLin ((CFC.sqrt S)⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, sqrt_mul_inv_sqrt hS, toEuclideanLin_one_apply]

/-- Applying `(CFC.sqrt S)⁻¹` after `CFC.sqrt S` is the identity. -/
theorem inv_sqrt_toEuclideanLin_sqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    (CFC.sqrt S)⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, inv_sqrt_mul_sqrt hS, toEuclideanLin_one_apply]

/-- Coordinate dot-product formula for `quadForm`. -/
theorem quadForm_eq_dotProduct (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    quadForm A v = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [quadForm, PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For positive-semidefinite `A`, `quadForm A v = ‖(CFC.sqrt A).toEuclideanLin v‖ ^ 2`. -/
theorem quadForm_eq_norm_sq_sqrt {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadForm A v = ‖(CFC.sqrt A).toEuclideanLin v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt A) 1 v
  rw [toEuclideanLin_one_apply, Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_sqrt, sqrt_mul_sqrt hA] at h1
  exact h1.symm

/-- For positive-semidefinite `A`, `0 ≤ quadForm A v`. -/
theorem quadForm_nonneg {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadForm A v := by
  rw [quadForm_eq_norm_sq_sqrt hA]
  positivity

/-- The quadratic form `quadForm A` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_quadForm (A : Matrix (Fin d) (Fin d) ℝ) : Continuous (quadForm A) := by
  unfold quadForm
  fun_prop

/-- For `c ≠ 0`, the inverse of `c • 1` is `c⁻¹ • 1`. -/
theorem inv_smul_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • 1 := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- For `0 ≤ c`, `CFC.sqrt (c • 1) = √c • 1`. -/
theorem sqrt_smul_one {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (c • (1 : Matrix (Fin d) (Fin d) ℝ)) = √c • 1 := by
  have hnn : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ √c • 1 := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one.smul (Real.sqrt_nonneg c)
  refine CFC.sqrt_unique (b := √c • (1 : Matrix (Fin d) (Fin d) ℝ)) ?_ hnn
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hc]

/-! ### Multivariate Setup and Point Estimators (Section 4.1–4.2) -/

/-- Canonical joint law of independent $\hat\tau_0 \sim N(\tau, \Sigma_0)$ and
$\hat\tau_1 \sim N(\tau + \Delta, \Sigma_1)$ (Assumption `ass:normal_multi`). -/
noncomputable def multiBivariateLaw (τ Δ : EuclideanSpace ℝ (Fin d))
    (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (multivariateGaussian τ S₀).prod (multivariateGaussian (τ + Δ) S₁)

/-- Defining equation for `multiBivariateLaw`. -/
theorem multiBivariateLaw_def (τ Δ : EuclideanSpace ℝ (Fin d))
    (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) :
    multiBivariateLaw τ Δ S₀ S₁ =
      (multivariateGaussian τ S₀).prod (multivariateGaussian (τ + Δ) S₁) := by rfl

/-- `multiBivariateLaw` is a probability measure. -/
instance isProbabilityMeasure_multiBivariateLaw (τ Δ : EuclideanSpace ℝ (Fin d))
    (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (multiBivariateLaw τ Δ S₀ S₁) := by
  unfold multiBivariateLaw
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Any two independent multivariate normal estimators have joint law `multiBivariateLaw`. -/
theorem hasLaw_prodMk_multiBivariateLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ₀ τ₁ : Ω → EuclideanSpace ℝ (Fin d)}
    {τ Δ : EuclideanSpace ℝ (Fin d)} {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hind : IndepFun τ₀ τ₁ P)
    (h₀ : HasLaw τ₀ (multivariateGaussian τ S₀) P)
    (h₁ : HasLaw τ₁ (multivariateGaussian (τ + Δ) S₁) P) :
    HasLaw (fun ω ↦ (τ₀ ω, τ₁ ω)) (multiBivariateLaw τ Δ S₀ S₁) P :=
  (indepFun_iff_hasLaw_prodMk_prod h₀ h₁).mp hind

/-- Relative bias hyperrectangle condition $|\Sigma^{-1/2} \Delta|_j \le b_j$ for all $j$
(`sec:multivariate`). -/
def inBiasBox (S : Matrix (Fin d) (Fin d) ℝ) (b Δ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin d, |((CFC.sqrt S)⁻¹.toEuclideanLin Δ) j| ≤ b j

/-- Defining equation for `inBiasBox`. -/
theorem inBiasBox_def (S : Matrix (Fin d) (Fin d) ℝ) (b Δ : EuclideanSpace ℝ (Fin d)) :
    inBiasBox S b Δ = ∀ j : Fin d, |((CFC.sqrt S)⁻¹.toEuclideanLin Δ) j| ≤ b j := by rfl

/-- Zero bias belongs to `inBiasBox S b` whenever $b \ge 0$ coordinatewise. -/
theorem inBiasBox_zero {S : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (hb : ∀ j, 0 ≤ b j) : inBiasBox S b 0 := fun j ↦ by
  simpa using hb j

/-- `inBiasBox` is coordinatewise monotone in $b$. -/
theorem inBiasBox_mono {S : Matrix (Fin d) (Fin d) ℝ} {b b' Δ : EuclideanSpace ℝ (Fin d)}
    (hbb' : ∀ j, b j ≤ b' j) (hΔ : inBiasBox S b Δ) : inBiasBox S b' Δ :=
  fun j ↦ (hΔ j).trans (hbb' j)

/-- Characterization of `inBiasBox` after substituting $\Delta = \Sigma^{1/2} t$. -/
theorem inBiasBox_sqrt_iff {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (b t : EuclideanSpace ℝ (Fin d)) :
    inBiasBox S b ((CFC.sqrt S).toEuclideanLin t) ↔ ∀ j : Fin d, |t j| ≤ b j := by
  simp only [inBiasBox, inv_sqrt_toEuclideanLin_sqrt hS]

/-- Pointwise equivalence between $\tau \in \hat\tau - \mathcal{I}$ and
$\hat\tau - \tau \in \mathcal{I}$ in $\mathbb{R}^d$ (`eq:coverage_multi`). -/
theorem mem_sub_set_multi_iff (τ t : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    τ ∈ (fun a ↦ t - a) '' E ↔ t - τ ∈ E := by
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨t - τ, h, by abel_nf⟩

/-- Uniform bias-aware multivariate confidence region validity (Definition `def:CI_multi`,
equation `eq:coverage_multi`). -/
def IsValidMultiCI (τ : EuclideanSpace ℝ (Fin d)) (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (ζ : ℝ)
    (est : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  1 - ζ ≤ sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
    p = (multiBivariateLaw τ Δ S₀ S₁).real
      {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        est x.1 x.2 - τ ∈ I b ζ x.1 x.2}}

/-- Defining equation for `IsValidMultiCI`. -/
theorem IsValidMultiCI_def (τ : EuclideanSpace ℝ (Fin d)) (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (ζ : ℝ)
    (est : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Set (EuclideanSpace ℝ (Fin d))) :
    IsValidMultiCI τ S₀ S₁ S b ζ est I =
      (1 - ζ ≤ sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
        p = (multiBivariateLaw τ Δ S₀ S₁).real
          {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            est x.1 x.2 - τ ∈ I b ζ x.1 x.2}}) := by rfl

/-- Monotonicity conditions on $\mathcal{I}(b, \zeta)$ in $\mathbb{R}^d$
(Assumption `asp:monotonicity_multi`). -/
def IsMonotoneMultiCI
    (I : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ t₀ t₁ ζ b b', (∀ j, 0 ≤ b j) → (∀ j, b j ≤ b' j) → I b ζ t₀ t₁ ⊆ I b' ζ t₀ t₁) ∧
  (∀ t₀ t₁ b ζ ζ', 0 < ζ' → ζ' ≤ ζ → ζ < 1 → I b ζ t₀ t₁ ⊆ I b ζ' t₀ t₁)

/-- Defining equation for `IsMonotoneMultiCI`. -/
theorem IsMonotoneMultiCI_def
    (I : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Set (EuclideanSpace ℝ (Fin d))) :
    IsMonotoneMultiCI I =
      ((∀ t₀ t₁ ζ b b', (∀ j, 0 ≤ b j) → (∀ j, b j ≤ b' j) → I b ζ t₀ t₁ ⊆ I b' ζ t₀ t₁) ∧
        (∀ t₀ t₁ b ζ ζ', 0 < ζ' → ζ' ≤ ζ → ζ < 1 → I b ζ t₀ t₁ ⊆ I b ζ' t₀ t₁)) := by rfl

/-- The multivariate b-value boundary $\partial\{b \ge 0 : 0 \in \hat\tau - \mathcal{I}(b, \zeta)\}$
(Definition `def:b_multi`, equation `eq:b_multi`). -/
def multiBValue (ζ : ℝ)
    (est : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Set (EuclideanSpace ℝ (Fin d)))
    (t₀ t₁ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  frontier {b : EuclideanSpace ℝ (Fin d) | (∀ j, 0 ≤ b j) ∧ est t₀ t₁ ∈ I b ζ t₀ t₁}

/-- Defining equation for `multiBValue`. -/
theorem multiBValue_def (ζ : ℝ)
    (est : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Set (EuclideanSpace ℝ (Fin d)))
    (t₀ t₁ : EuclideanSpace ℝ (Fin d)) :
    multiBValue ζ est I t₀ t₁ =
      frontier {b : EuclideanSpace ℝ (Fin d) | (∀ j, 0 ≤ b j) ∧ est t₀ t₁ ∈ I b ζ t₀ t₁} := by
  rfl

/-- Multivariate precision-weighted estimator $\hat\tau_{\rm PW}$ (Section `sec:point_multi`). -/
noncomputable def multiPWEstimator (t₀ t₁ : EuclideanSpace ℝ (Fin d))
    (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) : EuclideanSpace ℝ (Fin d) :=
  t₀ + (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀)

/-- Defining equation for `multiPWEstimator`. -/
theorem multiPWEstimator_def (t₀ t₁ : EuclideanSpace ℝ (Fin d))
    (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) :
    multiPWEstimator t₀ t₁ S₀ S₁ = t₀ + (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀) := by rfl

/-- Weighted-average form $\hat\tau_{\rm PW} = (\Sigma_0^{-1} + \Sigma_1^{-1})^{-1}
(\Sigma_0^{-1} \hat\tau_0 + \Sigma_1^{-1} \hat\tau_1)$ (Section `sec:point_multi`). -/
theorem multiPWEstimator_eq_weighted_avg {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (t₀ t₁ : EuclideanSpace ℝ (Fin d)) :
    multiPWEstimator t₀ t₁ S₀ S₁ =
      (precisionSum S₀ S₁)⁻¹.toEuclideanLin
        (S₀⁻¹.toEuclideanLin t₀ + S₁⁻¹.toEuclideanLin t₁) := by
  have hP := posDef_precisionSum h₀ h₁
  have hPinv : (precisionSum S₀ S₁)⁻¹ * precisionSum S₀ S₁ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) - multiPWWeight S₀ S₁ =
      (precisionSum S₀ S₁)⁻¹ * S₀⁻¹ := by
    have hsum : (precisionSum S₀ S₁)⁻¹ * S₀⁻¹ + (precisionSum S₀ S₁)⁻¹ * S₁⁻¹ = 1 := by
      rw [← Matrix.mul_add, ← precisionSum_def, hPinv]
    rw [multiPWWeight_def]
    exact (eq_sub_of_add_eq hsum).symm
  have hlin : multiPWEstimator t₀ t₁ S₀ S₁ =
      ((1 : Matrix (Fin d) (Fin d) ℝ) - multiPWWeight S₀ S₁).toEuclideanLin t₀ +
        (multiPWWeight S₀ S₁).toEuclideanLin t₁ := by
    simp only [multiPWEstimator, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]
    abel
  rw [hlin, h1, multiPWWeight_def, map_add, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

/-- Multivariate pretest estimator $\hat\tau_{\rm PT}$ with critical value $q$
(Section `sec:point_multi`). -/
noncomputable def multiPTEstimator (t₀ t₁ : EuclideanSpace ℝ (Fin d))
    (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) : EuclideanSpace ℝ (Fin d) :=
  t₀ + if ‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (t₁ - t₀)‖ ^ 2 ≤ q
    then (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀)
    else 0

/-- Defining equation for `multiPTEstimator`. -/
theorem multiPTEstimator_def (t₀ t₁ : EuclideanSpace ℝ (Fin d))
    (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) :
    multiPTEstimator t₀ t₁ S₀ S₁ q =
      t₀ + if ‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (t₁ - t₀)‖ ^ 2 ≤ q
        then (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀)
        else 0 := by rfl

/-- Pretest estimator written as $\hat\tau_{\rm PW}$ minus the rejected shrinkage term. -/
theorem multiPTEstimator_eq_pw_sub (t₀ t₁ : EuclideanSpace ℝ (Fin d))
    (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) :
    multiPTEstimator t₀ t₁ S₀ S₁ q =
      multiPWEstimator t₀ t₁ S₀ S₁ -
        if ‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (t₁ - t₀)‖ ^ 2 ≤ q then 0
        else (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀) := by
  unfold multiPTEstimator multiPWEstimator
  split_ifs <;> abel

/-- Multivariate generic soft-thresholding estimator $\hat\tau_{\rm ST}$ with threshold $q$ and
shrinkage function $h_q^*$ (Section `sec:point_multi`). -/
noncomputable def multiSTEstimator (t₀ t₁ : EuclideanSpace ℝ (Fin d))
    (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) (hStar : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  t₀ +
    (if ‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (t₁ - t₀)‖ ^ 2 ≤ q
      then (1 : ℝ)
      else hStar (‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (t₁ - t₀)‖ ^ 2)) •
      (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀)

/-- Defining equation for `multiSTEstimator`. -/
theorem multiSTEstimator_def (t₀ t₁ : EuclideanSpace ℝ (Fin d))
    (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) (hStar : ℝ → ℝ) :
    multiSTEstimator t₀ t₁ S₀ S₁ q hStar =
      t₀ +
        (if ‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (t₁ - t₀)‖ ^ 2 ≤ q
          then (1 : ℝ)
          else hStar (‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (t₁ - t₀)‖ ^ 2)) •
          (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀) := by rfl

/-- Generic soft-thresholding estimator written as $\hat\tau_{\rm PW}$ minus the excess shrinkage
term. -/
theorem multiSTEstimator_eq_pw_sub (t₀ t₁ : EuclideanSpace ℝ (Fin d))
    (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) (hStar : ℝ → ℝ) :
    multiSTEstimator t₀ t₁ S₀ S₁ q hStar =
      multiPWEstimator t₀ t₁ S₀ S₁ -
        (if ‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (t₁ - t₀)‖ ^ 2 ≤ q
          then (0 : ℝ)
          else 1 - hStar (‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (t₁ - t₀)‖ ^ 2)) •
          (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀) := by
  unfold multiSTEstimator multiPWEstimator
  split_ifs
  · simp
  · rw [sub_smul, one_smul]
    abel

/-- Taking $h_q^* \equiv 0$ recovers the pretest estimator. -/
theorem multiSTEstimator_zero_eq_multiPTEstimator (t₀ t₁ : EuclideanSpace ℝ (Fin d))
    (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) :
    multiSTEstimator t₀ t₁ S₀ S₁ q (fun _ ↦ 0) = multiPTEstimator t₀ t₁ S₀ S₁ q := by
  unfold multiSTEstimator multiPTEstimator
  split_ifs <;> simp

/-- Taking $h_q^* \equiv 1$ recovers the precision-weighted estimator. -/
theorem multiSTEstimator_one_eq_multiPWEstimator (t₀ t₁ : EuclideanSpace ℝ (Fin d))
    (S₀ S₁ : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) :
    multiSTEstimator t₀ t₁ S₀ S₁ q (fun _ ↦ 1) = multiPWEstimator t₀ t₁ S₀ S₁ := by
  unfold multiSTEstimator multiPWEstimator
  split_ifs <;> simp

/-! ### Multivariate Orthogonal Gaussian Decomposition -/

/-- A block-diagonal matrix with positive-semidefinite blocks is positive semidefinite. -/
theorem posSemidef_fromBlocks_zero {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (h₀ : S₀.PosSemidef) (h₁ : S₁.PosSemidef) :
    (Matrix.fromBlocks S₀ 0 0 S₁).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    cases i <;> cases j
    · simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h₀.isHermitian _) _
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply]
    · simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h₁.isHermitian _) _
  · have hx : star x ⬝ᵥ (Matrix.fromBlocks S₀ 0 0 S₁ *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (S₀ *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ (S₁ *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum]
    rw [hx]
    exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₀).2 _)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₁).2 _)

/-- Pushforward of a block-diagonal multivariate Gaussian under `EuclideanSpace.sumEquivProd`
is the product of the two marginal Gaussians. -/
theorem map_sumEquivProd_multivariateGaussian_fromBlocks
    (μ₀ μ₁ : EuclideanSpace ℝ (Fin d)) {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (h₀ : S₀.PosSemidef) (h₁ : S₁.PosSemidef) :
    (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₀, μ₁))
        (Matrix.fromBlocks S₀ 0 0 S₁)).map EuclideanSpace.sumEquivProd =
      (multivariateGaussian μ₀ S₀).prod (multivariateGaussian μ₁ S₁) := by
  let m := EuclideanSpace.sumEquivProd.symm (μ₀, μ₁)
  let S := Matrix.fromBlocks S₀ 0 0 S₁
  have hS : S.PosSemidef := posSemidef_fromBlocks_zero h₀ h₁
  let P₁ : Matrix (Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.of fun i j ↦ match j with | Sum.inl k => (1 : Matrix (Fin d) (Fin d) ℝ) i k | _ => 0
  let P₂ : Matrix (Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.of fun i j ↦ match j with | Sum.inr k => (1 : Matrix (Fin d) (Fin d) ℝ) i k | _ => 0
  have hP₁ : ∀ x : EuclideanSpace ℝ (Fin d ⊕ Fin d),
      P₁.toEuclideanLin x = (EuclideanSpace.sumEquivProd x).1 := fun x ↦ by
    ext i
    simp [P₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply]
  have hP₂ : ∀ x : EuclideanSpace ℝ (Fin d ⊕ Fin d),
      P₂.toEuclideanLin x = (EuclideanSpace.sumEquivProd x).2 := fun x ↦ by
    ext i
    simp [P₂, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply]
  have hcross : P₁ * S * P₂ᵀ = 0 := by
    ext i j
    simp [P₁, P₂, S, Matrix.mul_apply, Fintype.sum_sum_type]
  have hind : IndepFun (fun x ↦ P₁.toEuclideanLin x) (fun x ↦ P₂.toEuclideanLin x)
      (multivariateGaussian m S) :=
    (TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff m hS P₁ P₂).mpr hcross
  have hlaw₁ : HasLaw (fun x ↦ P₁.toEuclideanLin x) (multivariateGaussian μ₀ S₀)
      (multivariateGaussian m S) := by
    refine ⟨by fun_prop, ?_⟩
    have hcov : P₁ * S * P₁ᵀ = S₀ := by
      ext i j
      simp [P₁, S, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hmean : P₁.toEuclideanLin m = μ₀ := by
      rw [hP₁]
      simp [m]
    simpa [hcov, hmean] using
      TauCeti.Probability.map_affine_multivariateGaussian m hS P₁ 0
  have hlaw₂ : HasLaw (fun x ↦ P₂.toEuclideanLin x) (multivariateGaussian μ₁ S₁)
      (multivariateGaussian m S) := by
    refine ⟨by fun_prop, ?_⟩
    have hcov : P₂ * S * P₂ᵀ = S₁ := by
      ext i j
      simp [P₂, S, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hmean : P₂.toEuclideanLin m = μ₁ := by
      rw [hP₂]
      simp [m]
    simpa [hcov, hmean] using
      TauCeti.Probability.map_affine_multivariateGaussian m hS P₂ 0
  have hpair := (indepFun_iff_hasLaw_prodMk_prod hlaw₁ hlaw₂).mp hind
  have heq : (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
      (P₁.toEuclideanLin x, P₂.toEuclideanLin x)) = EuclideanSpace.sumEquivProd := by
    funext x
    exact Prod.ext (hP₁ x) (hP₂ x)
  rw [← heq]
  exact hpair.map_eq

/-- Under `multiBivariateLaw τ Δ S₀ S₁`, the standardized precision-weighted error
$(\Sigma_0^{-1} + \Sigma_1^{-1})^{1/2}(\hat\tau_{\rm PW} - \tau)$ and standardized estimator
difference $(\Sigma_0 + \Sigma_1)^{-1/2}(\hat\tau_1 - \hat\tau_0)$ are independent identity-
covariance multivariate Gaussians. -/
theorem hasLaw_multiStdPW_diff_pair {τ Δ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) :
    HasLaw
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((CFC.sqrt (precisionSum S₀ S₁)).toEuclideanLin (multiPWEstimator p.1 p.2 S₀ S₁ - τ),
          (CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (p.2 - p.1)))
      ((multivariateGaussian
          ((CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ)) 1).prod
        (multivariateGaussian ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin Δ) 1))
      (multiBivariateLaw τ Δ S₀ S₁) := by
  set P := precisionSum S₀ S₁
  set Q := S₀ + S₁
  have hP : P.PosDef := posDef_precisionSum h₀ h₁
  have hQ : Q.PosDef := posDef_add_cov h₀ h₁
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)
  let A : Matrix (Fin d) (Fin d) ℝ := (CFC.sqrt P)⁻¹ * S₀⁻¹
  let B : Matrix (Fin d) (Fin d) ℝ := (CFC.sqrt P)⁻¹ * S₁⁻¹
  let C : Matrix (Fin d) (Fin d) ℝ := -(CFC.sqrt Q)⁻¹
  let D : Matrix (Fin d) (Fin d) ℝ := (CFC.sqrt Q)⁻¹
  let L : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks A B C D
  let c : EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
    e.symm (-(CFC.sqrt P).toEuclideanLin τ, 0)
  let T : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ ((CFC.sqrt P).toEuclideanLin (multiPWEstimator p.1 p.2 S₀ S₁ - τ),
      (CFC.sqrt Q)⁻¹.toEuclideanLin (p.2 - p.1))
  have hT_eq : ∀ p, T p = e (L.toEuclideanLin (e.symm p) + c) := by
    rintro ⟨t₀, t₁⟩
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply]
    have hfst : (e (L.toEuclideanLin (e.symm (t₀, t₁)))).1 =
        A.toEuclideanLin t₀ + B.toEuclideanLin t₁ := by
      ext i
      change (L *ᵥ (e.symm (t₀, t₁)).ofLp) (Sum.inl i) =
        (A *ᵥ t₀.ofLp) i + (B *ᵥ t₁.ofLp) i
      simp only [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
      rfl
    have hsnd : (e (L.toEuclideanLin (e.symm (t₀, t₁)))).2 =
        C.toEuclideanLin t₀ + D.toEuclideanLin t₁ := by
      ext i
      change (L *ᵥ (e.symm (t₀, t₁)).ofLp) (Sum.inr i) =
        (C *ᵥ t₀.ofLp) i + (D *ᵥ t₁.ofLp) i
      simp only [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      rfl
    refine Prod.ext ?_ ?_
    · simp only [T, Prod.fst_add, hfst, multiPWEstimator_eq_weighted_avg h₀ h₁, map_sub, map_add,
        ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, A, B]
      rw [show precisionSum S₀ S₁ = P from rfl, sqrt_mul_inv hP, sub_eq_add_neg]
    · simp only [T, Prod.snd_add, hsnd, add_zero, C, D, map_neg, LinearMap.neg_apply, map_sub]
      abel
  have hT_meas : Measurable T := by
    rw [show T = fun p ↦ e (L.toEuclideanLin (e.symm p) + c) from funext hT_eq]
    fun_prop
  refine ⟨hT_meas.aemeasurable, ?_⟩
  have hcomp_eq : T ∘ e = e ∘ fun z ↦ L.toEuclideanLin z + c := by
    funext z
    simpa [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hT_eq (e z)
  have hS : (Matrix.fromBlocks S₀ 0 0 S₁).PosSemidef :=
    posSemidef_fromBlocks_zero h₀.posSemidef h₁.posSemidef
  have hcov : L * Matrix.fromBlocks S₀ 0 0 S₁ * Lᵀ =
      Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 1 := by
    have hS₀inv : S₀⁻¹ * S₀ = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h₀.det_pos.ne')
    have hS₁inv : S₁⁻¹ * S₁ = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h₁.det_pos.ne')
    have hS₀invT : (S₀⁻¹)ᵀ = S₀⁻¹ := transpose_of_posDef (Matrix.posDef_inv_iff.mpr h₀)
    have hS₁invT : (S₁⁻¹)ᵀ = S₁⁻¹ := transpose_of_posDef (Matrix.posDef_inv_iff.mpr h₁)
    have hPT : (CFC.sqrt P)⁻¹ᵀ = (CFC.sqrt P)⁻¹ := transpose_inv_sqrt hP
    have hQT : (CFC.sqrt Q)⁻¹ᵀ = (CFC.sqrt Q)⁻¹ := transpose_inv_sqrt hQ
    have hA_mul : A * S₀ = (CFC.sqrt P)⁻¹ := by
      simp only [A, Matrix.mul_assoc, hS₀inv, Matrix.mul_one]
    have hB_mul : B * S₁ = (CFC.sqrt P)⁻¹ := by
      simp only [B, Matrix.mul_assoc, hS₁inv, Matrix.mul_one]
    have hAT : Aᵀ = S₀⁻¹ * (CFC.sqrt P)⁻¹ := by
      simp only [A, Matrix.transpose_mul, hS₀invT, hPT]
    have hBT : Bᵀ = S₁⁻¹ * (CFC.sqrt P)⁻¹ := by
      simp only [B, Matrix.transpose_mul, hS₁invT, hPT]
    have hCT : Cᵀ = -(CFC.sqrt Q)⁻¹ := by simp only [C, Matrix.transpose_neg, hQT]
    have hDT : Dᵀ = (CFC.sqrt Q)⁻¹ := by simp only [D, hQT]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add]
    congr 1
    · rw [hA_mul, hB_mul, hAT, hBT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul,
        ← Matrix.mul_add, ← precisionSum_def, inv_sqrt_mul_self_mul_inv_sqrt hP]
    · rw [hA_mul, hB_mul, hCT, hDT, Matrix.mul_neg, neg_add_cancel]
    · rw [hAT, hBT, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      have h1 : C * S₀ * S₀⁻¹ = -(CFC.sqrt Q)⁻¹ := by
        simp only [C, Matrix.neg_mul, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h₀.det_pos.ne'), Matrix.mul_one]
      have h2 : D * S₁ * S₁⁻¹ = (CFC.sqrt Q)⁻¹ := by
        simp only [D, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h₁.det_pos.ne'), Matrix.mul_one]
      rw [h1, h2, Matrix.neg_mul, neg_add_cancel]
    · rw [hCT, hDT]
      simp only [C, D, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.add_mul,
        ← Matrix.mul_add]
      exact inv_sqrt_mul_self_mul_inv_sqrt hQ
  have hmean : L.toEuclideanLin (e.symm (τ, τ + Δ)) + c =
      e.symm ((CFC.sqrt P)⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ),
        (CFC.sqrt Q)⁻¹.toEuclideanLin Δ) := by
    apply e.injective
    rw [← hT_eq (τ, τ + Δ), ContinuousLinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · dsimp only [T]
      rw [multiPWEstimator_eq_weighted_avg h₀ h₁, map_add (S₁⁻¹.toEuclideanLin)]
      have hPtau : S₀⁻¹.toEuclideanLin τ + S₁⁻¹.toEuclideanLin τ = P.toEuclideanLin τ := by
        simp [P, precisionSum]
      have hlin : (precisionSum S₀ S₁)⁻¹.toEuclideanLin
            (S₀⁻¹.toEuclideanLin τ + (S₁⁻¹.toEuclideanLin τ + S₁⁻¹.toEuclideanLin Δ)) - τ =
          (precisionSum S₀ S₁)⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ) := by
        rw [← add_assoc, hPtau, map_add, ← toEuclideanLin_mul_apply,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne'),
          toEuclideanLin_one_apply, add_sub_cancel_left]
      rw [hlin, ← toEuclideanLin_mul_apply, show precisionSum S₀ S₁ = P from rfl, sqrt_mul_inv hP]
    · simp only [T, add_sub_cancel_left]
  rw [multiBivariateLaw,
    ← map_sumEquivProd_multivariateGaussian_fromBlocks τ (τ + Δ) h₀.posSemidef h₁.posSemidef,
    Measure.map_map hT_meas e.continuous.measurable, hcomp_eq,
    ← Measure.map_map e.continuous.measurable (by fun_prop),
    TauCeti.Probability.map_affine_multivariateGaussian _ hS L c, hcov, hmean,
    map_sumEquivProd_multivariateGaussian_fromBlocks _ _
      Matrix.PosSemidef.one Matrix.PosSemidef.one]

/-- Marginal law of the standardized precision-weighted error under `multiBivariateLaw`. -/
theorem hasLaw_multiStdPW {τ Δ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) :
    HasLaw
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (CFC.sqrt (precisionSum S₀ S₁)).toEuclideanLin (multiPWEstimator p.1 p.2 S₀ S₁ - τ))
      (multivariateGaussian
        ((CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ)) 1)
      (multiBivariateLaw τ Δ S₀ S₁) :=
  MeasureTheory.measurePreserving_fst.hasLaw.fun_comp (hasLaw_multiStdPW_diff_pair h₀ h₁)

/-- Law of the precision-weighted quadratic form under `multiBivariateLaw`. -/
theorem hasLaw_multiPWQuadForm {τ Δ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) :
    HasLaw
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        quadForm (precisionSum S₀ S₁) (multiPWEstimator p.1 p.2 S₀ S₁ - τ))
      (TauCeti.Probability.noncentralChiSquaredMeasure d
        (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ)‖₊ ^ 2))
      (multiBivariateLaw τ Δ S₀ S₁) := by
  have hP := (posDef_precisionSum h₀ h₁).posSemidef
  have hnorm := (hasLaw_multiStdPW (τ := τ) (Δ := Δ) h₀ h₁).norm_sq_multivariateGaussian
  simpa only [Fintype.card_fin, ← quadForm_eq_norm_sq_sqrt hP] using hnorm

/-! ### Noncentral Chi-Squared CDF and Multivariate Gaussian Conditioning Helpers -/

/-- Noncentral chi-squared cumulative distribution function $\Psi_d(M; \lambda)$. -/
noncomputable def noncentralChiSqCdf (d : ℕ) (M l : ℝ) : ℝ :=
  cdf (TauCeti.Probability.noncentralChiSquaredMeasure d l.toNNReal) M

/-- Defining equation for `noncentralChiSqCdf`. -/
theorem noncentralChiSqCdf_def (d : ℕ) (M l : ℝ) :
    noncentralChiSqCdf d M l =
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure d l.toNNReal) M := by rfl

/-- `0 ≤ noncentralChiSqCdf d M l`. -/
theorem noncentralChiSqCdf_nonneg (d : ℕ) (M l : ℝ) : 0 ≤ noncentralChiSqCdf d M l :=
  cdf_nonneg _ M

/-- `noncentralChiSqCdf d M l ≤ 1`. -/
theorem noncentralChiSqCdf_le_one (d : ℕ) (M l : ℝ) : noncentralChiSqCdf d M l ≤ 1 :=
  cdf_le_one _ M

/-- At positive degrees of freedom, `noncentralChiSqCdf d 0 l = 0`. -/
@[simp]
theorem noncentralChiSqCdf_zero_left {d : ℕ} (hd : 0 < d) (l : ℝ) :
    noncentralChiSqCdf d 0 l = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp [noncentralChiSqCdf, TauCeti.Probability.cdf_noncentralChiSquaredMeasure_zero
    (Nat.cast_nonneg d), hd0]

/-- For positive degrees of freedom, `M ↦ noncentralChiSqCdf d M l` is strictly increasing on
$[0, \infty)$. -/
theorem strictMonoOn_noncentralChiSqCdf_left {d : ℕ} (hd : 0 < d) (l : ℝ) :
    StrictMonoOn (fun M ↦ noncentralChiSqCdf d M l) (Ici 0) :=
  TauCeti.Probability.strictMonoOn_cdf_noncentralChiSquaredMeasure (Nat.cast_nonneg d)
    (Or.inl (Nat.cast_ne_zero.mpr hd.ne'))

/-- `noncentralChiSqCdf d M l` is non-increasing in the noncentrality parameter $l$. -/
theorem noncentralChiSqCdf_anti_right (d : ℕ) (M : ℝ) {l₁ l₂ : ℝ} (hl : l₁ ≤ l₂) :
    noncentralChiSqCdf d M l₂ ≤ noncentralChiSqCdf d M l₁ :=
  TauCeti.Probability.cdf_noncentralChiSquaredMeasure_le (Nat.cast_nonneg d) le_rfl
    (Real.toNNReal_le_toNNReal hl) M

/-- For positive degrees of freedom, `(M, l) ↦ noncentralChiSqCdf d M l` is jointly continuous on
$\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_noncentralChiSqCdf {d : ℕ} (hd : 0 < d) :
    Continuous (fun p : ℝ × ℝ ↦ noncentralChiSqCdf d p.1 p.2) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [continuous_iff_continuousAt]
  intro ⟨M₀, l₀⟩
  set R : ℝ := max l₀ 0 + 1
  have hR : 0 ≤ R := by positivity
  let s : Set (ℝ × ℝ) := univ ×ˢ Iic R
  have hcontOn : ContinuousOn (fun p : ℝ × ℝ ↦ noncentralChiSqCdf d p.1 p.2) s := by
    have heq : (fun p : ℝ × ℝ ↦ noncentralChiSqCdf d p.1 p.2) =
        fun p ↦ ∑' n : ℕ,
          (Real.exp (-(p.2.toNNReal : ℝ) / 2) * ((p.2.toNNReal : ℝ) / 2) ^ n / n.factorial) *
            TauCeti.regularizedGamma (((d : ℝ) + 2 * n) / 2) (p.1 / 2) := by
      funext ⟨M, l⟩
      exact TauCeti.Probability.cdf_noncentralChiSquaredMeasure_eq hdpos l.toNNReal M
    rw [heq]
    refine continuousOn_tsum (u := fun n : ℕ ↦ (R / 2) ^ n / n.factorial) ?_ ?_ ?_
    · intro n
      refine Continuous.continuousOn ?_
      have h1 : Continuous (fun p : ℝ × ℝ ↦ (p.2.toNNReal : ℝ)) :=
        NNReal.continuous_coe.comp (continuous_real_toNNReal.comp continuous_snd)
      have h2 : Continuous (fun p : ℝ × ℝ ↦
          TauCeti.regularizedGamma (((d : ℝ) + 2 * n) / 2) (p.1 / 2)) :=
        (TauCeti.continuous_regularizedGamma _).comp (continuous_fst.div_const 2)
      exact (((Real.continuous_exp.comp (h1.neg.div_const 2)).mul
        ((h1.div_const 2).pow n)).div_const _).mul h2
    · exact Real.summable_pow_div_factorial (R / 2)
    · intro n ⟨M, l⟩ hmem
      have hlR : l ≤ R := hmem.2
      have hl_nn : (0 : ℝ) ≤ (l.toNNReal : ℝ) := l.toNNReal.coe_nonneg
      have hl_le : (l.toNNReal : ℝ) ≤ R := by
        rw [Real.coe_toNNReal']; exact max_le hlR hR
      have hexp : Real.exp (-(l.toNNReal : ℝ) / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      have hgam0 : 0 ≤ TauCeti.regularizedGamma (((d : ℝ) + 2 * n) / 2) (M / 2) :=
        TauCeti.regularizedGamma_nonneg _ _
      have hgam1 : TauCeti.regularizedGamma (((d : ℝ) + 2 * n) / 2) (M / 2) ≤ 1 :=
        TauCeti.regularizedGamma_le_one _ _
      have hnonneg : 0 ≤ (Real.exp (-(l.toNNReal : ℝ) / 2) *
          ((l.toNNReal : ℝ) / 2) ^ n / n.factorial) *
          TauCeti.regularizedGamma (((d : ℝ) + 2 * n) / 2) (M / 2) := by positivity
      rw [Real.norm_of_nonneg hnonneg]
      calc
        (Real.exp (-(l.toNNReal : ℝ) / 2) * ((l.toNNReal : ℝ) / 2) ^ n / n.factorial) *
            TauCeti.regularizedGamma (((d : ℝ) + 2 * n) / 2) (M / 2)
          ≤ (1 * ((l.toNNReal : ℝ) / 2) ^ n / n.factorial) * 1 := by gcongr
        _ ≤ (R / 2) ^ n / n.factorial := by rw [one_mul, mul_one]; gcongr
  have hmem_nhds : s ∈ 𝓝 (M₀, l₀) := by
    refine Filter.mem_of_superset ((isOpen_univ.prod (isOpen_Iio (a := R))).mem_nhds ?_) ?_
    · exact ⟨trivial, show l₀ < R by dsimp only [R]; linarith [le_max_left l₀ 0]⟩
    · exact Set.prod_mono Subset.rfl Iio_subset_Iic_self
  exact hcontOn.continuousAt hmem_nhds

/-- For $Z \sim N(m, I_d)$, $P(\|Z\|^2 \le M) = \Psi_d(M; \|m\|^2)$. -/
theorem measureReal_stdGaussian_norm_sq_le (m : EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)).real
        {z : EuclideanSpace ℝ (Fin d) | ‖z‖ ^ 2 ≤ M} =
      noncentralChiSqCdf d M (‖m‖ ^ 2) := by
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (TauCeti.Probability.noncentralChiSquaredMeasure d (‖m‖₊ ^ 2))
      (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.map_norm_sq_multivariateGaussian_noncentral m
  have : IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure d (‖m‖₊ ^ 2)) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (Nat.cast_nonneg d) _
  have hnn : (‖m‖ ^ 2).toNNReal = ‖m‖₊ ^ 2 := by
    apply NNReal.coe_injective
    simp
  have hset : {z : EuclideanSpace ℝ (Fin d) | ‖z‖ ^ 2 ≤ M} =
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) ⁻¹' Iic M := rfl
  rw [hset, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic,
    hlaw.map_eq, ← measureReal_def, ← cdf_eq_real, noncentralChiSqCdf, hnn]

/-- For $Z \sim N(m, I_d)$ and shift $c$, $P(\|Z - c\|^2 \le M) = \Psi_d(M; \|m - c\|^2)$. -/
theorem measureReal_stdGaussian_sub_norm_sq_le (m c : EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)).real
        {z : EuclideanSpace ℝ (Fin d) | ‖z - c‖ ^ 2 ≤ M} =
      noncentralChiSqCdf d M (‖m - c‖ ^ 2) := by
  have hmap : (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun z ↦ z - c) =
      multivariateGaussian (m - c) (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian m
      (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)) 1 (-c)
    simpa [sub_eq_add_neg] using h
  have hset : {z : EuclideanSpace ℝ (Fin d) | ‖z - c‖ ^ 2 ≤ M} =
      (fun z ↦ z - c) ⁻¹' {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ^ 2 ≤ M} := rfl
  have hmeas_set : MeasurableSet {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ^ 2 ≤ M} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [hset, measureReal_def, ← Measure.map_apply (by fun_prop) hmeas_set, hmap,
    ← measureReal_def, measureReal_stdGaussian_norm_sq_le]

/-- Conditioning identity for independent identity-covariance Gaussians $(Z, U)$:
$P(U \in S \wedge \|Z - \mathrm{shift}(U)\|^2 \le M) =
\int_{u \in S} \Psi_d(M; \|m_Z - \mathrm{shift}(u)\|^2) \phi_{m_U, I_d}(u)\,du$. -/
theorem measureReal_prod_stdGaussian_shift_sq_le
    (mZ mU : EuclideanSpace ℝ (Fin d))
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    {shift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hshift : Measurable shift)
    (M : ℝ) :
    ((multivariateGaussian mZ (1 : Matrix (Fin d) (Fin d) ℝ)).prod
      (multivariateGaussian mU (1 : Matrix (Fin d) (Fin d) ℝ))).real
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          p.2 ∈ E ∧ ‖p.1 - shift p.2‖ ^ 2 ≤ M} =
      ∫ u in E, noncentralChiSqCdf d M (‖mZ - shift u‖ ^ 2) *
        TauCeti.Probability.multivariateGaussianPDFReal mU 1 u := by
  let μZ := multivariateGaussian mZ (1 : Matrix (Fin d) (Fin d) ℝ)
  let μU := multivariateGaussian mU (1 : Matrix (Fin d) (Fin d) ℝ)
  let A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | p.2 ∈ E ∧ ‖p.1 - shift p.2‖ ^ 2 ≤ M}
  have hA : MeasurableSet A :=
    (hE.preimage measurable_snd).inter
      (measurableSet_le (((measurable_fst.sub (hshift.comp measurable_snd)).norm).pow_const 2)
        measurable_const)
  have hprod : (μZ.prod μU) A =
      ∫⁻ u in E, ENNReal.ofReal (noncentralChiSqCdf d M (‖mZ - shift u‖ ^ 2)) ∂μU := by
    rw [Measure.prod_apply_symm hA, ← lintegral_indicator hE]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ E
    · rw [Set.indicator_of_mem hu]
      have hpre : (fun z ↦ (z, u)) ⁻¹' A = {z | ‖z - shift u‖ ^ 2 ≤ M} := by
        ext z; simp [A, hu]
      rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top μZ _), ← measureReal_def,
        measureReal_stdGaussian_sub_norm_sq_le]
    · rw [Set.indicator_of_notMem hu]
      have hpre : (fun z ↦ (z, u)) ⁻¹' A = ∅ := by
        ext z; simp [A, hu]
      rw [hpre, measure_empty]
  have hmeas_g : Measurable (fun u ↦ noncentralChiSqCdf d M (‖mZ - shift u‖ ^ 2)) := by
    let g : ℝ≥0 → ℝ := fun l ↦ cdf (TauCeti.Probability.noncentralChiSquaredMeasure d l) M
    have hg : Measurable g := by
      have hm : Measurable (fun l : ℝ≥0 ↦
          TauCeti.Probability.noncentralChiSquaredMeasure (d : ℝ) l) :=
        TauCeti.Probability.measurable_noncentralChiSquaredMeasure.comp
          (measurable_const.prodMk measurable_id)
      have heval : Measurable (fun l : ℝ≥0 ↦
          (TauCeti.Probability.noncentralChiSquaredMeasure (d : ℝ) l (Iic M)).toReal) :=
        ENNReal.measurable_toReal.comp ((Measure.measurable_coe measurableSet_Iic).comp hm)
      have hgeq : g = fun l : ℝ≥0 ↦
          (TauCeti.Probability.noncentralChiSquaredMeasure (d : ℝ) l (Iic M)).toReal := by
        funext l
        have := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure
          (Nat.cast_nonneg d) l
        dsimp only [g]
        rw [cdf_eq_real, measureReal_def]
      rw [hgeq]
      exact heval
    exact hg.comp (continuous_real_toNNReal.measurable.comp
      (((measurable_const.sub hshift).norm).pow_const 2))
  have hreal : (μZ.prod μU).real A =
      ∫ u in E, noncentralChiSqCdf d M (‖mZ - shift u‖ ^ 2) ∂μU := by
    rw [measureReal_def, hprod, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun u ↦ noncentralChiSqCdf_nonneg _ _ _) hmeas_g.aestronglyMeasurable]
  rw [hreal]
  have hdens : μU = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF mU 1) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one mU
  rw [hdens, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (TauCeti.Probability.measurable_multivariateGaussianPDF mU 1)
    (ae_of_all _ fun u ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top mU 1 u) _ hE]
  refine setIntegral_congr_fun hE fun u _ ↦ ?_
  simp only [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]

/-- Uniform Gaussian PDF dominating bound for `‖m‖ ≤ R`:
`multivariateGaussianPDFReal m 1 u ≤ 2^(d/2) * exp(R^2 / 2) *`
`multivariateGaussianPDFReal 0 (2 • 1) u`. -/
theorem multivariateGaussianPDFReal_le_of_norm_le {m : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hm : ‖m‖ ≤ R) (u : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal m 1 u ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / 2) *
        TauCeti.Probability.multivariateGaussianPDFReal 0
          ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) u := by
  have hdet : ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = (2 : ℝ) ^ d := by
    simp
  have hinv : ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = (2 : ℝ)⁻¹ • 1 :=
    inv_smul_one two_ne_zero
  have hquad1 : ⟪u - m, ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹).toEuclideanLin (u - m)⟫ =
      ‖u - m‖ ^ 2 := by
    simp
  have hquad2 : ⟪u - 0, (((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).toEuclideanLin (u - 0)⟫ =
      2⁻¹ * ‖u‖ ^ 2 := by
    rw [sub_zero, hinv, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have htri : ‖u‖ ^ 2 ≤ 2 * ‖u - m‖ ^ 2 + 2 * R ^ 2 := by
    have h1 : ‖u‖ ≤ ‖u - m‖ + ‖m‖ := by
      simpa using norm_add_le (u - m) m
    have h2 : ‖u‖ ≤ ‖u - m‖ + R := by linarith
    nlinarith [norm_nonneg u, norm_nonneg (u - m), sq_nonneg (‖u - m‖ - R)]
  have hexp : Real.exp (-‖u - m‖ ^ 2 / 2) ≤
      Real.exp (R ^ 2 / 2) * Real.exp (-(2⁻¹ * ‖u‖ ^ 2) / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hrpow : (2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    have hex : (d : ℝ) / 2 + (d : ℝ) * (-(1 : ℝ) / 2) = 0 := by ring
    rw [hex, Real.rpow_zero]
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, Matrix.det_one,
    Real.one_rpow, mul_one, hquad1, hdet, hquad2]
  calc
    (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖u - m‖ ^ 2 / 2)
      ≤ (2 * π) ^ (-(d : ℝ) / 2) * (Real.exp (R ^ 2 / 2) * Real.exp (-(2⁻¹ * ‖u‖ ^ 2) / 2)) := by
        gcongr
    _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d) ^ (-(1 : ℝ) / 2)) *
          ((2 * π) ^ (-(d : ℝ) / 2) *
            (Real.exp (R ^ 2 / 2) * Real.exp (-(2⁻¹ * ‖u‖ ^ 2) / 2))) := by
        rw [hrpow, one_mul]
    _ = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / 2) *
          ((2 * π) ^ (-(d : ℝ) / 2) * ((2 : ℝ) ^ d) ^ (-(1 : ℝ) / 2) *
            Real.exp (-(2⁻¹ * ‖u‖ ^ 2) / 2)) := by ring

/-- The Gaussian density `multivariateGaussianPDFReal m S` is integrable on
`EuclideanSpace ℝ (Fin d)` whenever `S.PosDef`. -/
theorem integrable_multivariateGaussianPDFReal (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x ↦ ‖TauCeti.Probability.multivariateGaussianPDFReal m S x‖ₑ) =
      TauCeti.Probability.multivariateGaussianPDF m S := by
    funext x
    rw [Real.eNorm_eq_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x),
      TauCeti.Probability.multivariateGaussianPDF_def]
  rw [heq]
  have htot : ∫⁻ x, TauCeti.Probability.multivariateGaussianPDF m S x ∂volume =
      (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m S)) univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [htot, ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m, measure_univ]
  exact ENNReal.one_lt_top

/-! ### Shared Compact-Infimum and Root-Uniqueness Helpers -/

/-- The standardized hyperrectangle $\{t : \forall j, |t_j| \le b_j\}$ is compact. -/
theorem isCompact_stdBiasBox (b : EuclideanSpace ℝ (Fin d)) :
    IsCompact {t : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, |t j| ≤ b j} := by
  have heq : {t : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, |t j| ≤ b j} =
      (WithLp.toLp 2) '' (Set.pi univ fun j : Fin d ↦ Icc (-b j) (b j)) := by
    ext t
    constructor
    · intro ht
      exact ⟨t.ofLp, fun j _ ↦ abs_le.mp (ht j), rfl⟩
    · rintro ⟨v, hv, rfl⟩ j
      exact abs_le.mpr (hv j (mem_univ j))
  rw [heq]
  exact (isCompact_univ_pi fun j ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- If $f : \mathbb{R} \times X \to \mathbb{R}$ is jointly continuous on $\mathbb{R} \times X$
and $K \subseteq X$ is nonempty and compact, then $M \mapsto \inf_{t \in K} f(M, t)$ is
continuous. -/
theorem continuous_sInf_compact {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) {f : ℝ → X → ℝ}
    (hf : Continuous (fun p : ℝ × X ↦ f p.1 p.2)) :
    Continuous (fun M : ℝ ↦ sInf {p : ℝ | ∃ t ∈ K, p = f M t}) := by
  rw [Metric.continuous_iff]
  intro M₀ ε hε
  have hcomp : IsCompact (Icc (M₀ - 1) (M₀ + 1) ×ˢ K) := isCompact_Icc.prod hK
  have huc := hcomp.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc (ε / 2) (half_pos hε) with ⟨δ, hδpos, hδ⟩
  refine ⟨min δ 1, lt_min hδpos zero_lt_one, fun M hM ↦ ?_⟩
  have hM1 : |M - M₀| < 1 := lt_of_lt_of_le hM (min_le_right _ _)
  have hMδ : |M - M₀| < δ := lt_of_lt_of_le hM (min_le_left _ _)
  have hMIcc : M ∈ Icc (M₀ - 1) (M₀ + 1) :=
    ⟨by linarith [(abs_lt.mp hM1).1], by linarith [(abs_lt.mp hM1).2]⟩
  have hM₀Icc : M₀ ∈ Icc (M₀ - 1) (M₀ + 1) := ⟨by linarith, by linarith⟩
  have hclose : ∀ t ∈ K, |f M t - f M₀ t| < ε / 2 := fun t ht ↦ by
    have hdist : dist (M, t) (M₀, t) < δ := by
      simpa [Prod.dist_eq, Real.dist_eq] using hMδ
    simpa [Real.dist_eq] using hδ (M, t) ⟨hMIcc, ht⟩ (M₀, t) ⟨hM₀Icc, ht⟩ hdist
  have hmin : ∀ r : ℝ, ∃ t ∈ K, IsMinOn (f r) K t ∧
      sInf {p : ℝ | ∃ t' ∈ K, p = f r t'} = f r t := fun r ↦ by
    have hcont_r : ContinuousOn (f r) K :=
      (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
    rcases hK.exists_isMinOn hKne hcont_r with ⟨t, ht, hmin⟩
    refine ⟨t, ht, hmin, le_antisymm (csInf_le ⟨f r t, ?_⟩ ⟨t, ht, rfl⟩)
      (le_csInf ⟨f r t, t, ht, rfl⟩ ?_)⟩
    · rintro _ ⟨t', ht', rfl⟩; exact hmin ht'
    · rintro _ ⟨t', ht', rfl⟩; exact hmin ht'
  rcases hmin M with ⟨t₁, ht₁, hmin₁, heq₁⟩
  rcases hmin M₀ with ⟨t₀, ht₀, hmin₀, heq₀⟩
  have hle₁ : f M t₁ ≤ f M t₀ := hmin₁ ht₀
  have hle₀ : f M₀ t₀ ≤ f M₀ t₁ := hmin₀ ht₁
  rw [Real.dist_eq, heq₁, heq₀, abs_lt]
  have hc₀ := abs_lt.mp (hclose t₀ ht₀)
  have hc₁ := abs_lt.mp (hclose t₁ ht₁)
  constructor <;> linarith

/-- Unique root characterization for a continuous function $g : \mathbb{R} \to \mathbb{R}$ that is
strictly increasing on $[0, \infty)$ with $g(0) = 0$ and $\lim_{M \to \infty} g(M) = 1$. -/
theorem sInf_Ici_eq_unique_root {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_mono : StrictMonoOn g (Ici 0)) (hg0 : g 0 = 0) (hg_top : Tendsto g atTop (𝓝 1))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let MStar := sInf {M : ℝ | 0 ≤ M ∧ α ≤ g M}
    0 < MStar ∧ g MStar = α ∧ (∀ M : ℝ, (0 ≤ M ∧ g M = α) ↔ M = MStar) ∧
      (∀ M : ℝ, (0 ≤ M ∧ α ≤ g M) ↔ MStar ≤ M) := by
  have hev : ∀ᶠ M in atTop, α < g M :=
    (tendsto_order.mp hg_top).1 α hα1
  rcases hev.exists_forall_of_atTop with ⟨M₁, hM₁⟩
  set M₂ := max M₁ 0
  have hM₂_nonneg : 0 ≤ M₂ := le_max_right M₁ 0
  have hM₂_gt : α < g M₂ := hM₁ M₂ (le_max_left M₁ 0)
  have hmem : α ∈ Icc (g 0) (g M₂) := ⟨by linarith [hg0], hM₂_gt.le⟩
  rcases intermediate_value_Icc hM₂_nonneg hg_cont.continuousOn hmem with ⟨M₀, hM₀_mem, hM₀_eq⟩
  have hM₀_pos : 0 < M₀ := by
    rcases hM₀_mem.1.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, hg0] at hM₀_eq; linarith
    · exact hpos
  have hset_eq : {M : ℝ | 0 ≤ M ∧ α ≤ g M} = Ici M₀ := by
    ext M
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨hM0, hMg⟩
      by_contra hlt
      push Not at hlt
      have := hg_mono hM0 hM₀_mem.1 hlt
      linarith
    · intro hle
      refine ⟨hM₀_mem.1.trans hle, ?_⟩
      rw [← hM₀_eq]
      exact hg_mono.monotoneOn hM₀_mem.1 (hM₀_mem.1.trans hle) hle
  have hMStar_eq : sInf {M : ℝ | 0 ≤ M ∧ α ≤ g M} = M₀ := by
    rw [hset_eq, csInf_Ici]
  dsimp only
  rw [hMStar_eq]
  refine ⟨hM₀_pos, hM₀_eq, fun M ↦ ?_, fun M ↦ ?_⟩
  · constructor
    · rintro ⟨hM0, hMeq⟩
      exact hg_mono.injOn hM0 hM₀_mem.1 (hMeq.trans hM₀_eq.symm)
    · rintro rfl
      exact ⟨hM₀_pos.le, hM₀_eq⟩
  · have hiff := Set.ext_iff.mp hset_eq M
    simpa only [mem_ofPred_eq, mem_Ici] using hiff

end Papers.arxiv_2602_16310
