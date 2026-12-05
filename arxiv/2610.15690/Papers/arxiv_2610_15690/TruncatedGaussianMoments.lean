module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjie Dong, "Notes on Uniform Policy Score
   Bounds and Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and
   Softmax Policies", arXiv:2610.15690 (v1), https://arxiv.org/abs/2610.15690v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Mean-Parameter Truncated Gaussian Density, Moments, Covariance Bound, and Derivatives

This module formalizes the mean-parameter analytic core of Section 2 of Yanjie Dong,
*Notes on Uniform Policy Score Bounds and Lipschitz Continuity for Truncated Gaussian,
Product Cauchy, Boltzmann, and Softmax Policies* (`arXiv:2610.15690v1`), on
$\mathbb{R}^m \cong \mathrm{EuclideanSpace}\ \mathbb{R}\ \iota$ equipped with Lebesgue measure
`volume`.

## Main declarations

- `Papers.arxiv_2610_15690.truncGaussKernel`,
  `Papers.arxiv_2610_15690.truncGaussNormalizer`,
  `Papers.arxiv_2610_15690.truncGaussDensity`,
  `Papers.arxiv_2610_15690.truncGaussMeasure`:
  unnormalized Gaussian kernel $\exp(-\frac{1}{2}\langle x - \mu, \Sigma^{-1}(x - \mu)\rangle)$,
  partition function
  $Z(\mu) = \int_{\mathcal{A}} \exp(-\frac{1}{2}(x-\mu)^\top\Sigma^{-1}(x-\mu))\,dx$,
  conditioned Lebesgue density $\pi_\mu(a)$, and probability measure on
  `EuclideanSpace ℝ ι`.
- `Papers.arxiv_2610_15690.truncGaussMean`,
  `Papers.arxiv_2610_15690.truncGaussCov`,
  `Papers.arxiv_2610_15690.integral_truncGaussDensity_mul_sub_mean`,
  `Papers.arxiv_2610_15690.integral_truncGaussDensity_inner_sub_mean_smul`:
  truncated mean $m(\mu) = \mathbb{E}_\mu[X]$, truncated covariance matrix
  $C(\mu) = \mathbb{E}_\mu[(X - m(\mu))(X - m(\mu))^\top]$, and cross-moment centering identities.
- `Papers.arxiv_2610_15690.norm_sub_truncGaussMean_le`,
  `Papers.arxiv_2610_15690.norm_sub_truncGaussMean_le_diam`,
  `Papers.arxiv_2610_15690.inner_truncGaussCov_self`,
  `Papers.arxiv_2610_15690.posSemidef_truncGaussCov`,
  `Papers.arxiv_2610_15690.inner_truncGaussCov_self_le`,
  `Papers.arxiv_2610_15690.posSemidef_smul_one_sub_truncGaussCov`,
  `Papers.arxiv_2610_15690.norm_truncGaussCov_toEuclideanLin_le`,
  `Papers.arxiv_2610_15690.l2_opNorm_truncGaussCov_le`:
  diameter bound $\|a - m(\mu)\|_2 \le D$ for $a \in \mathcal{A}$ (without convexity of
  $\mathcal{A}$), Popoviciu directional variance bound
  $v^\top C(\mu) v \le \frac{D^2}{4}\|v\|_2^2$, Loewner order bound
  $0 \preceq C(\mu) \preceq \frac{D^2}{4} I_m$, and spectral operator-norm bound
  $\|C(\mu)\|_{\mathrm{op}} \le \frac{D^2}{4}$.
- `Papers.arxiv_2610_15690.hasFDerivAt_truncGaussKernel`,
  `Papers.arxiv_2610_15690.hasFDerivAt_truncGaussNormalizer`,
  `Papers.arxiv_2610_15690.hasFDerivAt_log_truncGaussNormalizer`,
  `Papers.arxiv_2610_15690.hasFDerivAt_log_truncGaussDensity`,
  `Papers.arxiv_2610_15690.fderiv_log_truncGaussDensity`,
  `Papers.arxiv_2610_15690.norm_fderiv_log_truncGaussDensity`,
  `Papers.arxiv_2610_15690.hasFDerivAt_truncGaussMean`,
  `Papers.arxiv_2610_15690.fderiv_truncGaussMean`,
  `Papers.arxiv_2610_15690.fderiv_truncGaussMean_apply`,
  `Papers.arxiv_2610_15690.hasFDerivAt_inv_sub_truncGaussMean`:
  differentiation under the integral for $\nabla_\mu Z(\mu)$,
  $\nabla_\mu \log Z(\mu) = \Sigma^{-1}(m(\mu) - \mu)$,
  $\nabla_\mu \log \pi_\mu(a) = \Sigma^{-1}(a - m(\mu))$ for $a \in \mathcal{A}$, and
  $D_\mu m(\mu)[h] = C(\mu)\Sigma^{-1} h$.

## Source correspondence

- `truncated_gaussian_score_lipschitz_note.tex`, Section 2:
  - Equation `(3)`: `truncGaussKernel`, `truncGaussNormalizer`,
    `truncGaussDensity`, `truncGaussMeasure`, `truncGaussNormalizer_pos`,
    `integral_truncGaussDensity_eq_one`, `isProbabilityMeasure_truncGaussMeasure`.
  - Equation `(4)`: `truncGaussMean`, `truncGaussCov`,
    `integral_truncGaussDensity_mul_sub_mean`, `integral_truncGaussDensity_inner_sub_mean_smul`.
  - Equation `(8)`: `hasFDerivAt_truncGaussNormalizer`,
    `integral_truncGaussKernel_smul_inv_sub`, `hasFDerivAt_log_truncGaussNormalizer`,
    `fderiv_log_truncGaussNormalizer`.
  - Equation `(9)`: `hasFDerivAt_log_truncGaussDensity`,
    `fderiv_log_truncGaussDensity`, `fderiv_log_truncGaussDensity_apply`,
    `norm_fderiv_log_truncGaussDensity`.
  - Equation `(10)`: `hasFDerivAt_truncGaussMean`,
    `fderiv_truncGaussMean`, `fderiv_truncGaussMean_apply`, `hasFDerivAt_inv_sub_truncGaussMean`.
  - Equations `(12)`–`(13)` and lines
    209–217: `norm_sub_truncGaussMean_le`, `norm_sub_truncGaussMean_le_diam`,
    `inner_truncGaussCov_self`, `posSemidef_truncGaussCov`, `inner_truncGaussCov_self_le`,
    `posSemidef_smul_one_sub_truncGaussCov`, `norm_truncGaussCov_toEuclideanLin_le`,
    `l2_opNorm_truncGaussCov_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Metric Set Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology ENNReal

namespace Papers.arxiv_2610_15690

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Section 1: Unnormalized Gaussian Kernel, Normalizer, and Conditioned Density -/

/-- The unnormalized Gaussian kernel
$\exp\bigl(-\frac{1}{2}\langle x - \mu, \Sigma^{-1}(x - \mu)\rangle\bigr)$ on
`EuclideanSpace ℝ ι` with mean parameter `μ` and covariance matrix `S`. -/
noncomputable def truncGaussKernel (S : Matrix ι ι ℝ) (μ x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)

/-- Definitional unfolding of `truncGaussKernel`. -/
theorem truncGaussKernel_def (S : Matrix ι ι ℝ) (μ x : EuclideanSpace ℝ ι) :
    truncGaussKernel S μ x =
      Real.exp (-(1 / 2 : ℝ) * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) := by
  rfl

/-- The unnormalized Gaussian kernel is strictly positive everywhere. -/
theorem truncGaussKernel_pos (S : Matrix ι ι ℝ) (μ x : EuclideanSpace ℝ ι) :
    0 < truncGaussKernel S μ x :=
  Real.exp_pos _

/-- The unnormalized Gaussian kernel is nonnegative everywhere. -/
theorem truncGaussKernel_nonneg (S : Matrix ι ι ℝ) (μ x : EuclideanSpace ℝ ι) :
    0 ≤ truncGaussKernel S μ x :=
  (truncGaussKernel_pos S μ x).le

/-- The unnormalized Gaussian kernel is nonzero everywhere. -/
theorem truncGaussKernel_ne_zero (S : Matrix ι ι ℝ) (μ x : EuclideanSpace ℝ ι) :
    truncGaussKernel S μ x ≠ 0 :=
  (truncGaussKernel_pos S μ x).ne'

/-- At `x = μ`, the unnormalized Gaussian kernel evaluates to `1`. -/
@[simp, grind =]
theorem truncGaussKernel_self (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    truncGaussKernel S μ μ = 1 := by
  simp [truncGaussKernel]

private theorem inner_toEuclideanLin_eq_dotProduct (M : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) :=
  Matrix.inner_toEuclideanCLM M x y

private theorem inner_toEuclideanLin_symm {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin x, y⟫ = ⟪x, M.toEuclideanLin y⟫ := by
  rw [real_inner_comm, inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
  have hsymm : ∀ i j, M j i = M i j := fun i j ↦ by
    simpa [Matrix.IsHermitian, Matrix.transpose_apply] using congr_fun (congr_fun hM i) j
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsymm i j]
  ring

private theorem inner_toEuclideanLin_nonneg_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪x, M.toEuclideanLin x⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simpa using hM.dotProduct_mulVec_nonneg x.ofLp

/-- For a positive definite covariance matrix `S`, the unnormalized Gaussian kernel is bounded
above by `1`. -/
theorem truncGaussKernel_le_one {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ x : EuclideanSpace ℝ ι) :
    truncGaussKernel S μ x ≤ 1 := by
  rw [truncGaussKernel, Real.exp_le_one_iff]
  have hnonneg : 0 ≤ ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ :=
    inner_toEuclideanLin_nonneg_of_posSemidef hS.inv.posSemidef (x - μ)
  linarith

/-- Continuity of the unnormalized Gaussian kernel in the spatial variable `x`. -/
@[fun_prop]
theorem continuous_truncGaussKernel (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    Continuous (truncGaussKernel S μ) := by
  unfold truncGaussKernel
  have hL : Continuous (fun x : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin (x - μ)) :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S⁻¹).continuous.comp
      (continuous_id.sub continuous_const)
  exact Real.continuous_exp.comp
    (continuous_const.mul ((continuous_id.sub continuous_const).inner hL))

/-- Continuity of the unnormalized Gaussian kernel in the mean parameter `μ`. -/
@[fun_prop]
theorem continuous_truncGaussKernel_left (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    Continuous (fun μ ↦ truncGaussKernel S μ x) := by
  unfold truncGaussKernel
  have hL : Continuous (fun μ : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin (x - μ)) :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S⁻¹).continuous.comp
      (continuous_const.sub continuous_id)
  exact Real.continuous_exp.comp
    (continuous_const.mul ((continuous_const.sub continuous_id).inner hL))

/-- Measurability of the unnormalized Gaussian kernel in the spatial variable `x`. -/
@[fun_prop]
theorem measurable_truncGaussKernel (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    Measurable (truncGaussKernel S μ) :=
  (continuous_truncGaussKernel S μ).measurable

omit [DecidableEq ι] in
private theorem integrableOn_of_continuous_of_isBounded {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ ι → E} (hf : Continuous f) {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) :
    IntegrableOn f A volume :=
  (hf.continuousOn.integrableOn_compact hA_bdd.isCompact_closure).mono_set subset_closure

/-- The unnormalized Gaussian kernel is integrable on any bounded set `A`. -/
theorem integrableOn_truncGaussKernel {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    IntegrableOn (truncGaussKernel S μ) A volume :=
  integrableOn_of_continuous_of_isBounded (continuous_truncGaussKernel S μ) hA_bdd

/-- The truncated Gaussian normalizer (partition function)
$Z(\mu) := \int_{\mathcal{A}} \exp\bigl(-\frac{1}{2}\langle x - \mu,
\Sigma^{-1}(x - \mu)\rangle\bigr)\,dx$. -/
noncomputable def truncGaussNormalizer (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x in A, truncGaussKernel S μ x

/-- Definitional unfolding of `truncGaussNormalizer`. -/
theorem truncGaussNormalizer_def (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) :
    truncGaussNormalizer A S μ = ∫ x in A, truncGaussKernel S μ x := by
  rfl

/-- The truncated Gaussian normalizer is nonnegative for any support set `A`. -/
theorem truncGaussNormalizer_nonneg (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) :
    0 ≤ truncGaussNormalizer A S μ :=
  integral_nonneg fun x ↦ truncGaussKernel_nonneg S μ x

/-- On any bounded set `A` of positive Lebesgue measure, the truncated Gaussian normalizer is
strictly positive. -/
theorem truncGaussNormalizer_pos {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    0 < truncGaussNormalizer A S μ := by
  rw [truncGaussNormalizer, integral_pos_iff_support_of_nonneg (truncGaussKernel_nonneg S μ)
    (integrableOn_truncGaussKernel hA_bdd S μ)]
  have hsupp : Function.support (truncGaussKernel S μ) = Set.univ := by
    ext x
    simp [truncGaussKernel_ne_zero]
  simpa [hsupp] using hA_pos

/-- On any bounded set `A` of positive Lebesgue measure, the truncated Gaussian normalizer is
nonzero. -/
theorem truncGaussNormalizer_ne_zero {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    truncGaussNormalizer A S μ ≠ 0 :=
  (truncGaussNormalizer_pos hA_bdd hA_pos S μ).ne'

/-- The truncated Gaussian Lebesgue density
$\pi_\mu(a) := \mathbf{1}_{\mathcal{A}}(a)\exp\bigl(-\frac{1}{2}\langle a - \mu,
\Sigma^{-1}(a - \mu)\rangle\bigr) / Z(\mu)$ conditioned on membership in `A`. -/
noncomputable def truncGaussDensity (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ a : EuclideanSpace ℝ ι) : ℝ :=
  A.indicator (truncGaussKernel S μ) a / truncGaussNormalizer A S μ

/-- Definitional unfolding of `truncGaussDensity`. -/
theorem truncGaussDensity_def (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ a : EuclideanSpace ℝ ι) :
    truncGaussDensity A S μ a =
      A.indicator (truncGaussKernel S μ) a / truncGaussNormalizer A S μ := by
  rfl

/-- For `a ∈ A`, `truncGaussDensity` simplifies to the unnormalized kernel divided by the
normalizer. -/
@[simp, grind =]
theorem truncGaussDensity_of_mem {A : Set (EuclideanSpace ℝ ι)} (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) {a : EuclideanSpace ℝ ι} (ha : a ∈ A) :
    truncGaussDensity A S μ a = truncGaussKernel S μ a / truncGaussNormalizer A S μ := by
  simp [truncGaussDensity, ha]

/-- Outside the support set `A`, `truncGaussDensity` vanishes. -/
@[simp, grind =]
theorem truncGaussDensity_of_notMem {A : Set (EuclideanSpace ℝ ι)} (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) {a : EuclideanSpace ℝ ι} (ha : a ∉ A) :
    truncGaussDensity A S μ a = 0 := by
  simp [truncGaussDensity, ha]

/-- The truncated Gaussian density is everywhere nonnegative. -/
theorem truncGaussDensity_nonneg (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ a : EuclideanSpace ℝ ι) :
    0 ≤ truncGaussDensity A S μ a :=
  div_nonneg (indicator_nonneg (fun x _ ↦ truncGaussKernel_nonneg S μ x) a)
    (truncGaussNormalizer_nonneg A S μ)

/-- For `a ∈ A` on a bounded set `A` of positive measure, the truncated Gaussian density is
strictly positive. -/
theorem truncGaussDensity_pos_of_mem {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) {a : EuclideanSpace ℝ ι} (ha : a ∈ A) :
    0 < truncGaussDensity A S μ a := by
  rw [truncGaussDensity_of_mem S μ ha]
  exact div_pos (truncGaussKernel_pos S μ a) (truncGaussNormalizer_pos hA_bdd hA_pos S μ)

/-- For `a ∈ A` on a bounded set `A` of positive measure, the truncated Gaussian density is
nonzero. -/
theorem truncGaussDensity_ne_zero_of_mem {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) {a : EuclideanSpace ℝ ι} (ha : a ∈ A) :
    truncGaussDensity A S μ a ≠ 0 :=
  (truncGaussDensity_pos_of_mem hA_bdd hA_pos S μ ha).ne'

/-- Measurability of the truncated Gaussian density when `A` is measurable. -/
theorem measurable_truncGaussDensity {A : Set (EuclideanSpace ℝ ι)} (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    Measurable (truncGaussDensity A S μ) :=
  ((measurable_truncGaussKernel S μ).indicator hA_meas).div_const _

private theorem truncGaussDensity_smul_eq_indicator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → E) :
    (fun x ↦ truncGaussDensity A S μ x • g x) =
      A.indicator
        (fun x ↦ (truncGaussNormalizer A S μ)⁻¹ • (truncGaussKernel S μ x • g x)) := by
  ext x
  by_cases hx : x ∈ A
  · simp [truncGaussDensity, hx, div_eq_inv_mul, mul_smul]
  · simp [truncGaussDensity, hx]

private theorem truncGaussDensity_mul_eq_indicator (A : Set (EuclideanSpace ℝ ι))
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → ℝ) :
    (fun x ↦ truncGaussDensity A S μ x * g x) =
      A.indicator
        (fun x ↦ (truncGaussNormalizer A S μ)⁻¹ * (truncGaussKernel S μ x * g x)) := by
  ext x
  by_cases hx : x ∈ A
  · simp [truncGaussDensity, hx, div_eq_inv_mul, mul_assoc]
  · simp [truncGaussDensity, hx]

private theorem integrable_truncGaussDensity_smul_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : EuclideanSpace ℝ ι → E} (hg : Continuous g)
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ truncGaussDensity A S μ x • g x) volume := by
  rw [truncGaussDensity_smul_eq_indicator, integrable_indicator_iff hA_meas]
  exact (integrableOn_of_continuous_of_isBounded
    ((continuous_truncGaussKernel S μ).smul hg) hA_bdd).smul _

private theorem integrable_truncGaussDensity_mul_of_continuous {g : EuclideanSpace ℝ ι → ℝ}
    (hg : Continuous g) {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ truncGaussDensity A S μ x * g x) volume := by
  simpa using integrable_truncGaussDensity_smul_of_continuous hg hA_bdd hA_meas S μ

/-- The truncated Gaussian density is integrable over the entire space whenever `A` is bounded
and measurable. -/
theorem integrable_truncGaussDensity {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    Integrable (truncGaussDensity A S μ) volume := by
  simpa using integrable_truncGaussDensity_mul_of_continuous
    (continuous_const (y := (1 : ℝ))) hA_bdd hA_meas S μ

/-- The truncated Gaussian density is integrable on `A` whenever `A` is bounded and measurable. -/
theorem integrableOn_truncGaussDensity {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    IntegrableOn (truncGaussDensity A S μ) A volume :=
  (integrable_truncGaussDensity hA_bdd hA_meas S μ).integrableOn

/-- The integral of the truncated Gaussian density over the support set `A` equals `1`. -/
theorem setIntegral_truncGaussDensity_eq_one {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    ∫ x in A, truncGaussDensity A S μ x = 1 := by
  have hcongr : EqOn (truncGaussDensity A S μ)
      (fun x ↦ truncGaussKernel S μ x / truncGaussNormalizer A S μ) A :=
    fun x hx ↦ truncGaussDensity_of_mem S μ hx
  rw [setIntegral_congr_fun hA_meas hcongr, integral_div]
  exact div_self (truncGaussNormalizer_ne_zero hA_bdd hA_pos S μ)

/-- The integral of the truncated Gaussian density over the full space equals `1`. -/
theorem integral_truncGaussDensity_eq_one {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    ∫ x, truncGaussDensity A S μ x = 1 := by
  have heq : truncGaussDensity A S μ =
      A.indicator (fun x ↦ truncGaussKernel S μ x / truncGaussNormalizer A S μ) := by
    ext x
    by_cases hx : x ∈ A <;> simp [truncGaussDensity, hx]
  rw [heq, integral_indicator hA_meas, integral_div]
  exact div_self (truncGaussNormalizer_ne_zero hA_bdd hA_pos S μ)

/-- The probability measure on `EuclideanSpace ℝ ι` with Lebesgue density `truncGaussDensity`. -/
noncomputable def truncGaussMeasure (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (truncGaussDensity A S μ x))

/-- Definitional unfolding of `truncGaussMeasure`. -/
theorem truncGaussMeasure_def (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) :
    truncGaussMeasure A S μ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (truncGaussDensity A S μ x)) := by
  rfl

/-- For a bounded measurable support set `A` of positive Lebesgue measure, `truncGaussMeasure`
is a probability measure. -/
theorem isProbabilityMeasure_truncGaussMeasure {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (truncGaussMeasure A S μ) := by
  constructor
  rw [truncGaussMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_truncGaussDensity hA_bdd hA_meas S μ)
      (Eventually.of_forall (truncGaussDensity_nonneg A S μ)),
    integral_truncGaussDensity_eq_one hA_bdd hA_meas hA_pos S μ, ENNReal.ofReal_one]

/-! ### Section 2: Truncated Mean and Covariance Matrix -/

/-- The truncated Gaussian mean vector $m(\mu) := \mathbb{E}_\mu[X] = \int \pi_\mu(x) x\,dx$. -/
noncomputable def truncGaussMean (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∫ x, truncGaussDensity A S μ x • x

/-- Definitional unfolding of `truncGaussMean`. -/
theorem truncGaussMean_def (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) :
    truncGaussMean A S μ = ∫ x, truncGaussDensity A S μ x • x := by
  rfl

/-- The unnormalized first-moment integrand `x ↦ truncGaussKernel S μ x • x` is integrable on
any bounded set `A`. -/
theorem integrableOn_truncGaussKernel_smul_id {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    IntegrableOn (fun x ↦ truncGaussKernel S μ x • x) A volume :=
  integrableOn_of_continuous_of_isBounded
    ((continuous_truncGaussKernel S μ).smul continuous_id) hA_bdd

/-- The normalized first-moment integrand `x ↦ truncGaussDensity A S μ x • x` is integrable over
the full space when `A` is bounded and measurable. -/
theorem integrable_truncGaussDensity_smul_id {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ truncGaussDensity A S μ x • x) volume :=
  integrable_truncGaussDensity_smul_of_continuous continuous_id hA_bdd hA_meas S μ

/-- The truncated mean expressed as a set integral over `A`. -/
theorem truncGaussMean_eq_setIntegral {A : Set (EuclideanSpace ℝ ι)} (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    truncGaussMean A S μ = ∫ x in A, truncGaussDensity A S μ x • x := by
  rw [truncGaussMean]
  have heq : (fun x ↦ truncGaussDensity A S μ x • x) =
      A.indicator (fun x ↦ truncGaussDensity A S μ x • x) := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  nth_rw 1 [heq]
  exact integral_indicator hA_meas

/-- The truncated mean expressed as the inverse normalizer scaling the unnormalized first moment
over `A`. -/
theorem truncGaussMean_eq_setIntegral_div {A : Set (EuclideanSpace ℝ ι)}
    (hA_meas : MeasurableSet A) (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    truncGaussMean A S μ =
      (truncGaussNormalizer A S μ)⁻¹ • ∫ x in A, truncGaussKernel S μ x • x := by
  rw [truncGaussMean, truncGaussDensity_smul_eq_indicator, integral_indicator hA_meas,
    integral_smul]

/-- Inner product of a fixed vector `v` with the truncated mean equals the expectation of
`⟪v, x⟫` under `truncGaussDensity`. -/
theorem inner_truncGaussMean {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ v : EuclideanSpace ℝ ι) :
    ⟪v, truncGaussMean A S μ⟫ = ∫ x, truncGaussDensity A S μ x * ⟪v, x⟫ := by
  change innerSL ℝ v (∫ x, truncGaussDensity A S μ x • x) =
    ∫ x, truncGaussDensity A S μ x * ⟪v, x⟫
  rw [← (innerSL ℝ v).integral_comp_comm
    (integrable_truncGaussDensity_smul_id hA_bdd hA_meas S μ)]
  congr 1 with x
  simp [innerSL_apply_apply]

/-- Inner product of the truncated mean with a fixed vector `v` on the right. -/
theorem inner_truncGaussMean_right {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ v : EuclideanSpace ℝ ι) :
    ⟪truncGaussMean A S μ, v⟫ = ∫ x, truncGaussDensity A S μ x * ⟪x, v⟫ := by
  rw [real_inner_comm, inner_truncGaussMean hA_bdd hA_meas]
  congr 1 with x
  rw [real_inner_comm]

/-- Coordinate formula for the truncated mean: `(m(μ))_i = ∫ π_μ(x) x_i dx`. -/
theorem truncGaussMean_apply {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) (i : ι) :
    truncGaussMean A S μ i = ∫ x, truncGaussDensity A S μ x * x i := by
  have h := inner_truncGaussMean hA_bdd hA_meas S μ (EuclideanSpace.basisFun ι ℝ i)
  simp_rw [EuclideanSpace.basisFun_inner] at h
  exact h

/-- The centered first moment `∫ π_μ(x) • (x - m(μ)) dx` vanishes. -/
theorem integral_truncGaussDensity_smul_sub_mean {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    ∫ x, truncGaussDensity A S μ x • (x - truncGaussMean A S μ) = 0 := by
  have heq : (fun x : EuclideanSpace ℝ ι ↦
      truncGaussDensity A S μ x • (x - truncGaussMean A S μ)) =
      fun x ↦ truncGaussDensity A S μ x • x -
        truncGaussDensity A S μ x • truncGaussMean A S μ := by
    ext x : 1
    exact smul_sub (truncGaussDensity A S μ x) x (truncGaussMean A S μ)
  rw [heq, integral_sub (integrable_truncGaussDensity_smul_id hA_bdd hA_meas S μ)
    ((integrable_truncGaussDensity hA_bdd hA_meas S μ).smul_const _),
    integral_smul_const, integral_truncGaussDensity_eq_one hA_bdd hA_meas hA_pos S μ,
    one_smul, ← truncGaussMean_def, sub_self]

/-- For every direction `v`, the scalar centered first moment `∫ π_μ(x) ⟪v, x - m(μ)⟫ dx`
vanishes. -/
theorem integral_truncGaussDensity_mul_inner_sub_mean {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ v : EuclideanSpace ℝ ι) :
    ∫ x, truncGaussDensity A S μ x * ⟪v, x - truncGaussMean A S μ⟫ = 0 := by
  have heq : (fun x : EuclideanSpace ℝ ι ↦
      truncGaussDensity A S μ x * ⟪v, x - truncGaussMean A S μ⟫) =
      fun x ↦ truncGaussDensity A S μ x * ⟪v, x⟫ -
        truncGaussDensity A S μ x * ⟪v, truncGaussMean A S μ⟫ := by
    ext x
    rw [inner_sub_right, mul_sub]
  have hint1 : Integrable (fun x ↦ truncGaussDensity A S μ x * ⟪v, x⟫) volume :=
    integrable_truncGaussDensity_mul_of_continuous
      (continuous_const.inner continuous_id) hA_bdd hA_meas S μ
  have hint2 : Integrable
      (fun x ↦ truncGaussDensity A S μ x * ⟪v, truncGaussMean A S μ⟫) volume :=
    (integrable_truncGaussDensity hA_bdd hA_meas S μ).mul_const _
  rw [heq, integral_sub hint1 hint2, integral_mul_const,
    integral_truncGaussDensity_eq_one hA_bdd hA_meas hA_pos S μ, one_mul,
    ← inner_truncGaussMean hA_bdd hA_meas S μ v, sub_self]

/-- For every coordinate `j`, the centered coordinate integral `∫ π_μ(x) (x - m(μ))_j dx`
vanishes. -/
theorem integral_truncGaussDensity_mul_coord_sub_mean {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) (j : ι) :
    ∫ x, truncGaussDensity A S μ x * (x - truncGaussMean A S μ) j = 0 := by
  have h := integral_truncGaussDensity_mul_inner_sub_mean hA_bdd hA_meas hA_pos S μ
    (EuclideanSpace.basisFun ι ℝ j)
  simp_rw [EuclideanSpace.basisFun_inner] at h
  exact h

/-- The truncated Gaussian covariance matrix
$C(\mu) := \mathbb{E}_\mu\bigl[(X - m(\mu))(X - m(\mu))^\top\bigr]$ with entries
$C(\mu)_{ij} = \int \pi_\mu(x) (x - m(\mu))_i (x - m(\mu))_j\,dx$. -/
noncomputable def truncGaussCov (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ∫ x, truncGaussDensity A S μ x *
      ((x - truncGaussMean A S μ) i * (x - truncGaussMean A S μ) j)

/-- Definitional unfolding of `truncGaussCov`. -/
theorem truncGaussCov_def (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) :
    truncGaussCov A S μ =
      Matrix.of fun i j ↦
        ∫ x, truncGaussDensity A S μ x *
          ((x - truncGaussMean A S μ) i * (x - truncGaussMean A S μ) j) := by
  rfl

/-- Entrywise formula for the truncated Gaussian covariance matrix `truncGaussCov`. -/
@[simp, grind =]
theorem truncGaussCov_apply (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) (i j : ι) :
    truncGaussCov A S μ i j =
      ∫ x, truncGaussDensity A S μ x *
        ((x - truncGaussMean A S μ) i * (x - truncGaussMean A S μ) j) := by
  rfl

/-- The truncated Gaussian covariance matrix is symmetric. -/
theorem isSymm_truncGaussCov (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) :
    (truncGaussCov A S μ).IsSymm := by
  ext i j
  simp only [transpose_apply, truncGaussCov_apply]
  congr 1 with x
  ring

/-- The truncated Gaussian covariance matrix is Hermitian. -/
theorem isHermitian_truncGaussCov (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) :
    (truncGaussCov A S μ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_truncGaussCov A S μ)

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_coord (i : ι) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦ x i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))

/-- Cross-moment centering identity:
$\int \pi_\mu(x) x_i (x - m(\mu))_j\,dx = C(\mu)_{ij}$. -/
theorem integral_truncGaussDensity_mul_sub_mean {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) (i j : ι) :
    ∫ x, truncGaussDensity A S μ x * (x i * (x - truncGaussMean A S μ) j) =
      truncGaussCov A S μ i j := by
  rw [truncGaussCov_apply]
  have heq : (fun x : EuclideanSpace ℝ ι ↦
      truncGaussDensity A S μ x * (x i * (x - truncGaussMean A S μ) j)) =
      fun x ↦ truncGaussDensity A S μ x *
        ((x - truncGaussMean A S μ) i * (x - truncGaussMean A S μ) j) +
        truncGaussMean A S μ i *
          (truncGaussDensity A S μ x * (x - truncGaussMean A S μ) j) := by
    ext x
    simp only [PiLp.sub_apply]
    ring
  have hcont_sub (k : ι) : Continuous (fun x : EuclideanSpace ℝ ι ↦
      (x - truncGaussMean A S μ) k) :=
    (continuous_coord k).comp (continuous_id.sub continuous_const)
  have hint1 : Integrable (fun x : EuclideanSpace ℝ ι ↦ truncGaussDensity A S μ x *
      ((x - truncGaussMean A S μ) i * (x - truncGaussMean A S μ) j)) volume :=
    integrable_truncGaussDensity_mul_of_continuous
      ((hcont_sub i).mul (hcont_sub j)) hA_bdd hA_meas S μ
  have hint2 : Integrable (fun x : EuclideanSpace ℝ ι ↦
      truncGaussMean A S μ i *
        (truncGaussDensity A S μ x * (x - truncGaussMean A S μ) j)) volume :=
    (integrable_truncGaussDensity_mul_of_continuous
      (hcont_sub j) hA_bdd hA_meas S μ).const_mul _
  rw [heq, integral_add hint1 hint2, integral_const_mul,
    integral_truncGaussDensity_mul_coord_sub_mean hA_bdd hA_meas hA_pos S μ j, mul_zero,
    add_zero]

/-- Vector cross-moment centering identity:
$\mathbb{E}_\mu\bigl[\langle X - m(\mu), u\rangle X\bigr] = C(\mu) u$. -/
theorem integral_truncGaussDensity_inner_sub_mean_smul {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ u : EuclideanSpace ℝ ι) :
    ∫ x, (truncGaussDensity A S μ x * ⟪x - truncGaussMean A S μ, u⟫) • x =
      (truncGaussCov A S μ).toEuclideanLin u := by
  ext i
  rw [← EuclideanSpace.basisFun_inner ι ℝ
    (∫ x, (truncGaussDensity A S μ x * ⟪x - truncGaussMean A S μ, u⟫) • x) i]
  have hint : Integrable
      (fun x : EuclideanSpace ℝ ι ↦
        (truncGaussDensity A S μ x * ⟪x - truncGaussMean A S μ, u⟫) • x) volume := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦
        (truncGaussDensity A S μ x * ⟪x - truncGaussMean A S μ, u⟫) • x) =
        fun x ↦ truncGaussDensity A S μ x • (⟪x - truncGaussMean A S μ, u⟫ • x) := by
      ext x : 1
      rw [mul_smul]
    rw [heq]
    exact integrable_truncGaussDensity_smul_of_continuous (by fun_prop) hA_bdd hA_meas S μ
  change innerSL ℝ (EuclideanSpace.basisFun ι ℝ i)
      (∫ x, (truncGaussDensity A S μ x * ⟪x - truncGaussMean A S μ, u⟫) • x) = _
  rw [← (innerSL ℝ (EuclideanSpace.basisFun ι ℝ i)).integral_comp_comm hint]
  simp only [innerSL_apply_apply, EuclideanSpace.basisFun_inner, PiLp.smul_apply, smul_eq_mul]
  have hsum : (fun x : EuclideanSpace ℝ ι ↦
      truncGaussDensity A S μ x * ⟪x - truncGaussMean A S μ, u⟫ * x.ofLp i) =
      fun x ↦ ∑ j : ι, u j *
        (truncGaussDensity A S μ x * (x i * (x - truncGaussMean A S μ) j)) := by
    ext x
    rw [PiLp.inner_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hsum, integral_finsetSum _ fun j _ ↦
    (integrable_truncGaussDensity_mul_of_continuous
      (g := fun x ↦ x i * (x - truncGaussMean A S μ) j)
      (by fun_prop) hA_bdd hA_meas S μ).const_mul (u j)]
  simp only [integral_const_mul,
    integral_truncGaussDensity_mul_sub_mean hA_bdd hA_meas hA_pos S μ i]
  change _ = (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (truncGaussCov A S μ) u).ofLp i
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Section 3: Support Diameter and Popoviciu Covariance Bounds -/

/-- For any `a ∈ A` and any pairwise diameter bound `D` on `A`, the distance from `a` to the
truncated mean `m(μ)` is at most `D`, without requiring convexity of `A`. -/
theorem norm_sub_truncGaussMean_le {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) {a : EuclideanSpace ℝ ι} (ha : a ∈ A)
    {D : ℝ} (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) :
    ‖a - truncGaussMean A S μ‖ ≤ D := by
  have hsub : a - truncGaussMean A S μ =
      ∫ x, truncGaussDensity A S μ x • (a - x) := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ truncGaussDensity A S μ x • (a - x)) =
        fun x ↦ truncGaussDensity A S μ x • a - truncGaussDensity A S μ x • x := by
      ext x : 1
      exact smul_sub (truncGaussDensity A S μ x) a x
    rw [heq, integral_sub ((integrable_truncGaussDensity hA_bdd hA_meas S μ).smul_const a)
      (integrable_truncGaussDensity_smul_id hA_bdd hA_meas S μ),
      integral_smul_const, integral_truncGaussDensity_eq_one hA_bdd hA_meas hA_pos S μ,
      one_smul, truncGaussMean_def]
  rw [hsub]
  calc
    ‖∫ x, truncGaussDensity A S μ x • (a - x)‖
      ≤ ∫ x, ‖truncGaussDensity A S μ x • (a - x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, D * truncGaussDensity A S μ x := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ norm_nonneg _)
          ((integrable_truncGaussDensity hA_bdd hA_meas S μ).const_mul D)
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        by_cases hx : x ∈ A
        · rw [norm_smul, Real.norm_of_nonneg (truncGaussDensity_nonneg A S μ x), mul_comm]
          exact mul_le_mul_of_nonneg_right (hD a ha x hx) (truncGaussDensity_nonneg A S μ x)
        · simp [truncGaussDensity_of_notMem S μ hx]
    _ = D := by
        rw [integral_const_mul, integral_truncGaussDensity_eq_one hA_bdd hA_meas hA_pos S μ,
          mul_one]

/-- Specialization of `norm_sub_truncGaussMean_le` to the metric diameter `Metric.diam A`. -/
theorem norm_sub_truncGaussMean_le_diam {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) {a : EuclideanSpace ℝ ι} (ha : a ∈ A) :
    ‖a - truncGaussMean A S μ‖ ≤ Metric.diam A :=
  norm_sub_truncGaussMean_le hA_bdd hA_meas hA_pos S μ ha fun x hx y hy ↦ by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hA_bdd hx hy

/-- Quadratic form identity for the truncated covariance matrix:
$v^\top C(\mu) v = \int \pi_\mu(x) (\langle v, x\rangle - \langle v, m(\mu)\rangle)^2\,dx$. -/
theorem inner_truncGaussCov_self {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ v : EuclideanSpace ℝ ι) :
    ⟪v, (truncGaussCov A S μ).toEuclideanLin v⟫ =
      ∫ x, truncGaussDensity A S μ x * (⟪v, x⟫ - ⟪v, truncGaussMean A S μ⟫) ^ 2 := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simp only [dotProduct, Matrix.mulVec, truncGaussCov_apply]
  have h_inner_sum : ∀ i : ι, v.ofLp i *
      (∑ j : ι, (∫ x, truncGaussDensity A S μ x *
        ((x - truncGaussMean A S μ) i * (x - truncGaussMean A S μ) j)) * v.ofLp j) =
      ∫ x, truncGaussDensity A S μ x *
        (v.ofLp i * (x - truncGaussMean A S μ) i *
          ∑ j : ι, v.ofLp j * (x - truncGaussMean A S μ) j) := by
    intro i
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ fun j _ ↦
      (integrable_truncGaussDensity_mul_of_continuous
        (g := fun x ↦ (x - truncGaussMean A S μ) i * (x - truncGaussMean A S μ) j)
        (by fun_prop) hA_bdd hA_meas S μ).mul_const (v.ofLp j),
      ← integral_const_mul]
    congr 1 with x
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [h_inner_sum]
  have hint_i (i : ι) : Integrable (fun x : EuclideanSpace ℝ ι ↦
      truncGaussDensity A S μ x *
        (v.ofLp i * (x - truncGaussMean A S μ) i *
          ∑ j : ι, v.ofLp j * (x - truncGaussMean A S μ) j)) volume :=
    integrable_truncGaussDensity_mul_of_continuous (by fun_prop) hA_bdd hA_meas S μ
  rw [← integral_finsetSum _ fun i _ ↦ hint_i i]
  congr 1 with x
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  congr 2
  rw [← inner_sub_right, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The quadratic form `⟪v, C(μ) v⟫` is nonnegative for all `v`. -/
theorem inner_truncGaussCov_self_nonneg {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪v, (truncGaussCov A S μ).toEuclideanLin v⟫ := by
  rw [inner_truncGaussCov_self hA_bdd hA_meas S μ v]
  exact integral_nonneg fun x ↦ mul_nonneg (truncGaussDensity_nonneg A S μ x) (sq_nonneg _)

/-- The truncated Gaussian covariance matrix `C(μ)` is positive semidefinite. -/
theorem posSemidef_truncGaussCov {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    (truncGaussCov A S μ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_truncGaussCov A S μ) fun x ↦ ?_
  have h := inner_truncGaussCov_self_nonneg hA_bdd hA_meas S μ (WithLp.toLp 2 x)
  rwa [inner_toEuclideanLin_eq_dotProduct] at h

/-- Popoviciu directional variance bound: if `A` has pairwise diameter at most `D`, then
for every vector `v`, `⟪v, C(μ) v⟫ ≤ (D ^ 2 / 4) * ‖v‖ ^ 2`. -/
theorem inner_truncGaussCov_self_le {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι)
    {D : ℝ} (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) (v : EuclideanSpace ℝ ι) :
    ⟪v, (truncGaussCov A S μ).toEuclideanLin v⟫ ≤ (D ^ 2 / 4) * ‖v‖ ^ 2 := by
  obtain ⟨x₀, hx₀⟩ : A.Nonempty := nonempty_of_measure_ne_zero hA_pos.ne'
  have hD_nonneg : 0 ≤ D := by
    have h0 := hD x₀ hx₀ x₀ hx₀
    simpa using h0
  let W : Set ℝ := (fun x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫) '' A
  have hW_ne : W.Nonempty := ⟨⟪v, x₀⟫, x₀, hx₀, rfl⟩
  have h_diff_le : ∀ x ∈ A, ∀ y ∈ A, ⟪v, x⟫ - ⟪v, y⟫ ≤ D * ‖v‖ := by
    intro x hx y hy
    calc
      ⟪v, x⟫ - ⟪v, y⟫ = ⟪v, x - y⟫ := (inner_sub_right v x y).symm
      _ ≤ ‖v‖ * ‖x - y‖ := real_inner_le_norm v (x - y)
      _ ≤ ‖v‖ * D := mul_le_mul_of_nonneg_left (hD x hx y hy) (norm_nonneg v)
      _ = D * ‖v‖ := mul_comm _ _
  have hW_bddAbove : BddAbove W := by
    refine ⟨⟪v, x₀⟫ + D * ‖v‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    linarith [h_diff_le x hx x₀ hx₀]
  have hW_bddBelow : BddBelow W := by
    refine ⟨⟪v, x₀⟫ - D * ‖v‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    linarith [h_diff_le x₀ hx₀ x hx]
  let α : ℝ := sInf W
  let β : ℝ := sSup W
  have hα_le : ∀ x ∈ A, α ≤ ⟪v, x⟫ := fun x hx ↦ csInf_le hW_bddBelow ⟨x, hx, rfl⟩
  have h_le_β : ∀ x ∈ A, ⟪v, x⟫ ≤ β := fun x hx ↦ le_csSup hW_bddAbove ⟨x, hx, rfl⟩
  have hβα_nonneg : 0 ≤ β - α := sub_nonneg.mpr ((hα_le x₀ hx₀).trans (h_le_β x₀ hx₀))
  have hβα_le : β - α ≤ D * ‖v‖ := by
    have hβ_le : ∀ y ∈ A, β ≤ ⟪v, y⟫ + D * ‖v‖ := by
      intro y hy
      refine csSup_le hW_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [h_diff_le x hx y hy]
    have hα_ge : β - D * ‖v‖ ≤ α := by
      refine le_csInf hW_ne ?_
      rintro _ ⟨y, hy, rfl⟩
      linarith [hβ_le y hy]
    linarith
  let ym : ℝ := ⟪v, truncGaussMean A S μ⟫
  have h_ptwise : ∀ x : EuclideanSpace ℝ ι,
      truncGaussDensity A S μ x * (⟪v, x⟫ - ym) ^ 2 ≤
        ((β - α) ^ 2 / 4) * truncGaussDensity A S μ x +
          (α + β - 2 * ym) * (truncGaussDensity A S μ x * (⟪v, x⟫ - ym)) := by
    intro x
    by_cases hx : x ∈ A
    · have hprod : 0 ≤ (β - ⟪v, x⟫) * (⟪v, x⟫ - α) :=
        mul_nonneg (sub_nonneg.mpr (h_le_β x hx)) (sub_nonneg.mpr (hα_le x hx))
      have hsq : 0 ≤ (ym - (α + β) / 2) ^ 2 := sq_nonneg _
      have halg : (⟪v, x⟫ - ym) ^ 2 ≤
          (β - α) ^ 2 / 4 + (α + β - 2 * ym) * (⟪v, x⟫ - ym) := by
        linarith [show (β - α) ^ 2 / 4 + (α + β - 2 * ym) * (⟪v, x⟫ - ym) -
            (⟪v, x⟫ - ym) ^ 2 =
            (β - ⟪v, x⟫) * (⟪v, x⟫ - α) + (ym - (α + β) / 2) ^ 2 by ring]
      have hmul := mul_le_mul_of_nonneg_left halg (truncGaussDensity_nonneg A S μ x)
      linarith
    · simp [truncGaussDensity_of_notMem S μ hx]
  have hint_lhs : Integrable
      (fun x ↦ truncGaussDensity A S μ x * (⟪v, x⟫ - ym) ^ 2) volume :=
    integrable_truncGaussDensity_mul_of_continuous
      (((continuous_const.inner continuous_id).sub continuous_const).pow 2) hA_bdd hA_meas S μ
  have hint_rhs1 : Integrable
      (fun x ↦ ((β - α) ^ 2 / 4) * truncGaussDensity A S μ x) volume :=
    (integrable_truncGaussDensity hA_bdd hA_meas S μ).const_mul _
  have hint_rhs2 : Integrable
      (fun x ↦ (α + β - 2 * ym) *
        (truncGaussDensity A S μ x * (⟪v, x⟫ - ym))) volume :=
    (integrable_truncGaussDensity_mul_of_continuous
      ((continuous_const.inner continuous_id).sub continuous_const)
      hA_bdd hA_meas S μ).const_mul _
  rw [inner_truncGaussCov_self hA_bdd hA_meas S μ v]
  calc
    ∫ x, truncGaussDensity A S μ x * (⟪v, x⟫ - ym) ^ 2
      ≤ ∫ x, (((β - α) ^ 2 / 4) * truncGaussDensity A S μ x +
          (α + β - 2 * ym) * (truncGaussDensity A S μ x * (⟪v, x⟫ - ym))) :=
        integral_mono hint_lhs (hint_rhs1.add hint_rhs2) h_ptwise
    _ = ((β - α) ^ 2 / 4) * (∫ x, truncGaussDensity A S μ x) +
          (α + β - 2 * ym) *
            (∫ x, truncGaussDensity A S μ x * ⟪v, x - truncGaussMean A S μ⟫) := by
        rw [integral_add hint_rhs1 hint_rhs2, integral_const_mul, integral_const_mul]
        congr 3 with x
        rw [inner_sub_right]
    _ = (β - α) ^ 2 / 4 := by
        rw [integral_truncGaussDensity_eq_one hA_bdd hA_meas hA_pos S μ,
          integral_truncGaussDensity_mul_inner_sub_mean hA_bdd hA_meas hA_pos S μ v,
          mul_one, mul_zero, add_zero]
    _ ≤ (D * ‖v‖) ^ 2 / 4 := by
        gcongr
    _ = (D ^ 2 / 4) * ‖v‖ ^ 2 := by ring

/-- Specialization of `inner_truncGaussCov_self_le` to `Metric.diam A`. -/
theorem inner_truncGaussCov_self_le_diam {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ v : EuclideanSpace ℝ ι) :
    ⟪v, (truncGaussCov A S μ).toEuclideanLin v⟫ ≤ (Metric.diam A ^ 2 / 4) * ‖v‖ ^ 2 :=
  inner_truncGaussCov_self_le hA_bdd hA_meas hA_pos S μ (fun x hx y hy ↦ by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hA_bdd hx hy) v

/-- Loewner order upper bound: `(D ^ 2 / 4) • 1 - C(μ)` is positive semidefinite. -/
theorem posSemidef_smul_one_sub_truncGaussCov {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι)
    {D : ℝ} (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) :
    ((D ^ 2 / 4) • (1 : Matrix ι ι ℝ) - truncGaussCov A S μ).PosSemidef := by
  have hHerm : ((D ^ 2 / 4) • (1 : Matrix ι ι ℝ) - truncGaussCov A S μ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, star_trivial,
      conjTranspose_one, (isHermitian_truncGaussCov A S μ).eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hle := inner_truncGaussCov_self_le hA_bdd hA_meas hA_pos S μ hD v
  rw [inner_toEuclideanLin_eq_dotProduct] at hle
  have hnorm : ‖v‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, dotProduct, sq]
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  change x ⬝ᵥ truncGaussCov A S μ *ᵥ x ≤ D ^ 2 / 4 * ‖v‖ ^ 2 at hle
  rwa [hnorm] at hle

/-- Specialization of `posSemidef_smul_one_sub_truncGaussCov` to `Metric.diam A`. -/
theorem posSemidef_smul_one_sub_truncGaussCov_diam {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    ((Metric.diam A ^ 2 / 4) • (1 : Matrix ι ι ℝ) - truncGaussCov A S μ).PosSemidef :=
  posSemidef_smul_one_sub_truncGaussCov hA_bdd hA_meas hA_pos S μ fun x hx y hy ↦ by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hA_bdd hx hy

/-- Euclidean operator bound for `C(μ)`: for every vector `v`,
`‖C(μ) v‖ ≤ (D ^ 2 / 4) * ‖v‖`. -/
theorem norm_truncGaussCov_toEuclideanLin_le {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι)
    {D : ℝ} (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) (v : EuclideanSpace ℝ ι) :
    ‖(truncGaussCov A S μ).toEuclideanLin v‖ ≤ (D ^ 2 / 4) * ‖v‖ := by
  let T := (truncGaussCov A S μ).toEuclideanLin
  let c : ℝ := D ^ 2 / 4
  have hc_nonneg : 0 ≤ c := by positivity
  let u : EuclideanSpace ℝ ι := ‖T v‖ • v
  let w : EuclideanSpace ℝ ι := ‖v‖ • T v
  have hsymm : ∀ x y : EuclideanSpace ℝ ι, ⟪T x, y⟫ = ⟪x, T y⟫ :=
    inner_toEuclideanLin_symm (isHermitian_truncGaussCov A S μ)
  have h_pol : ⟪u + w, T (u + w)⟫ - ⟪u - w, T (u - w)⟫ = 4 * ‖v‖ * ‖T v‖ ^ 3 := by
    have h1 : ⟪u + w, T (u + w)⟫ =
        ⟪u, T u⟫ + ⟪u, T w⟫ + ⟪w, T u⟫ + ⟪w, T w⟫ := by
      simp only [map_add, inner_add_left, inner_add_right]
      ring
    have h2 : ⟪u - w, T (u - w)⟫ =
        ⟪u, T u⟫ - ⟪u, T w⟫ - ⟪w, T u⟫ + ⟪w, T w⟫ := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      ring
    have huw : ⟪u, T w⟫ = ‖v‖ * ‖T v‖ ^ 3 := by
      rw [← hsymm u w]
      simp only [u, w, map_smul, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    have hwu : ⟪w, T u⟫ = ‖v‖ * ‖T v‖ ^ 3 := by
      simp only [u, w, map_smul, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    linarith
  have h_nonneg : 0 ≤ ⟪u - w, T (u - w)⟫ :=
    inner_truncGaussCov_self_nonneg hA_bdd hA_meas S μ (u - w)
  have h_upper : ⟪u + w, T (u + w)⟫ ≤ 4 * c * ‖v‖ ^ 2 * ‖T v‖ ^ 2 := by
    have h_norm_uw : ‖u + w‖ ≤ 2 * ‖v‖ * ‖T v‖ := by
      calc
        ‖u + w‖ ≤ ‖u‖ + ‖w‖ := norm_add_le u w
        _ = ‖T v‖ * ‖v‖ + ‖v‖ * ‖T v‖ := by
            simp [u, w, norm_smul]
        _ = 2 * ‖v‖ * ‖T v‖ := by ring
    calc
      ⟪u + w, T (u + w)⟫ ≤ c * ‖u + w‖ ^ 2 :=
        inner_truncGaussCov_self_le hA_bdd hA_meas hA_pos S μ hD (u + w)
      _ ≤ c * (2 * ‖v‖ * ‖T v‖) ^ 2 := by
        gcongr
      _ = 4 * c * ‖v‖ ^ 2 * ‖T v‖ ^ 2 := by ring
  have h_ineq : ‖v‖ * ‖T v‖ ^ 3 ≤ c * ‖v‖ ^ 2 * ‖T v‖ ^ 2 := by
    linarith
  by_cases hTv : ‖T v‖ = 0
  · change ‖T v‖ ≤ c * ‖v‖
    rw [hTv]
    positivity
  · by_cases hv : ‖v‖ = 0
    · have hv0 : v = 0 := norm_eq_zero.mp hv
      simp [hv0]
    · have hpos : 0 < ‖v‖ * ‖T v‖ ^ 2 := by positivity
      have h_mul : ‖T v‖ * (‖v‖ * ‖T v‖ ^ 2) ≤ (c * ‖v‖) * (‖v‖ * ‖T v‖ ^ 2) := by
        linarith [show ‖T v‖ * (‖v‖ * ‖T v‖ ^ 2) = ‖v‖ * ‖T v‖ ^ 3 by ring,
          show (c * ‖v‖) * (‖v‖ * ‖T v‖ ^ 2) = c * ‖v‖ ^ 2 * ‖T v‖ ^ 2 by ring]
      exact le_of_mul_le_mul_right h_mul hpos

/-- Specialization of `norm_truncGaussCov_toEuclideanLin_le` to `Metric.diam A`. -/
theorem norm_truncGaussCov_toEuclideanLin_le_diam {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ v : EuclideanSpace ℝ ι) :
    ‖(truncGaussCov A S μ).toEuclideanLin v‖ ≤ (Metric.diam A ^ 2 / 4) * ‖v‖ :=
  norm_truncGaussCov_toEuclideanLin_le hA_bdd hA_meas hA_pos S μ (fun x hx y hy ↦ by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hA_bdd hx hy) v

/-- Spectral (`L2Operator`) norm bound for the truncated covariance matrix:
`‖C(μ)‖ ≤ D ^ 2 / 4`. -/
theorem l2_opNorm_truncGaussCov_le {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι)
    {D : ℝ} (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) :
    ‖truncGaussCov A S μ‖ ≤ D ^ 2 / 4 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  exact norm_truncGaussCov_toEuclideanLin_le hA_bdd hA_meas hA_pos S μ hD v

/-- Specialization of `l2_opNorm_truncGaussCov_le` to `Metric.diam A`. -/
theorem l2_opNorm_truncGaussCov_le_diam {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    ‖truncGaussCov A S μ‖ ≤ Metric.diam A ^ 2 / 4 :=
  l2_opNorm_truncGaussCov_le hA_bdd hA_meas hA_pos S μ fun x hx y hy ↦ by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hA_bdd hx hy

/-! ### Section 4: Mean-Parameter Fréchet Derivatives Under the Integral -/

/-- Pointwise Fréchet derivative of the unnormalized Gaussian kernel with respect to the mean
parameter `μ`:
$D_\mu \exp\bigl(-\frac{1}{2}\langle x - \mu, \Sigma^{-1}(x - \mu)\rangle\bigr)
= \exp\bigl(-\frac{1}{2}\langle x - \mu, \Sigma^{-1}(x - \mu)\rangle\bigr)
\langle \Sigma^{-1}(x - \mu), \cdot\rangle$. -/
theorem hasFDerivAt_truncGaussKernel {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x μ : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun μ' ↦ truncGaussKernel S μ' x)
      (truncGaussKernel S μ x • innerSL ℝ (S⁻¹.toEuclideanLin (x - μ))) μ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S⁻¹
  have hf₁ : HasFDerivAt (fun μ' : EuclideanSpace ℝ ι ↦ x - μ')
      (0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) μ :=
    (hasFDerivAt_const x μ).sub (hasFDerivAt_id μ)
  have hf₂ : HasFDerivAt (fun μ' : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin (x - μ'))
      (L.comp (0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))) μ :=
    L.hasFDerivAt.comp μ hf₁
  have h_inner : HasFDerivAt
      (fun μ' : EuclideanSpace ℝ ι ↦ ⟪x - μ', S⁻¹.toEuclideanLin (x - μ')⟫)
      ((fderivInnerCLM ℝ (x - μ, S⁻¹.toEuclideanLin (x - μ))).comp
        ((0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod
          (L.comp (0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))))) μ :=
    hf₁.inner ℝ hf₂
  have h_quad : HasFDerivAt
      (fun μ' : EuclideanSpace ℝ ι ↦ -(1 / 2 : ℝ) * ⟪x - μ', S⁻¹.toEuclideanLin (x - μ')⟫)
      (innerSL ℝ (S⁻¹.toEuclideanLin (x - μ))) μ := by
    refine (h_inner.const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_sub,
      fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
    simp only [neg_apply, ContinuousLinearMap.id_apply, map_neg, inner_neg_left, inner_neg_right]
    have hL : L h = S⁻¹.toEuclideanLin h := rfl
    rw [hL, ← inner_toEuclideanLin_symm hS.inv.isHermitian (x - μ) h,
      real_inner_comm h (S⁻¹.toEuclideanLin (x - μ))]
    ring
  simpa [truncGaussKernel] using h_quad.exp

/-- Differentiation under the integral for the truncated Gaussian normalizer `Z(μ)`:
$D_\mu Z(\mu) = \bigl\langle \int_{\mathcal{A}} \exp(-\frac{1}{2}\langle x-\mu,
\Sigma^{-1}(x-\mu)\rangle) \Sigma^{-1}(x-\mu)\,dx, \cdot\bigr\rangle$. -/
theorem hasFDerivAt_truncGaussNormalizer {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ : EuclideanSpace ℝ ι) :
    HasFDerivAt (truncGaussNormalizer A S)
      (innerSL ℝ (∫ x in A, truncGaussKernel S μ x • S⁻¹.toEuclideanLin (x - μ))) μ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S⁻¹
  obtain ⟨R, hR⟩ := hA_bdd.subset_closedBall μ
  let B : ℝ := ‖L‖ * (max R 0 + 1)
  have hA_fin : volume A < ⊤ :=
    (measure_mono subset_closure).trans_lt hA_bdd.isCompact_closure.measure_lt_top
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
  let F' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    fun μ' x ↦ truncGaussKernel S μ' x • innerSL ℝ (S⁻¹.toEuclideanLin (x - μ'))
  have hF'_cont : Continuous (F' μ) := by
    have h1 : Continuous (fun x : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin (x - μ)) :=
      L.continuous.comp (continuous_id.sub continuous_const)
    exact (continuous_truncGaussKernel S μ).smul ((innerSL ℝ).continuous.comp h1)
  have h_dom : HasFDerivAt (truncGaussNormalizer A S) (∫ x in A, F' μ x) μ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.ball μ 1) (bound := fun _ ↦ B) (ball_mem_nhds μ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun μ' ↦
        (continuous_truncGaussKernel S μ').aestronglyMeasurable
    · exact integrableOn_truncGaussKernel hA_bdd S μ
    · exact hF'_cont.aestronglyMeasurable
    · refine ae_restrict_of_ae_restrict_of_subset hR
        (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx μ' hμ' ↦ ?_)
      dsimp [F']
      rw [norm_smul, Real.norm_of_nonneg (truncGaussKernel_nonneg S μ' x),
        innerSL_apply_norm]
      have h_ker : truncGaussKernel S μ' x ≤ 1 := truncGaussKernel_le_one hS μ' x
      have hx_le : ‖x - μ‖ ≤ max R 0 := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        exact hx.trans (le_max_left R 0)
      have hμ'_le : ‖μ - μ'‖ ≤ 1 := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hμ'
        exact hμ'.le
      have h_sub : ‖x - μ'‖ ≤ max R 0 + 1 := by
        calc
          ‖x - μ'‖ = ‖(x - μ) + (μ - μ')‖ := by abel_nf
          _ ≤ ‖x - μ‖ + ‖μ - μ'‖ := norm_add_le _ _
          _ ≤ max R 0 + 1 := add_le_add hx_le hμ'_le
      calc
        truncGaussKernel S μ' x * ‖S⁻¹.toEuclideanLin (x - μ')‖
          ≤ 1 * ‖L (x - μ')‖ :=
            mul_le_mul h_ker le_rfl (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖L‖ * ‖x - μ'‖) := by
            rw [one_mul, one_mul]
            exact L.le_opNorm (x - μ')
        _ ≤ ‖L‖ * (max R 0 + 1) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left h_sub (norm_nonneg L)
    · exact integrable_const B
    · exact Eventually.of_forall fun x μ' _ ↦ hasFDerivAt_truncGaussKernel hS x μ'
  refine h_dom.congr_fderiv ?_
  have hint_vec : IntegrableOn
      (fun x ↦ truncGaussKernel S μ x • S⁻¹.toEuclideanLin (x - μ)) A volume :=
    integrableOn_of_continuous_of_isBounded
      ((continuous_truncGaussKernel S μ).smul
        (L.continuous.comp (continuous_id.sub continuous_const))) hA_bdd
  have hcomm := (innerSL ℝ (E := EuclideanSpace ℝ ι)).integral_comp_comm hint_vec
  rw [← hcomm]
  congr 1 with x
  rw [map_smul]

/-- Unnormalized score-moment identity:
$\int_{\mathcal{A}} \exp(-\frac{1}{2}\langle x-\mu, \Sigma^{-1}(x-\mu)\rangle)
\Sigma^{-1}(x - \mu)\,dx = Z(\mu) \Sigma^{-1}(m(\mu) - \mu)$. -/
theorem integral_truncGaussKernel_smul_inv_sub {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    (∫ x in A, truncGaussKernel S μ x • S⁻¹.toEuclideanLin (x - μ)) =
      truncGaussNormalizer A S μ • S⁻¹.toEuclideanLin (truncGaussMean A S μ - μ) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S⁻¹
  have hint_sub : IntegrableOn (fun x ↦ truncGaussKernel S μ x • (x - μ)) A volume :=
    integrableOn_of_continuous_of_isBounded
      ((continuous_truncGaussKernel S μ).smul (continuous_id.sub continuous_const)) hA_bdd
  have hL_comm : (∫ x in A, truncGaussKernel S μ x • S⁻¹.toEuclideanLin (x - μ)) =
      S⁻¹.toEuclideanLin (∫ x in A, truncGaussKernel S μ x • (x - μ)) := by
    have heq : (fun x ↦ truncGaussKernel S μ x • S⁻¹.toEuclideanLin (x - μ)) =
        fun x ↦ L (truncGaussKernel S μ x • (x - μ)) := by
      ext x : 1
      rw [map_smul]
      rfl
    rw [heq]
    exact L.integral_comp_comm hint_sub
  rw [hL_comm, ← map_smul]
  congr 1
  have h_split : (fun x : EuclideanSpace ℝ ι ↦ truncGaussKernel S μ x • (x - μ)) =
      fun x ↦ truncGaussKernel S μ x • x - truncGaussKernel S μ x • μ := by
    ext x : 1
    exact smul_sub (truncGaussKernel S μ x) x μ
  rw [h_split, integral_sub (integrableOn_truncGaussKernel_smul_id hA_bdd S μ)
    ((integrableOn_truncGaussKernel hA_bdd S μ).smul_const μ),
    integral_smul_const, ← truncGaussNormalizer_def, smul_sub,
    truncGaussMean_eq_setIntegral_div hA_meas S μ,
    smul_inv_smul₀ (truncGaussNormalizer_ne_zero hA_bdd hA_pos S μ)]

/-- Mean-parameter Fréchet derivative of the log-partition function `log Z(μ)`:
$\nabla_\mu \log Z(\mu) = \Sigma^{-1}(m(\mu) - \mu)$. -/
theorem hasFDerivAt_log_truncGaussNormalizer {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (μ : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun μ' ↦ Real.log (truncGaussNormalizer A S μ'))
      (innerSL ℝ (S⁻¹.toEuclideanLin (truncGaussMean A S μ - μ))) μ := by
  have hZ := hasFDerivAt_truncGaussNormalizer hA_bdd hS μ
  rw [integral_truncGaussKernel_smul_inv_sub hA_bdd hA_meas hA_pos S μ, map_smul] at hZ
  have hlog := hZ.log (truncGaussNormalizer_ne_zero hA_bdd hA_pos S μ)
  rwa [smul_smul, inv_mul_cancel₀ (truncGaussNormalizer_ne_zero hA_bdd hA_pos S μ),
    one_smul] at hlog

/-- Mean-parameter score formula for `a ∈ A`:
$\nabla_\mu \log \pi_\mu(a) = \Sigma^{-1}(a - m(\mu))$. -/
theorem hasFDerivAt_log_truncGaussDensity {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ∈ A)
    (μ : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun μ' ↦ Real.log (truncGaussDensity A S μ' a))
      (innerSL ℝ (S⁻¹.toEuclideanLin (a - truncGaussMean A S μ))) μ := by
  have hker := (hasFDerivAt_truncGaussKernel hS a μ).log (truncGaussKernel_ne_zero S μ a)
  rw [smul_smul, inv_mul_cancel₀ (truncGaussKernel_ne_zero S μ a), one_smul] at hker
  have hZ := hasFDerivAt_log_truncGaussNormalizer hA_bdd hA_meas hA_pos hS μ
  have hsub := hker.sub hZ
  have hfun : (fun μ' ↦ Real.log (truncGaussDensity A S μ' a)) =
      fun μ' ↦ Real.log (truncGaussKernel S μ' a) - Real.log (truncGaussNormalizer A S μ') := by
    ext μ'
    rw [truncGaussDensity_of_mem S μ' ha,
      Real.log_div (truncGaussKernel_ne_zero S μ' a)
        (truncGaussNormalizer_ne_zero hA_bdd hA_pos S μ')]
  rw [hfun]
  refine hsub.congr_fderiv ?_
  rw [← map_sub, ← map_sub]
  congr 2
  abel

/-- Mean-parameter Fréchet derivative of the truncated mean `m(μ)`:
$D_\mu m(\mu) = C(\mu)\Sigma^{-1}$. -/
theorem hasFDerivAt_truncGaussMean {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (μ : EuclideanSpace ℝ ι) :
    HasFDerivAt (truncGaussMean A S)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (truncGaussCov A S μ * S⁻¹)) μ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S⁻¹
  obtain ⟨R, hR⟩ := hA_bdd.subset_closedBall μ
  let R' : ℝ := max R 0
  let B : ℝ := ‖L‖ * (R' + 1) * (‖μ‖ + R')
  have hA_fin : volume A < ⊤ :=
    (measure_mono subset_closure).trans_lt hA_bdd.isCompact_closure.measure_lt_top
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
  let M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun μ' ↦ ∫ x in A, truncGaussKernel S μ' x • x
  let G' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    fun μ' x ↦ (truncGaussKernel S μ' x • innerSL ℝ (S⁻¹.toEuclideanLin (x - μ'))).smulRight x
  have hG'_cont : Continuous (G' μ) := by
    have h1 : Continuous (fun x : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin (x - μ)) :=
      L.continuous.comp (continuous_id.sub continuous_const)
    have h2 : Continuous (fun x : EuclideanSpace ℝ ι ↦
        truncGaussKernel S μ x • innerSL ℝ (S⁻¹.toEuclideanLin (x - μ))) :=
      (continuous_truncGaussKernel S μ).smul ((innerSL ℝ).continuous.comp h1)
    exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι)).continuous₂.comp₂ h2 continuous_id
  have hM_deriv : HasFDerivAt M (∫ x in A, G' μ x) μ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.ball μ 1) (bound := fun _ ↦ B) (ball_mem_nhds μ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun μ' ↦
        ((continuous_truncGaussKernel S μ').smul continuous_id).aestronglyMeasurable
    · exact integrableOn_truncGaussKernel_smul_id hA_bdd S μ
    · exact hG'_cont.aestronglyMeasurable
    · refine ae_restrict_of_ae_restrict_of_subset hR
        (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx μ' hμ' ↦ ?_)
      dsimp [G']
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul,
        Real.norm_of_nonneg (truncGaussKernel_nonneg S μ' x), innerSL_apply_norm]
      have h_ker : truncGaussKernel S μ' x ≤ 1 := truncGaussKernel_le_one hS μ' x
      have hx_le : ‖x - μ‖ ≤ R' := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        exact hx.trans (le_max_left R 0)
      have hx_norm : ‖x‖ ≤ ‖μ‖ + R' := by
        calc
          ‖x‖ = ‖μ + (x - μ)‖ := by abel_nf
          _ ≤ ‖μ‖ + ‖x - μ‖ := norm_add_le _ _
          _ ≤ ‖μ‖ + R' := by linarith
      have hμ'_le : ‖μ - μ'‖ ≤ 1 := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hμ'
        exact hμ'.le
      have h_sub : ‖x - μ'‖ ≤ R' + 1 := by
        calc
          ‖x - μ'‖ = ‖(x - μ) + (μ - μ')‖ := by abel_nf
          _ ≤ ‖x - μ‖ + ‖μ - μ'‖ := norm_add_le _ _
          _ ≤ R' + 1 := add_le_add hx_le hμ'_le
      have h_L : truncGaussKernel S μ' x * ‖S⁻¹.toEuclideanLin (x - μ')‖ ≤ ‖L‖ * (R' + 1) := by
        calc
          truncGaussKernel S μ' x * ‖S⁻¹.toEuclideanLin (x - μ')‖
            ≤ 1 * ‖L (x - μ')‖ :=
              mul_le_mul h_ker le_rfl (norm_nonneg _) zero_le_one
          _ ≤ 1 * (‖L‖ * ‖x - μ'‖) := by
              rw [one_mul, one_mul]
              exact L.le_opNorm (x - μ')
          _ ≤ ‖L‖ * (R' + 1) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left h_sub (norm_nonneg L)
      exact mul_le_mul h_L hx_norm (norm_nonneg x) (by positivity)
    · exact integrable_const B
    · exact Eventually.of_forall fun x μ' _ ↦
        (hasFDerivAt_truncGaussKernel hS x μ').smul_const x
  have hZ := hasFDerivAt_truncGaussNormalizer hA_bdd hS μ
  rw [integral_truncGaussKernel_smul_inv_sub hA_bdd hA_meas hA_pos S μ, map_smul] at hZ
  have hZ_ne := truncGaussNormalizer_ne_zero hA_bdd hA_pos S μ
  have hZ_inv : HasFDerivAt (fun μ' ↦ (truncGaussNormalizer A S μ')⁻¹)
      (-(truncGaussNormalizer A S μ)⁻¹ •
        innerSL ℝ (S⁻¹.toEuclideanLin (truncGaussMean A S μ - μ))) μ := by
    refine ((hasDerivAt_inv hZ_ne).comp_hasFDerivAt μ hZ).congr_fderiv ?_
    ext h
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hZ_ne]
  have h_smul := hZ_inv.smul hM_deriv
  have h_eq_fn : truncGaussMean A S =
      fun μ' ↦ (truncGaussNormalizer A S μ')⁻¹ • M μ' := by
    ext μ' : 1
    exact truncGaussMean_eq_setIntegral_div hA_meas S μ'
  rw [h_eq_fn]
  refine h_smul.congr_fderiv ?_
  ext h : 1
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hG'_int : IntegrableOn (G' μ) A volume :=
    integrableOn_of_continuous_of_isBounded hG'_cont hA_bdd
  rw [ContinuousLinearMap.integral_apply hG'_int h]
  have h_term1 : (truncGaussNormalizer A S μ)⁻¹ • (∫ x in A, G' μ x h) =
      ∫ x, (truncGaussDensity A S μ x * ⟪x - μ, S⁻¹.toEuclideanLin h⟫) • x := by
    rw [← integral_smul, ← integral_indicator hA_meas]
    congr 1 with x
    by_cases hx : x ∈ A
    · simp only [G', indicator_of_mem hx, ContinuousLinearMap.smulRight_apply,
        smul_apply, innerSL_apply_apply, truncGaussDensity_of_mem S μ hx,
        div_eq_inv_mul, smul_smul,
        inner_toEuclideanLin_symm hS.inv.isHermitian (x - μ) h]
      ring_nf
    · simp [hx]
  have h_term2 : (-(truncGaussNormalizer A S μ)⁻¹ •
      ⟪S⁻¹.toEuclideanLin (truncGaussMean A S μ - μ), h⟫) • M μ =
      -∫ x, (truncGaussDensity A S μ x *
        ⟪truncGaussMean A S μ - μ, S⁻¹.toEuclideanLin h⟫) • x := by
    have hM_eq : (truncGaussNormalizer A S μ)⁻¹ • M μ = truncGaussMean A S μ :=
      (truncGaussMean_eq_setIntegral_div hA_meas S μ).symm
    have h_int_m : ∫ x, (truncGaussDensity A S μ x *
        ⟪truncGaussMean A S μ - μ, S⁻¹.toEuclideanLin h⟫) • x =
        ⟪truncGaussMean A S μ - μ, S⁻¹.toEuclideanLin h⟫ • truncGaussMean A S μ := by
      have heq : (fun x : EuclideanSpace ℝ ι ↦
          (truncGaussDensity A S μ x *
            ⟪truncGaussMean A S μ - μ, S⁻¹.toEuclideanLin h⟫) • x) =
          fun x ↦ ⟪truncGaussMean A S μ - μ, S⁻¹.toEuclideanLin h⟫ •
            (truncGaussDensity A S μ x • x) := by
        ext x : 1
        rw [mul_comm, mul_smul]
      rw [heq, integral_smul, truncGaussMean_def]
    rw [h_int_m, ← hM_eq, inner_toEuclideanLin_symm hS.inv.isHermitian]
    ext i
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  rw [h_term1, h_term2, ← sub_eq_add_neg]
  have hint1 : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (truncGaussDensity A S μ x * ⟪x - μ, S⁻¹.toEuclideanLin h⟫) • x) volume := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦
        (truncGaussDensity A S μ x * ⟪x - μ, S⁻¹.toEuclideanLin h⟫) • x) =
        fun x ↦ truncGaussDensity A S μ x • (⟪x - μ, S⁻¹.toEuclideanLin h⟫ • x) := by
      ext x : 1
      rw [mul_smul]
    rw [heq]
    exact integrable_truncGaussDensity_smul_of_continuous (by fun_prop) hA_bdd hA_meas S μ
  have hint2 : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (truncGaussDensity A S μ x *
        ⟪truncGaussMean A S μ - μ, S⁻¹.toEuclideanLin h⟫) • x) volume := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦
        (truncGaussDensity A S μ x *
          ⟪truncGaussMean A S μ - μ, S⁻¹.toEuclideanLin h⟫) • x) =
        fun x ↦ truncGaussDensity A S μ x •
          (⟪truncGaussMean A S μ - μ, S⁻¹.toEuclideanLin h⟫ • x) := by
      ext x : 1
      rw [mul_smul]
    rw [heq]
    exact integrable_truncGaussDensity_smul_of_continuous (by fun_prop) hA_bdd hA_meas S μ
  rw [← integral_sub hint1 hint2]
  have h_combine : (fun x : EuclideanSpace ℝ ι ↦
      (truncGaussDensity A S μ x * ⟪x - μ, S⁻¹.toEuclideanLin h⟫) • x -
        (truncGaussDensity A S μ x *
          ⟪truncGaussMean A S μ - μ, S⁻¹.toEuclideanLin h⟫) • x) =
      fun x ↦ (truncGaussDensity A S μ x *
        ⟪x - truncGaussMean A S μ, S⁻¹.toEuclideanLin h⟫) • x := by
    ext x : 1
    rw [← sub_smul, ← mul_sub, ← inner_sub_left]
    congr 3
    abel
  rw [h_combine, integral_truncGaussDensity_inner_sub_mean_smul hA_bdd hA_meas hA_pos S μ
    (S⁻¹.toEuclideanLin h), map_mul]
  rfl

/-- The Fréchet derivative of the log-partition function `log Z(μ)`. -/
theorem fderiv_log_truncGaussNormalizer {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (μ : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun μ' ↦ Real.log (truncGaussNormalizer A S μ')) μ =
      innerSL ℝ (S⁻¹.toEuclideanLin (truncGaussMean A S μ - μ)) :=
  (hasFDerivAt_log_truncGaussNormalizer hA_bdd hA_meas hA_pos hS μ).fderiv

/-- The Fréchet derivative of the log-density `log π_μ(a)` for `a ∈ A`. -/
theorem fderiv_log_truncGaussDensity {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ∈ A)
    (μ : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun μ' ↦ Real.log (truncGaussDensity A S μ' a)) μ =
      innerSL ℝ (S⁻¹.toEuclideanLin (a - truncGaussMean A S μ)) :=
  (hasFDerivAt_log_truncGaussDensity hA_bdd hA_meas hA_pos hS ha μ).fderiv

/-- Directional derivative of `log π_μ(a)` with respect to `μ` in direction `h`. -/
theorem fderiv_log_truncGaussDensity_apply {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ∈ A)
    (μ h : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun μ' ↦ Real.log (truncGaussDensity A S μ' a)) μ h =
      ⟪S⁻¹.toEuclideanLin (a - truncGaussMean A S μ), h⟫ := by
  rw [fderiv_log_truncGaussDensity hA_bdd hA_meas hA_pos hS ha μ, innerSL_apply_apply]

/-- Dual operator norm of `fderiv ℝ (fun μ' ↦ Real.log (truncGaussDensity A S μ' a)) μ` equals
the Euclidean norm `‖Σ⁻¹ (a - m(μ))‖`. -/
theorem norm_fderiv_log_truncGaussDensity {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ∈ A)
    (μ : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (fun μ' ↦ Real.log (truncGaussDensity A S μ' a)) μ‖ =
      ‖S⁻¹.toEuclideanLin (a - truncGaussMean A S μ)‖ := by
  rw [fderiv_log_truncGaussDensity hA_bdd hA_meas hA_pos hS ha μ, innerSL_apply_norm]

/-- The truncated Gaussian normalizer `Z(μ)` is everywhere differentiable in `μ`. -/
theorem differentiable_truncGaussNormalizer {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Differentiable ℝ (truncGaussNormalizer A S) :=
  fun μ ↦ (hasFDerivAt_truncGaussNormalizer hA_bdd hS μ).differentiableAt

/-- For `a ∈ A`, the log-density `μ ↦ log π_μ(a)` is everywhere differentiable in `μ`. -/
theorem differentiable_log_truncGaussDensity {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ∈ A) :
    Differentiable ℝ (fun μ' ↦ Real.log (truncGaussDensity A S μ' a)) :=
  fun μ ↦ (hasFDerivAt_log_truncGaussDensity hA_bdd hA_meas hA_pos hS ha μ).differentiableAt

/-- The Fréchet derivative of the truncated mean `m(μ)` as a continuous linear map. -/
theorem fderiv_truncGaussMean {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (μ : EuclideanSpace ℝ ι) :
    fderiv ℝ (truncGaussMean A S) μ =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (truncGaussCov A S μ * S⁻¹) :=
  (hasFDerivAt_truncGaussMean hA_bdd hA_meas hA_pos hS μ).fderiv

/-- Directional form of the Fréchet derivative of the truncated mean `m(μ)`:
$D_\mu m(\mu)[h] = C(\mu)\Sigma^{-1} h$. -/
theorem fderiv_truncGaussMean_apply {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (μ h : EuclideanSpace ℝ ι) :
    fderiv ℝ (truncGaussMean A S) μ h =
      (truncGaussCov A S μ).toEuclideanLin (S⁻¹.toEuclideanLin h) := by
  rw [fderiv_truncGaussMean hA_bdd hA_meas hA_pos hS μ, map_mul]
  rfl

/-- The truncated mean `m(μ)` is everywhere differentiable in `μ`. -/
theorem differentiable_truncGaussMean {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Differentiable ℝ (truncGaussMean A S) :=
  fun μ ↦ (hasFDerivAt_truncGaussMean hA_bdd hA_meas hA_pos hS μ).differentiableAt

/-- Fréchet derivative of the vector-valued score map `μ' ↦ Σ⁻¹ (a - m(μ'))`:
$D_\mu\bigl[\Sigma^{-1}(a - m(\mu))\bigr] = -\Sigma^{-1} C(\mu)\Sigma^{-1}$. -/
theorem hasFDerivAt_inv_sub_truncGaussMean {A : Set (EuclideanSpace ℝ ι)}
    (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (a μ : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun μ' ↦ S⁻¹.toEuclideanLin (a - truncGaussMean A S μ'))
      (-Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (S⁻¹ * truncGaussCov A S μ * S⁻¹)) μ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S⁻¹
  have hsub := (hasFDerivAt_const a μ).sub (hasFDerivAt_truncGaussMean hA_bdd hA_meas hA_pos hS μ)
  have hcomp : HasFDerivAt (fun μ' ↦ L (a - truncGaussMean A S μ'))
      (L.comp (0 - Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (truncGaussCov A S μ * S⁻¹))) μ :=
    L.hasFDerivAt.comp μ hsub
  refine hcomp.congr_fderiv ?_
  ext h : 1
  simp only [L, ContinuousLinearMap.comp_apply, zero_sub, neg_apply, map_neg, map_mul]
  rfl

end Papers.arxiv_2610_15690
