module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Della Pia, Lucia Russo, Ioannis
   Kevrekidis, Constantinos Siettos, "Autoencoders vs. Numerical Analysis--Informed Manifold
   Learning for Navier--Stokes Flows", arXiv:2609.24332, https://arxiv.org/abs/2609.24332v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import Papers.arxiv_2609_24332.AutoencoderPod

import PaperLib.Analysis.CompletelyMonotone.Schoenberg

/-!
# ARD-RBF Gaussian Process Regression Surrogate Model and ROM Benchmark

This module formalizes the Automatic Relevance Determination (ARD) radial basis function
Gaussian Process Regression (GPR) latent surrogate model, one-step Embed–Learn–Lift reduced-order
prediction, and joint non-degenerate benchmark witness from arXiv:2609.24332v1 under standard
Lean axioms.

## Main declarations

- **Gaussian Process Regression with ARD RBF kernel**:
  `Papers.arxiv_2609_24332.romGprInput`,
  `Papers.arxiv_2609_24332.ardRbfKernel`,
  `Papers.arxiv_2609_24332.ardRbfKernel_symm`,
  `Papers.arxiv_2609_24332.ardRbfKernel_self`,
  `Papers.arxiv_2609_24332.ardRbfKernel_nonneg`,
  `Papers.arxiv_2609_24332.gprKernelMatrix`,
  `Papers.arxiv_2609_24332.ardRbfKernelMatrix`,
  `Papers.arxiv_2609_24332.posSemidef_ardRbfKernelMatrix`,
  `Papers.arxiv_2609_24332.gprCovarianceMatrix`,
  `Papers.arxiv_2609_24332.gprCovarianceMatrix_eq_nuggetMatrix`,
  `Papers.arxiv_2609_24332.posDef_gprCovarianceMatrix_of_posSemidef`,
  `Papers.arxiv_2609_24332.posDef_ardRbfGprCovarianceMatrix`,
  `Papers.arxiv_2609_24332.gprCrossCovVec`,
  `Papers.arxiv_2609_24332.gprJointKernelMatrix`,
  `Papers.arxiv_2609_24332.posSemidef_ardRbfJointKernelMatrix`,
  `Papers.arxiv_2609_24332.gprPosteriorMean`,
  `Papers.arxiv_2609_24332.gprPosteriorMean_eq_simpleKrigingMean`,
  `Papers.arxiv_2609_24332.gprPosteriorVar`,
  `Papers.arxiv_2609_24332.ardRbfGprPosteriorVar_unit_eq_simpleKrigingVar`,
  `Papers.arxiv_2609_24332.gprPosteriorVar_nonneg`,
  `Papers.arxiv_2609_24332.ardRbfGprPosteriorVar_nonneg`,
  `Papers.arxiv_2609_24332.gprPosteriorVar_le_diag`,
  `Papers.arxiv_2609_24332.ardRbfGprPosteriorVar_le_sq`,
  `Papers.arxiv_2609_24332.gprPosteriorMean_train_eq`,
  `Papers.arxiv_2609_24332.gprPosteriorVar_train_eq_zero`,
  `Papers.arxiv_2609_24332.gprNegLogMarginalLikelihood`,
  `Papers.arxiv_2609_24332.two_mul_gprNegLogMarginalLikelihood_eq`,
  `Papers.arxiv_2609_24332.gprDiscreteMap`,
  `Papers.arxiv_2609_24332.romOneStepPredict`.
- **Non-degenerate surrogate benchmark witness**:
  `Papers.arxiv_2609_24332.surrogateComparison_benchmark_witness`.

## Source correspondence

`paper.tex` (`arXiv:2609.24332v1`):

- `\label{subsec:learning}`, `\label{eq:regression_basic_map}`: discrete-time latent surrogate
  structure and one-step ROM prediction (`romGprInput`, `gprDiscreteMap`, `romOneStepPredict`).
- `\label{app:GPR}`, `\label{eq:GPR_y}`: ARD-RBF Gaussian Process
  Regression surrogate (`ardRbfKernel`, `gprKernelMatrix`, `ardRbfKernelMatrix`,
  `posSemidef_ardRbfKernelMatrix`, `gprCovarianceMatrix`, `posDef_ardRbfGprCovarianceMatrix`,
  `gprJointKernelMatrix`, `posSemidef_ardRbfJointKernelMatrix`, `gprPosteriorMean`,
  `gprPosteriorMean_eq_simpleKrigingMean`, `gprPosteriorVar`, `gprPosteriorVar_nonneg`,
  `ardRbfGprPosteriorVar_nonneg`, `gprPosteriorVar_le_diag`, `ardRbfGprPosteriorVar_le_sq`,
  `gprPosteriorMean_train_eq`, `gprPosteriorVar_train_eq_zero`,
  `gprNegLogMarginalLikelihood`, `two_mul_gprNegLogMarginalLikelihood_eq`,
  `surrogateComparison_benchmark_witness`).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2609_24332

open PaperLib
open NumericalAnalysis

/-! ### 4. Gaussian Process Regression Surrogate Model with ARD RBF Kernel -/

section GaussianProcessSurrogate

/-- Augmented GPR regressor vector $\mathbf{z} = [\mathbf{y}, Re, \alpha]^\top \in \mathbb{R}^{d+2}$
concatenating the $d$-dimensional latent state `y` with the Reynolds number `reynolds` and
cylinder rotation rate `rotationRate`. -/
def romGprInput {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (reynolds rotationRate : ℝ) : EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 (Fin.append y.ofLp ![reynolds, rotationRate])

/-- Definitional expansion of `romGprInput`. -/
theorem romGprInput_def {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (reynolds rotationRate : ℝ) :
    romGprInput y reynolds rotationRate =
      WithLp.toLp 2 (Fin.append y.ofLp ![reynolds, rotationRate]) := by rfl

@[simp, grind =]
theorem romGprInput_latent {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (reynolds rotationRate : ℝ) (i : Fin d) :
    romGprInput y reynolds rotationRate (Fin.castAdd 2 i) = y i := by
  rw [romGprInput_def]
  exact Fin.append_left y.ofLp ![reynolds, rotationRate] i

@[simp, grind =]
theorem romGprInput_reynolds {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (reynolds rotationRate : ℝ) :
    romGprInput y reynolds rotationRate (Fin.natAdd d 0) = reynolds := by
  rw [romGprInput_def]
  change Fin.append y.ofLp ![reynolds, rotationRate] (Fin.natAdd d 0) = reynolds
  simp [Fin.append_right]

@[simp, grind =]
theorem romGprInput_rotationRate {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (reynolds rotationRate : ℝ) :
    romGprInput y reynolds rotationRate (Fin.natAdd d 1) = rotationRate := by
  rw [romGprInput_def]
  change Fin.append y.ofLp ![reynolds, rotationRate] (Fin.natAdd d 1) = rotationRate
  simp [Fin.append_right]

/-- Automatic Relevance Determination (ARD) radial basis function (RBF) covariance kernel
$k(\mathbf{z}, \mathbf{z}') = \theta_0^2 \exp\!\left(-\sum_{j=0}^{q-1}
\frac{(z_j - z'_j)^2}{2 \theta_{\mathrm{len}, j}^2}\right)$ on `EuclideanSpace ℝ (Fin q)`. -/
noncomputable def ardRbfKernel {q : ℕ} (θ₀ : ℝ) (θLen : Fin q → ℝ)
    (z z' : EuclideanSpace ℝ (Fin q)) : ℝ :=
  θ₀ ^ 2 * Real.exp (-∑ j : Fin q, (z j - z' j) ^ 2 / (2 * (θLen j) ^ 2))

/-- Definitional expansion of `ardRbfKernel`. -/
theorem ardRbfKernel_def {q : ℕ} (θ₀ : ℝ) (θLen : Fin q → ℝ)
    (z z' : EuclideanSpace ℝ (Fin q)) :
    ardRbfKernel θ₀ θLen z z' =
      θ₀ ^ 2 * Real.exp (-∑ j : Fin q, (z j - z' j) ^ 2 / (2 * (θLen j) ^ 2)) := by rfl

/-- Symmetry of the ARD RBF kernel. -/
theorem ardRbfKernel_symm {q : ℕ} (θ₀ : ℝ) (θLen : Fin q → ℝ)
    (z z' : EuclideanSpace ℝ (Fin q)) :
    ardRbfKernel θ₀ θLen z z' = ardRbfKernel θ₀ θLen z' z := by
  rw [ardRbfKernel_def, ardRbfKernel_def]
  congr 3
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Diagonal evaluation of the ARD RBF kernel: $k(\mathbf{z}, \mathbf{z}) = \theta_0^2$. -/
@[simp, grind =]
theorem ardRbfKernel_self {q : ℕ} (θ₀ : ℝ) (θLen : Fin q → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) :
    ardRbfKernel θ₀ θLen z z = θ₀ ^ 2 := by
  simp [ardRbfKernel_def]

/-- Nonnegativity of `ardRbfKernel`. -/
theorem ardRbfKernel_nonneg {q : ℕ} (θ₀ : ℝ) (θLen : Fin q → ℝ)
    (z z' : EuclideanSpace ℝ (Fin q)) :
    0 ≤ ardRbfKernel θ₀ θLen z z' := by
  rw [ardRbfKernel_def]
  exact mul_nonneg (sq_nonneg θ₀) (Real.exp_nonneg _)

private noncomputable def ardRescale {q : ℕ} (θLen : Fin q → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun j ↦ (Real.sqrt 2 * θLen j)⁻¹ * z j

private lemma norm_sub_ardRescale_sq {q : ℕ} (θLen : Fin q → ℝ)
    (z z' : EuclideanSpace ℝ (Fin q)) :
    ‖ardRescale θLen z - ardRescale θLen z'‖ ^ 2 =
      ∑ j : Fin q, (z j - z' j) ^ 2 / (2 * (θLen j) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  change ((Real.sqrt 2 * θLen j)⁻¹ * z j - (Real.sqrt 2 * θLen j)⁻¹ * z' j) ^ 2 =
    (z j - z' j) ^ 2 / (2 * (θLen j) ^ 2)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc ((Real.sqrt 2 * θLen j)⁻¹ * z j - (Real.sqrt 2 * θLen j)⁻¹ * z' j) ^ 2
      = ((Real.sqrt 2 * θLen j)⁻¹) ^ 2 * (z j - z' j) ^ 2 := by ring
    _ = (Real.sqrt 2 ^ 2 * (θLen j) ^ 2)⁻¹ * (z j - z' j) ^ 2 := by rw [inv_pow, mul_pow]
    _ = (z j - z' j) ^ 2 / (2 * (θLen j) ^ 2) := by rw [h2, div_eq_inv_mul]

/-- Kernel Gram matrix $\mathbf{K}(\mathbf{Z}, \mathbf{Z}) \in \mathbb{R}^{n \times n}$ associated
to a covariance kernel `k : α → α → ℝ` and finite site family `Z : ι → α`. -/
def gprKernelMatrix {ι α : Type*} (k : α → α → ℝ) (Z : ι → α) : Matrix ι ι ℝ :=
  Matrix.of fun m l ↦ k (Z m) (Z l)

/-- Definitional expansion of `gprKernelMatrix`. -/
theorem gprKernelMatrix_def {ι α : Type*} (k : α → α → ℝ) (Z : ι → α) :
    gprKernelMatrix k Z = Matrix.of fun m l ↦ k (Z m) (Z l) := by rfl

@[simp, grind =]
theorem gprKernelMatrix_apply {ι α : Type*} (k : α → α → ℝ) (Z : ι → α) (m l : ι) :
    gprKernelMatrix k Z m l = k (Z m) (Z l) := by rfl

/-- ARD RBF Gram matrix $\mathbf{K}_i(\mathbf{Z}, \mathbf{Z})$ on an indexed family
`Z : ι → EuclideanSpace ℝ (Fin q)`. -/
noncomputable def ardRbfKernelMatrix {ι : Type*} {q : ℕ}
    (θ₀ : ℝ) (θLen : Fin q → ℝ) (Z : ι → EuclideanSpace ℝ (Fin q)) : Matrix ι ι ℝ :=
  gprKernelMatrix (ardRbfKernel θ₀ θLen) Z

/-- Definitional expansion of `ardRbfKernelMatrix`. -/
theorem ardRbfKernelMatrix_def {ι : Type*} {q : ℕ}
    (θ₀ : ℝ) (θLen : Fin q → ℝ) (Z : ι → EuclideanSpace ℝ (Fin q)) :
    ardRbfKernelMatrix θ₀ θLen Z = gprKernelMatrix (ardRbfKernel θ₀ θLen) Z := by rfl

@[simp, grind =]
theorem ardRbfKernelMatrix_apply {ι : Type*} {q : ℕ}
    (θ₀ : ℝ) (θLen : Fin q → ℝ) (Z : ι → EuclideanSpace ℝ (Fin q)) (m l : ι) :
    ardRbfKernelMatrix θ₀ θLen Z m l = ardRbfKernel θ₀ θLen (Z m) (Z l) := by rfl

/-- Unconditional positive semidefiniteness of the ARD RBF Gram matrix
$\mathbf{K}_i(\mathbf{Z}, \mathbf{Z})$ for any finite site family `Z : ι → EuclideanSpace ℝ (Fin q)`
and any amplitude `θ₀ : ℝ` and length-scales `θLen : Fin q → ℝ`, proved via Schoenberg's
exponential kernel theorem. -/
theorem posSemidef_ardRbfKernelMatrix {ι : Type*} {q : ℕ}
    (θ₀ : ℝ) (θLen : Fin q → ℝ) (Z : ι → EuclideanSpace ℝ (Fin q)) :
    (ardRbfKernelMatrix θ₀ θLen Z).PosSemidef := by
  have hcnd : TauCeti.IsConditionallyNegDef
      (fun m l : ι ↦ ‖ardRescale θLen (Z m) - ardRescale θLen (Z l)‖ ^ 2) :=
    TauCeti.isConditionallyNegDef_norm_sub_sq.comp (fun m ↦ ardRescale θLen (Z m))
  have hexp : Matrix.PosSemidef
      (Matrix.of fun m l : ι ↦
        Real.exp (-(1 * ‖ardRescale θLen (Z m) - ardRescale θLen (Z l)‖ ^ 2))) :=
    hcnd.posSemidef_real_exp_of_nonneg zero_le_one
  have hsmul := hexp.smul (sq_nonneg θ₀)
  have heq : (θ₀ ^ 2) • (Matrix.of fun m l : ι ↦
        Real.exp (-(1 * ‖ardRescale θLen (Z m) - ardRescale θLen (Z l)‖ ^ 2))) =
      ardRbfKernelMatrix θ₀ θLen Z := by
    ext m l
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, one_mul,
      norm_sub_ardRescale_sq, ardRbfKernelMatrix_apply, ardRbfKernel_def]
  exact heq ▸ hsmul

/-- Nugget-regularized GPR covariance matrix
$\mathbf{\Sigma}_i = \mathbf{K}_i(\mathbf{Z}, \mathbf{Z}) + \sigma_i^2 \mathbf{I}_M$. -/
def gprCovarianceMatrix {M : ℕ} {α : Type*} (k : α → α → ℝ) (Z : Fin M → α)
    (σNoise : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  gprKernelMatrix k Z + (σNoise ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)

/-- Definitional expansion of `gprCovarianceMatrix`. -/
theorem gprCovarianceMatrix_def {M : ℕ} {α : Type*} (k : α → α → ℝ) (Z : Fin M → α)
    (σNoise : ℝ) :
    gprCovarianceMatrix k Z σNoise =
      gprKernelMatrix k Z + (σNoise ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ) := by rfl

@[simp, grind =]
theorem gprCovarianceMatrix_apply {M : ℕ} {α : Type*} (k : α → α → ℝ) (Z : Fin M → α)
    (σNoise : ℝ) (m l : Fin M) :
    gprCovarianceMatrix k Z σNoise m l =
      k (Z m) (Z l) + σNoise ^ 2 * (1 : Matrix (Fin M) (Fin M) ℝ) m l := by rfl

/-- Exact bridge identifying `gprCovarianceMatrix` with `ProbabilityTheory.nuggetMatrix` at
nugget $\tau = \sigma_{\mathrm{noise}}^2$. -/
theorem gprCovarianceMatrix_eq_nuggetMatrix {M : ℕ} {α : Type*} (k : α → α → ℝ)
    (Z : Fin M → α) (σNoise : ℝ) :
    gprCovarianceMatrix k Z σNoise =
      ProbabilityTheory.nuggetMatrix (gprKernelMatrix k Z) (σNoise ^ 2) := by
  rw [gprCovarianceMatrix_def, ProbabilityTheory.nuggetMatrix_def]

@[simp, grind =]
theorem gprCovarianceMatrix_zero_noise {M : ℕ} {α : Type*} (k : α → α → ℝ)
    (Z : Fin M → α) :
    gprCovarianceMatrix k Z 0 = gprKernelMatrix k Z := by
  rw [gprCovarianceMatrix_eq_nuggetMatrix, zero_pow two_ne_zero,
    ProbabilityTheory.nuggetMatrix_zero]

/-- Positive definiteness of `gprCovarianceMatrix` whenever `gprKernelMatrix k Z` is positive
semidefinite and `σNoise ≠ 0`. -/
theorem posDef_gprCovarianceMatrix_of_posSemidef {M : ℕ} {α : Type*} {k : α → α → ℝ}
    {Z : Fin M → α} (hK : (gprKernelMatrix k Z).PosSemidef)
    {σNoise : ℝ} (hσ : σNoise ≠ 0) :
    (gprCovarianceMatrix k Z σNoise).PosDef := by
  rw [gprCovarianceMatrix_eq_nuggetMatrix]
  exact ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef hK (sq_pos_of_ne_zero hσ)

/-- Strict positive definiteness of the ARD RBF GPR covariance matrix
$\mathbf{\Sigma}_i = \mathbf{K}_i(\mathbf{Z}, \mathbf{Z}) + \sigma_i^2 \mathbf{I}_M$ for any
training inputs `Z` whenever `σNoise ≠ 0`. -/
theorem posDef_ardRbfGprCovarianceMatrix {M q : ℕ}
    (θ₀ : ℝ) (θLen : Fin q → ℝ) (Z : Fin M → EuclideanSpace ℝ (Fin q))
    {σNoise : ℝ} (hσ : σNoise ≠ 0) :
    (gprCovarianceMatrix (ardRbfKernel θ₀ θLen) Z σNoise).PosDef :=
  posDef_gprCovarianceMatrix_of_posSemidef (posSemidef_ardRbfKernelMatrix θ₀ θLen Z) hσ

/-- Cross-covariance vector $\mathbf{k}(\mathbf{Z}, \mathbf{z}_*) \in \mathbb{R}^M$ between the
$M$ training inputs `Z` and a query input `zStar`. -/
def gprCrossCovVec {M : ℕ} {α : Type*} (k : α → α → ℝ) (Z : Fin M → α)
    (zStar : α) : Fin M → ℝ :=
  fun m ↦ k (Z m) zStar

/-- Definitional expansion of `gprCrossCovVec`. -/
theorem gprCrossCovVec_def {M : ℕ} {α : Type*} (k : α → α → ℝ) (Z : Fin M → α)
    (zStar : α) :
    gprCrossCovVec k Z zStar = fun m ↦ k (Z m) zStar := by rfl

@[simp, grind =]
theorem gprCrossCovVec_apply {M : ℕ} {α : Type*} (k : α → α → ℝ) (Z : Fin M → α)
    (zStar : α) (m : Fin M) :
    gprCrossCovVec k Z zStar m = k (Z m) zStar := by rfl

/-- Joint $(M + 1) \times (M + 1)$ Gaussian Process prior-plus-noise covariance block matrix
$\begin{bmatrix} \mathbf{K}(\mathbf{Z}, \mathbf{Z}) + \sigma^2 \mathbf{I}_M &
\mathbf{k}(\mathbf{Z}, \mathbf{z}_*) \\
\mathbf{k}(\mathbf{z}_*, \mathbf{Z}) & k(\mathbf{z}_*, \mathbf{z}_*) \end{bmatrix}$
indexed over `Fin M ⊕ Fin 1`. -/
def gprJointKernelMatrix {M : ℕ} {α : Type*} (k : α → α → ℝ) (Z : Fin M → α)
    (σNoise : ℝ) (zStar : α) : Matrix (Fin M ⊕ Fin 1) (Fin M ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks
    (gprCovarianceMatrix k Z σNoise)
    (Matrix.of fun m (_ : Fin 1) ↦ k (Z m) zStar)
    (Matrix.of fun (_ : Fin 1) l ↦ k zStar (Z l))
    (Matrix.of fun (_ _ : Fin 1) ↦ k zStar zStar)

/-- Definitional expansion of `gprJointKernelMatrix`. -/
theorem gprJointKernelMatrix_def {M : ℕ} {α : Type*} (k : α → α → ℝ) (Z : Fin M → α)
    (σNoise : ℝ) (zStar : α) :
    gprJointKernelMatrix k Z σNoise zStar =
      Matrix.fromBlocks
        (gprCovarianceMatrix k Z σNoise)
        (Matrix.of fun m (_ : Fin 1) ↦ k (Z m) zStar)
        (Matrix.of fun (_ : Fin 1) l ↦ k zStar (Z l))
        (Matrix.of fun (_ _ : Fin 1) ↦ k zStar zStar) := by rfl

/-- Unconditional positive semidefiniteness of the $(M + 1) \times (M + 1)$ joint covariance
matrix `gprJointKernelMatrix` for `ardRbfKernel` across all `θ₀`, `θLen`, `Z`, `σNoise`, and
`zStar`. -/
theorem posSemidef_ardRbfJointKernelMatrix {M q : ℕ}
    (θ₀ : ℝ) (θLen : Fin q → ℝ) (Z : Fin M → EuclideanSpace ℝ (Fin q))
    (σNoise : ℝ) (zStar : EuclideanSpace ℝ (Fin q)) :
    (gprJointKernelMatrix (ardRbfKernel θ₀ θLen) Z σNoise zStar).PosSemidef := by
  let ZAug : Fin M ⊕ Fin 1 → EuclideanSpace ℝ (Fin q) := Sum.elim Z (fun _ ↦ zStar)
  have hKAug : (ardRbfKernelMatrix θ₀ θLen ZAug).PosSemidef :=
    posSemidef_ardRbfKernelMatrix θ₀ θLen ZAug
  let D : Fin M ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ σNoise ^ 2) (fun _ ↦ 0)
  have hD : (Matrix.diagonal D).PosSemidef :=
    Matrix.PosSemidef.diagonal fun idx ↦ by cases idx <;> simp [D, sq_nonneg]
  have hsum := hKAug.add hD
  have heq : ardRbfKernelMatrix θ₀ θLen ZAug + Matrix.diagonal D =
      gprJointKernelMatrix (ardRbfKernel θ₀ θLen) Z σNoise zStar := by
    ext i j
    cases i <;> cases j <;>
      simp [ZAug, D, gprJointKernelMatrix_def, gprCovarianceMatrix_apply,
        Matrix.diagonal_apply, Matrix.one_apply]
  exact heq ▸ hsum

/-- Posterior predictive GPR mean
$\mu_{i,*}(\mathbf{z}_*) = \mathbf{k}_i(\mathbf{z}_*, \mathbf{Z})
[\mathbf{K}_i(\mathbf{Z}, \mathbf{Z}) + \sigma_i^2 \mathbf{I}_M]^{-1} \mathbf{Y}_i$. -/
noncomputable def gprPosteriorMean {M : ℕ} {α : Type*} (k : α → α → ℝ) (Z : Fin M → α)
    (σNoise : ℝ) (Y : Fin M → ℝ) (zStar : α) : ℝ :=
  (fun m ↦ k zStar (Z m)) ⬝ᵥ ((gprCovarianceMatrix k Z σNoise)⁻¹ *ᵥ Y)

/-- Definitional expansion of `gprPosteriorMean`. -/
theorem gprPosteriorMean_def {M : ℕ} {α : Type*} (k : α → α → ℝ) (Z : Fin M → α)
    (σNoise : ℝ) (Y : Fin M → ℝ) (zStar : α) :
    gprPosteriorMean k Z σNoise Y zStar =
      (fun m ↦ k zStar (Z m)) ⬝ᵥ ((gprCovarianceMatrix k Z σNoise)⁻¹ *ᵥ Y) := by rfl

/-- Exact bridge identifying `gprPosteriorMean` (for any symmetric kernel `k`) with zero-mean
simple kriging `ProbabilityTheory.simpleKrigingMean` at $\mu = 0$. -/
theorem gprPosteriorMean_eq_simpleKrigingMean {M : ℕ} {α : Type*} {k : α → α → ℝ}
    (hk : ∀ x y, k x y = k y x) (Z : Fin M → α) (σNoise : ℝ) (Y : Fin M → ℝ) (zStar : α) :
    gprPosteriorMean k Z σNoise Y zStar =
      ProbabilityTheory.simpleKrigingMean (gprCovarianceMatrix k Z σNoise)
        (gprCrossCovVec k Z zStar) Y 0 := by
  have hsymm : (gprCovarianceMatrix k Z σNoise).IsSymm := by
    rw [gprCovarianceMatrix_eq_nuggetMatrix]
    refine ProbabilityTheory.isSymm_nuggetMatrix ?_ _
    ext m l
    simp [gprKernelMatrix_apply, hk]
  have hinvSymm : ((gprCovarianceMatrix k Z σNoise)⁻¹)ᵀ = (gprCovarianceMatrix k Z σNoise)⁻¹ :=
    hsymm.inv.eq
  have hvec : (fun m ↦ k zStar (Z m)) = gprCrossCovVec k Z zStar := by
    ext m
    simp [gprCrossCovVec_apply, hk]
  rw [gprPosteriorMean_def, ProbabilityTheory.simpleKrigingMean_def, zero_add, zero_smul, sub_zero,
    hvec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinvSymm, dotProduct_comm]

/-- Posterior predictive GPR variance
$\sigma_{i,*}^2(\mathbf{z}_*) = k_i(\mathbf{z}_*, \mathbf{z}_*) -
\mathbf{k}_i(\mathbf{z}_*, \mathbf{Z})
[\mathbf{K}_i(\mathbf{Z}, \mathbf{Z}) + \sigma_i^2 \mathbf{I}_M]^{-1}
\mathbf{k}_i(\mathbf{Z}, \mathbf{z}_*)$. -/
noncomputable def gprPosteriorVar {M : ℕ} {α : Type*} (k : α → α → ℝ) (Z : Fin M → α)
    (σNoise : ℝ) (zStar : α) : ℝ :=
  k zStar zStar -
    (fun m ↦ k zStar (Z m)) ⬝ᵥ
      ((gprCovarianceMatrix k Z σNoise)⁻¹ *ᵥ gprCrossCovVec k Z zStar)

/-- Definitional expansion of `gprPosteriorVar`. -/
theorem gprPosteriorVar_def {M : ℕ} {α : Type*} (k : α → α → ℝ) (Z : Fin M → α)
    (σNoise : ℝ) (zStar : α) :
    gprPosteriorVar k Z σNoise zStar =
      k zStar zStar -
        (fun m ↦ k zStar (Z m)) ⬝ᵥ
           ((gprCovarianceMatrix k Z σNoise)⁻¹ *ᵥ gprCrossCovVec k Z zStar) := by rfl

/-- Exact bridge connecting `gprPosteriorVar` for unit-amplitude ARD RBF kernels to
`ProbabilityTheory.simpleKrigingVar`: for `ardRbfKernel 1 θLen`, `gprPosteriorVar` coincides with
`simpleKrigingVar` at $\sigma^2 = 1$. -/
theorem ardRbfGprPosteriorVar_unit_eq_simpleKrigingVar {M q : ℕ}
    (θLen : Fin q → ℝ) (Z : Fin M → EuclideanSpace ℝ (Fin q))
    (σNoise : ℝ) (zStar : EuclideanSpace ℝ (Fin q)) :
    gprPosteriorVar (ardRbfKernel 1 θLen) Z σNoise zStar =
      ProbabilityTheory.simpleKrigingVar
        (gprCovarianceMatrix (ardRbfKernel 1 θLen) Z σNoise)
        (gprCrossCovVec (ardRbfKernel 1 θLen) Z zStar) 1 := by
  have hvec : (fun m ↦ ardRbfKernel 1 θLen zStar (Z m)) =
      gprCrossCovVec (ardRbfKernel 1 θLen) Z zStar := by
    ext m
    simp [gprCrossCovVec_apply, ardRbfKernel_symm]
  rw [gprPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def, ardRbfKernel_self, one_pow,
    one_mul, hvec]

/-- Nonnegativity of the GPR posterior predictive variance whenever the kernel is symmetric,
the regularized covariance matrix $\mathbf{\Sigma}_i$ is positive definite, and the
$(M + 1) \times (M + 1)$ joint kernel matrix is positive semidefinite. -/
theorem gprPosteriorVar_nonneg {M : ℕ} {α : Type*} {k : α → α → ℝ}
    (hk : ∀ x y, k x y = k y x) {Z : Fin M → α} {σNoise : ℝ}
    (hCov : (gprCovarianceMatrix k Z σNoise).PosDef) {zStar : α}
    (hJoint : (gprJointKernelMatrix k Z σNoise zStar).PosSemidef) :
    0 ≤ gprPosteriorVar k Z σNoise zStar := by
  have hvec : (fun m ↦ k zStar (Z m)) = gprCrossCovVec k Z zStar := by
    ext m
    simp [gprCrossCovVec_apply, hk]
  have hblock : (Matrix.fromBlocks (gprCovarianceMatrix k Z σNoise)
      (Matrix.of fun m (_ : Fin 1) ↦ gprCrossCovVec k Z zStar m)
      (Matrix.of fun (_ : Fin 1) l ↦ gprCrossCovVec k Z zStar l)
      (Matrix.of fun (_ _ : Fin 1) ↦ k zStar zStar)).PosSemidef := by
    have heq : Matrix.fromBlocks (gprCovarianceMatrix k Z σNoise)
        (Matrix.of fun m (_ : Fin 1) ↦ gprCrossCovVec k Z zStar m)
        (Matrix.of fun (_ : Fin 1) l ↦ gprCrossCovVec k Z zStar l)
        (Matrix.of fun (_ _ : Fin 1) ↦ k zStar zStar) =
        gprJointKernelMatrix k Z σNoise zStar := by
      ext i j
      cases i <;> cases j <;> simp [gprJointKernelMatrix_def, gprCrossCovVec_apply, hk]
    exact heq.symm ▸ hJoint
  rw [gprPosteriorVar_def, hvec]
  exact ProbabilityTheory.schurComplement_nonneg_of_fromBlocks_posSemidef hCov hblock

/-- Unconditional nonnegativity of the ARD RBF GPR posterior predictive variance whenever
`σNoise ≠ 0`. -/
theorem ardRbfGprPosteriorVar_nonneg {M q : ℕ}
    (θ₀ : ℝ) (θLen : Fin q → ℝ) (Z : Fin M → EuclideanSpace ℝ (Fin q))
    {σNoise : ℝ} (hσ : σNoise ≠ 0) (zStar : EuclideanSpace ℝ (Fin q)) :
    0 ≤ gprPosteriorVar (ardRbfKernel θ₀ θLen) Z σNoise zStar :=
  gprPosteriorVar_nonneg (ardRbfKernel_symm θ₀ θLen)
    (posDef_ardRbfGprCovarianceMatrix θ₀ θLen Z hσ)
    (posSemidef_ardRbfJointKernelMatrix θ₀ θLen Z σNoise zStar)

/-- Information-reduction upper bound: when the kernel is symmetric and the covariance matrix
$\mathbf{\Sigma}_i$ is positive semidefinite, conditioning never increases variance beyond the
prior variance $k(\mathbf{z}_*, \mathbf{z}_*)$ (`gprPosteriorVar ≤ k zStar zStar`). -/
theorem gprPosteriorVar_le_diag {M : ℕ} {α : Type*} {k : α → α → ℝ}
    (hk : ∀ x y, k x y = k y x) {Z : Fin M → α} {σNoise : ℝ}
    (hCov : (gprCovarianceMatrix k Z σNoise).PosSemidef) (zStar : α) :
    gprPosteriorVar k Z σNoise zStar ≤ k zStar zStar := by
  have hvec : (fun m ↦ k zStar (Z m)) = gprCrossCovVec k Z zStar := by
    ext m
    simp [gprCrossCovVec_apply, hk]
  rw [gprPosteriorVar_def, hvec]
  have hnn : 0 ≤ gprCrossCovVec k Z zStar ⬝ᵥ
      ((gprCovarianceMatrix k Z σNoise)⁻¹ *ᵥ gprCrossCovVec k Z zStar) := by
    simpa using hCov.inv.dotProduct_mulVec_nonneg (gprCrossCovVec k Z zStar)
  linarith

/-- For `ardRbfKernel` with any `σNoise : ℝ`, the posterior predictive variance is bounded above
by the prior variance $\theta_0^2$. -/
theorem ardRbfGprPosteriorVar_le_sq {M q : ℕ}
    (θ₀ : ℝ) (θLen : Fin q → ℝ) (Z : Fin M → EuclideanSpace ℝ (Fin q))
    (σNoise : ℝ) (zStar : EuclideanSpace ℝ (Fin q)) :
    gprPosteriorVar (ardRbfKernel θ₀ θLen) Z σNoise zStar ≤ θ₀ ^ 2 := by
  have hCov : (gprCovarianceMatrix (ardRbfKernel θ₀ θLen) Z σNoise).PosSemidef := by
    rw [gprCovarianceMatrix_def, Matrix.smul_one_eq_diagonal]
    exact (posSemidef_ardRbfKernelMatrix θ₀ θLen Z).add
      (Matrix.PosSemidef.diagonal fun _ ↦ sq_nonneg σNoise)
  simpa [ardRbfKernel_self] using
    gprPosteriorVar_le_diag (ardRbfKernel_symm θ₀ θLen) hCov zStar

/-- Exact noiseless training-site interpolation for the GPR predictive mean: when $\sigma_i = 0$,
$k$ is symmetric, and $\det \mathbf{K}_i(\mathbf{Z}, \mathbf{Z}) \ne 0$, evaluating at any training
input `Z m` recovers the target observation `Y m`. -/
theorem gprPosteriorMean_train_eq {M : ℕ} {α : Type*} {k : α → α → ℝ}
    (hk : ∀ x y, k x y = k y x) {Z : Fin M → α}
    (hdet : (gprKernelMatrix k Z).det ≠ 0) (Y : Fin M → ℝ) (m : Fin M) :
    gprPosteriorMean k Z 0 Y (Z m) = Y m := by
  rw [gprPosteriorMean_eq_simpleKrigingMean hk, gprCovarianceMatrix_zero_noise]
  have hcol : gprCrossCovVec k Z (Z m) = fun j ↦ gprKernelMatrix k Z j m := by
    ext j
    simp [gprCrossCovVec_apply, gprKernelMatrix_apply]
  rw [hcol]
  exact ProbabilityTheory.simpleKrigingMean_col_eq hdet Y 0 m

/-- Exact noiseless training-site variance vanishing: when $\sigma_i = 0$ and
$\det \mathbf{K}_i(\mathbf{Z}, \mathbf{Z}) \ne 0$, the posterior predictive variance at every
training input `Z m` equals `0`. -/
theorem gprPosteriorVar_train_eq_zero {M : ℕ} {α : Type*} {k : α → α → ℝ}
    {Z : Fin M → α} (hdet : (gprKernelMatrix k Z).det ≠ 0) (m : Fin M) :
    gprPosteriorVar k Z 0 (Z m) = 0 := by
  have hcol : gprCrossCovVec k Z (Z m) = gprKernelMatrix k Z *ᵥ Pi.single m 1 := by
    ext j
    simp [gprCrossCovVec_apply, gprKernelMatrix_apply, Matrix.mulVec_single]
  have hinv : (gprKernelMatrix k Z)⁻¹ *ᵥ gprCrossCovVec k Z (Z m) = Pi.single m 1 := by
    rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]
  rw [gprPosteriorVar_def, gprCovarianceMatrix_zero_noise, hinv, dotProduct_single, mul_one,
    sub_self]

/-- Negative log marginal likelihood (NLML) objective
$-\log P(\mathbf{Y}_i \mid \mathbf{Z}, \boldsymbol{\theta}_i) =
\frac{1}{2} \mathbf{Y}_i^\top \mathbf{\Sigma}_i^{-1} \mathbf{Y}_i +
\frac{1}{2} \log \det \mathbf{\Sigma}_i + \frac{M}{2} \log(2\pi)$ for hyperparameter estimation. -/
noncomputable def gprNegLogMarginalLikelihood {M : ℕ} {α : Type*}
    (k : α → α → ℝ) (Z : Fin M → α) (σNoise : ℝ) (Y : Fin M → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Y ⬝ᵥ ((gprCovarianceMatrix k Z σNoise)⁻¹ *ᵥ Y)) +
    (1 / 2 : ℝ) * Real.log (gprCovarianceMatrix k Z σNoise).det +
    ((M : ℝ) / 2) * Real.log (2 * Real.pi)

/-- Definitional expansion of `gprNegLogMarginalLikelihood`. -/
theorem gprNegLogMarginalLikelihood_def {M : ℕ} {α : Type*}
    (k : α → α → ℝ) (Z : Fin M → α) (σNoise : ℝ) (Y : Fin M → ℝ) :
    gprNegLogMarginalLikelihood k Z σNoise Y =
      (1 / 2 : ℝ) * (Y ⬝ᵥ ((gprCovarianceMatrix k Z σNoise)⁻¹ *ᵥ Y)) +
        (1 / 2 : ℝ) * Real.log (gprCovarianceMatrix k Z σNoise).det +
        ((M : ℝ) / 2) * Real.log (2 * Real.pi) := by rfl

/-- Exact bridge connecting `gprNegLogMarginalLikelihood` to the scaled Gaussian profile
log-likelihood `ProbabilityTheory.gaussianProfileLogLik` at unit scale $\sigma^2 = 1$:
$2 \cdot \mathrm{NLML} = -\mathcal{L}_M(\mathbf{\Sigma}_i,
\mathbf{Y}_i^\top \mathbf{\Sigma}_i^{-1} \mathbf{Y}_i, 1) + M \log(2\pi)$. -/
theorem two_mul_gprNegLogMarginalLikelihood_eq {M : ℕ} {α : Type*}
    (k : α → α → ℝ) (Z : Fin M → α) (σNoise : ℝ) (Y : Fin M → ℝ) :
    2 * gprNegLogMarginalLikelihood k Z σNoise Y =
      -ProbabilityTheory.gaussianProfileLogLik (gprCovarianceMatrix k Z σNoise)
          (Y ⬝ᵥ ((gprCovarianceMatrix k Z σNoise)⁻¹ *ᵥ Y)) 1 +
        (M : ℝ) * Real.log (2 * Real.pi) := by
  rw [gprNegLogMarginalLikelihood_def, ProbabilityTheory.gaussianProfileLogLik_def,
    Real.log_one, mul_zero, div_one]
  ring

/-- Multi-output discrete-time GPR latent surrogate map
$\mathbf{y}(t + T_p) = [g_1(\mathbf{z}(t)), \ldots, g_d(\mathbf{z}(t))]^\top$ evaluating the $d$
component posterior predictive means at $\mathbf{z}(t) = [\mathbf{y}(t), Re, \alpha]^\top$. -/
noncomputable def gprDiscreteMap {M d : ℕ}
    (k : Fin d → EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin (d + 2)))
    (σNoise : Fin d → ℝ)
    (Y : Fin d → Fin M → ℝ)
    (reynolds rotationRate : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    gprPosteriorMean (k i) Z (σNoise i) (Y i) (romGprInput y reynolds rotationRate)

/-- Definitional expansion of `gprDiscreteMap`. -/
theorem gprDiscreteMap_def {M d : ℕ}
    (k : Fin d → EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin (d + 2)))
    (σNoise : Fin d → ℝ)
    (Y : Fin d → Fin M → ℝ)
    (reynolds rotationRate : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    gprDiscreteMap k Z σNoise Y reynolds rotationRate y =
      WithLp.toLp 2 fun i ↦
        gprPosteriorMean (k i) Z (σNoise i) (Y i) (romGprInput y reynolds rotationRate) := by rfl

@[simp, grind =]
theorem gprDiscreteMap_apply {M d : ℕ}
    (k : Fin d → EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin (d + 2)))
    (σNoise : Fin d → ℝ)
    (Y : Fin d → Fin M → ℝ)
    (reynolds rotationRate : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gprDiscreteMap k Z σNoise Y reynolds rotationRate y i =
      gprPosteriorMean (k i) Z (σNoise i) (Y i) (romGprInput y reynolds rotationRate) := by rfl

/-- Full one-step Embed–Learn–Lift ROM prediction operator
$\hat{\mathbf{x}}(t + T_p) = \Gamma_M(\mathrm{gprDiscreteMap}(\Phi_M(\mathbf{x}(t))))$
combining encoder $\Phi_M$, multi-output GPR latent map, and pre-image lifting map $\Gamma_M$. -/
noncomputable def romOneStepPredict {M N d : ℕ}
    (ΦM : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (ΓM : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (k : Fin d → EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin (d + 2)))
    (σNoise : Fin d → ℝ)
    (Y : Fin d → Fin M → ℝ)
    (reynolds rotationRate : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ΓM (gprDiscreteMap k Z σNoise Y reynolds rotationRate (ΦM x))

/-- Definitional expansion of `romOneStepPredict`. -/
theorem romOneStepPredict_def {M N d : ℕ}
    (ΦM : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (ΓM : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (k : Fin d → EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin (d + 2)))
    (σNoise : Fin d → ℝ)
    (Y : Fin d → Fin M → ℝ)
    (reynolds rotationRate : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    romOneStepPredict ΦM ΓM k Z σNoise Y reynolds rotationRate x =
      ΓM (gprDiscreteMap k Z σNoise Y reynolds rotationRate (ΦM x)) := by rfl

end GaussianProcessSurrogate

/-! ### 5. Non-Degenerate Benchmark Witness -/

section BenchmarkWitness

private noncomputable def benchSnapshots : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![2, 0]
  | 1 => WithLp.toLp 2 ![0, 0]

private noncomputable def benchQuery : EuclideanSpace ℝ (Fin 3) :=
  romGprInput (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 45 (11 / 2)

private noncomputable def benchTrainZ : Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0 => romGprInput (WithLp.toLp 2 ![0] : EuclideanSpace ℝ (Fin 1)) 40 (9 / 2)
  | 1 => romGprInput (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) 70 (13 / 2)

/-- Concrete non-degenerate benchmark witness simultaneously verifying:
1. Nontrivial mean-centered POD snapshot decomposition on `Fin 2 → EuclideanSpace ℝ (Fin 2)` with
   nonzero empirical mean, zero-sum fluctuations, sorted Sirovich eigensystem, and Eckart–Young
   best-$1$-dimensional affine reconstruction optimality over all unit modes;
2. Strict positive definiteness of the ARD RBF GPR covariance matrix on $\mathbb{R}^{1+2}$ with
   bounded nonnegative posterior predictive variance $0 \le \sigma_{i,*}^2 \le \theta_0^2$;
3. Exact $50\%$ relative reconstruction error (`percentReconError x xHat = 50`) on a nonzero
   2D velocity snapshot. -/
theorem surrogateComparison_benchmark_witness :
    ∃ (X : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (σ : Fin 2 → ℝ) (a : Fin 2 → Fin 2 → ℝ)
      (Z : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (zStar : EuclideanSpace ℝ (Fin 3))
      (xRef xApprox : EuclideanSpace ℝ (Fin 2)),
      snapshotMean X ≠ 0 ∧
      ∑ m : Fin 2, snapshotFluctuation X m = 0 ∧
      ReducedOrder.IsCorrelationEigenSystem (snapshotFluctuation X) σ a ∧
      (∀ (ψ : Fin 1 → EuclideanSpace ℝ (Fin 2)), Orthonormal ℝ ψ →
        ∀ Y : Fin 2 → EuclideanSpace ℝ (Fin 1),
          ∑ m : Fin 2,
            ‖X m - podLift (snapshotMean X)
              (ReducedOrder.snapshotPodBasis (snapshotFluctuation X) σ a 1 (by decide))
              (podRestrict (snapshotMean X)
                (ReducedOrder.snapshotPodBasis (snapshotFluctuation X) σ a 1 (by decide))
                (X m))‖ ^ 2 ≤
            ∑ m : Fin 2, ‖X m - podLift (snapshotMean X) ψ (Y m)‖ ^ 2) ∧
      (gprCovarianceMatrix (ardRbfKernel 2 ![1, 10, 1]) Z (1 / 10)).PosDef ∧
      0 ≤ gprPosteriorVar (ardRbfKernel 2 ![1, 10, 1]) Z (1 / 10) zStar ∧
      gprPosteriorVar (ardRbfKernel 2 ![1, 10, 1]) Z (1 / 10) zStar ≤ 4 ∧
      xRef ≠ 0 ∧
      percentReconError xRef xApprox = 50 := by
  obtain ⟨σ, a, heig, _⟩ := exists_fluctuationCorrelationEigenSystem benchSnapshots
  have hmean_ne : snapshotMean benchSnapshots ≠ 0 := by
    intro h0
    have hval : (snapshotMean benchSnapshots).ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h0) 0
    simp [snapshotMean_def, benchSnapshots, Fin.sum_univ_two] at hval
  let xRef : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let xApprox : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hxRef_ne : xRef ≠ 0 := by
    intro h0
    have hval : xRef.ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h0) 0
    norm_num [xRef] at hval
  have hnormRef : ‖xRef‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [xRef]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnormDiff : ‖xRef - xApprox‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [xRef, xApprox]
  have herr : percentReconError xRef xApprox = 50 := by
    rw [percentReconError_def, hnormDiff, hnormRef]
    norm_num
  have hσNoise : (1 / 10 : ℝ) ≠ 0 := by norm_num
  have hvar_le : gprPosteriorVar (ardRbfKernel 2 ![1, 10, 1]) benchTrainZ (1 / 10) benchQuery ≤ 4 :=
    (ardRbfGprPosteriorVar_le_sq 2 ![1, 10, 1] benchTrainZ (1 / 10) benchQuery).trans_eq
      (by norm_num)
  refine ⟨benchSnapshots, σ, a, benchTrainZ, benchQuery, xRef, xApprox,
    hmean_ne, sum_snapshotFluctuation benchSnapshots, heig,
    fun ψ hψ Y ↦ sum_norm_sub_podLift_snapshotPodBasis_sq_le benchSnapshots heig (by decide) hψ Y,
    posDef_ardRbfGprCovarianceMatrix 2 ![1, 10, 1] benchTrainZ hσNoise,
    ardRbfGprPosteriorVar_nonneg 2 ![1, 10, 1] benchTrainZ hσNoise benchQuery,
    hvar_le, hxRef_ne, herr⟩

end BenchmarkWitness

end Papers.arxiv_2609_24332
