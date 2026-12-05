module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Juan Zhang, "Data-driven
   accelerated multigrid method for Riesz space fractional diffusion equations",
   arXiv:2610.27017v1, https://arxiv.org/abs/2610.27017. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (CC BY 4.0 §5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Gaussian Process Prior Covariance Kernels and Schur-Complement Posteriors

Formalizes, under standard Lean axioms, the deterministic kernel, Gram-matrix, Schur-complement,
and kernel ridge-regression foundations of the Gaussian process regression (GPR) relaxation
parameter predictor for two-dimensional Riesz space fractional diffusion solvers
(`Fde_arxiv.tex`, `arXiv:2610.27017v1`, Section 4).

1. **Gaussian covariance kernel and prior/noisy observation matrices**:
   `gprKernel`, strict positive definiteness via
   `RadialBasis.isStrictlyPosDefKernel_gaussianKernel`, Gram matrices `gprCovMatrix`, noisy
   observation covariance `gprNoisyCov`, and joint block prior covariance `gprJointCov`, with
   symmetry, positive semidefiniteness, quadratic-form lower bounds, and strict positive
   definiteness under node injectivity or positive observation noise.
2. **Posterior predictive mean, Schur-complement covariance, and ridge-regression optimality**:
   `gprPosteriorMean`, `gprPosteriorMeanScalar`, `gprPosteriorCov`, and `gprPosteriorVarScalar`,
   the block LDU Schur-complement factorization `gprJointCov_eq_schurComplement` and determinant
   identity `det_gprJointCov`, symmetry and positive semidefiniteness of the Schur complement,
   nonnegativity and strict uncertainty reduction relative to the prior variance
   $\delta_{\mathcal{F}}^2$, and global quadratic variational optimality of the posterior weights.

## Main declarations

* `Papers.arxiv_2610_27017.gprKernel`,
  `Papers.arxiv_2610_27017.gprKernel_eq_mul_gaussianKernel`,
  `Papers.arxiv_2610_27017.isStrictlyPosDefKernel_gprKernel`
* `Papers.arxiv_2610_27017.gprCovMatrix`, `Papers.arxiv_2610_27017.gprNoisyCov`,
  `Papers.arxiv_2610_27017.posDef_gprNoisyCov`, `Papers.arxiv_2610_27017.gprJointCov`,
  `Papers.arxiv_2610_27017.posSemidef_gprJointCov`,
  `Papers.arxiv_2610_27017.posDef_gprJointCov_of_injective`,
  `Papers.arxiv_2610_27017.posDef_gprJointCov_of_injective_right`
* `Papers.arxiv_2610_27017.gprPosteriorMean`,
  `Papers.arxiv_2610_27017.gprPosteriorMeanScalar`,
  `Papers.arxiv_2610_27017.gprPosteriorCov`,
  `Papers.arxiv_2610_27017.gprJointCov_eq_schurComplement`,
  `Papers.arxiv_2610_27017.det_gprJointCov`,
  `Papers.arxiv_2610_27017.posSemidef_gprPosteriorCov`
* `Papers.arxiv_2610_27017.gprPosteriorVarScalar`,
  `Papers.arxiv_2610_27017.gprPosteriorVarScalar_nonneg`,
  `Papers.arxiv_2610_27017.gprPosteriorVarScalar_le_prior`,
  `Papers.arxiv_2610_27017.gprPosteriorVarScalar_lt_prior`,
  `Papers.arxiv_2610_27017.gprPosteriorMeanScalar_optimality`,
  `Papers.arxiv_2610_27017.gprPosteriorMeanScalar_strict_optimality`

## Source correspondence

`Fde_arxiv.tex` (`arXiv:2610.27017v1`, Section 4 `\label{GPR}`):
* Squared-exponential kernel $\kappa(N_i, N_j)$ and prior/noisy Gram matrices (unnumbered displays
  and equations (4.2)–(4.3)): `gprKernel`, `gprKernel_eq_mul_gaussianKernel`,
  `isStrictlyPosDefKernel_gprKernel`, `gprCovMatrix`, `gprNoisyCov`, `posDef_gprNoisyCov`,
  `gprJointCov`, `posSemidef_gprJointCov`, `posDef_gprJointCov_of_injective`,
  `posDef_gprJointCov_of_injective_right`.
* Posterior predictive mean and Schur-complement covariance formulas (equations (4.4)–(4.5)):
  `gprPosteriorMean`, `gprPosteriorMeanScalar`, `gprPosteriorCov`,
  `gprJointCov_eq_schurComplement`, `det_gprJointCov`, `posSemidef_gprPosteriorCov`,
  `gprPosteriorVarScalar`, `gprPosteriorVarScalar_nonneg`, `gprPosteriorVarScalar_le_prior`,
  `gprPosteriorVarScalar_lt_prior`, `gprPosteriorMeanScalar_optimality`,
  `gprPosteriorMeanScalar_strict_optimality`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2610_27017

/-! ### 1. Gaussian Covariance Kernel and Gram / Prior / Noisy Observation Matrices -/

/-- Squared-exponential Gaussian covariance kernel
$\kappa(x, y) = \delta_{\mathcal{F}}^2 \exp\bigl(-(x - y)^2 / (2 \delta_{\mathcal{L}}^2)\bigr)$
used in Gaussian process regression. -/
noncomputable def gprKernel (δF δL : ℝ) : ℝ → ℝ → ℝ :=
  fun x y ↦ δF ^ 2 * Real.exp (-((x - y) ^ 2) / (2 * δL ^ 2))

/-- Definitional formula for `gprKernel`. -/
theorem gprKernel_def (δF δL : ℝ) :
    gprKernel δF δL = fun x y ↦ δF ^ 2 * Real.exp (-((x - y) ^ 2) / (2 * δL ^ 2)) := by rfl

/-- Pointwise evaluation formula for `gprKernel`. -/
@[simp, grind =]
theorem gprKernel_apply (δF δL x y : ℝ) :
    gprKernel δF δL x y = δF ^ 2 * Real.exp (-((x - y) ^ 2) / (2 * δL ^ 2)) := by rfl

/-- Symmetry of `gprKernel`: $\kappa(x, y) = \kappa(y, x)$. -/
theorem gprKernel_symm (δF δL x y : ℝ) : gprKernel δF δL x y = gprKernel δF δL y x := by
  simp only [gprKernel_apply]
  rw [sub_sq_comm]

/-- Diagonal value of `gprKernel`: $\kappa(x, x) = \delta_{\mathcal{F}}^2$. -/
theorem gprKernel_self (δF δL x : ℝ) : gprKernel δF δL x x = δF ^ 2 := by
  simp

/-- Nonnegativity of `gprKernel`: $0 \le \kappa(x, y)$. -/
theorem gprKernel_nonneg (δF δL x y : ℝ) : 0 ≤ gprKernel δF δL x y := by
  rw [gprKernel_apply]
  positivity

/-- Strict positivity of `gprKernel` whenever $\delta_{\mathcal{F}} \ne 0$. -/
theorem gprKernel_pos {δF : ℝ} (hδF : δF ≠ 0) (δL x y : ℝ) : 0 < gprKernel δF δL x y := by
  rw [gprKernel_apply]
  exact mul_pos (sq_pos_of_ne_zero hδF) (Real.exp_pos _)

/-- Prior variance upper bound $\kappa(x, y) \le \delta_{\mathcal{F}}^2$. -/
theorem gprKernel_le (δF δL x y : ℝ) : gprKernel δF δL x y ≤ δF ^ 2 := by
  rw [gprKernel_apply]
  have hexp : Real.exp (-((x - y) ^ 2) / (2 * δL ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
    positivity
  calc
    δF ^ 2 * Real.exp (-((x - y) ^ 2) / (2 * δL ^ 2)) ≤ δF ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hexp (sq_nonneg δF)
    _ = δF ^ 2 := mul_one _

/-- Representation of `gprKernel` as a scalar multiple of `RadialBasis.gaussianKernel` on
$\mathbb{R}$. -/
theorem gprKernel_eq_mul_gaussianKernel (δF δL x y : ℝ) :
    gprKernel δF δL x y =
      δF ^ 2 * RadialBasis.gaussianKernel (1 / (2 * δL ^ 2)) x y := by
  rw [gprKernel_apply, RadialBasis.gaussianKernel_def, Real.norm_eq_abs, sq_abs]
  congr 2
  ring

/-- **Strict positive definiteness of `gprKernel`**: for nonzero amplitude
$\delta_{\mathcal{F}} \ne 0$ and nonzero length scale $\delta_{\mathcal{L}} \ne 0$,
`gprKernel δF δL` is a strictly positive-definite scalar kernel on $\mathbb{R}$. -/
theorem isStrictlyPosDefKernel_gprKernel {δF δL : ℝ} (hδF : δF ≠ 0) (hδL : δL ≠ 0) :
    Matrix.IsStrictlyPosDefKernel (gprKernel δF δL) := by
  have ht : 0 < 1 / (2 * δL ^ 2) := by positivity
  have hgauss := (Matrix.isStrictlyPosDefKernel_iff.mp
    (RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := ℝ) ht)).2
  rw [Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨gprKernel_symm δF δL, fun N x hx c hc ↦ ?_⟩
  have hpos := hgauss N x hx c hc
  have hsum :
      (∑ j, ∑ k, c j * c k * gprKernel δF δL (x j) (x k)) =
        δF ^ 2 * ∑ j, ∑ k,
          c j * c k * RadialBasis.gaussianKernel (1 / (2 * δL ^ 2)) (x j) (x k) := by
    simp_rw [gprKernel_eq_mul_gaussianKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  exact mul_pos (sq_pos_of_ne_zero hδF) hpos

private lemma posSemidef_gprKernel (δF δL : ℝ) :
    Matrix.PosSemidef (gprKernel δF δL) := by
  have hpsd := Matrix.posSemidef_rexp_neg_mul_sq_norm (V := ℝ) (c := 1 / (2 * δL ^ 2))
    (by positivity)
  have hsmul : Matrix.PosSemidef
      (fun x y : ℝ ↦ δF ^ 2 * Real.exp (-(1 / (2 * δL ^ 2) * ‖x - y‖ ^ 2))) :=
    hpsd.smul (sq_nonneg δF)
  have heq : gprKernel δF δL =
      fun x y : ℝ ↦ δF ^ 2 * Real.exp (-(1 / (2 * δL ^ 2) * ‖x - y‖ ^ 2)) := by
    ext x y
    rw [gprKernel_apply, Real.norm_eq_abs, sq_abs]
    congr 2
    ring
  rwa [heq]

/-- Cross-covariance matrix $K(\boldsymbol{X}, \boldsymbol{Y}) = (\kappa(x_i, y_j))$ between
node families `x : Fin m → ℝ` and `y : Fin n → ℝ`. -/
noncomputable def gprCovMatrix {m n : ℕ} (δF δL : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ gprKernel δF δL (x i) (y j)

/-- Definitional formula for `gprCovMatrix`. -/
theorem gprCovMatrix_def {m n : ℕ} (δF δL : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    gprCovMatrix δF δL x y = Matrix.of fun i j ↦ gprKernel δF δL (x i) (y j) := by rfl

/-- Entrywise evaluation formula for `gprCovMatrix`. -/
@[simp, grind =]
theorem gprCovMatrix_apply {m n : ℕ} (δF δL : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    gprCovMatrix δF δL x y i j = gprKernel δF δL (x i) (y j) := by rfl

/-- Transpose identity $K(\boldsymbol{X}, \boldsymbol{Y})^T = K(\boldsymbol{Y}, \boldsymbol{X})$.
-/
@[simp]
theorem gprCovMatrix_transpose {m n : ℕ} (δF δL : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    (gprCovMatrix δF δL x y)ᵀ = gprCovMatrix δF δL y x := by
  ext i j
  rw [Matrix.transpose_apply, gprCovMatrix_apply, gprCovMatrix_apply, gprKernel_symm]

/-- Symmetry of the square prior Gram matrix $K(\boldsymbol{N}, \boldsymbol{N})$. -/
theorem isSymm_gprCovMatrix {d : ℕ} (δF δL : ℝ) (N : Fin d → ℝ) :
    (gprCovMatrix δF δL N N).IsSymm :=
  gprCovMatrix_transpose δF δL N N

/-- Unconditional positive semidefiniteness of $K(\boldsymbol{N}, \boldsymbol{N})$. -/
theorem posSemidef_gprCovMatrix {d : ℕ} (δF δL : ℝ) (N : Fin d → ℝ) :
    (gprCovMatrix δF δL N N).PosSemidef :=
  (posSemidef_gprKernel δF δL).submatrix N

/-- Strict positive definiteness of $K(\boldsymbol{N}, \boldsymbol{N})$ when
$\delta_{\mathcal{F}} \ne 0$, $\delta_{\mathcal{L}} \ne 0$, and the training points `N` are
pairwise distinct. -/
theorem posDef_gprCovMatrix_of_injective {d : ℕ} {δF δL : ℝ} (hδF : δF ≠ 0) (hδL : δL ≠ 0)
    {N : Fin d → ℝ} (hN : Function.Injective N) :
    (gprCovMatrix δF δL N N).PosDef :=
  (isStrictlyPosDefKernel_gprKernel hδF hδL).posDef_of_injective hN

/-- Noisy training covariance matrix $K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d$. -/
noncomputable def gprNoisyCov {d : ℕ} (δF δL δ : ℝ) (N : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  gprCovMatrix δF δL N N + (δ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional formula for `gprNoisyCov`. -/
theorem gprNoisyCov_def {d : ℕ} (δF δL δ : ℝ) (N : Fin d → ℝ) :
    gprNoisyCov δF δL δ N =
      gprCovMatrix δF δL N N + (δ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- Entrywise evaluation formula for `gprNoisyCov`. -/
@[simp, grind =]
theorem gprNoisyCov_apply {d : ℕ} (δF δL δ : ℝ) (N : Fin d → ℝ) (i j : Fin d) :
    gprNoisyCov δF δL δ N i j =
      gprKernel δF δL (N i) (N j) + if i = j then δ ^ 2 else 0 := by
  simp [gprNoisyCov_def, Matrix.one_apply]

/-- Symmetry of the noisy training covariance matrix
$K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d$. -/
theorem isSymm_gprNoisyCov {d : ℕ} (δF δL δ : ℝ) (N : Fin d → ℝ) :
    (gprNoisyCov δF δL δ N).IsSymm := by
  rw [gprNoisyCov_def]
  exact (isSymm_gprCovMatrix δF δL N).add (Matrix.isSymm_one.smul _)

/-- Unconditional positive semidefiniteness of `gprNoisyCov`. -/
theorem posSemidef_gprNoisyCov {d : ℕ} (δF δL δ : ℝ) (N : Fin d → ℝ) :
    (gprNoisyCov δF δL δ N).PosSemidef :=
  (posSemidef_gprCovMatrix δF δL N).add (Matrix.PosSemidef.one.smul (sq_nonneg δ))

/-- Quadratic-form lower bound
$\delta^2 \langle v, v \rangle \le
  \langle v, (K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d) v \rangle$
for every vector $v \in \mathbb{R}^d$. -/
theorem dotProduct_mulVec_gprNoisyCov_ge {d : ℕ} (δF δL δ : ℝ) (N : Fin d → ℝ)
    (v : Fin d → ℝ) :
    δ ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (gprNoisyCov δF δL δ N *ᵥ v) := by
  have hpsd : 0 ≤ v ⬝ᵥ (gprCovMatrix δF δL N N *ᵥ v) := by
    simpa using (posSemidef_gprCovMatrix δF δL N).dotProduct_mulVec_nonneg v
  rw [gprNoisyCov_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith

/-- Strict positive definiteness of $K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d$ for any
training points `N` whenever the observation noise standard deviation $\delta \ne 0$. -/
theorem posDef_gprNoisyCov {d : ℕ} (δF δL : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (N : Fin d → ℝ) :
    (gprNoisyCov δF δL δ N).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_gprCovMatrix δF δL N)
    (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hδ))

/-- Invertibility of $K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d$ whenever $\delta \ne 0$.
-/
theorem isUnit_gprNoisyCov {d : ℕ} (δF δL : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (N : Fin d → ℝ) :
    IsUnit (gprNoisyCov δF δL δ N) :=
  (posDef_gprNoisyCov δF δL hδ N).isUnit

/-- Joint prior block covariance matrix
$\begin{bmatrix}
  K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d & K(\boldsymbol{N}, \boldsymbol{N}_*) \\
  K(\boldsymbol{N}_*, \boldsymbol{N}) & K(\boldsymbol{N}_*, \boldsymbol{N}_*)
\end{bmatrix}$
of observed outputs and latent test values. -/
noncomputable def gprJointCov {d m : ℕ} (δF δL δ : ℝ) (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (gprNoisyCov δF δL δ N) (gprCovMatrix δF δL N N_star)
    (gprCovMatrix δF δL N_star N) (gprCovMatrix δF δL N_star N_star)

/-- Definitional block representation of `gprJointCov`. -/
theorem gprJointCov_def {d m : ℕ} (δF δL δ : ℝ) (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    gprJointCov δF δL δ N N_star =
      Matrix.fromBlocks (gprNoisyCov δF δL δ N) (gprCovMatrix δF δL N N_star)
        (gprCovMatrix δF δL N_star N) (gprCovMatrix δF δL N_star N_star) := by rfl

/-- Entrywise evaluation formula for `gprJointCov`. -/
@[simp, grind =]
theorem gprJointCov_apply {d m : ℕ} (δF δL δ : ℝ) (N : Fin d → ℝ) (N_star : Fin m → ℝ)
    (i j : Fin d ⊕ Fin m) :
    gprJointCov δF δL δ N N_star i j =
      gprKernel δF δL (Sum.elim N N_star i) (Sum.elim N N_star j) +
        if i = j then Sum.elim (fun _ : Fin d ↦ δ ^ 2) (fun _ : Fin m ↦ 0) i else 0 := by
  cases i <;> cases j <;> simp [gprJointCov_def]

/-- Decomposition of `gprJointCov` into the joint kernel Gram matrix on `Sum.elim N N_star` plus
a nonnegative diagonal observation-noise matrix. -/
theorem gprJointCov_eq_covMatrix_add_diagonal {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    gprJointCov δF δL δ N N_star =
      (Matrix.of fun i j : Fin d ⊕ Fin m ↦
        gprKernel δF δL (Sum.elim N N_star i) (Sum.elim N N_star j)) +
      Matrix.diagonal (Sum.elim (fun _ : Fin d ↦ δ ^ 2) (fun _ : Fin m ↦ 0)) := by
  ext i j
  simp [Matrix.diagonal_apply]

/-- Symmetry of the joint prior covariance matrix `gprJointCov`. -/
theorem isSymm_gprJointCov {d m : ℕ} (δF δL δ : ℝ) (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    (gprJointCov δF δL δ N N_star).IsSymm := by
  rw [gprJointCov_def]
  exact Matrix.IsSymm.fromBlocks (isSymm_gprNoisyCov δF δL δ N)
    (gprCovMatrix_transpose δF δL N N_star) (isSymm_gprCovMatrix δF δL N_star)

/-- Unconditional positive semidefiniteness of `gprJointCov`. -/
theorem posSemidef_gprJointCov {d m : ℕ} (δF δL δ : ℝ) (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    (gprJointCov δF δL δ N N_star).PosSemidef := by
  rw [gprJointCov_eq_covMatrix_add_diagonal]
  refine ((posSemidef_gprKernel δF δL).submatrix (Sum.elim N N_star)).add
    (Matrix.PosSemidef.diagonal fun i ↦ ?_)
  cases i <;> simp [sq_nonneg]

/-- Strict positive definiteness of `gprJointCov` when $\delta_{\mathcal{F}} \ne 0$,
$\delta_{\mathcal{L}} \ne 0$, and the combined node family `Sum.elim N N_star` is injective. -/
theorem posDef_gprJointCov_of_injective {d m : ℕ} {δF δL : ℝ} (hδF : δF ≠ 0) (hδL : δL ≠ 0)
    (δ : ℝ) {N : Fin d → ℝ} {N_star : Fin m → ℝ}
    (h_inj : Function.Injective (Sum.elim N N_star)) :
    (gprJointCov δF δL δ N N_star).PosDef := by
  rw [gprJointCov_eq_covMatrix_add_diagonal]
  refine ((isStrictlyPosDefKernel_gprKernel hδF hδL).posDef_of_injective h_inj).add_posSemidef
    (Matrix.PosSemidef.diagonal fun i ↦ ?_)
  cases i <;> simp [sq_nonneg]

/-- Strict positive definiteness of `gprJointCov` when $\delta \ne 0$,
$\delta_{\mathcal{F}} \ne 0$, $\delta_{\mathcal{L}} \ne 0$, and the test node family `N_star` is
injective (even if training points coincide or overlap with test points). -/
theorem posDef_gprJointCov_of_injective_right {d m : ℕ} {δF δL δ : ℝ} (hδF : δF ≠ 0)
    (hδL : δL ≠ 0) (hδ : δ ≠ 0) (N : Fin d → ℝ) {N_star : Fin m → ℝ}
    (h_inj : Function.Injective N_star) :
    (gprJointCov δF δL δ N N_star).PosDef := by
  let G : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
    Matrix.of fun i j ↦ gprKernel δF δL (Sum.elim N N_star i) (Sum.elim N N_star j)
  let E : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
    Matrix.fromBlocks ((δ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 0
  have hblock : gprJointCov δF δL δ N N_star = G + E := by
    ext i j
    cases i <;> cases j <;> simp [G, E, Matrix.one_apply]
  have hHerm : (G + E).IsHermitian := by
    rw [← hblock]
    exact Matrix.isHermitian_iff_isSymm.mpr (isSymm_gprJointCov δF δL δ N N_star)
  rw [hblock]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hgram : 0 ≤ star v ⬝ᵥ (G *ᵥ v) :=
    ((posSemidef_gprKernel δF δL).submatrix (Sum.elim N N_star)).dotProduct_mulVec_nonneg v
  let v1 : Fin d → ℝ := fun i ↦ v (.inl i)
  let v2 : Fin m → ℝ := fun j ↦ v (.inr j)
  have hE_eq : star v ⬝ᵥ (E *ᵥ v) = δ ^ 2 * (v1 ⬝ᵥ v1) := by
    simp only [E, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_zero,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, ite_mul,
      Pi.star_apply, star_trivial, Finset.mul_sum, v1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [ite_eq_left rfl]
      ring
    · intro x _ hx
      exact ite_eq_right hx.symm
  rw [Matrix.add_mulVec, dotProduct_add, hE_eq]
  by_cases hv1 : v1 = 0
  · have hv2 : v2 ≠ 0 := by
      intro h0
      apply hv
      ext x
      cases x with
      | inl i => exact congrFun hv1 i
      | inr j => exact congrFun h0 j
    have htest : 0 < star v2 ⬝ᵥ (gprCovMatrix δF δL N_star N_star *ᵥ v2) :=
      (posDef_gprCovMatrix_of_injective hδF hδL h_inj).dotProduct_mulVec_pos hv2
    have hG_eq : star v ⬝ᵥ (G *ᵥ v) = star v2 ⬝ᵥ (gprCovMatrix δF δL N_star N_star *ᵥ v2) := by
      simp only [G, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, Pi.star_apply, star_trivial, gprCovMatrix_apply, v2]
      have hv1' : ∀ i : Fin d, v (.inl i) = 0 := congrFun hv1
      simp [hv1']
    rw [hG_eq, hv1, dotProduct_zero, mul_zero, add_zero]
    exact htest
  · have hpos1 : 0 < v1 ⬝ᵥ v1 := by
      simpa using (Matrix.PosDef.one (n := Fin d) (R := ℝ)).dotProduct_mulVec_pos hv1
    have hnoise : 0 < δ ^ 2 * (v1 ⬝ᵥ v1) := mul_pos (sq_pos_of_ne_zero hδ) hpos1
    linarith

/-! ### 2. Posterior Predictive Mean, Schur-Complement Covariance, and Optimality -/

/-- Posterior predictive mean vector
$\mathbb{E}[\mathcal{F}(\boldsymbol{N}_*) \mid \boldsymbol{\omega}] =
  K(\boldsymbol{N}_*, \boldsymbol{N})
  [K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d]^{-1} \boldsymbol{\omega}$
at test points `N_star : Fin m → ℝ`. -/
noncomputable def gprPosteriorMean {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (ω : Fin d → ℝ) : Fin m → ℝ :=
  gprCovMatrix δF δL N_star N *ᵥ ((gprNoisyCov δF δL δ N)⁻¹ *ᵥ ω)

/-- Definitional formula for `gprPosteriorMean`. -/
theorem gprPosteriorMean_def {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (ω : Fin d → ℝ) :
    gprPosteriorMean δF δL δ N N_star ω =
      gprCovMatrix δF δL N_star N *ᵥ ((gprNoisyCov δF δL δ N)⁻¹ *ᵥ ω) := by rfl

/-- Coordinatewise evaluation formula for `gprPosteriorMean`. -/
@[simp, grind =]
theorem gprPosteriorMean_apply {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (ω : Fin d → ℝ) (j : Fin m) :
    gprPosteriorMean δF δL δ N N_star ω j =
      dotProduct (fun i ↦ gprKernel δF δL (N_star j) (N i))
        ((gprNoisyCov δF δL δ N)⁻¹ *ᵥ ω) := by rfl

/-- Dual inner-product representation
$\mathbb{E}[\mathcal{F}(N_{*, j}) \mid \boldsymbol{\omega}] =
  \langle \boldsymbol{\omega},
    (K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d)^{-1} K(\boldsymbol{N}, N_{*, j}) \rangle$.
-/
theorem gprPosteriorMean_apply_eq_dotProduct_symm {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (ω : Fin d → ℝ) (j : Fin m) :
    gprPosteriorMean δF δL δ N N_star ω j =
      dotProduct ω
        ((gprNoisyCov δF δL δ N)⁻¹ *ᵥ fun i ↦ gprKernel δF δL (N i) (N_star j)) := by
  rw [gprPosteriorMean_apply,
    show (fun i ↦ gprKernel δF δL (N_star j) (N i)) =
        fun i ↦ gprKernel δF δL (N i) (N_star j) from
      funext fun i ↦ gprKernel_symm δF δL (N_star j) (N i),
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv,
    (isSymm_gprNoisyCov δF δL δ N).eq, dotProduct_comm]

/-- Scalar posterior predictive mean
$\widehat{\omega}_* = \mathbb{E}[\mathcal{F}(n_*) \mid \boldsymbol{\omega}]$ at a single test
point $n_* \in \mathbb{R}$. -/
noncomputable def gprPosteriorMeanScalar {d : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (n_star : ℝ) : (Fin d → ℝ) → ℝ :=
  fun ω ↦ gprPosteriorMean δF δL δ N (fun _ : Fin 1 ↦ n_star) ω 0

/-- Definitional formula for `gprPosteriorMeanScalar`. -/
theorem gprPosteriorMeanScalar_def {d : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (n_star : ℝ) :
    gprPosteriorMeanScalar δF δL δ N n_star =
      fun ω ↦ gprPosteriorMean δF δL δ N (fun _ : Fin 1 ↦ n_star) ω 0 := by rfl

/-- Evaluation formula for `gprPosteriorMeanScalar`. -/
@[simp, grind =]
theorem gprPosteriorMeanScalar_apply {d : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (n_star : ℝ) (ω : Fin d → ℝ) :
    gprPosteriorMeanScalar δF δL δ N n_star ω =
      dotProduct (fun i ↦ gprKernel δF δL n_star (N i))
        ((gprNoisyCov δF δL δ N)⁻¹ *ᵥ ω) := by rfl

/-- Kernel-expansion representation
$\widehat{\omega}_* = \sum_{i=0}^{d-1} \alpha_{*, i} \, \kappa(n_*, N_i)$ with
$\boldsymbol{\alpha}_* =
  (K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d)^{-1} \boldsymbol{\omega}$. -/
theorem gprPosteriorMeanScalar_eq_sum_alpha {d : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (n_star : ℝ) (ω : Fin d → ℝ) :
    gprPosteriorMeanScalar δF δL δ N n_star ω =
      ∑ i : Fin d, ((gprNoisyCov δF δL δ N)⁻¹ *ᵥ ω) i * gprKernel δF δL n_star (N i) := by
  rw [gprPosteriorMeanScalar_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Posterior predictive covariance matrix (Schur complement of
$K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d$ in `gprJointCov`):
$\mathrm{Var}[\mathcal{F}(\boldsymbol{N}_*) \mid \boldsymbol{\omega}] =
  K(\boldsymbol{N}_*, \boldsymbol{N}_*) -
  K(\boldsymbol{N}_*, \boldsymbol{N})
  [K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d]^{-1}
  K(\boldsymbol{N}, \boldsymbol{N}_*)$. -/
noncomputable def gprPosteriorCov {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  gprCovMatrix δF δL N_star N_star -
    gprCovMatrix δF δL N_star N * (gprNoisyCov δF δL δ N)⁻¹ * gprCovMatrix δF δL N N_star

/-- Definitional formula for `gprPosteriorCov`. -/
theorem gprPosteriorCov_def {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    gprPosteriorCov δF δL δ N N_star =
      gprCovMatrix δF δL N_star N_star -
        gprCovMatrix δF δL N_star N * (gprNoisyCov δF δL δ N)⁻¹ *
          gprCovMatrix δF δL N N_star := by rfl

/-- Entrywise evaluation formula for `gprPosteriorCov`. -/
@[simp, grind =]
theorem gprPosteriorCov_apply {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (j k : Fin m) :
    gprPosteriorCov δF δL δ N N_star j k =
      gprKernel δF δL (N_star j) (N_star k) -
        dotProduct (fun i ↦ gprKernel δF δL (N_star j) (N i))
          ((gprNoisyCov δF δL δ N)⁻¹ *ᵥ fun i ↦ gprKernel δF δL (N i) (N_star k)) := by
  rw [gprPosteriorCov_def, Matrix.sub_apply, gprCovMatrix_apply, Matrix.mul_assoc]
  simp [dotProduct, Matrix.mulVec, Matrix.mul_apply]

/-- Symmetry of the Schur-complement posterior covariance matrix `gprPosteriorCov`. -/
theorem isSymm_gprPosteriorCov {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    (gprPosteriorCov δF δL δ N N_star).IsSymm := by
  rw [Matrix.IsSymm, gprPosteriorCov_def, Matrix.transpose_sub,
    (isSymm_gprCovMatrix δF δL N_star).eq]
  congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, gprCovMatrix_transpose,
    Matrix.transpose_nonsing_inv, (isSymm_gprNoisyCov δF δL δ N).eq, gprCovMatrix_transpose,
    Matrix.mul_assoc]

/-- **Block LDU Schur-complement factorization of `gprJointCov`**: whenever $\delta \ne 0$,
`gprJointCov δF δL δ N N_star` factors into a block unit-lower-triangular matrix, the
block-diagonal matrix of `gprNoisyCov` and `gprPosteriorCov`, and a block unit-upper-triangular
matrix. -/
theorem gprJointCov_eq_schurComplement {d m : ℕ} (δF δL : ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    let A := gprNoisyCov δF δL δ N
    let B := gprCovMatrix δF δL N N_star
    let C := gprCovMatrix δF δL N_star N
    gprJointCov δF δL δ N N_star =
      Matrix.fromBlocks 1 0 (C * A⁻¹) 1 *
        Matrix.fromBlocks A 0 0 (gprPosteriorCov δF δL δ N N_star) *
        Matrix.fromBlocks 1 (A⁻¹ * B) 0 1 := by
  intro A B C
  let _ : Invertible A := (isUnit_gprNoisyCov δF δL hδ N).invertible
  have h := Matrix.fromBlocks_eq_of_invertible₁₁ A B C (gprCovMatrix δF δL N_star N_star)
  rwa [Matrix.invOf_eq_nonsing_inv, ← gprJointCov_def, ← gprPosteriorCov_def] at h

/-- **Schur-complement determinant identity**: whenever $\delta \ne 0$, the determinant of the
joint covariance `gprJointCov` equals the product of the determinants of `gprNoisyCov` and the
posterior covariance `gprPosteriorCov`. -/
theorem det_gprJointCov {d m : ℕ} (δF δL : ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    (gprJointCov δF δL δ N N_star).det =
      (gprNoisyCov δF δL δ N).det * (gprPosteriorCov δF δL δ N N_star).det := by
  let A := gprNoisyCov δF δL δ N
  let _ : Invertible A := (isUnit_gprNoisyCov δF δL hδ N).invertible
  have h := Matrix.det_fromBlocks₁₁ A (gprCovMatrix δF δL N N_star)
    (gprCovMatrix δF δL N_star N) (gprCovMatrix δF δL N_star N_star)
  rwa [Matrix.invOf_eq_nonsing_inv, ← gprJointCov_def, ← gprPosteriorCov_def] at h

/-- **Positive semidefiniteness of the Schur-complement posterior covariance**: whenever
$\delta \ne 0$, `gprPosteriorCov δF δL δ N N_star` is positive semidefinite. -/
theorem posSemidef_gprPosteriorCov {d m : ℕ} (δF δL : ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    (gprPosteriorCov δF δL δ N N_star).PosSemidef := by
  have hA : (gprNoisyCov δF δL δ N).PosDef := posDef_gprNoisyCov δF δL hδ N
  have hHerm : (gprPosteriorCov δF δL δ N N_star).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_gprPosteriorCov δF δL δ N N_star)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  set A := gprNoisyCov δF δL δ N
  set B := gprCovMatrix δF δL N N_star
  set D := gprCovMatrix δF δL N_star N_star
  let u : Fin d → ℝ := -(A⁻¹ *ᵥ (B *ᵥ v))
  let w : Fin d ⊕ Fin m → ℝ := Sum.elim u v
  have hw : 0 ≤ star w ⬝ᵥ (gprJointCov δF δL δ N N_star *ᵥ w) :=
    (posSemidef_gprJointCov δF δL δ N N_star).dotProduct_mulVec_nonneg w
  have hA_mul_inv : A *ᵥ (A⁻¹ *ᵥ (B *ᵥ v)) = B *ᵥ v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
  have hquad_post :
      star v ⬝ᵥ (gprPosteriorCov δF δL δ N N_star *ᵥ v) =
        v ⬝ᵥ (D *ᵥ v) - (B *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ v)) := by
    rw [gprPosteriorCov_def, Matrix.sub_mulVec, dotProduct_sub, star_trivial]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, gprCovMatrix_transpose]
  have hquad_joint :
      star w ⬝ᵥ (gprJointCov δF δL δ N N_star *ᵥ w) =
        v ⬝ᵥ (D *ᵥ v) - (B *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ v)) := by
    rw [gprJointCov_def]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, w]
    have h1 : (∑ x : Fin d, u x * ((∑ x_1 : Fin d, A x x_1 * u x_1) +
        ∑ x_1 : Fin m, B x x_1 * v x_1)) =
        u ⬝ᵥ (A *ᵥ u) + u ⬝ᵥ (B *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, mul_add, Finset.sum_add_distrib]
    have h2 : (∑ x : Fin m, v x * ((∑ x_1 : Fin d, gprCovMatrix δF δL N_star N x x_1 * u x_1) +
        ∑ x_1 : Fin m, D x x_1 * v x_1)) =
        v ⬝ᵥ (Bᵀ *ᵥ u) + v ⬝ᵥ (D *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, mul_add, Finset.sum_add_distrib, B,
        gprCovMatrix_transpose]
    have huA : u ⬝ᵥ (A *ᵥ u) = (B *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ v)) := by
      dsimp [u]
      rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hA_mul_inv, dotProduct_comm]
    have huB : u ⬝ᵥ (B *ᵥ v) = -((B *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ v))) := by
      dsimp [u]
      rw [neg_dotProduct, dotProduct_comm]
    have hvB : v ⬝ᵥ (Bᵀ *ᵥ u) = -((B *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ v))) := by
      dsimp [u]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_neg]
    rw [h1, h2, huA, huB, hvB]
    simp only [dotProduct, Matrix.mulVec]
    ring
  linarith

/-- Scalar posterior predictive variance $\mathrm{Var}[\mathcal{F}(n_*) \mid \boldsymbol{\omega}]$
at a single test point $n_* \in \mathbb{R}$. -/
noncomputable def gprPosteriorVarScalar {d : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (n_star : ℝ) : ℝ :=
  gprPosteriorCov δF δL δ N (fun _ : Fin 1 ↦ n_star) 0 0

/-- Definitional formula for `gprPosteriorVarScalar`. -/
theorem gprPosteriorVarScalar_def {d : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (n_star : ℝ) :
    gprPosteriorVarScalar δF δL δ N n_star =
      gprPosteriorCov δF δL δ N (fun _ : Fin 1 ↦ n_star) 0 0 := by rfl

/-- Evaluation formula for `gprPosteriorVarScalar`. -/
@[simp, grind =]
theorem gprPosteriorVarScalar_apply {d : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (n_star : ℝ) :
    gprPosteriorVarScalar δF δL δ N n_star =
      δF ^ 2 -
        dotProduct (fun i ↦ gprKernel δF δL n_star (N i))
          ((gprNoisyCov δF δL δ N)⁻¹ *ᵥ fun i ↦ gprKernel δF δL (N i) n_star) := by
  rw [gprPosteriorVarScalar_def, gprPosteriorCov_apply]
  simp

/-- Nonnegativity of the scalar posterior variance whenever $\delta \ne 0$. -/
theorem gprPosteriorVarScalar_nonneg {d : ℕ} (δF δL : ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (N : Fin d → ℝ) (n_star : ℝ) :
    0 ≤ gprPosteriorVarScalar δF δL δ N n_star :=
  (posSemidef_gprPosteriorCov δF δL hδ N (fun _ : Fin 1 ↦ n_star)).diag_nonneg

/-- **Uncertainty reduction**: conditioning on noisy observations never increases predictive
variance beyond the prior variance $\delta_{\mathcal{F}}^2$. -/
theorem gprPosteriorVarScalar_le_prior {d : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (n_star : ℝ) :
    gprPosteriorVarScalar δF δL δ N n_star ≤ δF ^ 2 := by
  rw [gprPosteriorVarScalar_apply]
  have hinv_psd : ((gprNoisyCov δF δL δ N)⁻¹).PosSemidef :=
    (posSemidef_gprNoisyCov δF δL δ N).inv
  let u : Fin d → ℝ := fun i ↦ gprKernel δF δL (N i) n_star
  have hu_symm : (fun i ↦ gprKernel δF δL n_star (N i)) = u :=
    funext fun i ↦ gprKernel_symm δF δL n_star (N i)
  have hquad : 0 ≤ u ⬝ᵥ ((gprNoisyCov δF δL δ N)⁻¹ *ᵥ u) := by
    simpa using hinv_psd.dotProduct_mulVec_nonneg u
  rw [hu_symm]
  linarith

/-- **Strict uncertainty reduction**: whenever there is at least one training observation
($0 < d$), nonzero prior amplitude ($\delta_{\mathcal{F}} \ne 0$), and nonzero observation noise
($\delta \ne 0$), the posterior predictive variance is strictly smaller than the prior variance
$\delta_{\mathcal{F}}^2$. -/
theorem gprPosteriorVarScalar_lt_prior {d : ℕ} (hd : 0 < d) {δF : ℝ} (hδF : δF ≠ 0)
    (δL : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (N : Fin d → ℝ) (n_star : ℝ) :
    gprPosteriorVarScalar δF δL δ N n_star < δF ^ 2 := by
  rw [gprPosteriorVarScalar_apply]
  have hinv_pd : ((gprNoisyCov δF δL δ N)⁻¹).PosDef :=
    (posDef_gprNoisyCov δF δL hδ N).inv
  let u : Fin d → ℝ := fun i ↦ gprKernel δF δL (N i) n_star
  have hu_symm : (fun i ↦ gprKernel δF δL n_star (N i)) = u :=
    funext fun i ↦ gprKernel_symm δF δL n_star (N i)
  have hu_ne : u ≠ 0 := by
    intro h0
    have hpos : 0 < u ⟨0, hd⟩ := gprKernel_pos hδF δL (N ⟨0, hd⟩) n_star
    rw [congrFun h0 ⟨0, hd⟩] at hpos
    exact lt_irrefl 0 hpos
  have hquad : 0 < u ⬝ᵥ ((gprNoisyCov δF δL δ N)⁻¹ *ᵥ u) := by
    simpa using hinv_pd.dotProduct_mulVec_pos hu_ne
  rw [hu_symm]
  linarith

private lemma ridge_objective_identity {d : ℕ} (δF δL : ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (N : Fin d → ℝ) (ω α : Fin d → ℝ) :
    let K := gprCovMatrix δF δL N N
    let α_star := (gprNoisyCov δF δL δ N)⁻¹ *ᵥ ω
    let Δ := α - α_star
    dotProduct (ω - K *ᵥ α) (ω - K *ᵥ α) + δ ^ 2 * dotProduct α (K *ᵥ α) =
      (dotProduct (ω - K *ᵥ α_star) (ω - K *ᵥ α_star) +
        δ ^ 2 * dotProduct α_star (K *ᵥ α_star)) +
      (dotProduct (K *ᵥ Δ) (K *ᵥ Δ) + δ ^ 2 * dotProduct Δ (K *ᵥ Δ)) := by
  intro K α_star Δ
  have hunit : IsUnit (gprNoisyCov δF δL δ N) := isUnit_gprNoisyCov δF δL hδ N
  have hsolve : gprNoisyCov δF δL δ N *ᵥ α_star = ω := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hres : ω - K *ᵥ α_star = (δ ^ 2) • α_star := by
    have hsplit : gprNoisyCov δF δL δ N *ᵥ α_star = K *ᵥ α_star + (δ ^ 2) • α_star := by
      rw [gprNoisyCov_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← hsolve, hsplit]
    ext i
    simp
  have hα : α = α_star + Δ := by
    ext i
    simp [Δ]
  have hKα : K *ᵥ α = K *ᵥ α_star + K *ᵥ Δ := by
    rw [hα, Matrix.mulVec_add]
  have hres_α : ω - K *ᵥ α = (δ ^ 2) • α_star - K *ᵥ Δ := by
    rw [hKα, ← sub_sub, hres]
  have hsymm_cross : dotProduct (K *ᵥ Δ) α_star = dotProduct α_star (K *ᵥ Δ) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_gprCovMatrix δF δL N).eq]
  have hα_dot1 : dotProduct α (K *ᵥ α_star) =
      dotProduct α_star (K *ᵥ α_star) + dotProduct α_star (K *ᵥ Δ) := by
    rw [hα, add_dotProduct]
    congr 1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_gprCovMatrix δF δL N).eq, dotProduct_comm]
  have hα_dot2 : dotProduct α (K *ᵥ Δ) =
      dotProduct α_star (K *ᵥ Δ) + dotProduct Δ (K *ᵥ Δ) := by
    rw [hα, add_dotProduct]
  rw [hres, hres_α, hKα]
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  rw [hsymm_cross, hα_dot1, hα_dot2]
  ring

/-- **Variational / kernel ridge-regression optimality**: for $\delta \ne 0$, the dual weight
vector $\boldsymbol{\alpha}_* =
  (K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d)^{-1} \boldsymbol{\omega}$
defining `gprPosteriorMeanScalar` globally minimizes the regularized least-squares objective
$\|\boldsymbol{\omega} - K(\boldsymbol{N}, \boldsymbol{N})\boldsymbol{\alpha}\|_2^2 +
  \delta^2 \boldsymbol{\alpha}^T K(\boldsymbol{N}, \boldsymbol{N}) \boldsymbol{\alpha}$
over all $\boldsymbol{\alpha} \in \mathbb{R}^d$. -/
theorem gprPosteriorMeanScalar_optimality {d : ℕ} (δF δL : ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (N : Fin d → ℝ) (ω α : Fin d → ℝ) :
    let K := gprCovMatrix δF δL N N
    let α_star := (gprNoisyCov δF δL δ N)⁻¹ *ᵥ ω
    dotProduct (ω - K *ᵥ α_star) (ω - K *ᵥ α_star) +
        δ ^ 2 * dotProduct α_star (K *ᵥ α_star) ≤
      dotProduct (ω - K *ᵥ α) (ω - K *ᵥ α) + δ ^ 2 * dotProduct α (K *ᵥ α) := by
  intro K α_star
  rw [ridge_objective_identity δF δL hδ N ω α]
  set Δ := α - α_star
  have h1 : 0 ≤ dotProduct (K *ᵥ Δ) (K *ᵥ Δ) := by
    simpa using dotProduct_star_self_nonneg (K *ᵥ Δ)
  have h2 : 0 ≤ dotProduct Δ (K *ᵥ Δ) := by
    simpa using (posSemidef_gprCovMatrix δF δL N).dotProduct_mulVec_nonneg Δ
  have h3 : 0 ≤ δ ^ 2 * dotProduct Δ (K *ᵥ Δ) := mul_nonneg (sq_nonneg δ) h2
  linarith

/-- **Strict uniqueness of the variational minimizer**: when $K(\boldsymbol{N}, \boldsymbol{N})$
is positive definite and $\delta \ne 0$, $\boldsymbol{\alpha}_*$ is the unique global minimizer
of the kernel ridge-regression objective. -/
theorem gprPosteriorMeanScalar_strict_optimality {d : ℕ} (δF δL : ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    {N : Fin d → ℝ} (hK : (gprCovMatrix δF δL N N).PosDef) (ω α : Fin d → ℝ)
    (hα : α ≠ (gprNoisyCov δF δL δ N)⁻¹ *ᵥ ω) :
    let K := gprCovMatrix δF δL N N
    let α_star := (gprNoisyCov δF δL δ N)⁻¹ *ᵥ ω
    dotProduct (ω - K *ᵥ α_star) (ω - K *ᵥ α_star) +
        δ ^ 2 * dotProduct α_star (K *ᵥ α_star) <
      dotProduct (ω - K *ᵥ α) (ω - K *ᵥ α) + δ ^ 2 * dotProduct α (K *ᵥ α) := by
  intro K α_star
  rw [ridge_objective_identity δF δL hδ N ω α]
  set Δ := α - α_star
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hα
  have h1 : 0 ≤ dotProduct (K *ᵥ Δ) (K *ᵥ Δ) := by
    simpa using dotProduct_star_self_nonneg (K *ᵥ Δ)
  have h2 : 0 < dotProduct Δ (K *ᵥ Δ) := by
    simpa using hK.dotProduct_mulVec_pos hΔ
  have h3 : 0 < δ ^ 2 * dotProduct Δ (K *ᵥ Δ) := mul_pos (sq_pos_of_ne_zero hδ) h2
  linarith

end Papers.arxiv_2610_27017
