module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, John Harlim, Senwei Liang,
   "Learning Closure of Dynamical Systems with Kernel Ridge Regression", arXiv:2610.02564,
   https://arxiv.org/abs/2610.02564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Diffusion Maps Kernel Ridge Regression and Rollout-Aware Model Selection

This module formalizes Subsection "Diffusion Maps Kernel Ridge Regression (DMKRR)" and
Appendix "Rollout-aware model selection" of Evan Habbershaw, John Harlim, and Senwei Liang,
*Learning Closure of Dynamical Systems with Kernel Ridge Regression* (`arXiv:2610.02564`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_02564.concatState`, `Papers.arxiv_2610_02564.norm_concatState_sq`:
  canonical state concatenation $(x^\top, y^\top)^\top \in \mathbb{R}^{d_x + d_y}$, linearity,
  and the Pythagorean norm-squared identity.
* `Papers.arxiv_2610_02564.gramMatrix`, `Papers.arxiv_2610_02564.krrRegObj`,
  `Papers.arxiv_2610_02564.krrCoeffMatrix`, `Papers.arxiv_2610_02564.krrPredictor`:
  matrix kernel ridge regression formulation, resolvent invertibility for PSD Gram matrices with
  positive nugget, exact quadratic excess identity, global `IsLeast` optimality, strict uniqueness
  when `K.PosDef`, and equivalence with `RKHS.krrEstimator` for scalar-identity kernels.
* `Papers.arxiv_2610_02564.rbfKernel`: standard RBF kernel $\widetilde{k}_\varepsilon$,
  positivity, symmetry, Gram PSD, and nugget-regularized strict positive definiteness.
* `Papers.arxiv_2610_02564.dmDensity`, `Papers.arxiv_2610_02564.dmKHat`,
  `Papers.arxiv_2610_02564.dmQHat`, `Papers.arxiv_2610_02564.dmKernel`,
  `Papers.arxiv_2610_02564.dmTransition`: two-step Diffusion Maps kernel normalization,
  positivity, symmetry, Gram PSD via diagonal congruence, nugget-regularized PD, row-stochastic
  Markov transition matrix, similarity identity
  $N^{-1} K_{\varepsilon,N} = D_{\widehat{q}}^{1/2} P D_{\widehat{q}}^{-1/2}$, characteristic
  polynomial identity, spectrum containment in $[0, 1]$, and top eigenvalue $1$.
* `Papers.arxiv_2610_02564.modelSelKernel`, `Papers.arxiv_2610_02564.modelSelSum`,
  `Papers.arxiv_2610_02564.estIntrinsicDim`, `Papers.arxiv_2610_02564.manifoldEpsInit`,
  `Papers.arxiv_2610_02564.chaoticEpsInit`, `Papers.arxiv_2610_02564.hyperparamWindow`:
  rollout-aware hyperparameter selection quantities, monotonicity, exact derivative formulas,
  nonnegativity and strict positivity of $\tilde{d}(\eta)$, and nonemptiness of the search window.
* Concrete non-vacuity witnesses on `Fin 2 → EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

`02_sections.tex` (Section "Learning missing components of
dynamical systems with kernel ridge regression", Subsection "Diffusion Maps Kernel Ridge
Regression (DMKRR)"):
* Concatenated state `z_n = (x_n^T, y_n^T)^T`: `concatState`, `concatStateLinearMap`,
  `norm_concatState_sq`.
* Gram matrix, regularized KRR objective, coefficient matrix, resolvent invertibility, and KRR
  predictor: `gramMatrix`, `krrRegObj`, `krrCoeffMatrix`, `krrPredictor`, `posDef_add_smul_one`,
  `isUnit_add_smul_one`, `mul_inv_add_smul_one`, `inv_mul_add_smul_one`, `add_smul_one_mulVec_inv`,
  `krrRegObj_sub_eq`, `isLeast_krrRegObj`, `krrRegObj_lt_of_ne`, `rkhs_krrEstimator_eq_gram_solve`.
* Standard RBF kernel (`eq:RBFKernel`): `rbfKernel`, `gramMatrix_rbfKernel_posSemidef`,
  `gramMatrix_rbfKernel_add_smul_one_posDef`.
* Diffusion Maps kernel (`eq:DMKernel`) and spectral equivalence: `dmDensity`, `dmKHat`,
  `dmQHat`, `dmKernel`, `gramMatrix_dmKernel_posSemidef`, `dmTransition`,
  `inv_card_smul_gramMatrix_dmKernel_eq_conj`, `inv_card_smul_gramMatrix_dmKernel_charpoly`,
  `eigenvalues_inv_card_smul_gramMatrix_dmKernel_nonneg`,
  `eigenvalues_inv_card_smul_gramMatrix_dmKernel_le_one`,
  `one_mem_range_eigenvalues_inv_card_smul_gramMatrix_dmKernel`.

`03_appendix.tex` (Appendix "Rollout-aware model selection"):
* Gaussian correlation kernel, correlation sum, and intrinsic-dimension estimator:
  `modelSelKernel`, `modelSelSum`, `estIntrinsicDim`, `strictMonoOn_modelSelSum`,
  `hasDerivAt_modelSelSum`, `estIntrinsicDim_eq_div`, `estIntrinsicDim_pos`.
* Initial bandwidth formulas and hyperparameter search box: `manifoldEpsInit`, `chaoticEpsInit`,
  `hyperparamWindow`, `hyperparamWindow_nonempty`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02564

open Matrix
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Concatenated State Vectors -/

section ConcatState

/-- Concatenation of resolved state `x : EuclideanSpace ℝ (Fin d_x)` and unresolved state
`y : EuclideanSpace ℝ (Fin d_y)` into `z = (x^T, y^T)^T : EuclideanSpace ℝ (Fin (d_x + d_y))`. -/
def concatState {d_x d_y : ℕ}
    (x : EuclideanSpace ℝ (Fin d_x)) (y : EuclideanSpace ℝ (Fin d_y)) :
    EuclideanSpace ℝ (Fin (d_x + d_y)) :=
  WithLp.toLp 2 (Fin.addCases (fun i ↦ x i) (fun j ↦ y j))

/-- Unfolding formula for `concatState`. -/
theorem concatState_def {d_x d_y : ℕ}
    (x : EuclideanSpace ℝ (Fin d_x)) (y : EuclideanSpace ℝ (Fin d_y)) :
    concatState x y = WithLp.toLp 2 (Fin.addCases (fun i ↦ x i) (fun j ↦ y j)) := by rfl

/-- Coordinate evaluation of `concatState`. -/
@[simp, grind =]
theorem concatState_apply {d_x d_y : ℕ}
    (x : EuclideanSpace ℝ (Fin d_x)) (y : EuclideanSpace ℝ (Fin d_y)) (i : Fin (d_x + d_y)) :
    concatState x y i = Fin.addCases (fun a ↦ x a) (fun b ↦ y b) i := by rfl

/-- First block coordinates of `concatState x y` recover `x`. -/
theorem concatState_castAdd {d_x d_y : ℕ}
    (x : EuclideanSpace ℝ (Fin d_x)) (y : EuclideanSpace ℝ (Fin d_y)) (i : Fin d_x) :
    concatState x y (Fin.castAdd d_y i) = x i := by
  simp

/-- Second block coordinates of `concatState x y` recover `y`. -/
theorem concatState_natAdd {d_x d_y : ℕ}
    (x : EuclideanSpace ℝ (Fin d_x)) (y : EuclideanSpace ℝ (Fin d_y)) (j : Fin d_y) :
    concatState x y (Fin.natAdd d_x j) = y j := by
  simp

/-- `concatState` maps `(0, 0)` to `0`. -/
@[simp]
theorem concatState_zero {d_x d_y : ℕ} :
    concatState (0 : EuclideanSpace ℝ (Fin d_x)) (0 : EuclideanSpace ℝ (Fin d_y)) = 0 := by
  ext i; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

/-- Additivity of `concatState`. -/
theorem concatState_add {d_x d_y : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin d_x)) (y₁ y₂ : EuclideanSpace ℝ (Fin d_y)) :
    concatState (x₁ + x₂) (y₁ + y₂) = concatState x₁ y₁ + concatState x₂ y₂ := by
  ext i; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

/-- Negation compatibility of `concatState`. -/
theorem concatState_neg {d_x d_y : ℕ}
    (x : EuclideanSpace ℝ (Fin d_x)) (y : EuclideanSpace ℝ (Fin d_y)) :
    concatState (-x) (-y) = -concatState x y := by
  ext i; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

/-- Subtraction compatibility of `concatState`. -/
theorem concatState_sub {d_x d_y : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin d_x)) (y₁ y₂ : EuclideanSpace ℝ (Fin d_y)) :
    concatState (x₁ - x₂) (y₁ - y₂) = concatState x₁ y₁ - concatState x₂ y₂ := by
  ext i; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

/-- Scalar multiplication compatibility of `concatState`. -/
theorem concatState_smul {d_x d_y : ℕ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (y : EuclideanSpace ℝ (Fin d_y)) :
    concatState (c • x) (c • y) = c • concatState x y := by
  ext i; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

/-- `concatState` bundled as an `ℝ`-linear map from the product of resolved and unresolved
state spaces. -/
def concatStateLinearMap (d_x d_y : ℕ) :
    EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d_x + d_y)) where
  toFun p := concatState p.1 p.2
  map_add' p q := concatState_add p.1 q.1 p.2 q.2
  map_smul' c p := by simpa using concatState_smul c p.1 p.2

/-- Evaluation of `concatStateLinearMap`. -/
@[simp, grind =]
theorem concatStateLinearMap_apply {d_x d_y : ℕ}
    (p : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)) :
    concatStateLinearMap d_x d_y p = concatState p.1 p.2 := by rfl

/-- Inner product of concatenated states splits orthogonally across the two blocks. -/
theorem inner_concatState {d_x d_y : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin d_x)) (y₁ y₂ : EuclideanSpace ℝ (Fin d_y)) :
    ⟪concatState x₁ y₁, concatState x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]

/-- Pythagorean norm-squared identity `‖concatState x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`. -/
theorem norm_concatState_sq {d_x d_y : ℕ}
    (x : EuclideanSpace ℝ (Fin d_x)) (y : EuclideanSpace ℝ (Fin d_y)) :
    ‖concatState x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_concatState,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Squared Euclidean distance between concatenated states splits as the sum of squared block
distances. -/
theorem norm_concatState_sub_sq {d_x d_y : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin d_x)) (y₁ y₂ : EuclideanSpace ℝ (Fin d_y)) :
    ‖concatState x₁ y₁ - concatState x₂ y₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := by
  rw [← concatState_sub, norm_concatState_sq]

end ConcatState

/-! ### 2. Matrix Kernel Ridge Regression Formulation and Optimality -/

section MatrixKRR

/-- Empirical Gram matrix `[K]_{i, j} = k (z i) (z j)` of a scalar kernel `k` on sample
points `z : Fin N → α`. -/
def gramMatrix {α : Type*} (k : α → α → ℝ) {N : ℕ} (z : Fin N → α) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ k (z i) (z j)

/-- Unfolding formula for `gramMatrix`. -/
theorem gramMatrix_def {α : Type*} (k : α → α → ℝ) {N : ℕ} (z : Fin N → α) :
    gramMatrix k z = Matrix.of fun i j ↦ k (z i) (z j) := by rfl

/-- Entry evaluation of `gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply {α : Type*} (k : α → α → ℝ) {N : ℕ} (z : Fin N → α) (i j : Fin N) :
    gramMatrix k z i j = k (z i) (z j) := by rfl

/-- Symmetry of `k` implies that `gramMatrix k z` is Hermitian (symmetric). -/
theorem gramMatrix_isHermitian {α : Type*} {k : α → α → ℝ}
    (hk : ∀ x y, k x y = k y x) {N : ℕ} (z : Fin N → α) :
    (gramMatrix k z).IsHermitian := by
  ext i j
  simp [hk (z j) (z i)]

/-- Columnwise kernel ridge regression objective
`‖y_col - K a‖₂² + lam * (aᵀ K a)` for Gram matrix `K`, regularization `lam`, target column
`y_col`, and dual coefficient vector `a`. -/
def krrRegObj {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (y_col a : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (y_col i - (K *ᵥ a) i) ^ 2) + lam * (a ⬝ᵥ (K *ᵥ a))

/-- Unfolding formula for `krrRegObj`. -/
theorem krrRegObj_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (y_col a : Fin N → ℝ) :
    krrRegObj K lam y_col a =
      (∑ i : Fin N, (y_col i - (K *ᵥ a) i) ^ 2) + lam * (a ⬝ᵥ (K *ᵥ a)) := by rfl

/-- Closed-form KRR dual coefficient matrix `A = (K + lam • 1)⁻¹ * Y`. -/
def krrCoeffMatrix {N d_y : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (Y : Matrix (Fin N) (Fin d_y) ℝ) : Matrix (Fin N) (Fin d_y) ℝ :=
  (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * Y

/-- Unfolding formula for `krrCoeffMatrix`. -/
theorem krrCoeffMatrix_def {N d_y : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (Y : Matrix (Fin N) (Fin d_y) ℝ) :
    krrCoeffMatrix K lam Y = (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * Y := by rfl

/-- Each column `j` of `krrCoeffMatrix K lam Y` equals `(K + lam • 1)⁻¹ *ᵥ (fun i ↦ Y i j)`. -/
theorem krrCoeffMatrix_col {N d_y : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (Y : Matrix (Fin N) (Fin d_y) ℝ) (j : Fin d_y) :
    (fun i : Fin N ↦ krrCoeffMatrix K lam Y i j) =
      (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ (fun i ↦ Y i j) := by
  ext i
  simp [krrCoeffMatrix_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Vector-valued KRR predictor `z' ↦ (∑ i, k z' (z i) * A i j)_j ∈ EuclideanSpace ℝ (Fin d_y)`
associated with sample points `z` and dual coefficient matrix `A`. -/
def krrPredictor {α : Type*} {N d_y : ℕ} (k : α → α → ℝ) (z : Fin N → α)
    (A : Matrix (Fin N) (Fin d_y) ℝ) (z' : α) : EuclideanSpace ℝ (Fin d_y) :=
  WithLp.toLp 2 fun j : Fin d_y ↦ ∑ i : Fin N, k z' (z i) * A i j

/-- Unfolding formula for `krrPredictor`. -/
theorem krrPredictor_def {α : Type*} {N d_y : ℕ} (k : α → α → ℝ) (z : Fin N → α)
    (A : Matrix (Fin N) (Fin d_y) ℝ) (z' : α) :
    krrPredictor k z A z' =
      WithLp.toLp 2 fun j : Fin d_y ↦ ∑ i : Fin N, k z' (z i) * A i j := by rfl

/-- Coordinate evaluation of `krrPredictor`. -/
@[simp, grind =]
theorem krrPredictor_apply {α : Type*} {N d_y : ℕ} (k : α → α → ℝ) (z : Fin N → α)
    (A : Matrix (Fin N) (Fin d_y) ℝ) (z' : α) (j : Fin d_y) :
    krrPredictor k z A z' j = ∑ i : Fin N, k z' (z i) * A i j := by rfl

/-- For symmetric kernels, `krrPredictor k z A z'` equals `Aᵀ *ᵥ k(Z, z')`. -/
theorem krrPredictor_apply_eq_transpose_mulVec {α : Type*} {N d_y : ℕ} {k : α → α → ℝ}
    (hk : ∀ x y, k x y = k y x) (z : Fin N → α) (A : Matrix (Fin N) (Fin d_y) ℝ)
    (z' : α) (j : Fin d_y) :
    krrPredictor k z A z' j = (Aᵀ *ᵥ (fun i ↦ k (z i) z')) j := by
  simp only [krrPredictor_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hk z' (z i), mul_comm]

/-- Adding a positive ridge parameter `lam • 1` to any PSD matrix yields a strictly
positive-definite matrix. -/
theorem posDef_add_smul_one {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
  Matrix.posDef_add_smul_one_of_posSemidef hK hlam

/-- When `K.PosSemidef` and `0 < lam`, `K + lam • 1` is invertible (`IsUnit`). -/
theorem isUnit_add_smul_one {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
  (posDef_add_smul_one hK hlam).isUnit

/-- Right inverse identity `(K + lam • 1) * (K + lam • 1)⁻¹ = 1` for `K.PosSemidef`,
`0 < lam`. -/
theorem mul_inv_add_smul_one {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) *
      (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_add_smul_one hK hlam))

/-- Left inverse identity `(K + lam • 1)⁻¹ * (K + lam • 1) = 1` for `K.PosSemidef`,
`0 < lam`. -/
theorem inv_mul_add_smul_one {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *
      (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_add_smul_one hK hlam))

/-- The dual vector `a* = (K + lam • 1)⁻¹ *ᵥ y_col` satisfies `(K + lam • 1) *ᵥ a* = y_col`. -/
theorem add_smul_one_mulVec_inv {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (y_col : Fin N → ℝ) :
    (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
      ((K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y_col) = y_col := by
  rw [Matrix.mulVec_mulVec, mul_inv_add_smul_one hK hlam, Matrix.one_mulVec]

/-- **Exact quadratic excess identity** for the matrix KRR objective: for `K.PosSemidef`,
`0 < lam`, and `a* = (K + lam • 1)⁻¹ *ᵥ y_col`,
`krrRegObj K lam y_col a - krrRegObj K lam y_col a*` equals
`‖K *ᵥ (a - a*)‖₂² + lam * ((a - a*) ⬝ᵥ K *ᵥ (a - a*))`. -/
theorem krrRegObj_sub_eq {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (y_col a : Fin N → ℝ) :
    let aStar := (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y_col
    krrRegObj K lam y_col a - krrRegObj K lam y_col aStar =
      (∑ i : Fin N, (K *ᵥ (a - aStar)) i ^ 2) + lam * ((a - aStar) ⬝ᵥ (K *ᵥ (a - aStar))) := by
  intro aStar
  set d := a - aStar
  have ha : a = aStar + d := by simp [d]
  have hnorm_eq : K *ᵥ aStar + lam • aStar = y_col := by
    have h := add_smul_one_mulVec_inv hK hlam y_col
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    exact h
  have hres : ∀ i : Fin N, y_col i - (K *ᵥ aStar) i = lam * aStar i := fun i ↦ by
    have hi := congrFun hnorm_eq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    linarith
  have hKa : ∀ i : Fin N, (K *ᵥ a) i = (K *ᵥ aStar) i + (K *ᵥ d) i := fun i ↦ by
    rw [ha, Matrix.mulVec_add, Pi.add_apply]
  have hfit : (∑ i : Fin N, (y_col i - (K *ᵥ a) i) ^ 2) -
      (∑ i : Fin N, (y_col i - (K *ᵥ aStar) i) ^ 2) =
      (∑ i : Fin N, (K *ᵥ d) i ^ 2) - 2 * lam * (aStar ⬝ᵥ (K *ᵥ d)) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin N,
        (y_col i - (K *ᵥ a) i) ^ 2 - (y_col i - (K *ᵥ aStar) i) ^ 2 =
          (K *ᵥ d) i ^ 2 - 2 * lam * (aStar i * (K *ᵥ d) i) := fun i ↦ by
      rw [hKa i]
      have h1 : y_col i - ((K *ᵥ aStar) i + (K *ᵥ d) i) =
          (y_col i - (K *ᵥ aStar) i) - (K *ᵥ d) i := by ring
      rw [h1, hres i]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  have hsym : d ⬝ᵥ (K *ᵥ aStar) = aStar ⬝ᵥ (K *ᵥ d) := by
    have hKsym : Kᵀ = K := by simpa using hK.isHermitian.eq
    calc d ⬝ᵥ (K *ᵥ aStar) = (d ᵥ* K) ⬝ᵥ aStar := Matrix.dotProduct_mulVec d K aStar
      _ = (Kᵀ *ᵥ d) ⬝ᵥ aStar := by rw [Matrix.mulVec_transpose]
      _ = (K *ᵥ d) ⬝ᵥ aStar := by rw [hKsym]
      _ = aStar ⬝ᵥ (K *ᵥ d) := dotProduct_comm _ _
  have hreg : lam * (a ⬝ᵥ (K *ᵥ a)) - lam * (aStar ⬝ᵥ (K *ᵥ aStar)) =
      2 * lam * (aStar ⬝ᵥ (K *ᵥ d)) + lam * (d ⬝ᵥ (K *ᵥ d)) := by
    have hquad : a ⬝ᵥ (K *ᵥ a) =
        aStar ⬝ᵥ (K *ᵥ aStar) + 2 * (aStar ⬝ᵥ (K *ᵥ d)) + d ⬝ᵥ (K *ᵥ d) := by
      rw [ha, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym]
      ring
    rw [hquad]
    ring
  simp only [krrRegObj_def]
  linarith

/-- Global `IsLeast` optimality of `a* = (K + lam • 1)⁻¹ *ᵥ y_col` for `krrRegObj K lam y_col`
whenever `K.PosSemidef` and `0 < lam`. -/
theorem isLeast_krrRegObj {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (y_col : Fin N → ℝ) :
    IsLeast (Set.range (krrRegObj K lam y_col))
      (krrRegObj K lam y_col ((K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y_col)) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  let d := a - (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y_col
  have hdiff := krrRegObj_sub_eq hK hlam y_col a
  have hsum_nn : 0 ≤ ∑ i : Fin N, (K *ᵥ d) i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hquad_nn : 0 ≤ d ⬝ᵥ (K *ᵥ d) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg d
  have hlam_nn : 0 ≤ lam * (d ⬝ᵥ (K *ᵥ d)) := mul_nonneg hlam.le hquad_nn
  linarith

/-- Strict optimality when `K.PosDef`: any vector `a ≠ (K + lam • 1)⁻¹ *ᵥ y_col` strictly
increases `krrRegObj K lam y_col`. -/
theorem krrRegObj_lt_of_ne {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (y_col : Fin N → ℝ) {a : Fin N → ℝ}
    (ha : a ≠ (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y_col) :
    krrRegObj K lam y_col ((K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y_col) <
      krrRegObj K lam y_col a := by
  let d := a - (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y_col
  have hdiff := krrRegObj_sub_eq hK.posSemidef hlam y_col a
  have hd : d ≠ 0 := sub_ne_zero.mpr ha
  have hsum_nn : 0 ≤ ∑ i : Fin N, (K *ᵥ d) i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hquad_pos : 0 < d ⬝ᵥ (K *ᵥ d) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_pos hd
  have hlam_pos : 0 < lam * (d ⬝ᵥ (K *ᵥ d)) := mul_pos hlam hquad_pos
  linarith

/-- Strict uniqueness of the minimizer of `krrRegObj K lam y_col` when `K.PosDef` and
`0 < lam`. -/
theorem eq_inv_mulVec_of_isMinOn_krrRegObj {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosDef) {lam : ℝ} (hlam : 0 < lam) (y_col : Fin N → ℝ) {a : Fin N → ℝ}
    (hmin : IsMinOn (krrRegObj K lam y_col) Set.univ a) :
    a = (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y_col := by
  by_contra hne
  exact (krrRegObj_lt_of_ne hK hlam y_col hne).not_ge (hmin (Set.mem_univ _))

/-- Each column of `krrCoeffMatrix K lam Y` achieves the global minimum of `krrRegObj` for
that target column. -/
theorem isLeast_krrRegObj_krrCoeffMatrix_col {N d_y : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (Y : Matrix (Fin N) (Fin d_y) ℝ)
    (j : Fin d_y) :
    IsLeast (Set.range (krrRegObj K lam (fun i ↦ Y i j)))
      (krrRegObj K lam (fun i ↦ Y i j) (fun i ↦ krrCoeffMatrix K lam Y i j)) := by
  rw [krrCoeffMatrix_col]
  exact isLeast_krrRegObj hK hlam (fun i ↦ Y i j)

/-- Gram matrix of a scalar-identity RKHS kernel is positive semidefinite. -/
theorem gramMatrix_posSemidef_of_isScalarIdKernel {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H α ℝ] {k : α → α → ℝ}
    (hk : RKHS.IsScalarIdKernel H k) {N : ℕ} (z : Fin N → α) :
    (gramMatrix k z).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (gramMatrix_isHermitian hk.symm z) fun v ↦ ?_
  have hk_eq : ∀ a b : α, RKHS.kernel H a b = k a b • ContinuousLinearMap.id ℝ ℝ :=
    (RKHS.isScalarIdKernel_iff H k).mp hk
  have hnorm : 0 ≤ ‖∑ i : Fin N, RKHS.kerFun H (z i) (v i)‖ ^ 2 := sq_nonneg _
  have hsq : ‖∑ i : Fin N, RKHS.kerFun H (z i) (v i)‖ ^ 2 =
      star v ⬝ᵥ (gramMatrix k z *ᵥ v) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, RKHS.kerFun_inner, RKHS.kerFun_apply, hk_eq]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, star_trivial, dotProduct, Matrix.mulVec,
      gramMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- **RKHS-to-matrix KRR bridge**: for any real scalar-valued RKHS `H` with
`RKHS.IsScalarIdKernel H k`, sample size `0 < N`, and `0 < lam`, evaluating `RKHS.krrEstimator`
at regularization `lam / N` matches the matrix KRR dual solve `(gramMatrix k z + lam • 1)⁻¹ *ᵥ y`.
-/
theorem rkhs_krrEstimator_eq_gram_solve {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H α ℝ] {k : α → α → ℝ}
    (hk : RKHS.IsScalarIdKernel H k) {N : ℕ} (hN : 0 < N) (z : Fin N → α)
    (y : Fin N → ℝ) {lam : ℝ} (hlam : 0 < lam) (z' : α) :
    (RKHS.krrEstimator H z y (div_pos hlam (Nat.cast_pos.mpr hN))) z' =
      ∑ i : Fin N, k z' (z i) *
        ((gramMatrix k z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y) i := by
  have hk_eq : ∀ a b : α, RKHS.kernel H a b = k a b • ContinuousLinearMap.id ℝ ℝ :=
    (RKHS.isScalarIdKernel_iff H k).mp hk
  have hlamN : 0 < lam / (N : ℝ) := div_pos hlam (Nat.cast_pos.mpr hN)
  obtain ⟨c, hc_rep, hc_eq⟩ := RKHS.krrEstimator_scalarId_gram_representer H hk z y hlamN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsys : (gramMatrix k z + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ c = y := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    have hi := hc_eq i
    simp only [smul_eq_mul] at hi
    have hmul := congrArg (fun t : ℝ ↦ (N : ℝ) * t) hi
    simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hNne, one_mul] at hmul
    have hlam_term : (N : ℝ) * (lam / (N : ℝ)) * c i = lam * c i := by
      field_simp [hNne]
    rw [hlam_term] at hmul
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      gramMatrix_apply] using hmul
  have hpsd := gramMatrix_posSemidef_of_isScalarIdKernel hk z
  have hc_solve : c = (gramMatrix k z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y := by
    calc c = 1 *ᵥ c := (Matrix.one_mulVec c).symm
      _ = ((gramMatrix k z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *
            (gramMatrix k z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))) *ᵥ c := by
          rw [inv_mul_add_smul_one hpsd hlam]
      _ = (gramMatrix k z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y := by
          rw [← Matrix.mulVec_mulVec, hsys]
  have hev : (∑ i : Fin N, RKHS.kerFun H (z i) (c i)) z' = ∑ i : Fin N, k z' (z i) * c i := by
    rw [← RKHS.eval_apply (H := H) z', map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RKHS.eval_apply, RKHS.kerFun_apply, hk_eq z' (z i), smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [hc_rep, hev, hc_solve]

/-- Vector-valued `krrPredictor` built from `krrCoeffMatrix` agrees componentwise with
`RKHS.krrEstimator`. -/
theorem krrPredictor_krrCoeffMatrix_apply_eq_rkhs_krrEstimator {α H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H α ℝ]
    {k : α → α → ℝ} (hk : RKHS.IsScalarIdKernel H k) {N d_y : ℕ} (hN : 0 < N)
    (z : Fin N → α) (Y : Matrix (Fin N) (Fin d_y) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (z' : α) (j : Fin d_y) :
    krrPredictor k z (krrCoeffMatrix (gramMatrix k z) lam Y) z' j =
      (RKHS.krrEstimator H z (fun i ↦ Y i j) (div_pos hlam (Nat.cast_pos.mpr hN))) z' := by
  rw [rkhs_krrEstimator_eq_gram_solve hk hN z (fun i ↦ Y i j) hlam z']
  simp only [krrPredictor_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [congrFun (krrCoeffMatrix_col (gramMatrix k z) lam Y j) i]

end MatrixKRR

/-! ### 3. Standard Radial Basis Function (RBF) Kernel -/

section RBFKernel

/-- Standard Gaussian radial basis function (RBF) kernel
`k̃_ε(z, z') = exp (-‖z - z'‖^2 / (4 * ε))`. -/
def rbfKernel {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) (z z' : V) : ℝ :=
  Real.exp (-(‖z - z'‖ ^ 2 / (4 * eps)))

/-- Unfolding formula for `rbfKernel`. -/
theorem rbfKernel_def {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) (z z' : V) :
    rbfKernel eps z z' = Real.exp (-(‖z - z'‖ ^ 2 / (4 * eps))) := by rfl

/-- Evaluation formula for `rbfKernel`. -/
@[simp, grind =]
theorem rbfKernel_apply {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) (z z' : V) :
    rbfKernel eps z z' = Real.exp (-(‖z - z'‖ ^ 2 / (4 * eps))) := by rfl

/-- `rbfKernel eps z z'` is strictly positive for all `eps`, `z`, `z'`. -/
theorem rbfKernel_pos {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) (z z' : V) :
    0 < rbfKernel eps z z' :=
  Real.exp_pos _

/-- `rbfKernel eps z z' ≤ 1` whenever `0 ≤ eps`. -/
theorem rbfKernel_le_one {V : Type*} [SeminormedAddCommGroup V] {eps : ℝ} (heps : 0 ≤ eps)
    (z z' : V) :
    rbfKernel eps z z' ≤ 1 := by
  rw [rbfKernel_def, Real.exp_le_one_iff, neg_nonpos]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) heps)

/-- Diagonal evaluation `rbfKernel eps z z = 1`. -/
theorem rbfKernel_self {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) (z : V) :
    rbfKernel eps z z = 1 := by
  simp

/-- Symmetry of `rbfKernel`. -/
theorem rbfKernel_symm {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) (z z' : V) :
    rbfKernel eps z z' = rbfKernel eps z' z := by
  simp [norm_sub_rev]

/-- Positive semidefiniteness of the RBF kernel Gram matrix for `0 < eps` on any real
inner-product space `V`. -/
theorem gramMatrix_rbfKernel_posSemidef {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {eps : ℝ} (heps : 0 < eps) {N : ℕ} (z : Fin N → V) :
    (gramMatrix (rbfKernel eps) z).PosSemidef := by
  have hc : 0 ≤ (4 * eps)⁻¹ := inv_nonneg.mpr (by positivity)
  have heq : gramMatrix (rbfKernel eps) z =
      fun i j : Fin N ↦ Real.exp (-((4 * eps)⁻¹ * ‖z i - z j‖ ^ 2)) := by
    ext i j
    simp only [gramMatrix_apply, rbfKernel_def, div_eq_inv_mul]
  rw [heq]
  exact Matrix.posSemidef_rexp_neg_mul_sq_norm_comp z hc

/-- Strict positive definiteness of the nugget-regularized RBF Gram matrix
`gramMatrix (rbfKernel eps) z + lam • 1` for `0 < eps` and `0 < lam`. -/
theorem gramMatrix_rbfKernel_add_smul_one_posDef {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam)
    {N : ℕ} (z : Fin N → V) :
    (gramMatrix (rbfKernel eps) z + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
  have hc : 0 ≤ (4 * eps)⁻¹ := inv_nonneg.mpr (by positivity)
  have heq : gramMatrix (rbfKernel eps) z =
      Matrix.of fun i j : Fin N ↦ Real.exp (-((4 * eps)⁻¹ * ‖z i - z j‖ ^ 2)) := by
    ext i j
    simp only [gramMatrix_apply, rbfKernel_def, Matrix.of_apply, div_eq_inv_mul]
  rw [heq]
  exact Matrix.posDef_rexp_neg_mul_sq_norm_add_smul_one z hc hlam

end RBFKernel

/-! ### 4. Diffusion Maps (DM) Kernel and Spectral Equivalence -/

section DMKernel

/-- First-step empirical kernel density estimate
`q_{ε, N}(x) = N⁻¹ * ∑ j, rbfKernel eps x (z j)`. -/
def dmDensity {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x : V) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, rbfKernel eps x (z j)

/-- Unfolding formula for `dmDensity`. -/
theorem dmDensity_def {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x : V) :
    dmDensity eps z x = (N : ℝ)⁻¹ * ∑ j : Fin N, rbfKernel eps x (z j) := by rfl

/-- Evaluation formula for `dmDensity`. -/
@[simp, grind =]
theorem dmDensity_apply {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x : V) :
    dmDensity eps z x = (N : ℝ)⁻¹ * ∑ j : Fin N, rbfKernel eps x (z j) := by rfl

/-- First-step normalized kernel
`k̂_{ε, N}(x, y) = rbfKernel eps x y / (dmDensity eps z x * dmDensity eps z y)`. -/
def dmKHat {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x y : V) : ℝ :=
  rbfKernel eps x y / (dmDensity eps z x * dmDensity eps z y)

/-- Unfolding formula for `dmKHat`. -/
theorem dmKHat_def {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x y : V) :
    dmKHat eps z x y = rbfKernel eps x y / (dmDensity eps z x * dmDensity eps z y) := by rfl

/-- Evaluation formula for `dmKHat`. -/
@[simp, grind =]
theorem dmKHat_apply {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x y : V) :
    dmKHat eps z x y = rbfKernel eps x y / (dmDensity eps z x * dmDensity eps z y) := by rfl

/-- Second-step row normalization factor
`q̂_{ε, N}(x) = N⁻¹ * ∑ j, dmKHat eps z x (z j)`. -/
def dmQHat {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x : V) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, dmKHat eps z x (z j)

/-- Unfolding formula for `dmQHat`. -/
theorem dmQHat_def {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x : V) :
    dmQHat eps z x = (N : ℝ)⁻¹ * ∑ j : Fin N, dmKHat eps z x (z j) := by rfl

/-- Evaluation formula for `dmQHat`. -/
@[simp, grind =]
theorem dmQHat_apply {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x : V) :
    dmQHat eps z x = (N : ℝ)⁻¹ * ∑ j : Fin N, dmKHat eps z x (z j) := by rfl

/-- Symmetric Diffusion Maps kernel
`k_{ε, N}(x, y) = dmKHat eps z x y / √(dmQHat eps z x * dmQHat eps z y)`. -/
def dmKernel {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x y : V) : ℝ :=
  dmKHat eps z x y / Real.sqrt (dmQHat eps z x * dmQHat eps z y)

/-- Unfolding formula for `dmKernel`. -/
theorem dmKernel_def {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x y : V) :
    dmKernel eps z x y = dmKHat eps z x y / Real.sqrt (dmQHat eps z x * dmQHat eps z y) := by rfl

/-- Evaluation formula for `dmKernel`. -/
@[simp, grind =]
theorem dmKernel_apply {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x y : V) :
    dmKernel eps z x y = dmKHat eps z x y / Real.sqrt (dmQHat eps z x * dmQHat eps z y) := by rfl

/-- Nonnegativity of `dmDensity`. -/
theorem dmDensity_nonneg {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x : V) :
    0 ≤ dmDensity eps z x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun j _ ↦ (rbfKernel_pos eps x (z j)).le)

/-- Strict positivity of `dmDensity` when `0 < N`. -/
theorem dmDensity_pos {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (hN : 0 < N) (z : Fin N → V) (x : V) :
    0 < dmDensity eps z x := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) ?_
  exact Finset.sum_pos (fun j _ ↦ rbfKernel_pos eps x (z j)) Finset.univ_nonempty

/-- Nonnegativity of `dmKHat`. -/
theorem dmKHat_nonneg {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x y : V) :
    0 ≤ dmKHat eps z x y :=
  div_nonneg (rbfKernel_pos eps x y).le
    (mul_nonneg (dmDensity_nonneg eps z x) (dmDensity_nonneg eps z y))

/-- Strict positivity of `dmKHat` when `0 < N`. -/
theorem dmKHat_pos {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (hN : 0 < N) (z : Fin N → V) (x y : V) :
    0 < dmKHat eps z x y :=
  div_pos (rbfKernel_pos eps x y)
    (mul_pos (dmDensity_pos eps hN z x) (dmDensity_pos eps hN z y))

/-- Symmetry of `dmKHat`. -/
theorem dmKHat_symm {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x y : V) :
    dmKHat eps z x y = dmKHat eps z y x := by
  simp only [dmKHat_def, rbfKernel_symm eps x y, mul_comm (dmDensity eps z x)]

/-- Nonnegativity of `dmQHat`. -/
theorem dmQHat_nonneg {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x : V) :
    0 ≤ dmQHat eps z x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun j _ ↦ dmKHat_nonneg eps z x (z j))

/-- Strict positivity of `dmQHat` when `0 < N`. -/
theorem dmQHat_pos {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (hN : 0 < N) (z : Fin N → V) (x : V) :
    0 < dmQHat eps z x := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) ?_
  exact Finset.sum_pos (fun j _ ↦ dmKHat_pos eps hN z x (z j)) Finset.univ_nonempty

/-- Nonnegativity of `dmKernel`. -/
theorem dmKernel_nonneg {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x y : V) :
    0 ≤ dmKernel eps z x y :=
  div_nonneg (dmKHat_nonneg eps z x y) (Real.sqrt_nonneg _)

/-- Strict positivity of `dmKernel` when `0 < N`. -/
theorem dmKernel_pos {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (hN : 0 < N) (z : Fin N → V) (x y : V) :
    0 < dmKernel eps z x y :=
  div_pos (dmKHat_pos eps hN z x y)
    (Real.sqrt_pos.mpr (mul_pos (dmQHat_pos eps hN z x) (dmQHat_pos eps hN z y)))

/-- Symmetry of `dmKernel`. -/
theorem dmKernel_symm {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (x y : V) :
    dmKernel eps z x y = dmKernel eps z y x := by
  simp only [dmKernel_def, dmKHat_symm eps z x y, mul_comm (dmQHat eps z x)]

/-- The Gram matrix `gramMatrix (dmKernel eps z) z` is Hermitian (symmetric). -/
theorem gramMatrix_dmKernel_isHermitian {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ)
    {N : ℕ} (z : Fin N → V) :
    (gramMatrix (dmKernel eps z) z).IsHermitian :=
  gramMatrix_isHermitian (dmKernel_symm eps z) z

/-- Diagonal congruence factorization of the DM Gram matrix from the RBF Gram matrix:
`gramMatrix (dmKernel eps z) z = W * gramMatrix (rbfKernel eps) z * Wᴴ`, where
`W = diagonal (fun i ↦ (dmDensity eps z (z i) * √(dmQHat eps z (z i)))⁻¹)`. -/
theorem gramMatrix_dmKernel_eq_diagonal_mul {V : Type*} [SeminormedAddCommGroup V]
    (eps : ℝ) {N : ℕ} (hN : 0 < N) (z : Fin N → V) :
    let w : Fin N → ℝ := fun i ↦ (dmDensity eps z (z i) * Real.sqrt (dmQHat eps z (z i)))⁻¹
    gramMatrix (dmKernel eps z) z =
      Matrix.diagonal w * gramMatrix (rbfKernel eps) z * (Matrix.diagonal w)ᴴ := by
  intro w
  have hdiagH : (Matrix.diagonal w)ᴴ = Matrix.diagonal w := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  rw [hdiagH]
  ext i j
  simp only [gramMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [dmKernel_def, dmKHat_def, Real.sqrt_mul (dmQHat_nonneg eps z (z i))]
  have hqi : 0 < dmDensity eps z (z i) := dmDensity_pos eps hN z (z i)
  have hqj : 0 < dmDensity eps z (z j) := dmDensity_pos eps hN z (z j)
  have hsi : 0 < Real.sqrt (dmQHat eps z (z i)) := Real.sqrt_pos.mpr (dmQHat_pos eps hN z (z i))
  have hsj : 0 < Real.sqrt (dmQHat eps z (z j)) := Real.sqrt_pos.mpr (dmQHat_pos eps hN z (z j))
  simp only [w]
  field_simp [hqi.ne', hqj.ne', hsi.ne', hsj.ne']

/-- Positive semidefiniteness of the Diffusion Maps Gram matrix `gramMatrix (dmKernel eps z) z`
when `0 < eps` and `0 < N`. -/
theorem gramMatrix_dmKernel_posSemidef {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {eps : ℝ} (heps : 0 < eps) {N : ℕ} (hN : 0 < N)
    (z : Fin N → V) :
    (gramMatrix (dmKernel eps z) z).PosSemidef := by
  rw [gramMatrix_dmKernel_eq_diagonal_mul eps hN z]
  exact (gramMatrix_rbfKernel_posSemidef heps z).mul_mul_conjTranspose_same _

/-- Strict positive definiteness of the nugget-regularized Diffusion Maps Gram matrix
`gramMatrix (dmKernel eps z) z + lam • 1` for `0 < eps`, `0 < N`, `0 < lam`. -/
theorem gramMatrix_dmKernel_add_smul_one_posDef {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {eps lam : ℝ} (heps : 0 < eps) {N : ℕ} (hN : 0 < N)
    (hlam : 0 < lam) (z : Fin N → V) :
    (gramMatrix (dmKernel eps z) z + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
  Matrix.posDef_add_smul_one_of_posSemidef (gramMatrix_dmKernel_posSemidef heps hN z) hlam

/-- Diffusion Maps row-stochastic Markov transition matrix
`P_{i, j} = dmKHat eps z (z i) (z j) / (N * dmQHat eps z (z i))`. -/
def dmTransition {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ dmKHat eps z (z i) (z j) / ((N : ℝ) * dmQHat eps z (z i))

/-- Unfolding formula for `dmTransition`. -/
theorem dmTransition_def {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) :
    dmTransition eps z =
      Matrix.of fun i j ↦ dmKHat eps z (z i) (z j) / ((N : ℝ) * dmQHat eps z (z i)) := by rfl

/-- Entry evaluation of `dmTransition`. -/
@[simp, grind =]
theorem dmTransition_apply {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (i j : Fin N) :
    dmTransition eps z i j = dmKHat eps z (z i) (z j) / ((N : ℝ) * dmQHat eps z (z i)) := by rfl

/-- Nonnegativity of `dmTransition` entries. -/
theorem dmTransition_nonneg {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (z : Fin N → V) (i j : Fin N) :
    0 ≤ dmTransition eps z i j :=
  div_nonneg (dmKHat_nonneg eps z (z i) (z j))
    (mul_nonneg (Nat.cast_nonneg N) (dmQHat_nonneg eps z (z i)))

/-- Strict positivity of `dmTransition` entries when `0 < N`. -/
theorem dmTransition_pos {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (hN : 0 < N) (z : Fin N → V) (i j : Fin N) :
    0 < dmTransition eps z i j :=
  div_pos (dmKHat_pos eps hN z (z i) (z j))
    (mul_pos (Nat.cast_pos.mpr hN) (dmQHat_pos eps hN z (z i)))

/-- Row-stochasticity of `dmTransition`: every row sums to `1` when `0 < N`. -/
theorem dmTransition_rowSum_eq_one {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (hN : 0 < N) (z : Fin N → V) (i : Fin N) :
    ∑ j : Fin N, dmTransition eps z i j = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hqpos : 0 < dmQHat eps z (z i) := dmQHat_pos eps hN z (z i)
  simp only [dmTransition_apply, ← Finset.sum_div]
  rw [div_eq_iff (mul_ne_zero hNpos.ne' hqpos.ne'), one_mul, dmQHat_def]
  field_simp [hNpos.ne']

/-- The all-ones vector is a right eigenvector of `dmTransition eps z` with eigenvalue `1`. -/
theorem dmTransition_mulVec_ones {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ}
    (hN : 0 < N) (z : Fin N → V) :
    dmTransition eps z *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, dmTransition_rowSum_eq_one eps hN z i]

private lemma dm_diag_inv_mul_self {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ)
    {N : ℕ} (hN : 0 < N) (z : Fin N → V) :
    Matrix.diagonal (fun i : Fin N ↦ (Real.sqrt (dmQHat eps z (z i)))⁻¹) *
      Matrix.diagonal (fun i : Fin N ↦ Real.sqrt (dmQHat eps z (z i))) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  have hfun : (fun i : Fin N ↦ (Real.sqrt (dmQHat eps z (z i)))⁻¹ *
      Real.sqrt (dmQHat eps z (z i))) = fun _ ↦ 1 := by
    ext i
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (dmQHat_pos eps hN z (z i))).ne'
  rw [hfun, Matrix.diagonal_one]

private lemma dm_diag_self_mul_inv {V : Type*} [SeminormedAddCommGroup V] (eps : ℝ)
    {N : ℕ} (hN : 0 < N) (z : Fin N → V) :
    Matrix.diagonal (fun i : Fin N ↦ Real.sqrt (dmQHat eps z (z i))) *
      Matrix.diagonal (fun i : Fin N ↦ (Real.sqrt (dmQHat eps z (z i)))⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  have hfun : (fun i : Fin N ↦ Real.sqrt (dmQHat eps z (z i)) *
      (Real.sqrt (dmQHat eps z (z i)))⁻¹) = fun _ ↦ 1 := by
    ext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (dmQHat_pos eps hN z (z i))).ne'
  rw [hfun, Matrix.diagonal_one]

/-- **Similarity transform identity**: for `0 < N`, the scaled DM Gram matrix equals
`D_sqrt * dmTransition eps z * D_inv_sqrt`, where `D_sqrt = diag(√(q̂(z_i)))` and
`D_inv_sqrt = diag((√(q̂(z_i)))⁻¹)`. -/
theorem inv_card_smul_gramMatrix_dmKernel_eq_conj {V : Type*} [SeminormedAddCommGroup V]
    (eps : ℝ) {N : ℕ} (hN : 0 < N) (z : Fin N → V) :
    let D_sqrt := Matrix.diagonal (fun i : Fin N ↦ Real.sqrt (dmQHat eps z (z i)))
    let D_inv_sqrt := Matrix.diagonal (fun i : Fin N ↦ (Real.sqrt (dmQHat eps z (z i)))⁻¹)
    (N : ℝ)⁻¹ • gramMatrix (dmKernel eps z) z = D_sqrt * dmTransition eps z * D_inv_sqrt := by
  intro D_sqrt D_inv_sqrt
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, gramMatrix_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, D_sqrt, D_inv_sqrt, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, dmTransition_apply,
    dmKernel_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hqi : 0 < dmQHat eps z (z i) := dmQHat_pos eps hN z (z i)
  have hqj : 0 < dmQHat eps z (z j) := dmQHat_pos eps hN z (z j)
  have hsi : 0 < Real.sqrt (dmQHat eps z (z i)) := Real.sqrt_pos.mpr hqi
  have hsj : 0 < Real.sqrt (dmQHat eps z (z j)) := Real.sqrt_pos.mpr hqj
  rw [Real.sqrt_mul hqi.le]
  field_simp [hNpos.ne', hqi.ne', hsi.ne', hsj.ne']
  rw [Real.sq_sqrt hqi.le]

/-- Characteristic polynomial identity: `(N⁻¹ • gramMatrix (dmKernel eps z) z)` and
`dmTransition eps z` have the exact same characteristic polynomial when `0 < N`. -/
theorem inv_card_smul_gramMatrix_dmKernel_charpoly {V : Type*} [SeminormedAddCommGroup V]
    (eps : ℝ) {N : ℕ} (hN : 0 < N) (z : Fin N → V) :
    ((N : ℝ)⁻¹ • gramMatrix (dmKernel eps z) z).charpoly = (dmTransition eps z).charpoly := by
  let D_sqrt := Matrix.diagonal (fun i : Fin N ↦ Real.sqrt (dmQHat eps z (z i)))
  let D_inv_sqrt := Matrix.diagonal (fun i : Fin N ↦ (Real.sqrt (dmQHat eps z (z i)))⁻¹)
  rw [inv_card_smul_gramMatrix_dmKernel_eq_conj eps hN z]
  change (D_sqrt * dmTransition eps z * D_inv_sqrt).charpoly = (dmTransition eps z).charpoly
  rw [Matrix.charpoly_mul_comm (D_sqrt * dmTransition eps z) D_inv_sqrt, ← Matrix.mul_assoc,
    dm_diag_inv_mul_self eps hN z, Matrix.one_mul]

/-- The scaled DM Gram matrix `(N⁻¹ • gramMatrix (dmKernel eps z) z)` is Hermitian. -/
theorem inv_card_smul_gramMatrix_dmKernel_isHermitian {V : Type*} [SeminormedAddCommGroup V]
    (eps : ℝ) {N : ℕ} (z : Fin N → V) :
    ((N : ℝ)⁻¹ • gramMatrix (dmKernel eps z) z).IsHermitian :=
  IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)))
    (gramMatrix_dmKernel_isHermitian eps z)

/-- The scaled DM Gram matrix `(N⁻¹ • gramMatrix (dmKernel eps z) z)` is positive semidefinite
for `0 < eps` and `0 < N`. -/
theorem inv_card_smul_gramMatrix_dmKernel_posSemidef {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {eps : ℝ} (heps : 0 < eps) {N : ℕ} (hN : 0 < N)
    (z : Fin N → V) :
    ((N : ℝ)⁻¹ • gramMatrix (dmKernel eps z) z).PosSemidef :=
  (gramMatrix_dmKernel_posSemidef heps hN z).smul (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Every real eigenvalue `λ` of a nonnegative row-stochastic matrix `P` satisfies `|λ| ≤ 1`
(proved via an entry attaining `max |u k|`). -/
theorem abs_le_one_of_rowStochastic_mulVec {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP_nn : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i, ∑ j : Fin N, P i j = 1)
    {u : Fin N → ℝ} (hu : u ≠ 0) {lam : ℝ} (heig : P *ᵥ u = lam • u) :
    |lam| ≤ 1 := by
  have hne : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨i₀, hi₀_ne⟩ := hne
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j : Fin N ↦ |u j|)
    Finset.univ_nonempty
  have hk_pos : 0 < |u k| := lt_of_lt_of_le (abs_pos.mpr hi₀_ne) (hk i₀ (Finset.mem_univ i₀))
  have hrowk : lam * u k = ∑ j : Fin N, P k j * u j := by
    have h := congrFun heig k
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h.symm
  have hbound : |lam| * |u k| ≤ |u k| := by
    calc |lam| * |u k| = |lam * u k| := (abs_mul lam (u k)).symm
      _ = |∑ j : Fin N, P k j * u j| := by rw [hrowk]
      _ ≤ ∑ j : Fin N, |P k j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin N, P k j * |u j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hP_nn k j)]
      _ ≤ ∑ j : Fin N, P k j * |u k| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j)) (hP_nn k j)
      _ = (∑ j : Fin N, P k j) * |u k| := (Finset.sum_mul Finset.univ _ _).symm
      _ = |u k| := by rw [hP_row k, one_mul]
  exact le_of_mul_le_mul_right (by simpa [one_mul] using hbound) hk_pos

/-- All eigenvalues of `(N⁻¹ • gramMatrix (dmKernel eps z) z)` are nonnegative when `0 < eps`
and `0 < N`. -/
theorem eigenvalues_inv_card_smul_gramMatrix_dmKernel_nonneg {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {eps : ℝ} (heps : 0 < eps)
    {N : ℕ} (hN : 0 < N) (z : Fin N → V)
    (hK : ((N : ℝ)⁻¹ • gramMatrix (dmKernel eps z) z).IsHermitian) (i : Fin N) :
    0 ≤ hK.eigenvalues i :=
  (inv_card_smul_gramMatrix_dmKernel_posSemidef heps hN z).eigenvalues_nonneg i

/-- All eigenvalues of `(N⁻¹ • gramMatrix (dmKernel eps z) z)` satisfy `hK.eigenvalues i ≤ 1`
when `0 < N`. -/
theorem eigenvalues_inv_card_smul_gramMatrix_dmKernel_le_one {V : Type*}
    [NormedAddCommGroup V] (eps : ℝ)
    {N : ℕ} (hN : 0 < N) (z : Fin N → V)
    (hK : ((N : ℝ)⁻¹ • gramMatrix (dmKernel eps z) z).IsHermitian) (i : Fin N) :
    hK.eigenvalues i ≤ 1 := by
  let D_sqrt := Matrix.diagonal (fun j : Fin N ↦ Real.sqrt (dmQHat eps z (z j)))
  let D_inv_sqrt := Matrix.diagonal (fun j : Fin N ↦ (Real.sqrt (dmQHat eps z (z j)))⁻¹)
  let v : Fin N → ℝ := ⇑(hK.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := by
    intro h0
    exact hK.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
  have hv_eig : ((N : ℝ)⁻¹ • gramMatrix (dmKernel eps z) z) *ᵥ v = hK.eigenvalues i • v :=
    hK.mulVec_eigenvectorBasis i
  let u : Fin N → ℝ := D_inv_sqrt *ᵥ v
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hv_ne
    calc v = (D_sqrt * D_inv_sqrt) *ᵥ v := by
            rw [dm_diag_self_mul_inv eps hN z, Matrix.one_mulVec]
      _ = D_sqrt *ᵥ u := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hsim : (N : ℝ)⁻¹ • gramMatrix (dmKernel eps z) z =
      D_sqrt * dmTransition eps z * D_inv_sqrt :=
    inv_card_smul_gramMatrix_dmKernel_eq_conj eps hN z
  have hu_eig : dmTransition eps z *ᵥ u = hK.eigenvalues i • u := by
    calc dmTransition eps z *ᵥ u
        = (D_inv_sqrt * D_sqrt) *ᵥ (dmTransition eps z *ᵥ u) := by
            rw [dm_diag_inv_mul_self eps hN z, Matrix.one_mulVec]
      _ = D_inv_sqrt *ᵥ ((D_sqrt * dmTransition eps z * D_inv_sqrt) *ᵥ v) := by
            simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = D_inv_sqrt *ᵥ (((N : ℝ)⁻¹ • gramMatrix (dmKernel eps z) z) *ᵥ v) := by rw [← hsim]
      _ = D_inv_sqrt *ᵥ (hK.eigenvalues i • v) := by rw [hv_eig]
      _ = hK.eigenvalues i • u := by rw [Matrix.mulVec_smul]
  have habs : |hK.eigenvalues i| ≤ 1 :=
    abs_le_one_of_rowStochastic_mulVec
      (fun a b ↦ dmTransition_nonneg eps z a b)
      (fun a ↦ dmTransition_rowSum_eq_one eps hN z a)
      hu_ne hu_eig
  exact le_trans (le_abs_self _) habs

/-- Explicit top eigenvector of `N⁻¹ • gramMatrix (dmKernel eps z) z`:
`i ↦ √(dmQHat eps z (z i))` has eigenvalue `1` when `0 < N`. -/
theorem inv_card_smul_gramMatrix_dmKernel_mulVec_sqrt_dmQHat {V : Type*}
    [SeminormedAddCommGroup V] (eps : ℝ) {N : ℕ} (hN : 0 < N) (z : Fin N → V) :
    ((N : ℝ)⁻¹ • gramMatrix (dmKernel eps z) z) *ᵥ
        (fun i : Fin N ↦ Real.sqrt (dmQHat eps z (z i))) =
      fun i : Fin N ↦ Real.sqrt (dmQHat eps z (z i)) := by
  let D_sqrt := Matrix.diagonal (fun j : Fin N ↦ Real.sqrt (dmQHat eps z (z j)))
  let D_inv_sqrt := Matrix.diagonal (fun j : Fin N ↦ (Real.sqrt (dmQHat eps z (z j)))⁻¹)
  have hvec : (fun i : Fin N ↦ Real.sqrt (dmQHat eps z (z i))) = D_sqrt *ᵥ (fun _ ↦ 1) := by
    ext i
    simp [D_sqrt, Matrix.mulVec_diagonal]
  calc ((N : ℝ)⁻¹ • gramMatrix (dmKernel eps z) z) *ᵥ
        (fun i : Fin N ↦ Real.sqrt (dmQHat eps z (z i)))
      = (D_sqrt * dmTransition eps z * D_inv_sqrt) *ᵥ
          (fun i : Fin N ↦ Real.sqrt (dmQHat eps z (z i))) := by
          rw [inv_card_smul_gramMatrix_dmKernel_eq_conj eps hN z]
    _ = (D_sqrt * dmTransition eps z * D_inv_sqrt) *ᵥ (D_sqrt *ᵥ (fun _ ↦ 1)) := by
          conv_lhs => rhs; rw [hvec]
    _ = (D_sqrt * dmTransition eps z * (D_inv_sqrt * D_sqrt)) *ᵥ (fun _ ↦ 1) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = D_sqrt *ᵥ (dmTransition eps z *ᵥ (fun _ ↦ 1)) := by
          rw [dm_diag_inv_mul_self eps hN z, Matrix.mul_one, Matrix.mulVec_mulVec]
    _ = fun i : Fin N ↦ Real.sqrt (dmQHat eps z (z i)) := by
          rw [dmTransition_mulVec_ones eps hN z, ← hvec]

/-- `1` is an eigenvalue of `(N⁻¹ • gramMatrix (dmKernel eps z) z)` when `0 < N`. -/
theorem one_mem_range_eigenvalues_inv_card_smul_gramMatrix_dmKernel {V : Type*}
    [NormedAddCommGroup V] (eps : ℝ) {N : ℕ} (hN : 0 < N)
    (z : Fin N → V) (hK : ((N : ℝ)⁻¹ • gramMatrix (dmKernel eps z) z).IsHermitian) :
    (1 : ℝ) ∈ Set.range hK.eigenvalues := by
  let K_scaled := (N : ℝ)⁻¹ • gramMatrix (dmKernel eps z) z
  let φ : Fin N → ℝ := fun i ↦ Real.sqrt (dmQHat eps z (z i))
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hpos : 0 < φ ⟨0, hN⟩ := Real.sqrt_pos.mpr (dmQHat_pos eps hN z (z ⟨0, hN⟩))
    have hzero : φ ⟨0, hN⟩ = 0 := congrFun h0 ⟨0, hN⟩
    linarith
  have hφ_eig : (Matrix.scalar (Fin N) (1 : ℝ) - K_scaled) *ᵥ φ = 0 := by
    ext i
    have hi := congrFun (inv_card_smul_gramMatrix_dmKernel_mulVec_sqrt_dmQHat eps hN z) i
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.sub_apply, Pi.zero_apply, one_mul]
    exact sub_eq_zero.mpr hi.symm
  have hnot_inj : ¬ Function.Injective (Matrix.scalar (Fin N) (1 : ℝ) - K_scaled).mulVec := by
    intro hinj
    apply hφ_ne
    exact hinj (by simpa only [Matrix.mulVec_zero] using hφ_eig)
  have hdet0 : (Matrix.scalar (Fin N) (1 : ℝ) - K_scaled).det = 0 := by
    by_contra hne
    have hunit : IsUnit (Matrix.scalar (Fin N) (1 : ℝ) - K_scaled) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)
    exact hnot_inj (Matrix.mulVec_injective_of_isUnit hunit)
  have heval0 : K_scaled.charpoly.eval 1 = 0 := by
    rw [Matrix.eval_charpoly]
    exact hdet0
  rw [hK.charpoly_eq, Polynomial.eval_prod] at heval0
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at heval0
  obtain ⟨i, hi⟩ := heval0
  exact ⟨i, sub_eq_zero.mp hi |>.symm⟩

end DMKernel

/-! ### 5. Rollout-Aware Model Selection (Appendix) -/

section ModelSelection

/-- Model-selection Gaussian kernel
`ρ(z, z'; η) = exp (-‖z - z'‖^2 / (L^2 * η))`. -/
def modelSelKernel {V : Type*} [SeminormedAddCommGroup V] (L eta : ℝ) (z z' : V) : ℝ :=
  Real.exp (-(‖z - z'‖ ^ 2 / (L ^ 2 * eta)))

/-- Unfolding formula for `modelSelKernel`. -/
theorem modelSelKernel_def {V : Type*} [SeminormedAddCommGroup V] (L eta : ℝ) (z z' : V) :
    modelSelKernel L eta z z' = Real.exp (-(‖z - z'‖ ^ 2 / (L ^ 2 * eta))) := by rfl

/-- Evaluation formula for `modelSelKernel`. -/
@[simp, grind =]
theorem modelSelKernel_apply {V : Type*} [SeminormedAddCommGroup V] (L eta : ℝ) (z z' : V) :
    modelSelKernel L eta z z' = Real.exp (-(‖z - z'‖ ^ 2 / (L ^ 2 * eta))) := by rfl

/-- Empirical correlation sum `S(η) = N^(-2) * ∑ i j, ρ(z_i, z_j; η)`. -/
def modelSelSum {V : Type*} [SeminormedAddCommGroup V] (L eta : ℝ) {N : ℕ}
    (z : Fin N → V) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, modelSelKernel L eta (z i) (z j)

/-- Unfolding formula for `modelSelSum`. -/
theorem modelSelSum_def {V : Type*} [SeminormedAddCommGroup V] (L eta : ℝ) {N : ℕ}
    (z : Fin N → V) :
    modelSelSum L eta z =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, modelSelKernel L eta (z i) (z j) := by rfl

/-- Intrinsic-dimension estimator
`d̃(η) = 2 * η * deriv (fun s ↦ modelSelSum L s z) η / modelSelSum L η z`. -/
def estIntrinsicDim {V : Type*} [SeminormedAddCommGroup V] (L eta : ℝ) {N : ℕ}
    (z : Fin N → V) : ℝ :=
  2 * eta * deriv (fun s ↦ modelSelSum L s z) eta / modelSelSum L eta z

/-- Unfolding formula for `estIntrinsicDim`. -/
theorem estIntrinsicDim_def {V : Type*} [SeminormedAddCommGroup V] (L eta : ℝ) {N : ℕ}
    (z : Fin N → V) :
    estIntrinsicDim L eta z =
      2 * eta * deriv (fun s ↦ modelSelSum L s z) eta / modelSelSum L eta z := by rfl

/-- Initial bandwidth formula for smooth manifold problems:
`ε* = (5 / (2 * d_z)) * (L^2 * η*)^(1 / d*)`. -/
def manifoldEpsInit (d_z : ℕ) (L etaStar dStar : ℝ) : ℝ :=
  (5 / (2 * (d_z : ℝ))) * (L ^ 2 * etaStar) ^ dStar⁻¹

/-- Unfolding formula for `manifoldEpsInit`. -/
theorem manifoldEpsInit_def (d_z : ℕ) (L etaStar dStar : ℝ) :
    manifoldEpsInit d_z L etaStar dStar =
      (5 / (2 * (d_z : ℝ))) * (L ^ 2 * etaStar) ^ dStar⁻¹ := by rfl

/-- Initial bandwidth formula for chaotic problems: `ε* = 250 * L^2 * η*`. -/
def chaoticEpsInit (L etaStar : ℝ) : ℝ :=
  250 * L ^ 2 * etaStar

/-- Unfolding formula for `chaoticEpsInit`. -/
theorem chaoticEpsInit_def (L etaStar : ℝ) :
    chaoticEpsInit L etaStar = 250 * L ^ 2 * etaStar := by rfl

/-- Hyperparameter validation search box
`H = [ε* Δε, ε* / Δε] × [λ*, λ* / Δλ]`. -/
def hyperparamWindow (epsStar lamStar dEps dLam : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (epsStar * dEps) (epsStar / dEps) ×ˢ Set.Icc lamStar (lamStar / dLam)

/-- Unfolding formula for `hyperparamWindow`. -/
theorem hyperparamWindow_def (epsStar lamStar dEps dLam : ℝ) :
    hyperparamWindow epsStar lamStar dEps dLam =
      Set.Icc (epsStar * dEps) (epsStar / dEps) ×ˢ Set.Icc lamStar (lamStar / dLam) := by rfl

/-- Membership characterization for `hyperparamWindow`. -/
@[simp, grind =]
theorem mem_hyperparamWindow_iff (epsStar lamStar dEps dLam : ℝ) (p : ℝ × ℝ) :
    p ∈ hyperparamWindow epsStar lamStar dEps dLam ↔
      (epsStar * dEps ≤ p.1 ∧ p.1 ≤ epsStar / dEps) ∧
        (lamStar ≤ p.2 ∧ p.2 ≤ lamStar / dLam) := by
  rw [hyperparamWindow_def, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]

/-- Strict positivity of `modelSelKernel`. -/
theorem modelSelKernel_pos {V : Type*} [SeminormedAddCommGroup V] (L eta : ℝ) (z z' : V) :
    0 < modelSelKernel L eta z z' :=
  Real.exp_pos _

/-- Upper bound `modelSelKernel L eta z z' ≤ 1` when `0 ≤ L^2 * eta`. -/
theorem modelSelKernel_le_one {V : Type*} [SeminormedAddCommGroup V] {L eta : ℝ}
    (hLeta : 0 ≤ L ^ 2 * eta) (z z' : V) :
    modelSelKernel L eta z z' ≤ 1 := by
  rw [modelSelKernel_def, Real.exp_le_one_iff, neg_nonpos]
  exact div_nonneg (sq_nonneg _) hLeta

/-- Diagonal value `modelSelKernel L eta z z = 1`. -/
theorem modelSelKernel_self {V : Type*} [SeminormedAddCommGroup V] (L eta : ℝ) (z : V) :
    modelSelKernel L eta z z = 1 := by
  simp

/-- Symmetry of `modelSelKernel`. -/
theorem modelSelKernel_symm {V : Type*} [SeminormedAddCommGroup V] (L eta : ℝ) (z z' : V) :
    modelSelKernel L eta z z' = modelSelKernel L eta z' z := by
  simp [norm_sub_rev]

/-- Strict positivity of `modelSelSum L eta z` when `0 < N`. -/
theorem modelSelSum_pos {V : Type*} [SeminormedAddCommGroup V] (L eta : ℝ) {N : ℕ}
    (hN : 0 < N) (z : Fin N → V) :
    0 < modelSelSum L eta z := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine mul_pos (inv_pos.mpr (sq_pos_of_pos (Nat.cast_pos.mpr hN))) ?_
  exact Finset.sum_pos (fun i _ ↦
    Finset.sum_pos (fun j _ ↦ modelSelKernel_pos L eta (z i) (z j)) Finset.univ_nonempty)
    Finset.univ_nonempty

/-- Upper bound `modelSelSum L eta z ≤ 1` when `0 ≤ L^2 * eta` and `0 < N`. -/
theorem modelSelSum_le_one {V : Type*} [SeminormedAddCommGroup V] {L eta : ℝ}
    (hLeta : 0 ≤ L ^ 2 * eta) {N : ℕ} (hN : 0 < N) (z : Fin N → V) :
    modelSelSum L eta z ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : ∑ i : Fin N, ∑ j : Fin N, modelSelKernel L eta (z i) (z j) ≤ (N : ℝ) ^ 2 := by
    calc ∑ i : Fin N, ∑ j : Fin N, modelSelKernel L eta (z i) (z j)
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            modelSelKernel_le_one hLeta (z i) (z j)
      _ = (N : ℝ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sq]
  rw [modelSelSum_def]
  calc ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, modelSelKernel L eta (z i) (z j)
      ≤ ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (sq_nonneg _))
    _ = 1 := inv_mul_cancel₀ (sq_pos_of_pos hNpos).ne'

/-- Exact derivative of `s ↦ modelSelKernel L s x y` at `eta ≠ 0` when `L ≠ 0`. -/
theorem hasDerivAt_modelSelKernel {V : Type*} [SeminormedAddCommGroup V]
    {L eta : ℝ} (hL : L ≠ 0) (heta : eta ≠ 0) (x y : V) :
    HasDerivAt (fun s : ℝ ↦ modelSelKernel L s x y)
      (modelSelKernel L eta x y * (‖x - y‖ ^ 2 / (L ^ 2 * eta ^ 2))) eta := by
  let c : ℝ := -(‖x - y‖ ^ 2 / L ^ 2)
  have harg : HasDerivAt (fun s : ℝ ↦ c * s⁻¹) (-c * eta⁻¹ ^ 2) eta :=
    (hasDerivAt_inv heta).const_mul c |>.congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s⁻¹))
      (Real.exp (c * eta⁻¹) * (-c * eta⁻¹ ^ 2)) eta :=
    harg.exp
  have hfun : (fun s : ℝ ↦ Real.exp (c * s⁻¹)) = fun s ↦ modelSelKernel L s x y := by
    ext s
    simp only [c, modelSelKernel_def]
    congr 1
    ring
  rw [hfun] at hexp
  convert hexp using 1
  simp only [c, modelSelKernel_def]
  field_simp [hL, heta]

/-- Exact closed-form derivative of `s ↦ modelSelSum L s z` at `eta ≠ 0` when `L ≠ 0`. -/
theorem hasDerivAt_modelSelSum {V : Type*} [SeminormedAddCommGroup V]
    {L eta : ℝ} (hL : L ≠ 0) (heta : eta ≠ 0) {N : ℕ} (z : Fin N → V) :
    HasDerivAt (fun s : ℝ ↦ modelSelSum L s z)
      (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        modelSelKernel L eta (z i) (z j) * (‖z i - z j‖ ^ 2 / (L ^ 2 * eta ^ 2))) eta := by
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N, modelSelKernel L s (z i) (z j))
      (∑ i : Fin N, ∑ j : Fin N,
        modelSelKernel L eta (z i) (z j) * (‖z i - z j‖ ^ 2 / (L ^ 2 * eta ^ 2))) eta := by
    simpa using HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      hasDerivAt_modelSelKernel hL heta (z i) (z j)
  have hscaled := hsum.const_mul (((N : ℝ) ^ 2)⁻¹)
  simpa only [modelSelSum_def] using hscaled

/-- Derivative of `modelSelSum L · z` at `eta > 0` is strictly positive whenever `0 < L` and
there exist two distinct data points `z i ≠ z j`. -/
theorem deriv_modelSelSum_pos {V : Type*} [NormedAddCommGroup V] {L eta : ℝ}
    (hL : 0 < L) (heta : 0 < eta) {N : ℕ} (z : Fin N → V) (hdistinct : ∃ i j, z i ≠ z j) :
    0 < deriv (fun s : ℝ ↦ modelSelSum L s z) eta := by
  obtain ⟨i₀, j₀, hij⟩ := hdistinct
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ⟨i₀⟩
  rw [(hasDerivAt_modelSelSum hL.ne' heta.ne' z).deriv]
  refine mul_pos (inv_pos.mpr (sq_pos_of_pos (Nat.cast_pos.mpr hN))) ?_
  have hterm_nn : ∀ i j : Fin N,
      0 ≤ modelSelKernel L eta (z i) (z j) * (‖z i - z j‖ ^ 2 / (L ^ 2 * eta ^ 2)) :=
    fun i j ↦ mul_nonneg (modelSelKernel_pos L eta (z i) (z j)).le
      (div_nonneg (sq_nonneg _) (by positivity))
  have hterm_pos :
      0 < modelSelKernel L eta (z i₀) (z j₀) *
        (‖z i₀ - z j₀‖ ^ 2 / (L ^ 2 * eta ^ 2)) :=
    mul_pos (modelSelKernel_pos L eta (z i₀) (z j₀))
      (div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hij))) (by positivity))
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact Finset.sum_pos' (fun j _ ↦ hterm_nn i₀ j) ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩

/-- `η ↦ modelSelSum L η z` is strictly monotone on `(0, ∞)` whenever `0 < L` and
`∃ i j, z i ≠ z j`. -/
theorem strictMonoOn_modelSelSum {V : Type*} [NormedAddCommGroup V] {L : ℝ}
    (hL : 0 < L) {N : ℕ} (z : Fin N → V) (hdistinct : ∃ i j, z i ≠ z j) :
    StrictMonoOn (fun eta : ℝ ↦ modelSelSum L eta z) (Set.Ioi 0) := by
  obtain ⟨i₀, j₀, hij⟩ := hdistinct
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ⟨i₀⟩
  intro eta₁ heta₁ eta₂ heta₂ hlt
  have h1 : (0 : ℝ) < eta₁ := heta₁
  have h2 : (0 : ℝ) < eta₂ := heta₂
  have hle : ∀ i j : Fin N, modelSelKernel L eta₁ (z i) (z j) ≤
      modelSelKernel L eta₂ (z i) (z j) := fun i j ↦ by
    rw [modelSelKernel_def, modelSelKernel_def, Real.exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hlt.le (sq_nonneg L))
  have hstrict : modelSelKernel L eta₁ (z i₀) (z j₀) < modelSelKernel L eta₂ (z i₀) (z j₀) := by
    have hnorm : 0 < ‖z i₀ - z j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hij))
    rw [modelSelKernel_def, modelSelKernel_def, Real.exp_lt_exp, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hnorm (by positivity)
      (mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hL))
  have hsum_lt :
      (∑ i : Fin N, ∑ j : Fin N, modelSelKernel L eta₁ (z i) (z j)) <
        ∑ i : Fin N, ∑ j : Fin N, modelSelKernel L eta₂ (z i) (z j) := by
    refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j)
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact Finset.sum_lt_sum (fun j _ ↦ hle i₀ j) ⟨j₀, Finset.mem_univ j₀, hstrict⟩
  dsimp only
  rw [modelSelSum_def, modelSelSum_def]
  exact mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr (sq_pos_of_pos (Nat.cast_pos.mpr hN)))

/-- Closed-form ratio expression for `estIntrinsicDim L eta z` when `0 < N`, `L ≠ 0`, `eta ≠ 0`.
-/
theorem estIntrinsicDim_eq_div {V : Type*} [SeminormedAddCommGroup V]
    {L eta : ℝ} (hL : L ≠ 0) (heta : eta ≠ 0) {N : ℕ} (hN : 0 < N) (z : Fin N → V) :
    estIntrinsicDim L eta z =
      (∑ i : Fin N, ∑ j : Fin N,
        modelSelKernel L eta (z i) (z j) * (2 * ‖z i - z j‖ ^ 2 / (L ^ 2 * eta))) /
      (∑ i : Fin N, ∑ j : Fin N, modelSelKernel L eta (z i) (z j)) := by
  have hd := hasDerivAt_modelSelSum hL heta z
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [estIntrinsicDim_def, hd.deriv, modelSelSum_def]
  have hnum : 2 * eta * (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      modelSelKernel L eta (z i) (z j) * (‖z i - z j‖ ^ 2 / (L ^ 2 * eta ^ 2))) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        modelSelKernel L eta (z i) (z j) * (2 * ‖z i - z j‖ ^ 2 / (L ^ 2 * eta)) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hL, heta]
  rw [hnum]
  exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 2 hNne))

/-- Equivalence with the logarithmic-derivative form `2 * d(log S(η)) / d(log η)` for `0 < eta`
and `0 < N`. -/
theorem estIntrinsicDim_eq_two_deriv_log {V : Type*} [SeminormedAddCommGroup V]
    (L : ℝ) {eta : ℝ} (heta : 0 < eta) {N : ℕ} (hN : 0 < N) (z : Fin N → V) :
    estIntrinsicDim L eta z =
      2 * deriv (fun u : ℝ ↦ Real.log (modelSelSum L (Real.exp u) z)) (Real.log eta) := by
  have hS_diff : DifferentiableAt ℝ (fun s : ℝ ↦ modelSelSum L s z) eta := by
    by_cases hL : L = 0
    · subst hL
      have hconst : (fun s : ℝ ↦ modelSelSum 0 s z) =
          fun _ ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) := by
        ext s; simp [modelSelSum_def]
      rw [hconst]
      exact differentiableAt_const _
    · exact (hasDerivAt_modelSelSum hL heta.ne' z).differentiableAt
  have hS_ne : modelSelSum L eta z ≠ 0 := (modelSelSum_pos L eta hN z).ne'
  have hexp_log : Real.exp (Real.log eta) = eta := Real.exp_log heta
  have hcomp_S : HasDerivAt (fun u : ℝ ↦ modelSelSum L (Real.exp u) z)
      (deriv (fun s : ℝ ↦ modelSelSum L s z) eta * eta) (Real.log eta) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ modelSelSum L s z)
        (deriv (fun s : ℝ ↦ modelSelSum L s z) eta) (Real.exp (Real.log eta)) := by
      rw [hexp_log]; exact hS_diff.hasDerivAt
    have h2 := h1.comp (Real.log eta) (Real.hasDerivAt_exp (Real.log eta))
    rw [hexp_log] at h2
    exact h2
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (modelSelSum L (Real.exp u) z))
      ((deriv (fun s : ℝ ↦ modelSelSum L s z) eta * eta) / modelSelSum L eta z)
      (Real.log eta) := by
    have hne : modelSelSum L (Real.exp (Real.log eta)) z ≠ 0 := by rw [hexp_log]; exact hS_ne
    have h3 := hcomp_S.log hne
    rw [hexp_log] at h3
    exact h3
  rw [hlog.deriv, estIntrinsicDim_def]
  ring

/-- Nonnegativity of `estIntrinsicDim L eta z` for all `L` and `0 ≤ eta`. -/
theorem estIntrinsicDim_nonneg {V : Type*} [SeminormedAddCommGroup V]
    (L : ℝ) {eta : ℝ} (heta : 0 ≤ eta) {N : ℕ} (z : Fin N → V) :
    0 ≤ estIntrinsicDim L eta z := by
  rcases eq_or_lt_of_le heta with rfl | heta_pos
  · simp [estIntrinsicDim_def]
  by_cases hN : N = 0
  · subst hN
    simp [estIntrinsicDim_def, modelSelSum_def]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  by_cases hL : L = 0
  · subst hL
    have hconst : (fun s : ℝ ↦ modelSelSum 0 s z) =
        fun _ ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) := by
      ext s; simp [modelSelSum_def]
    rw [estIntrinsicDim_def, hconst, deriv_const]
    simp
  rw [estIntrinsicDim_eq_div hL heta_pos.ne' hNpos z]
  refine div_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg (modelSelKernel_pos L eta (z i) (z j)).le
      (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (mul_nonneg (sq_nonneg L) heta_pos.le))
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      (modelSelKernel_pos L eta (z i) (z j)).le

/-- Strict positivity of `estIntrinsicDim L eta z` when `0 < L`, `0 < eta`, and
`∃ i j, z i ≠ z j`. -/
theorem estIntrinsicDim_pos {V : Type*} [NormedAddCommGroup V] {L eta : ℝ}
    (hL : 0 < L) (heta : 0 < eta) {N : ℕ} (z : Fin N → V) (hdistinct : ∃ i j, z i ≠ z j) :
    0 < estIntrinsicDim L eta z := by
  obtain ⟨i₀, j₀, hij⟩ := hdistinct
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ⟨i₀⟩
  rw [estIntrinsicDim_def]
  exact div_pos
    (mul_pos (mul_pos zero_lt_two heta) (deriv_modelSelSum_pos hL heta z ⟨i₀, j₀, hij⟩))
    (modelSelSum_pos L eta hN z)

/-- Positivity of `manifoldEpsInit d_z L etaStar dStar` under positive parameters. -/
theorem manifoldEpsInit_pos {d_z : ℕ} (hd_z : 0 < d_z) {L etaStar : ℝ}
    (hL : 0 < L) (heta : 0 < etaStar) (dStar : ℝ) :
    0 < manifoldEpsInit d_z L etaStar dStar := by
  rw [manifoldEpsInit_def]
  have hd : (0 : ℝ) < (d_z : ℝ) := Nat.cast_pos.mpr hd_z
  exact mul_pos (div_pos (by norm_num) (mul_pos zero_lt_two hd))
    (Real.rpow_pos_of_pos (mul_pos (sq_pos_of_pos hL) heta) _)

/-- Positivity of `chaoticEpsInit L etaStar` when `0 < L` and `0 < etaStar`. -/
theorem chaoticEpsInit_pos {L etaStar : ℝ} (hL : 0 < L) (heta : 0 < etaStar) :
    0 < chaoticEpsInit L etaStar := by
  rw [chaoticEpsInit_def]
  positivity

/-- The reference pair `(epsStar, lamStar)` belongs to `hyperparamWindow` whenever
`0 ≤ epsStar`, `0 < dEps ≤ 1`, `0 ≤ lamStar`, and `0 < dLam ≤ 1`. -/
theorem mem_hyperparamWindow_self {epsStar lamStar dEps dLam : ℝ}
    (heps : 0 ≤ epsStar) (hdEps_pos : 0 < dEps) (hdEps_le : dEps ≤ 1)
    (hlam : 0 ≤ lamStar) (hdLam_pos : 0 < dLam) (hdLam_le : dLam ≤ 1) :
    (epsStar, lamStar) ∈ hyperparamWindow epsStar lamStar dEps dLam := by
  rw [mem_hyperparamWindow_iff]
  refine ⟨⟨?_, ?_⟩, le_rfl, ?_⟩
  · calc epsStar * dEps ≤ epsStar * 1 := mul_le_mul_of_nonneg_left hdEps_le heps
      _ = epsStar := mul_one epsStar
  · calc epsStar = epsStar / 1 := (div_one epsStar).symm
      _ ≤ epsStar / dEps := div_le_div_of_nonneg_left heps hdEps_pos hdEps_le
  · calc lamStar = lamStar / 1 := (div_one lamStar).symm
      _ ≤ lamStar / dLam := div_le_div_of_nonneg_left hlam hdLam_pos hdLam_le

/-- Nonemptiness of `hyperparamWindow`. -/
theorem hyperparamWindow_nonempty {epsStar lamStar dEps dLam : ℝ}
    (heps : 0 ≤ epsStar) (hdEps_pos : 0 < dEps) (hdEps_le : dEps ≤ 1)
    (hlam : 0 ≤ lamStar) (hdLam_pos : 0 < dLam) (hdLam_le : dLam ≤ 1) :
    (hyperparamWindow epsStar lamStar dEps dLam).Nonempty :=
  ⟨(epsStar, lamStar),
    mem_hyperparamWindow_self heps hdEps_pos hdEps_le hlam hdLam_pos hdLam_le⟩

/-- Nonemptiness of the default hyperparameter window with `Δε = 10⁻²` and `Δλ = 10⁻⁴`. -/
theorem hyperparamWindow_default_nonempty {epsStar lamStar : ℝ}
    (heps : 0 ≤ epsStar) (hlam : 0 ≤ lamStar) :
    (hyperparamWindow epsStar lamStar ((10 : ℝ) ^ (-2 : ℤ)) ((10 : ℝ) ^ (-4 : ℤ))).Nonempty :=
  hyperparamWindow_nonempty heps (by norm_num) (by norm_num) hlam (by norm_num) (by norm_num)

end ModelSelection

/-! ### 6. Concrete Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Concrete two-point RBF Gram matrix on `![!₂[0, 0], !₂[1, 0]]` is positive semidefinite
(and even strictly positive definite with nugget `1`). -/
theorem witness_rbf_finTwo_posSemidef_and_nugget_posDef :
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[(0 : ℝ), 0], !₂[1, 0]]
    (gramMatrix (rbfKernel 1) z).PosSemidef ∧
      (gramMatrix (rbfKernel 1) z + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  intro z
  exact ⟨gramMatrix_rbfKernel_posSemidef one_pos z,
    gramMatrix_rbfKernel_add_smul_one_posDef one_pos one_pos z⟩

/-- Concrete two-point Diffusion Maps Gram matrix on `![!₂[0, 0], !₂[1, 0]]` is positive
semidefinite and becomes strictly positive definite when regularized by a positive nugget. -/
theorem witness_dm_finTwo_posSemidef_and_nugget_posDef :
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[(0 : ℝ), 0], !₂[1, 0]]
    (gramMatrix (dmKernel 1 z) z).PosSemidef ∧
      (gramMatrix (dmKernel 1 z) z + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  intro z
  exact ⟨gramMatrix_dmKernel_posSemidef one_pos (by decide) z,
    gramMatrix_dmKernel_add_smul_one_posDef one_pos (by decide) one_pos z⟩

/-- Concrete two-point similarity identity and eigenvalue `1` witness on `![!₂[0, 0], !₂[1, 0]]`.
-/
theorem witness_dm_finTwo_similarity_and_eigOne :
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[(0 : ℝ), 0], !₂[1, 0]]
    let D_sqrt : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun i ↦ Real.sqrt (dmQHat 1 z (z i)))
    let D_inv_sqrt : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun i ↦ (Real.sqrt (dmQHat 1 z (z i)))⁻¹)
    let K_scaled : Matrix (Fin 2) (Fin 2) ℝ := ((2 : ℕ) : ℝ)⁻¹ • gramMatrix (dmKernel 1 z) z
    K_scaled = D_sqrt * dmTransition 1 z * D_inv_sqrt ∧
      K_scaled *ᵥ (fun i ↦ Real.sqrt (dmQHat 1 z (z i))) =
        (fun i ↦ Real.sqrt (dmQHat 1 z (z i))) ∧
      (1 : ℝ) ∈ Set.range
        (inv_card_smul_gramMatrix_dmKernel_isHermitian (V := EuclideanSpace ℝ (Fin 2))
          1 z).eigenvalues := by
  intro z D_sqrt D_inv_sqrt K_scaled
  refine ⟨inv_card_smul_gramMatrix_dmKernel_eq_conj 1 (by decide) z,
    inv_card_smul_gramMatrix_dmKernel_mulVec_sqrt_dmQHat 1 (by decide) z,
    one_mem_range_eigenvalues_inv_card_smul_gramMatrix_dmKernel 1 (by decide) z _⟩

/-- Concrete two-point Appendix A intrinsic-dimension witness: `0 < estIntrinsicDim 1 1 z` on
`z = ![!₂[0, 0], !₂[1, 0]]`. -/
theorem witness_estIntrinsicDim_finTwo_pos :
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[(0 : ℝ), 0], !₂[1, 0]]
    0 < estIntrinsicDim 1 1 z := by
  intro z
  refine estIntrinsicDim_pos one_pos one_pos z ⟨0, 1, ?_⟩
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp [z] at h0

/-- Concrete Pythagorean witness for `concatState` and strict KRR minimization witness on
`![!₂[0, 0], !₂[1, 0]]`. -/
theorem witness_concatState_and_krrRegObj :
    ‖concatState (!₂[(3 : ℝ)] : EuclideanSpace ℝ (Fin 1))
        (!₂[(4 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 25 ∧
      let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[(0 : ℝ), 0], !₂[1, 0]]
      let K := gramMatrix (rbfKernel 1) z
      let y_col : Fin 2 → ℝ := ![1, 2]
      IsLeast (Set.range (krrRegObj K 1 y_col))
        (krrRegObj K 1 y_col ((K + (1 : ℝ) • 1)⁻¹ *ᵥ y_col)) := by
  refine ⟨?_, ?_⟩
  · have hx : ‖(!₂[(3 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 9 := by
      rw [PiLp.norm_sq_eq_of_L2]; norm_num
    have hy : ‖(!₂[(4 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 16 := by
      rw [PiLp.norm_sq_eq_of_L2]; norm_num
    rw [norm_concatState_sq, hx, hy]; norm_num
  · intro z K y_col
    exact isLeast_krrRegObj (gramMatrix_rbfKernel_posSemidef one_pos z) one_pos y_col

end Witnesses

end Papers.arxiv_2610_02564
