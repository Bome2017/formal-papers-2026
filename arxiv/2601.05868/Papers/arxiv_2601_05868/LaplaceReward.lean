module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaichen Shen, Peng Chen, "Sequential
   Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
   Reinforcement Learning", arXiv:2601.05868 (v1), https://arxiv.org/abs/2601.05868.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Analysis.Matrix.CongruenceDiag
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Scalable Laplace, Low-Rank Hessian, and D-Optimality Reward Approximations

This module formalizes Section 4 of
Kaichen Shen and Peng Chen, *Sequential Bayesian Optimal Experimental Design in Infinite Dimensions
via Policy Gradient Reinforcement Learning* (`arXiv:2601.05868v1`), under standard Lean axioms:
nodal Lagrange FEM expansion and Matérn ($\alpha = 2$) prior covariance, discrete MAP optimization
and Gauss–Newton Hessian exactness, generalized $(\mathbf{H}_{\mathrm{GN}},
\mathbf{C}_{\mathrm{prior}}^{-1})$ spectral decomposition and low-rank posterior covariance Loewner
bounds, spectral D-optimality determinant identities, truncation bounds, sequential log-determinant
telescoping, linear-Gaussian expected KL divergence equivalence, and a non-degenerate `d_m = 2`
benchmark.

## Main declarations

- **FEM & Matérn prior**: `femExpansion`, `IsNodalLagrangeBasis`,
  `IsNodalLagrangeBasis.femExpansion_nodal`, `IsNodalLagrangeBasis.injective_femExpansion`,
  `IsNodalLagrangeBasis.linearIndependent`, `maternCovAlphaTwo`, `isSymm_maternCovAlphaTwo`,
  `posDef_maternCovAlphaTwo`, `inv_maternCovAlphaTwo`, `discretePtoMap`, `jacobianMatrix`,
  `hessianMatrix`, `jacobianMatrix_discretePtoMap`.
- **MAP & Gauss–Newton**: `quadForm`, `discreteMapCost`, `discreteMapCost_nonneg`,
  `discreteMapCost_le_iff_exp_neg_le`, `gaussNewtonHessian`, `isSymm_gaussNewtonHessian`,
  `posSemidef_gaussNewtonHessian`, `laplacePostCov`, `posDef_laplacePostCov`, `affineMapPoint`,
  `discreteMapCost_affine_eq_add_quadForm`, `discreteMapCost_affineMapPoint_lt_of_ne`,
  `hessianMatrix_discreteMapCost_eq`, `hessianMatrix_discreteMapCost_eq_of_zero_residual`,
  `hessianMatrix_discreteMapCost_affine`.
- **Generalized spectrum & low-rank covariance**: `generalizedEigenvalue_nonneg`,
  `exists_sorted_isPencilEigenbasis`, `lowRankPostCov`, `lowRankPostCov_full_eq_inv_add`,
  `posDef_lowRankPostCov_castLE`, `inv_add_le_lowRankPostCov_castLE`,
  `lowRankPostCov_castLE_le_prior`, `diag_inv_add_le_lowRankPostCov_castLE_le_prior`,
  `lowRankPostCov_castLE_eq_inv_add_of_tail_zero`.
- **D-optimality, telescoping & expected KL**: `covDOptimality`, `spectralDOptimality`,
  `covDOptimality_inv_add_eq_spectralDOptimality`,
  `covDOptimality_lowRankPostCov_castLE_eq_spectralDOptimality`,
  `covDOptimality_sub_spectralDOptimality_castLE_nonneg`,
  `covDOptimality_sub_spectralDOptimality_castLE_le_log`,
  `covDOptimality_sub_spectralDOptimality_castLE_le_lam`, `sum_covDOptimality_telescope`,
  `gaussianKLFormula`, `gaussianKLFormula_eq_toReal_klDiv`, `gaussianKLFormula_nonneg`,
  `linearMarginalDataCov`, `linearGaussianPostCov`, `linearGaussianPostMean`,
  `linearMarginalDataMeasure`, `integral_gaussianKLFormula_linearMarginalDataMeasure`,
  `integral_toReal_klDiv_linearMarginalDataMeasure`, `benchmark_fin_two_laplace_dOpt`.

## Source correspondence

From `main-r1.tex`, Section 4 (lines 378–445):
- Subsection 4.1 (`\label{subsection: High-fidelity discretization}`,
  `\eqref{eq: parameter discretization}`): `femExpansion`, `IsNodalLagrangeBasis`,
  `maternCovAlphaTwo`, `discretePtoMap`.
- Subsection 4.2 (`\label{subsection: Laplace approximation of the posterior distribution}`,
  `\eqref{eq: Laplace approximation}`–`\eqref{eq: low rank covariance}`): `discreteMapCost`,
  `affineMapPoint`, `gaussNewtonHessian`, `laplacePostCov`, `hessianMatrix_discreteMapCost_eq`,
  `generalizedEigenvalue_nonneg`, `exists_sorted_isPencilEigenbasis`, `lowRankPostCov`.
- Subsection 4.3 (`\label{subsection: Computation of the reward function}`,
  `\eqref{eq: D-optimality computation}`): `covDOptimality`, `spectralDOptimality`,
  `covDOptimality_inv_add_eq_spectralDOptimality`,
  `covDOptimality_lowRankPostCov_castLE_eq_spectralDOptimality`, `sum_covDOptimality_telescope`,
  `gaussianKLFormula`, `integral_gaussianKLFormula_linearMarginalDataMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ContDiff InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_05868

/-! ### 1. High-Fidelity FEM Discretization, Matérn Prior Covariance, and Discrete PtO Map -/

section FemDiscretization
variable {Ω_dom : Type*} {d_m d_u d_y : ℕ}

/-- Finite element parameter expansion $\hat{m}(x) = \sum_{j} m_j \phi_j(x)$. -/
def femExpansion (ϕ : Fin d_m → Ω_dom → ℝ) (m : Fin d_m → ℝ) (x : Ω_dom) : ℝ :=
  ∑ j : Fin d_m, m j * ϕ j x
/-- Function-level unfolding of `femExpansion`. -/
theorem femExpansion_def (ϕ : Fin d_m → Ω_dom → ℝ) (m : Fin d_m → ℝ) :
    femExpansion ϕ m = fun x ↦ ∑ j : Fin d_m, m j * ϕ j x := by rfl
/-- Pointwise evaluation of `femExpansion`. -/
@[simp, grind =] theorem femExpansion_apply (ϕ : Fin d_m → Ω_dom → ℝ) (m : Fin d_m → ℝ)
    (x : Ω_dom) : femExpansion ϕ m x = ∑ j : Fin d_m, m j * ϕ j x := by rfl
/-- Additivity of `femExpansion` in the nodal coefficient vector. -/
theorem femExpansion_add (ϕ : Fin d_m → Ω_dom → ℝ) (m₁ m₂ : Fin d_m → ℝ) :
    femExpansion ϕ (m₁ + m₂) = femExpansion ϕ m₁ + femExpansion ϕ m₂ := by
  ext x; simp only [femExpansion_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
/-- Scalar homogeneity of `femExpansion` in the nodal coefficient vector. -/
theorem femExpansion_smul (ϕ : Fin d_m → Ω_dom → ℝ) (c : ℝ) (m : Fin d_m → ℝ) :
    femExpansion ϕ (c • m) = c • femExpansion ϕ m := by
  ext x; simp only [femExpansion_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
/-- Nodal Lagrange Kronecker delta property $\phi_j(v_{j'}) = \delta_{jj'}$. -/
def IsNodalLagrangeBasis (v : Fin d_m → Ω_dom) (ϕ : Fin d_m → Ω_dom → ℝ) : Prop :=
  ∀ j j' : Fin d_m, ϕ j (v j') = if j = j' then 1 else 0
/-- Definitional unfolding of `IsNodalLagrangeBasis`. -/
theorem isNodalLagrangeBasis_def (v : Fin d_m → Ω_dom) (ϕ : Fin d_m → Ω_dom → ℝ) :
    IsNodalLagrangeBasis v ϕ = ∀ j j' : Fin d_m, ϕ j (v j') = if j = j' then 1 else 0 := by rfl
/-- Equivalence characterization of `IsNodalLagrangeBasis`. -/
@[simp, grind =] theorem isNodalLagrangeBasis_iff {v : Fin d_m → Ω_dom}
    {ϕ : Fin d_m → Ω_dom → ℝ} :
    IsNodalLagrangeBasis v ϕ ↔ ∀ j j' : Fin d_m, ϕ j (v j') = if j = j' then 1 else 0 := by rfl
/-- Nodal coefficient recovery: evaluating `femExpansion ϕ m` at vertex `v j'` recovers `m j'`. -/
theorem IsNodalLagrangeBasis.femExpansion_nodal {v : Fin d_m → Ω_dom} {ϕ : Fin d_m → Ω_dom → ℝ}
    (h : IsNodalLagrangeBasis v ϕ) (m : Fin d_m → ℝ) (j' : Fin d_m) :
    femExpansion ϕ m (v j') = m j' := by rw [femExpansion_apply]; simp [h _ j']
/-- A nodal Lagrange basis induces an injective finite element expansion map `femExpansion ϕ`. -/
theorem IsNodalLagrangeBasis.injective_femExpansion {v : Fin d_m → Ω_dom}
    {ϕ : Fin d_m → Ω_dom → ℝ} (h : IsNodalLagrangeBasis v ϕ) :
    Function.Injective (femExpansion ϕ) := by
  intro m₁ m₂ hm; ext j'
  have heval := congrFun hm (v j')
  rwa [h.femExpansion_nodal, h.femExpansion_nodal] at heval
/-- Any nodal Lagrange basis `ϕ : Fin d_m → Ω_dom → ℝ` is linearly independent over `ℝ`. -/
theorem IsNodalLagrangeBasis.linearIndependent {v : Fin d_m → Ω_dom} {ϕ : Fin d_m → Ω_dom → ℝ}
    (h : IsNodalLagrangeBasis v ϕ) : LinearIndependent ℝ ϕ := by
  rw [Fintype.linearIndependent_iff]; intro c hc j'
  have heval : (∑ j : Fin d_m, c j • ϕ j) (v j') = 0 := by rw [hc]; rfl
  have hsum : (∑ j : Fin d_m, c j • ϕ j) (v j') = femExpansion ϕ c (v j') := by
    simp [femExpansion_apply]
  rwa [hsum, h.femExpansion_nodal] at heval
/-- Discretized Matérn prior covariance $\mathbf{A}^{-1} \mathbf{M} \mathbf{A}^{-1}$ ($\alpha = 2$).
-/
def maternCovAlphaTwo (A M : Matrix (Fin d_m) (Fin d_m) ℝ) : Matrix (Fin d_m) (Fin d_m) ℝ :=
  A⁻¹ * M * A⁻¹
/-- Definitional unfolding of `maternCovAlphaTwo`. -/
theorem maternCovAlphaTwo_def (A M : Matrix (Fin d_m) (Fin d_m) ℝ) :
    maternCovAlphaTwo A M = A⁻¹ * M * A⁻¹ := by rfl
/-- Symmetry of `maternCovAlphaTwo A M` for symmetric `A` and positive-definite `M`. -/
theorem isSymm_maternCovAlphaTwo {A M : Matrix (Fin d_m) (Fin d_m) ℝ}
    (hA : A.IsSymm) (hM : M.PosDef) : (maternCovAlphaTwo A M).IsSymm := by
  have hAinv : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA.eq]
  rw [maternCovAlphaTwo_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hAinv,
    hM.isHermitian.isSymm.eq, Matrix.mul_assoc]
/-- Positive definiteness of `maternCovAlphaTwo A M` under `A.IsSymm`, `IsUnit A.det`, `M.PosDef`.
-/
theorem posDef_maternCovAlphaTwo {A M : Matrix (Fin d_m) (Fin d_m) ℝ}
    (hA_symm : A.IsSymm) (hA_det : IsUnit A.det) (hM : M.PosDef) :
    (maternCovAlphaTwo A M).PosDef := by
  have hAinv_conj : (A⁻¹)ᴴ = A⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hA_symm.eq]
  have hinj : Function.Injective (fun v : Fin d_m → ℝ ↦ v ᵥ* A⁻¹) := by
    intro u w huw; dsimp only at huw
    calc u = u ᵥ* (A⁻¹ * A) := by rw [Matrix.nonsing_inv_mul A hA_det, Matrix.vecMul_one]
      _ = (w ᵥ* A⁻¹) ᵥ* A := by rw [← Matrix.vecMul_vecMul, huw]
      _ = w := by rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A hA_det, Matrix.vecMul_one]
  simpa only [maternCovAlphaTwo_def, hAinv_conj] using
    hM.mul_mul_conjTranspose_same (B := A⁻¹) hinj
/-- Precision matrix identity `(maternCovAlphaTwo A M)⁻¹ = A * M⁻¹ * A`. -/
theorem inv_maternCovAlphaTwo {A M : Matrix (Fin d_m) (Fin d_m) ℝ}
    (hA_det : IsUnit A.det) (hM : M.PosDef) : (maternCovAlphaTwo A M)⁻¹ = A * M⁻¹ * A := by
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  refine Matrix.inv_eq_left_inv ?_
  calc (A * M⁻¹ * A) * (A⁻¹ * M * A⁻¹)
      = A * M⁻¹ * (A * A⁻¹) * M * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * (M⁻¹ * M) * A⁻¹ := by
        rw [Matrix.mul_nonsing_inv A hA_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.nonsing_inv_mul M hM_det, Matrix.mul_one, Matrix.mul_nonsing_inv A hA_det]
/-- Discretized parameter-to-observable map $\mathbf{B}_k \mathbf{u}_k(\mathbf{m})$. -/
def discretePtoMap (B_k : Matrix (Fin d_y) (Fin d_u) ℝ)
    (u_k : (Fin d_m → ℝ) → (Fin d_u → ℝ)) (m : Fin d_m → ℝ) : Fin d_y → ℝ := B_k *ᵥ u_k m
/-- Definitional unfolding of `discretePtoMap`. -/
theorem discretePtoMap_def (B_k : Matrix (Fin d_y) (Fin d_u) ℝ)
    (u_k : (Fin d_m → ℝ) → (Fin d_u → ℝ)) : discretePtoMap B_k u_k = fun m ↦ B_k *ᵥ u_k m := by rfl
/-- Pointwise evaluation of `discretePtoMap`. -/
@[simp, grind =] theorem discretePtoMap_apply (B_k : Matrix (Fin d_y) (Fin d_u) ℝ)
    (u_k : (Fin d_m → ℝ) → (Fin d_u → ℝ)) (m : Fin d_m → ℝ) :
    discretePtoMap B_k u_k m = B_k *ᵥ u_k m := by rfl
/-- Jacobian matrix $\nabla_{\mathbf{m}} \mathbf{G}(\mathbf{m}_0)$ along standard basis vectors. -/
def jacobianMatrix {d_out : ℕ} (G : (Fin d_m → ℝ) → (Fin d_out → ℝ)) (m₀ : Fin d_m → ℝ) :
    Matrix (Fin d_out) (Fin d_m) ℝ := Matrix.of fun i j ↦ fderiv ℝ G m₀ (Pi.single j 1) i
/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {d_out : ℕ} (G : (Fin d_m → ℝ) → (Fin d_out → ℝ)) (m₀ : Fin d_m → ℝ) :
    jacobianMatrix G m₀ = Matrix.of fun i j ↦ fderiv ℝ G m₀ (Pi.single j 1) i := by rfl
/-- Entrywise evaluation of `jacobianMatrix`. -/
@[simp, grind =] theorem jacobianMatrix_apply {d_out : ℕ} (G : (Fin d_m → ℝ) → (Fin d_out → ℝ))
    (m₀ : Fin d_m → ℝ) (i : Fin d_out) (j : Fin d_m) :
    jacobianMatrix G m₀ i j = fderiv ℝ G m₀ (Pi.single j 1) i := by rfl
/-- Hessian matrix $\nabla^2_{\mathbf{m}} f(\mathbf{m}_0)$ on standard basis vectors. -/
def hessianMatrix (f : (Fin d_m → ℝ) → ℝ) (m₀ : Fin d_m → ℝ) : Matrix (Fin d_m) (Fin d_m) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ f) m₀ (Pi.single i 1) (Pi.single j 1)
/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def (f : (Fin d_m → ℝ) → ℝ) (m₀ : Fin d_m → ℝ) :
    hessianMatrix f m₀ =
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ f) m₀ (Pi.single i 1) (Pi.single j 1) := by rfl
/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp, grind =] theorem hessianMatrix_apply (f : (Fin d_m → ℝ) → ℝ) (m₀ : Fin d_m → ℝ)
    (i j : Fin d_m) :
    hessianMatrix f m₀ i j = fderiv ℝ (fderiv ℝ f) m₀ (Pi.single i 1) (Pi.single j 1) := by rfl
/-- Jacobian chain rule for `discretePtoMap B_k u_k` at a differentiable point `m₀`. -/
theorem jacobianMatrix_discretePtoMap (B_k : Matrix (Fin d_y) (Fin d_u) ℝ)
    {u_k : (Fin d_m → ℝ) → (Fin d_u → ℝ)} {m₀ : Fin d_m → ℝ}
    (hu : DifferentiableAt ℝ u_k m₀) :
    jacobianMatrix (discretePtoMap B_k u_k) m₀ = B_k * jacobianMatrix u_k m₀ := by
  let L : (Fin d_u → ℝ) →L[ℝ] (Fin d_y → ℝ) := (Matrix.mulVecLin B_k).toContinuousLinearMap
  have hcomp : HasFDerivAt (discretePtoMap B_k u_k) (L.comp (fderiv ℝ u_k m₀)) m₀ :=
    L.hasFDerivAt.comp m₀ hu.hasFDerivAt
  ext i j; rw [jacobianMatrix_apply, hcomp.fderiv]
  simp [L, Matrix.mul_apply, Matrix.mulVec, dotProduct]

end FemDiscretization

/-! ### 2. Matrix Quadratic Forms, Discrete MAP Optimization, and Gauss–Newton Hessian -/

section LaplaceAndGaussNewton
private lemma dotProduct_mulVec_left {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : n → ℝ) (w : m → ℝ) : (A *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
/-- Matrix quadratic form $x^\top W x = x \cdot (W x)$ for `W : Matrix ι ι ℝ` and `x : ι → ℝ`. -/
def quadForm {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := dotProduct x (W *ᵥ x)
/-- Definitional unfolding of `quadForm`. -/
theorem quadForm_def {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm W x = dotProduct x (W *ᵥ x) := by rfl
/-- Zero vector yields zero quadratic form. -/
@[simp, grind =] theorem quadForm_zero_right {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) :
    quadForm W 0 = 0 := by simp [quadForm_def]
/-- Evenness `quadForm W (-x) = quadForm W x`. -/
@[simp, grind =] theorem quadForm_neg {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm W (-x) = quadForm W x := by
  rw [quadForm_def, quadForm_def, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
/-- Polarization expansion of `quadForm W (x + y)` for symmetric `W`. -/
theorem quadForm_add_of_isSymm {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (x y : ι → ℝ) : quadForm W (x + y) = quadForm W x + 2 * (y ⬝ᵥ (W *ᵥ x)) + quadForm W y := by
  have hcross : x ⬝ᵥ (W *ᵥ y) = y ⬝ᵥ (W *ᵥ x) := by
    rw [dotProduct_comm, dotProduct_mulVec_left, hW.eq]
  rw [quadForm_def, quadForm_def, quadForm_def, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, hcross]; ring
/-- Polarization expansion of `quadForm W (x - y)` for symmetric `W`. -/
theorem quadForm_sub_of_isSymm {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (x y : ι → ℝ) : quadForm W (x - y) = quadForm W x - 2 * (y ⬝ᵥ (W *ᵥ x)) + quadForm W y := by
  rw [sub_eq_add_neg, quadForm_add_of_isSymm hW, neg_dotProduct, quadForm_neg]; ring
/-- Nonnegativity of `quadForm W x` when `W.PosSemidef`. -/
theorem quadForm_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) (x : ι → ℝ) : 0 ≤ quadForm W x := by
  simpa only [quadForm_def, star_trivial] using hW.dotProduct_mulVec_nonneg x
/-- Strict positivity of `quadForm W x` for `W.PosDef` and `x ≠ 0`. -/
theorem quadForm_pos_of_posDef {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ}
    (hW : W.PosDef) {x : ι → ℝ} (hx : x ≠ 0) : 0 < quadForm W x := by
  simpa only [quadForm_def, star_trivial] using hW.dotProduct_mulVec_pos hx
/-- Identification of `quadForm W x.ofLp` with `⟪x, W.toEuclideanLin x⟫_ℝ`. -/
theorem quadForm_eq_inner_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadForm W x.ofLp = ⟪x, W.toEuclideanLin x⟫_ℝ := by
  rw [quadForm_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

variable {d_m d_y K : ℕ}

/-- Discrete MAP negative log-posterior cost functional over `active : Finset (Fin K)`. -/
def discreteMapCost (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (F : Fin K → (Fin d_m → ℝ) → (Fin d_y → ℝ)) (y : Fin K → Fin d_y → ℝ)
    (active : Finset (Fin K)) (m : Fin d_m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ k ∈ active, quadForm Γ_noise⁻¹ (y k - F k m)) +
    (1 / 2 : ℝ) * quadForm C_prior⁻¹ (m - m_prior)
/-- Definitional unfolding of `discreteMapCost`. -/
theorem discreteMapCost_def (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (F : Fin K → (Fin d_m → ℝ) → (Fin d_y → ℝ)) (y : Fin K → Fin d_y → ℝ)
    (active : Finset (Fin K)) (m : Fin d_m → ℝ) :
    discreteMapCost Γ_noise C_prior m_prior F y active m =
      (1 / 2 : ℝ) * (∑ k ∈ active, quadForm Γ_noise⁻¹ (y k - F k m)) +
        (1 / 2 : ℝ) * quadForm C_prior⁻¹ (m - m_prior) := by rfl
/-- Nonnegativity of `discreteMapCost` for positive-definite `Γ_noise` and `C_prior`. -/
theorem discreteMapCost_nonneg {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} (hΓ : Γ_noise.PosDef) (hC : C_prior.PosDef)
    (m_prior : Fin d_m → ℝ) (F : Fin K → (Fin d_m → ℝ) → (Fin d_y → ℝ))
    (y : Fin K → Fin d_y → ℝ) (active : Finset (Fin K)) (m : Fin d_m → ℝ) :
    0 ≤ discreteMapCost Γ_noise C_prior m_prior F y active m := by
  rw [discreteMapCost_def]
  have h1 := Finset.sum_nonneg fun k (_ : k ∈ active) ↦
    quadForm_nonneg_of_posSemidef hΓ.inv.posSemidef (y k - F k m)
  linarith [quadForm_nonneg_of_posSemidef hC.inv.posSemidef (m - m_prior)]
/-- Order reversal equivalence between `discreteMapCost` and `Real.exp (-discreteMapCost ...)`. -/
theorem discreteMapCost_le_iff_exp_neg_le (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (F : Fin K → (Fin d_m → ℝ) → (Fin d_y → ℝ)) (y : Fin K → Fin d_y → ℝ)
    (active : Finset (Fin K)) (m₁ m₂ : Fin d_m → ℝ) :
    discreteMapCost Γ_noise C_prior m_prior F y active m₁ ≤
      discreteMapCost Γ_noise C_prior m_prior F y active m₂ ↔
    Real.exp (-discreteMapCost Γ_noise C_prior m_prior F y active m₂) ≤
      Real.exp (-discreteMapCost Γ_noise C_prior m_prior F y active m₁) := by
  rw [Real.exp_le_exp, neg_le_neg_iff]
/-- Gauss–Newton data-misfit Hessian $\sum_{k \in \mathrm{active}} \mathbf{J}_{F,k}^\top
\boldsymbol{\Gamma}_{\mathrm{noise}}^{-1} \mathbf{J}_{F,k}$. -/
def gaussNewtonHessian (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (JF : Fin K → Matrix (Fin d_y) (Fin d_m) ℝ)
    (active : Finset (Fin K)) : Matrix (Fin d_m) (Fin d_m) ℝ :=
  ∑ k ∈ active, (JF k)ᵀ * Γ_noise⁻¹ * JF k
/-- Definitional unfolding of `gaussNewtonHessian`. -/
theorem gaussNewtonHessian_def (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (JF : Fin K → Matrix (Fin d_y) (Fin d_m) ℝ) (active : Finset (Fin K)) :
    gaussNewtonHessian Γ_noise JF active = ∑ k ∈ active, (JF k)ᵀ * Γ_noise⁻¹ * JF k := by rfl
/-- Symmetry of `gaussNewtonHessian Γ_noise JF active` for positive-definite `Γ_noise`. -/
theorem isSymm_gaussNewtonHessian {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    (hΓ : Γ_noise.PosDef) (JF : Fin K → Matrix (Fin d_y) (Fin d_m) ℝ)
    (active : Finset (Fin K)) : (gaussNewtonHessian Γ_noise JF active).IsSymm := by
  have hΓinv : (Γ_noise⁻¹)ᵀ = Γ_noise⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hΓ.isHermitian.isSymm.eq]
  rw [gaussNewtonHessian_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΓinv,
    Matrix.mul_assoc]
/-- Quadratic form of `gaussNewtonHessian` equals the sum of weighted Jacobian norms. -/
theorem quadForm_gaussNewtonHessian (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (JF : Fin K → Matrix (Fin d_y) (Fin d_m) ℝ) (active : Finset (Fin K)) (v : Fin d_m → ℝ) :
    quadForm (gaussNewtonHessian Γ_noise JF active) v =
      ∑ k ∈ active, quadForm Γ_noise⁻¹ (JF k *ᵥ v) := by
  rw [quadForm_def, gaussNewtonHessian_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [quadForm_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec_left]
/-- Positive semidefiniteness of `gaussNewtonHessian Γ_noise JF active` under `Γ_noise.PosDef`. -/
theorem posSemidef_gaussNewtonHessian {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    (hΓ : Γ_noise.PosDef) (JF : Fin K → Matrix (Fin d_y) (Fin d_m) ℝ)
    (active : Finset (Fin K)) : (gaussNewtonHessian Γ_noise JF active).PosSemidef := by
  rw [gaussNewtonHessian_def]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun k _ ↦ ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΓ.inv.posSemidef.conjTranspose_mul_mul_same (JF k)
/-- Positive definiteness of `gaussNewtonHessian Γ_noise JF active + C_prior⁻¹`. -/
theorem posDef_gaussNewtonHessian_add_inv {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} (hΓ : Γ_noise.PosDef) (hC : C_prior.PosDef)
    (JF : Fin K → Matrix (Fin d_y) (Fin d_m) ℝ) (active : Finset (Fin K)) :
    (gaussNewtonHessian Γ_noise JF active + C_prior⁻¹).PosDef := by
  rw [add_comm]; exact hC.inv.add_posSemidef (posSemidef_gaussNewtonHessian hΓ JF active)
/-- Laplace posterior covariance $(H_{\mathrm{GN}} + C_{\mathrm{prior}}^{-1})^{-1}$. -/
def laplacePostCov (C_prior H_GN : Matrix (Fin d_m) (Fin d_m) ℝ) : Matrix (Fin d_m) (Fin d_m) ℝ :=
  (H_GN + C_prior⁻¹)⁻¹
/-- Definitional unfolding of `laplacePostCov`. -/
theorem laplacePostCov_def (C_prior H_GN : Matrix (Fin d_m) (Fin d_m) ℝ) :
    laplacePostCov C_prior H_GN = (H_GN + C_prior⁻¹)⁻¹ := by rfl
/-- Positive definiteness of `H_GN + C_prior⁻¹` and `laplacePostCov C_prior H_GN`. -/
theorem posDef_laplacePostCov {C_prior H_GN : Matrix (Fin d_m) (Fin d_m) ℝ}
    (hC : C_prior.PosDef) (hH : H_GN.PosSemidef) :
    (H_GN + C_prior⁻¹).PosDef ∧ (laplacePostCov C_prior H_GN).PosDef := by
  have hsum : (H_GN + C_prior⁻¹).PosDef := by rw [add_comm]; exact hC.inv.add_posSemidef hH
  exact ⟨hsum, hsum.inv⟩
/-- Closed-form MAP point for an affine forward model $\mathbf{L}_k \mathbf{m} + \mathbf{c}^{(k)}$.
-/
def affineMapPoint (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (L : Fin K → Matrix (Fin d_y) (Fin d_m) ℝ) (c : Fin K → Fin d_y → ℝ)
    (y : Fin K → Fin d_y → ℝ) (active : Finset (Fin K)) : Fin d_m → ℝ :=
  (gaussNewtonHessian Γ_noise L active + C_prior⁻¹)⁻¹ *ᵥ
    (C_prior⁻¹ *ᵥ m_prior + ∑ k ∈ active, (L k)ᵀ *ᵥ (Γ_noise⁻¹ *ᵥ (y k - c k)))
/-- Definitional unfolding of `affineMapPoint`. -/
theorem affineMapPoint_def (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (L : Fin K → Matrix (Fin d_y) (Fin d_m) ℝ) (c : Fin K → Fin d_y → ℝ)
    (y : Fin K → Fin d_y → ℝ) (active : Finset (Fin K)) :
    affineMapPoint Γ_noise C_prior m_prior L c y active =
      (gaussNewtonHessian Γ_noise L active + C_prior⁻¹)⁻¹ *ᵥ
        (C_prior⁻¹ *ᵥ m_prior + ∑ k ∈ active, (L k)ᵀ *ᵥ (Γ_noise⁻¹ *ᵥ (y k - c k))) := by rfl
/-- Normal equations satisfied by `affineMapPoint` under `Γ_noise.PosDef` and `C_prior.PosDef`. -/
theorem mulVec_affineMapPoint {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} (hΓ : Γ_noise.PosDef) (hC : C_prior.PosDef)
    (m_prior : Fin d_m → ℝ) (L : Fin K → Matrix (Fin d_y) (Fin d_m) ℝ)
    (c : Fin K → Fin d_y → ℝ) (y : Fin K → Fin d_y → ℝ) (active : Finset (Fin K)) :
    (gaussNewtonHessian Γ_noise L active + C_prior⁻¹) *ᵥ
        affineMapPoint Γ_noise C_prior m_prior L c y active =
      C_prior⁻¹ *ᵥ m_prior + ∑ k ∈ active, (L k)ᵀ *ᵥ (Γ_noise⁻¹ *ᵥ (y k - c k)) := by
  have hdet : IsUnit (gaussNewtonHessian Γ_noise L active + C_prior⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_gaussNewtonHessian_add_inv hΓ hC L active).isUnit
  rw [affineMapPoint_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
/-- **Exact quadratic expansion around `affineMapPoint`** for an affine forward model. -/
theorem discreteMapCost_affine_eq_add_quadForm {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} (hΓ : Γ_noise.PosDef) (hC : C_prior.PosDef)
    (m_prior : Fin d_m → ℝ) (L : Fin K → Matrix (Fin d_y) (Fin d_m) ℝ)
    (c : Fin K → Fin d_y → ℝ) (y : Fin K → Fin d_y → ℝ) (active : Finset (Fin K))
    (m : Fin d_m → ℝ) :
    let m_MAP := affineMapPoint Γ_noise C_prior m_prior L c y active
    discreteMapCost Γ_noise C_prior m_prior (fun k x ↦ L k *ᵥ x + c k) y active m =
      discreteMapCost Γ_noise C_prior m_prior (fun k x ↦ L k *ᵥ x + c k) y active m_MAP +
        (1 / 2 : ℝ) * quadForm (gaussNewtonHessian Γ_noise L active + C_prior⁻¹) (m - m_MAP) := by
  intro m_MAP; let δ := m - m_MAP
  have hmisfit : ∀ k ∈ active, quadForm Γ_noise⁻¹ (y k - (L k *ᵥ m + c k)) =
      quadForm Γ_noise⁻¹ (y k - (L k *ᵥ m_MAP + c k)) -
        2 * (δ ⬝ᵥ ((L k)ᵀ *ᵥ (Γ_noise⁻¹ *ᵥ (y k - c k - L k *ᵥ m_MAP)))) +
        quadForm Γ_noise⁻¹ (L k *ᵥ δ) := fun k _ ↦ by
    have hsplit : y k - (L k *ᵥ m + c k) = (y k - (L k *ᵥ m_MAP + c k)) - L k *ᵥ δ := by
      rw [show m = m_MAP + δ by simp [δ], Matrix.mulVec_add]; abel
    rw [hsplit, quadForm_sub_of_isSymm hΓ.inv.isHermitian.isSymm,
      show y k - (L k *ᵥ m_MAP + c k) = y k - c k - L k *ᵥ m_MAP by abel,
      dotProduct_mulVec_left (L k) δ]
  have hprior : quadForm C_prior⁻¹ (m - m_prior) =
      quadForm C_prior⁻¹ (m_MAP - m_prior) + 2 * (δ ⬝ᵥ (C_prior⁻¹ *ᵥ (m_MAP - m_prior))) +
        quadForm C_prior⁻¹ δ := by
    rw [show m - m_prior = (m_MAP - m_prior) + δ by simp [δ],
      quadForm_add_of_isSymm hC.inv.isHermitian.isSymm]
  have hlin : δ ⬝ᵥ (C_prior⁻¹ *ᵥ (m_MAP - m_prior)) -
      ∑ k ∈ active, δ ⬝ᵥ ((L k)ᵀ *ᵥ (Γ_noise⁻¹ *ᵥ (y k - c k - L k *ᵥ m_MAP))) = 0 := by
    rw [← dotProduct_sum, ← dotProduct_sub]
    suffices hvec : C_prior⁻¹ *ᵥ (m_MAP - m_prior) -
        ∑ k ∈ active, (L k)ᵀ *ᵥ (Γ_noise⁻¹ *ᵥ (y k - c k - L k *ᵥ m_MAP)) = 0 by
      rw [hvec, dotProduct_zero]
    have hsum_sub : (∑ k ∈ active, (L k)ᵀ *ᵥ (Γ_noise⁻¹ *ᵥ (y k - c k - L k *ᵥ m_MAP))) =
        (∑ k ∈ active, (L k)ᵀ *ᵥ (Γ_noise⁻¹ *ᵥ (y k - c k))) -
          gaussNewtonHessian Γ_noise L active *ᵥ m_MAP := by
      rw [gaussNewtonHessian_def, Matrix.sum_mulVec, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_sub, hsum_sub]
    have hnorm := mulVec_affineMapPoint hΓ hC m_prior L c y active
    rw [Matrix.add_mulVec] at hnorm; ext i; have hi := congrFun hnorm i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; linarith
  have hquad : (∑ k ∈ active, quadForm Γ_noise⁻¹ (L k *ᵥ δ)) + quadForm C_prior⁻¹ δ =
      quadForm (gaussNewtonHessian Γ_noise L active + C_prior⁻¹) δ := by
    rw [← quadForm_gaussNewtonHessian, quadForm_def, quadForm_def, quadForm_def,
      Matrix.add_mulVec, dotProduct_add]
  rw [discreteMapCost_def, discreteMapCost_def, Finset.sum_congr rfl hmisfit,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hprior, ← hquad]; linarith
/-- **Strict unique global MAP minimizer theorem** for `m ≠ affineMapPoint ...`. -/
theorem discreteMapCost_affineMapPoint_lt_of_ne {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} (hΓ : Γ_noise.PosDef) (hC : C_prior.PosDef)
    (m_prior : Fin d_m → ℝ) (L : Fin K → Matrix (Fin d_y) (Fin d_m) ℝ)
    (c : Fin K → Fin d_y → ℝ) (y : Fin K → Fin d_y → ℝ) (active : Finset (Fin K))
    {m : Fin d_m → ℝ} (hne : m ≠ affineMapPoint Γ_noise C_prior m_prior L c y active) :
    discreteMapCost Γ_noise C_prior m_prior (fun k x ↦ L k *ᵥ x + c k) y active
        (affineMapPoint Γ_noise C_prior m_prior L c y active) <
      discreteMapCost Γ_noise C_prior m_prior (fun k x ↦ L k *ᵥ x + c k) y active m := by
  rw [discreteMapCost_affine_eq_add_quadForm hΓ hC m_prior L c y active m]
  linarith [quadForm_pos_of_posDef (posDef_gaussNewtonHessian_add_inv hΓ hC L active)
    (sub_ne_zero.mpr hne)]
/-- Global optimality of `affineMapPoint` for the affine MAP objective. -/
theorem discreteMapCost_affineMapPoint_le {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} (hΓ : Γ_noise.PosDef) (hC : C_prior.PosDef)
    (m_prior : Fin d_m → ℝ) (L : Fin K → Matrix (Fin d_y) (Fin d_m) ℝ)
    (c : Fin K → Fin d_y → ℝ) (y : Fin K → Fin d_y → ℝ) (active : Finset (Fin K))
    (m : Fin d_m → ℝ) :
    let m_MAP := affineMapPoint Γ_noise C_prior m_prior L c y active
    discreteMapCost Γ_noise C_prior m_prior (fun k x ↦ L k *ᵥ x + c k) y active m_MAP ≤
      discreteMapCost Γ_noise C_prior m_prior (fun k x ↦ L k *ᵥ x + c k) y active m := by
  intro m_MAP; by_cases h : m = m_MAP
  · subst h; rfl
  · exact (discreteMapCost_affineMapPoint_lt_of_ne hΓ hC m_prior L c y active h).le

/-! #### Exact Second-Order Hessian Decomposition and Gauss–Newton Exactness -/

private lemma contDiff_two_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 2 g) :
    Differentiable ℝ g ∧ Differentiable ℝ (fderiv ℝ g) := by
  have h := (contDiff_succ_iff_fderiv (n := 1)).mp hg; exact ⟨h.1, h.2.2.differentiable_one⟩
private lemma contDiff_coord {n : ℕ} {G : (Fin d_m → ℝ) → (Fin n → ℝ)}
    (hG : ContDiff ℝ 2 G) (p : Fin n) : ContDiff ℝ 2 (fun m ↦ G m p) := by
  have heq : (fun m ↦ G m p) = (ContinuousLinearMap.proj (R := ℝ) p) ∘ G := by ext m; simp
  rw [heq]; exact (ContinuousLinearMap.proj (R := ℝ) p).contDiff.comp hG
private lemma fderiv_coord_apply {n : ℕ} {G : (Fin d_m → ℝ) → (Fin n → ℝ)} {m₀ : Fin d_m → ℝ}
    (hG : DifferentiableAt ℝ G m₀) (p : Fin n) (u : Fin d_m → ℝ) :
    fderiv ℝ (fun m ↦ G m p) m₀ u = fderiv ℝ G m₀ u p := by
  have heq : (fun m ↦ G m p) = (ContinuousLinearMap.proj (R := ℝ) p) ∘ G := by ext m; simp
  rw [heq]; simpa using DFunLike.congr_fun
    (((ContinuousLinearMap.proj (R := ℝ) p).hasFDerivAt.comp m₀ hG.hasFDerivAt).fderiv) u
private lemma fderiv_prod_sub {g₁ g₂ : (Fin d_m → ℝ) → ℝ} (hg₁ : Differentiable ℝ g₁)
    (hg₂ : Differentiable ℝ g₂) (c₁ c₂ : ℝ) :
    fderiv ℝ (fun m ↦ (g₁ m - c₁) * (g₂ m - c₂)) =
      fun m ↦ (g₁ m - c₁) • fderiv ℝ g₂ m + (g₂ m - c₂) • fderiv ℝ g₁ m := by
  ext m u
  have hd := (((hg₁ m).hasFDerivAt.sub_const c₁).fun_mul ((hg₂ m).hasFDerivAt.sub_const c₂)).fderiv
  simpa [mul_comm] using DFunLike.congr_fun hd u
private lemma second_fderiv_prod_sub {g₁ g₂ : (Fin d_m → ℝ) → ℝ} (hg₁ : ContDiff ℝ 2 g₁)
    (hg₂ : ContDiff ℝ 2 g₂) (c₁ c₂ : ℝ) (m₀ u v : Fin d_m → ℝ) :
    fderiv ℝ (fderiv ℝ (fun m ↦ (g₁ m - c₁) * (g₂ m - c₂))) m₀ u v =
      fderiv ℝ g₁ m₀ u * fderiv ℝ g₂ m₀ v + fderiv ℝ g₂ m₀ u * fderiv ℝ g₁ m₀ v +
        (g₁ m₀ - c₁) * fderiv ℝ (fderiv ℝ g₂) m₀ u v +
        (g₂ m₀ - c₂) * fderiv ℝ (fderiv ℝ g₁) m₀ u v := by
  obtain ⟨hd₁, hdf₁⟩ := contDiff_two_fderiv hg₁; obtain ⟨hd₂, hdf₂⟩ := contDiff_two_fderiv hg₂
  rw [fderiv_prod_sub hd₁ hd₂ c₁ c₂]
  have hs₁ := ((hd₁ m₀).hasFDerivAt.sub_const c₁).fun_smul (hdf₂ m₀).hasFDerivAt
  have hs₂ := ((hd₂ m₀).hasFDerivAt.sub_const c₂).fun_smul (hdf₁ m₀).hasFDerivAt
  have heval := DFunLike.congr_fun (DFunLike.congr_fun (hs₁.fun_add hs₂).fderiv u) v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul] at heval
  linarith
private lemma symm_double_sum {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (a b : Fin n → ℝ) : (∑ p : Fin n, ∑ q : Fin n, W p q * (a q * b p)) =
      ∑ p : Fin n, ∑ q : Fin n, W p q * (a p * b q) := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hqp : W q p = W p q := by simpa [Matrix.transpose_apply] using congrFun (congrFun hW.eq p) q
  rw [hqp]

private lemma half_quadForm_misfit_fderiv_and_hessian {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (y₀ : Fin n → ℝ)
    {G : (Fin d_m → ℝ) → (Fin n → ℝ)} (hG : ContDiff ℝ 2 G) (m₀ : Fin d_m → ℝ) :
    Differentiable ℝ (fun m ↦ (1 / 2 : ℝ) * quadForm W (y₀ - G m)) ∧
      DifferentiableAt ℝ (fderiv ℝ (fun m ↦ (1 / 2 : ℝ) * quadForm W (y₀ - G m))) m₀ ∧
      hessianMatrix (fun m ↦ (1 / 2 : ℝ) * quadForm W (y₀ - G m)) m₀ =
        (jacobianMatrix G m₀)ᵀ * W * jacobianMatrix G m₀ -
          ∑ p : Fin n, (W *ᵥ (y₀ - G m₀)) p • hessianMatrix (fun m ↦ G m p) m₀ := by
  have hGp : ∀ p : Fin n, ContDiff ℝ 2 (fun m ↦ G m p) := contDiff_coord hG
  have hdGp := fun p ↦ (contDiff_two_fderiv (hGp p)).1
  have hdfGp := fun p ↦ (contDiff_two_fderiv (hGp p)).2
  let term (p q : Fin n) (m : Fin d_m → ℝ) : ℝ := W p q * ((G m p - y₀ p) * (G m q - y₀ q))
  have hfun_eq : (fun m ↦ (1 / 2 : ℝ) * quadForm W (y₀ - G m)) =
      fun m ↦ (1 / 2 : ℝ) * ∑ p : Fin n, ∑ q : Fin n, term p q m := by
    ext m; rw [quadForm_def]; congr 1
    simp only [term, dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hd_term : ∀ p q, Differentiable ℝ (term p q) := fun p q ↦
    (((hdGp p).sub_const _).mul ((hdGp q).sub_const _)).const_mul _
  have hf_term : ∀ p q, fderiv ℝ (term p q) =
      fun m ↦ W p q • fderiv ℝ (fun x ↦ (G x p - y₀ p) * (G x q - y₀ q)) m := fun p q ↦ by
    ext m u; have hp := ((hdGp p m).sub_const (y₀ p)).mul ((hdGp q m).sub_const (y₀ q))
    exact DFunLike.congr_fun (hp.hasFDerivAt.const_mul (W p q)).fderiv u
  have hprod_fdiff : ∀ p q,
      DifferentiableAt ℝ (fderiv ℝ (fun x ↦ (G x p - y₀ p) * (G x q - y₀ q))) m₀ := fun p q ↦ by
    rw [fderiv_prod_sub (hdGp p) (hdGp q) (y₀ p) (y₀ q)]
    exact (((hdGp p m₀).sub_const _).smul (hdfGp q m₀)).add
      (((hdGp q m₀).sub_const _).smul (hdfGp p m₀))
  have hdf_term : ∀ p q, DifferentiableAt ℝ (fderiv ℝ (term p q)) m₀ := fun p q ↦ by
    rw [hf_term p q]; exact (hprod_fdiff p q).fun_const_smul (W p q)
  have hd_outer : Differentiable ℝ (fun m ↦ ∑ p : Fin n, ∑ q : Fin n, term p q m) :=
    Differentiable.fun_sum fun p _ ↦ Differentiable.fun_sum fun q _ ↦ hd_term p q
  have hf_sum : fderiv ℝ (fun m ↦ (1 / 2 : ℝ) * ∑ p : Fin n, ∑ q : Fin n, term p q m) =
      fun m ↦ (1 / 2 : ℝ) • ∑ p : Fin n, ∑ q : Fin n, fderiv ℝ (term p q) m := by
    ext m u
    have h1 := HasFDerivAt.fun_sum fun p (_ : p ∈ (Finset.univ : Finset (Fin n))) ↦
      HasFDerivAt.fun_sum fun q (_ : q ∈ (Finset.univ : Finset (Fin n))) ↦
        (hd_term p q m).hasFDerivAt
    simpa using DFunLike.congr_fun (h1.const_mul (1 / 2 : ℝ)).fderiv u
  have hdf_sum : DifferentiableAt ℝ
      (fderiv ℝ (fun m ↦ (1 / 2 : ℝ) * ∑ p : Fin n, ∑ q : Fin n, term p q m)) m₀ := by
    rw [hf_sum]; exact (DifferentiableAt.fun_sum fun p _ ↦
      DifferentiableAt.fun_sum fun q _ ↦ hdf_term p q).fun_const_smul (1 / 2 : ℝ)
  refine ⟨hfun_eq ▸ hd_outer.const_mul _, hfun_eq ▸ hdf_sum, ?_⟩
  ext i j; rw [hessianMatrix_apply, hfun_eq, hf_sum]
  have h2sum := (HasFDerivAt.fun_sum fun p (_ : p ∈ (Finset.univ : Finset (Fin n))) ↦
    HasFDerivAt.fun_sum fun q (_ : q ∈ (Finset.univ : Finset (Fin n))) ↦
      (hdf_term p q).hasFDerivAt).fun_const_smul (1 / 2 : ℝ)
  rw [h2sum.fderiv]; simp only [smul_apply, sum_apply, smul_eq_mul]
  have hdG : DifferentiableAt ℝ G m₀ := (contDiff_two_fderiv hG).1 m₀
  have h2term : ∀ p q, fderiv ℝ (fderiv ℝ (term p q)) m₀ (Pi.single i 1) (Pi.single j 1) =
      W p q * (jacobianMatrix G m₀ p i * jacobianMatrix G m₀ q j +
        jacobianMatrix G m₀ q i * jacobianMatrix G m₀ p j +
        (G m₀ p - y₀ p) * hessianMatrix (fun m ↦ G m q) m₀ i j +
        (G m₀ q - y₀ q) * hessianMatrix (fun m ↦ G m p) m₀ i j) := fun p q ↦ by
    rw [hf_term p q, ((hprod_fdiff p q).hasFDerivAt.fun_const_smul (W p q)).fderiv]
    simp only [smul_apply, smul_eq_mul]
    rw [second_fderiv_prod_sub (hGp p) (hGp q) (y₀ p) (y₀ q) m₀ (Pi.single i 1) (Pi.single j 1),
      fderiv_coord_apply hdG p, fderiv_coord_apply hdG q,
      fderiv_coord_apply hdG q, fderiv_coord_apply hdG p]; rfl
  simp_rw [h2term]
  have hJ_swap := symm_double_sum hW (fun p ↦ jacobianMatrix G m₀ p i)
    (fun q ↦ jacobianMatrix G m₀ q j)
  have hH_swap := symm_double_sum hW (fun q ↦ G m₀ q - y₀ q)
    (fun p ↦ hessianMatrix (fun m ↦ G m p) m₀ i j)
  have hLHS : (1 / 2 : ℝ) * (∑ p : Fin n, ∑ q : Fin n,
        W p q * (jacobianMatrix G m₀ p i * jacobianMatrix G m₀ q j +
          jacobianMatrix G m₀ q i * jacobianMatrix G m₀ p j +
          (G m₀ p - y₀ p) * hessianMatrix (fun m ↦ G m q) m₀ i j +
          (G m₀ q - y₀ q) * hessianMatrix (fun m ↦ G m p) m₀ i j)) =
      (∑ p : Fin n, ∑ q : Fin n, W p q * (jacobianMatrix G m₀ p i * jacobianMatrix G m₀ q j)) +
        ∑ p : Fin n, ∑ q : Fin n,
          W p q * ((G m₀ q - y₀ q) * hessianMatrix (fun m ↦ G m p) m₀ i j) := by
    simp_rw [mul_add, Finset.sum_add_distrib]; linarith [hJ_swap, hH_swap]
  have hRHS1 : ((jacobianMatrix G m₀)ᵀ * W * jacobianMatrix G m₀) i j =
      ∑ p : Fin n, ∑ q : Fin n, W p q * (jacobianMatrix G m₀ p i * jacobianMatrix G m₀ q j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hRHS2 : (∑ p : Fin n, (W *ᵥ (y₀ - G m₀)) p • hessianMatrix (fun m ↦ G m p) m₀) i j =
      -∑ p : Fin n, ∑ q : Fin n,
        W p q * ((G m₀ q - y₀ q) * hessianMatrix (fun m ↦ G m p) m₀ i j) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Pi.sub_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hLHS, Matrix.sub_apply, hRHS1, hRHS2, sub_neg_eq_add]
private lemma jacobianMatrix_id (m₀ : Fin d_m → ℝ) :
    jacobianMatrix (id : (Fin d_m → ℝ) → (Fin d_m → ℝ)) m₀ = 1 := by
  ext i j; rw [jacobianMatrix_apply, (hasFDerivAt_id m₀).fderiv, ContinuousLinearMap.id_apply,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]
private lemma hessianMatrix_coord_id (m₀ : Fin d_m → ℝ) (p : Fin d_m) :
    hessianMatrix (fun m : Fin d_m → ℝ ↦ m p) m₀ = 0 := by
  have hproj : fderiv ℝ (fun m : Fin d_m → ℝ ↦ m p) =
      fun _ ↦ ContinuousLinearMap.proj (R := ℝ) p := by
    ext m u; exact DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℝ) p).hasFDerivAt.fderiv u
  ext i j; rw [hessianMatrix_apply, hproj, (hasFDerivAt_const _ m₀).fderiv]; simp
/-- **Exact second-order Hessian decomposition of `discreteMapCost`** for `C^2` forward maps. -/
theorem hessianMatrix_discreteMapCost_eq {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} (hΓ : Γ_noise.IsSymm) (hC : C_prior.IsSymm)
    (m_prior : Fin d_m → ℝ) {F : Fin K → (Fin d_m → ℝ) → (Fin d_y → ℝ)}
    (y : Fin K → Fin d_y → ℝ) {active : Finset (Fin K)}
    (hF : ∀ k ∈ active, ContDiff ℝ 2 (F k)) (m₀ : Fin d_m → ℝ) :
    hessianMatrix (discreteMapCost Γ_noise C_prior m_prior F y active) m₀ =
      gaussNewtonHessian Γ_noise (fun k ↦ jacobianMatrix (F k) m₀) active + C_prior⁻¹ -
        ∑ k ∈ active, ∑ p : Fin d_y,
          (Γ_noise⁻¹ *ᵥ (y k - F k m₀)) p • hessianMatrix (fun m ↦ F k m p) m₀ := by
  have hΓinv : Γ_noise⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hΓ.eq]
  have hCinv : C_prior⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hC.eq]
  have hterm := fun k (hk : k ∈ active) ↦
    half_quadForm_misfit_fderiv_and_hessian hΓinv (y k) (hF k hk) m₀
  have hprior_eq : (fun m ↦ (1 / 2 : ℝ) * quadForm C_prior⁻¹ (m - m_prior)) =
      fun m ↦ (1 / 2 : ℝ) * quadForm C_prior⁻¹ (m_prior - id m) := by
    ext m; rw [show m_prior - id m = -(m - m_prior) by simp, quadForm_neg]
  obtain ⟨hd_pr, hdf_pr, hH_pr⟩ :=
    half_quadForm_misfit_fderiv_and_hessian hCinv m_prior contDiff_id m₀
  have hH_prior : hessianMatrix (fun m ↦ (1 / 2 : ℝ) * quadForm C_prior⁻¹ (m - m_prior)) m₀ =
      C_prior⁻¹ := by
    rw [hprior_eq, hH_pr, jacobianMatrix_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    simp [hessianMatrix_coord_id]
  have hcost_eq : discreteMapCost Γ_noise C_prior m_prior F y active =
      fun m ↦ (∑ k ∈ active, (1 / 2 : ℝ) * quadForm Γ_noise⁻¹ (y k - F k m)) +
        (1 / 2 : ℝ) * quadForm C_prior⁻¹ (m - m_prior) := by
    ext m; rw [discreteMapCost_def, Finset.mul_sum]
  have hf_cost : fderiv ℝ (discreteMapCost Γ_noise C_prior m_prior F y active) =
      fun m ↦ (∑ k ∈ active, fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * quadForm Γ_noise⁻¹ (y k - F k x)) m) +
        fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * quadForm C_prior⁻¹ (x - m_prior)) m := by
    ext m u; rw [hcost_eq]
    have hsum := HasFDerivAt.fun_sum fun k (hk : k ∈ active) ↦ ((hterm k hk).1 m).hasFDerivAt
    have hpr : Differentiable ℝ (fun x ↦ (1 / 2 : ℝ) * quadForm C_prior⁻¹ (x - m_prior)) := by
      rwa [hprior_eq]
    simpa only [add_apply, sum_apply] using
      DFunLike.congr_fun (hsum.fun_add (hpr m).hasFDerivAt).fderiv u
  have h2_cost : fderiv ℝ (fderiv ℝ (discreteMapCost Γ_noise C_prior m_prior F y active)) m₀ =
      (∑ k ∈ active,
        fderiv ℝ (fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * quadForm Γ_noise⁻¹ (y k - F k x))) m₀) +
        fderiv ℝ (fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * quadForm C_prior⁻¹ (x - m_prior))) m₀ := by
    rw [hf_cost]
    have hsum := HasFDerivAt.fun_sum fun k (hk : k ∈ active) ↦ (hterm k hk).2.1.hasFDerivAt
    have hpr2 : DifferentiableAt ℝ
        (fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * quadForm C_prior⁻¹ (x - m_prior))) m₀ := by
      rwa [hprior_eq]
    exact (hsum.fun_add hpr2.hasFDerivAt).fderiv
  have hmat : hessianMatrix (discreteMapCost Γ_noise C_prior m_prior F y active) m₀ =
      (∑ k ∈ active, hessianMatrix (fun x ↦ (1 / 2 : ℝ) * quadForm Γ_noise⁻¹ (y k - F k x)) m₀) +
        hessianMatrix (fun x ↦ (1 / 2 : ℝ) * quadForm C_prior⁻¹ (x - m_prior)) m₀ := by
    ext i j; rw [hessianMatrix_apply, h2_cost]; simp [Matrix.sum_apply, hessianMatrix_apply]
  rw [hmat, Finset.sum_congr rfl fun k hk ↦ (hterm k hk).2.2, Finset.sum_sub_distrib, hH_prior,
    gaussNewtonHessian_def]; abel
/-- **Zero-residual exactness of the Gauss–Newton Hessian** for twice-differentiable `F k`. -/
theorem hessianMatrix_discreteMapCost_eq_of_zero_residual
    {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
    (hΓ : Γ_noise.PosDef) (hC : C_prior.PosDef) (m_prior : Fin d_m → ℝ)
    {F : Fin K → (Fin d_m → ℝ) → (Fin d_y → ℝ)} {y : Fin K → Fin d_y → ℝ}
    {active : Finset (Fin K)} (hF : ∀ k ∈ active, ContDiff ℝ 2 (F k)) {m₀ : Fin d_m → ℝ}
    (hres : ∀ k ∈ active, y k = F k m₀) :
    hessianMatrix (discreteMapCost Γ_noise C_prior m_prior F y active) m₀ =
      gaussNewtonHessian Γ_noise (fun k ↦ jacobianMatrix (F k) m₀) active + C_prior⁻¹ := by
  rw [hessianMatrix_discreteMapCost_eq hΓ.isHermitian.isSymm hC.isHermitian.isSymm m_prior y hF m₀]
  have hzero : (∑ k ∈ active, ∑ p : Fin d_y,
      (Γ_noise⁻¹ *ᵥ (y k - F k m₀)) p • hessianMatrix (fun m ↦ F k m p) m₀) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [hres k hk]
  rw [hzero, sub_zero]
/-- **Affine-model exactness of the Gauss–Newton Hessian** globally for any data `y`. -/
theorem hessianMatrix_discreteMapCost_affine {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} (hΓ : Γ_noise.PosDef) (hC : C_prior.PosDef)
    (m_prior : Fin d_m → ℝ) (L : Fin K → Matrix (Fin d_y) (Fin d_m) ℝ)
    (c : Fin K → Fin d_y → ℝ) (y : Fin K → Fin d_y → ℝ) (active : Finset (Fin K))
    (m₀ : Fin d_m → ℝ) :
    hessianMatrix
        (discreteMapCost Γ_noise C_prior m_prior (fun k m ↦ L k *ᵥ m + c k) y active) m₀ =
      gaussNewtonHessian Γ_noise L active + C_prior⁻¹ := by
  let F : Fin K → (Fin d_m → ℝ) → (Fin d_y → ℝ) := fun k m ↦ L k *ᵥ m + c k
  have hF_smooth : ∀ k ∈ active, ContDiff ℝ 2 (F k) := fun k _ ↦ by
    let Lk : (Fin d_m → ℝ) →L[ℝ] (Fin d_y → ℝ) := (Matrix.mulVecLin (L k)).toContinuousLinearMap
    rw [show F k = fun m ↦ Lk m + c k by ext m; simp [F, Lk]]; exact Lk.contDiff.add contDiff_const
  have hJ : ∀ k, jacobianMatrix (F k) m₀ = L k := fun k ↦ by
    let Lk : (Fin d_m → ℝ) →L[ℝ] (Fin d_y → ℝ) := (Matrix.mulVecLin (L k)).toContinuousLinearMap
    ext i j; rw [jacobianMatrix_apply, show F k = fun m ↦ Lk m + c k by ext m; simp [F, Lk],
      (Lk.hasFDerivAt.add_const (c k)).fderiv]
    simp [Lk, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hH_zero : ∀ k (p : Fin d_y), hessianMatrix (fun m ↦ F k m p) m₀ = 0 := fun k p ↦ by
    let lkp : (Fin d_m → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) p).comp (Matrix.mulVecLin (L k)).toContinuousLinearMap
    have hf1 : fderiv ℝ (fun m ↦ F k m p) = fun _ ↦ lkp := by
      ext m u; rw [show (fun m ↦ F k m p) = fun m ↦ lkp m + c k p by ext m; simp [F, lkp]]
      exact DFunLike.congr_fun (lkp.hasFDerivAt.add_const (c k p)).fderiv u
    ext i j; rw [hessianMatrix_apply, hf1, (hasFDerivAt_const lkp m₀).fderiv]; simp
  rw [hessianMatrix_discreteMapCost_eq hΓ.isHermitian.isSymm hC.isHermitian.isSymm m_prior y
    hF_smooth m₀]; simp [hJ, hH_zero]

end LaplaceAndGaussNewton

/-! ### 3. Generalized Eigenvalue Problem and Sorted `C_prior⁻¹`-Orthonormal Eigenbasis -/

section GeneralizedEigenproblem
variable {d_m : ℕ}

/-- Every generalized eigenvalue of `(H_GN, C_prior⁻¹)` is nonnegative under `C_prior.PosDef` and
`H_GN.PosSemidef`. -/
theorem generalizedEigenvalue_nonneg {C_prior H_GN : Matrix (Fin d_m) (Fin d_m) ℝ}
    {lam : ℝ} {w : Fin d_m → ℝ} (hC : C_prior.PosDef) (hH : H_GN.PosSemidef)
    (heig : Matrix.IsPencilEigenpair H_GN C_prior⁻¹ lam w) : 0 ≤ lam := by
  rw [heig.eq_rayleigh_div_of_posDef hC.inv]
  have hnum : 0 ≤ w ⬝ᵥ (H_GN *ᵥ w) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg w
  have hden : 0 < w ⬝ᵥ (C_prior⁻¹ *ᵥ w) := by
    simpa only [star_trivial] using hC.inv.dotProduct_mulVec_pos heig.ne_zero
  exact div_nonneg hnum hden.le
/-- Permuting columns and diagonal entries by `σ` preserves `Matrix.IsPencilEigenbasis`. -/
theorem isPencilEigenbasis_submatrix_perm {n : Type*} [Fintype n] [DecidableEq n]
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : Matrix.IsPencilEigenbasis A B V d)
    (σ : Equiv.Perm n) : Matrix.IsPencilEigenbasis A B (V.submatrix id σ) (d ∘ σ) := by
  obtain ⟨hB, hA⟩ := Matrix.isPencilEigenbasis_iff.mp h
  refine Matrix.isPencilEigenbasis_iff.mpr ⟨?_, ?_⟩
  · ext i j
    have hentry : ((V.submatrix id σ)ᵀ * B * V.submatrix id σ) i j =
        (Vᵀ * B * V) (σ i) (σ j) := by simp [Matrix.mul_apply]
    rw [hentry, hB]; simp [Matrix.one_apply, σ.injective.eq_iff]
  · ext i j
    have hentry : ((V.submatrix id σ)ᵀ * A * V.submatrix id σ) i j =
        (Vᵀ * A * V) (σ i) (σ j) := by simp [Matrix.mul_apply]
    rw [hentry, hA]; simp [Matrix.diagonal_apply, σ.injective.eq_iff]
/-- **Existence of a nonincreasingly sorted `C_prior⁻¹`-orthonormal generalized eigenbasis**. -/
theorem exists_sorted_isPencilEigenbasis {C_prior H_GN : Matrix (Fin d_m) (Fin d_m) ℝ}
    (hC : C_prior.PosDef) (hH : H_GN.PosSemidef) :
    ∃ (W : Matrix (Fin d_m) (Fin d_m) ℝ) (lam : Fin d_m → ℝ),
      Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam ∧ IsUnit W ∧
      H_GN * W = C_prior⁻¹ * W * Matrix.diagonal lam ∧
      (∀ j : Fin d_m, 0 ≤ lam j) ∧ Antitone lam := by
  obtain ⟨W₀, lam₀, hW₀, _⟩ := hC.inv.exists_isPencilEigenbasis hH.isHermitian.isSymm
  let σ : Equiv.Perm (Fin d_m) := Tuple.sort (-lam₀)
  have hW := isPencilEigenbasis_submatrix_perm hW₀ σ
  exact ⟨W₀.submatrix id σ, lam₀ ∘ σ, hW, hW.isUnit, hW.mul_eq_mul_diagonal,
    fun j ↦ generalizedEigenvalue_nonneg hC hH (hW.isPencilEigenpair j),
    fun _ _ hij ↦ neg_le_neg_iff.mp (Tuple.monotone_sort (-lam₀) hij)⟩

end GeneralizedEigenproblem

/-! ### 4. Low-Rank Posterior Covariance and Loewner Variance-Reduction Bounds -/

section LowRankCovariance
variable {d_m r : ℕ}

/-- Low-rank posterior covariance $\mathbf{C}_{\mathrm{prior}} -
\mathbf{W}_r \mathrm{diag}(\lambda_1/(1+\lambda_1), \dots, \lambda_r/(1+\lambda_r))
\mathbf{W}_r^\top$. -/
def lowRankPostCov (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (W_r : Matrix (Fin d_m) (Fin r) ℝ) (lam_r : Fin r → ℝ) : Matrix (Fin d_m) (Fin d_m) ℝ :=
  C_prior - W_r * Matrix.diagonal (fun j ↦ lam_r j / (1 + lam_r j)) * W_rᵀ
/-- Definitional unfolding of `lowRankPostCov`. -/
theorem lowRankPostCov_def (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (W_r : Matrix (Fin d_m) (Fin r) ℝ) (lam_r : Fin r → ℝ) :
    lowRankPostCov C_prior W_r lam_r =
      C_prior - W_r * Matrix.diagonal (fun j ↦ lam_r j / (1 + lam_r j)) * W_rᵀ := by rfl
/-- Zero generalized eigenvalues leave `C_prior` unchanged. -/
@[simp, grind =] theorem lowRankPostCov_zero_lam (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (W_r : Matrix (Fin d_m) (Fin r) ℝ) : lowRankPostCov C_prior W_r 0 = C_prior := by
  simp [lowRankPostCov_def]
/-- Rank-one outer-product expansion of `lowRankPostCov`. -/
theorem lowRankPostCov_eq_sub_sum_vecMulVec (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (W_r : Matrix (Fin d_m) (Fin r) ℝ) (lam_r : Fin r → ℝ) :
    lowRankPostCov C_prior W_r lam_r = C_prior - ∑ j : Fin r,
      (lam_r j / (1 + lam_r j)) • Matrix.vecMulVec (fun i ↦ W_r i j) (fun i ↦ W_r i j) := by
  rw [lowRankPostCov_def]; congr 1; ext p q; rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma prior_eq_mul_transpose_of_isPencilEigenbasis
    {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ} {lam : Fin d_m → ℝ}
    (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam) : C_prior = W * Wᵀ := by
  cases d_m with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    have hC_det : IsUnit C_prior.det := by
      by_contra hnot
      have hzero : C_prior⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit C_prior hnot
      exact not_isUnit_zero (hzero ▸ hW.isUnit_right :
        IsUnit (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    rw [← Matrix.nonsing_inv_nonsing_inv C_prior hC_det, hW.inv_right_eq]
/-- **Full-rank exactness**: `lowRankPostCov C_prior W lam = (H_GN + C_prior⁻¹)⁻¹`. -/
theorem lowRankPostCov_full_eq_inv_add {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ}
    {lam : Fin d_m → ℝ} (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam)
    (hlam : ∀ j, 0 ≤ lam j) : lowRankPostCov C_prior W lam = (H_GN + C_prior⁻¹)⁻¹ := by
  rw [hW.inv_add_eq_inv_sub_sum_vecMulVec (fun j ↦ by linarith [hlam j]), hW.inv_right_eq,
    lowRankPostCov_eq_sub_sum_vecMulVec, prior_eq_mul_transpose_of_isPencilEigenbasis hW]
/-- **Spectral congruence factorization of the rank-`r` truncated covariance**. -/
theorem lowRankPostCov_castLE_eq_mul_diagonal_mul_transpose
    {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ} {lam : Fin d_m → ℝ}
    (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam) (hlam : ∀ j, 0 ≤ lam j)
    (hr : r ≤ d_m) :
    lowRankPostCov C_prior (W.submatrix id (Fin.castLE hr)) (fun j ↦ lam (Fin.castLE hr j)) =
      W * Matrix.diagonal (fun j : Fin d_m ↦ if j.val < r then (1 + lam j)⁻¹ else 1) * Wᵀ := by
  have hprior := prior_eq_mul_transpose_of_isPencilEigenbasis hW
  have hsub_term : W.submatrix id (Fin.castLE hr) *
      Matrix.diagonal (fun k : Fin r ↦ lam (Fin.castLE hr k) / (1 + lam (Fin.castLE hr k))) *
      (W.submatrix id (Fin.castLE hr))ᵀ =
      W * Matrix.diagonal
        (fun j : Fin d_m ↦ if j.val < r then lam j / (1 + lam j) else 0) * Wᵀ := by
    ext p q; rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
    have hsplit : (∑ j : Fin d_m,
          W p j * (if j.val < r then lam j / (1 + lam j) else 0) * W q j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d_m ↦ j.val < r),
          W p j * (lam j / (1 + lam j)) * W q j := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hsplit]
    refine Finset.sum_bij (fun (k : Fin r) _ ↦ Fin.castLE hr k)
      (fun k _ ↦ by simp [k.isLt]) (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [lowRankPostCov_def, hsub_term, hprior]
  calc W * Wᵀ - W * Matrix.diagonal
        (fun j : Fin d_m ↦ if j.val < r then lam j / (1 + lam j) else 0) * Wᵀ
      = W * (1 - Matrix.diagonal
          (fun j : Fin d_m ↦ if j.val < r then lam j / (1 + lam j) else 0)) * Wᵀ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    _ = W * Matrix.diagonal (fun j : Fin d_m ↦ if j.val < r then (1 + lam j)⁻¹ else 1) * Wᵀ := by
        rw [← Matrix.diagonal_one, Matrix.diagonal_sub]; congr 3; ext j; split_ifs
        · have hpos : 1 + lam j ≠ 0 := by linarith [hlam j]
          field_simp [hpos]; ring
        · ring
private lemma posSemidef_mul_diagonal_mul_transpose {W : Matrix (Fin d_m) (Fin d_m) ℝ}
    {d : Fin d_m → ℝ} (hd : ∀ j, 0 ≤ d j) : (W * Matrix.diagonal d * Wᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    (Matrix.posSemidef_diagonal_iff.mpr hd).conjTranspose_mul_mul_same Wᵀ
/-- **Positive definiteness of the rank-`r` truncated posterior covariance**. -/
theorem posDef_lowRankPostCov_castLE {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ}
    {lam : Fin d_m → ℝ} (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam)
    (hlam : ∀ j, 0 ≤ lam j) (hr : r ≤ d_m) :
    (lowRankPostCov C_prior (W.submatrix id (Fin.castLE hr))
      (fun j ↦ lam (Fin.castLE hr j))).PosDef := by
  rw [lowRankPostCov_castLE_eq_mul_diagonal_mul_transpose hW hlam hr]
  have hdiag : (Matrix.diagonal
      (fun j : Fin d_m ↦ if j.val < r then (1 + lam j)⁻¹ else 1)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun j ↦ by
      split_ifs; exacts [inv_pos.mpr (by linarith [hlam j]), zero_lt_one]
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hinj : Function.Injective (fun v : Fin d_m → ℝ ↦ v ᵥ* W) := by
    intro u v huv; dsimp only at huv
    calc u = u ᵥ* (W * W⁻¹) := by rw [Matrix.mul_nonsing_inv W hW_det, Matrix.vecMul_one]
      _ = (v ᵥ* W) ᵥ* W⁻¹ := by rw [← Matrix.vecMul_vecMul, huv]
      _ = v := by rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv W hW_det, Matrix.vecMul_one]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same (B := W) hinj
/-- **Loewner lower bound**: `(H_GN + C_prior⁻¹)⁻¹ ≤ lowRankPostCov C_prior W_r lam_r`. -/
theorem inv_add_le_lowRankPostCov_castLE {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ}
    {lam : Fin d_m → ℝ} (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam)
    (hlam : ∀ j, 0 ≤ lam j) (hr : r ≤ d_m) :
    (H_GN + C_prior⁻¹)⁻¹ ≤
      lowRankPostCov C_prior (W.submatrix id (Fin.castLE hr)) (fun j ↦ lam (Fin.castLE hr j)) := by
  rw [Matrix.le_iff, lowRankPostCov_castLE_eq_mul_diagonal_mul_transpose hW hlam hr,
    hW.inv_add_eq_mul_diagonal_mul_transpose (fun j ↦ by linarith [hlam j])]
  have hdiff : W * Matrix.diagonal (fun j : Fin d_m ↦ if j.val < r then (1 + lam j)⁻¹ else 1) * Wᵀ -
      W * Matrix.diagonal (fun j : Fin d_m ↦ (1 + lam j)⁻¹) * Wᵀ =
      W * Matrix.diagonal
        (fun j : Fin d_m ↦ (if j.val < r then (1 + lam j)⁻¹ else 1) - (1 + lam j)⁻¹) * Wᵀ := by
    rw [← Matrix.diagonal_sub]; simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]; refine posSemidef_mul_diagonal_mul_transpose fun j ↦ ?_
  split_ifs
  · simp
  · linarith [inv_le_one_of_one_le₀ (by linarith [hlam j] : (1 : ℝ) ≤ 1 + lam j)]
/-- **Loewner upper bound**: `lowRankPostCov C_prior W_r lam_r ≤ C_prior`. -/
theorem lowRankPostCov_castLE_le_prior {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ}
    {lam : Fin d_m → ℝ} (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam)
    (hlam : ∀ j, 0 ≤ lam j) (hr : r ≤ d_m) :
    lowRankPostCov C_prior (W.submatrix id (Fin.castLE hr)) (fun j ↦ lam (Fin.castLE hr j)) ≤
      C_prior := by
  rw [Matrix.le_iff, lowRankPostCov_castLE_eq_mul_diagonal_mul_transpose hW hlam hr,
    prior_eq_mul_transpose_of_isPencilEigenbasis hW]
  have hdiff : W * Wᵀ -
      W * Matrix.diagonal (fun j : Fin d_m ↦ if j.val < r then (1 + lam j)⁻¹ else 1) * Wᵀ =
      W * Matrix.diagonal
        (fun j : Fin d_m ↦ 1 - (if j.val < r then (1 + lam j)⁻¹ else 1)) * Wᵀ := by
    rw [← Matrix.diagonal_sub, Matrix.diagonal_one]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [hdiff]; refine posSemidef_mul_diagonal_mul_transpose fun j ↦ ?_
  split_ifs
  · linarith [inv_le_one_of_one_le₀ (by linarith [hlam j] : (1 : ℝ) ≤ 1 + lam j)]
  · simp
private lemma diag_le_of_loewner {A B : Matrix (Fin d_m) (Fin d_m) ℝ} (hle : A ≤ B)
    (i : Fin d_m) : A i i ≤ B i i := by
  have hnn : 0 ≤ (Pi.single i (1 : ℝ)) ⬝ᵥ ((B - A) *ᵥ Pi.single i (1 : ℝ)) := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (Pi.single i 1)
  have heval : (Pi.single i (1 : ℝ)) ⬝ᵥ ((B - A) *ᵥ Pi.single i (1 : ℝ)) = B i i - A i i := by simp
  linarith
/-- **Pointwise nodal variance reduction** at every FEM node `i : Fin d_m`. -/
theorem diag_inv_add_le_lowRankPostCov_castLE_le_prior
    {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ} {lam : Fin d_m → ℝ}
    (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam) (hlam : ∀ j, 0 ≤ lam j)
    (hr : r ≤ d_m) (i : Fin d_m) :
    (H_GN + C_prior⁻¹)⁻¹ i i ≤
        lowRankPostCov C_prior (W.submatrix id (Fin.castLE hr))
          (fun j ↦ lam (Fin.castLE hr j)) i i ∧
      lowRankPostCov C_prior (W.submatrix id (Fin.castLE hr))
          (fun j ↦ lam (Fin.castLE hr j)) i i ≤ C_prior i i :=
  ⟨diag_le_of_loewner (inv_add_le_lowRankPostCov_castLE hW hlam hr) i,
    diag_le_of_loewner (lowRankPostCov_castLE_le_prior hW hlam hr) i⟩
/-- **Exact tail-rank exactness** when `∀ j, r ≤ j.val → lam j = 0`. -/
theorem lowRankPostCov_castLE_eq_inv_add_of_tail_zero
    {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ} {lam : Fin d_m → ℝ}
    (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam) (hlam : ∀ j, 0 ≤ lam j)
    (hr : r ≤ d_m) (htail : ∀ j : Fin d_m, r ≤ j.val → lam j = 0) :
    lowRankPostCov C_prior (W.submatrix id (Fin.castLE hr)) (fun j ↦ lam (Fin.castLE hr j)) =
      (H_GN + C_prior⁻¹)⁻¹ := by
  rw [lowRankPostCov_castLE_eq_mul_diagonal_mul_transpose hW hlam hr,
    hW.inv_add_eq_mul_diagonal_mul_transpose (fun j ↦ by linarith [hlam j])]
  congr 3; ext j; by_cases hj : j.val < r
  · simp [hj]
  · simp [hj, htail j (not_lt.mp hj)]

end LowRankCovariance

/-! ### 5. Spectral D-Optimality, Truncation Bounds, Telescoping, and Expected KL Bridge -/

section DOptimalityAndKLBridge
variable {d_m d_y r : ℕ}

/-- Covariance log-determinant D-optimality $(1/2) \log (\det C_{\mathrm{prior}} /
\det C_{\mathrm{post}})$. -/
def covDOptimality (C_prior C_post : Matrix (Fin d_m) (Fin d_m) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (C_prior.det / C_post.det)
/-- Definitional unfolding of `covDOptimality`. -/
theorem covDOptimality_def (C_prior C_post : Matrix (Fin d_m) (Fin d_m) ℝ) :
    covDOptimality C_prior C_post = (1 / 2 : ℝ) * Real.log (C_prior.det / C_post.det) := by rfl
/-- Spectral D-optimality utility $\frac{1}{2} \sum_{j=1}^r \log(1 + \lambda_j)$. -/
def spectralDOptimality {r : ℕ} (lam : Fin r → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin r, Real.log (1 + lam j)
/-- Definitional unfolding of `spectralDOptimality`. -/
theorem spectralDOptimality_def {r : ℕ} (lam : Fin r → ℝ) :
    spectralDOptimality lam = (1 / 2 : ℝ) * ∑ j : Fin r, Real.log (1 + lam j) := by rfl
/-- Zero generalized eigenvalues give zero spectral D-optimality. -/
@[simp, grind =] theorem spectralDOptimality_zero {r : ℕ} :
    spectralDOptimality (0 : Fin r → ℝ) = 0 := by simp [spectralDOptimality_def]
/-- **Exact rank-`r` truncated covariance D-optimality theorem**. -/
theorem covDOptimality_lowRankPostCov_castLE_eq_spectralDOptimality
    {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ} {lam : Fin d_m → ℝ}
    (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam) (hC : C_prior.PosDef)
    (hlam : ∀ j, 0 ≤ lam j) (hr : r ≤ d_m) :
    covDOptimality C_prior
        (lowRankPostCov C_prior (W.submatrix id (Fin.castLE hr)) (fun j ↦ lam (Fin.castLE hr j))) =
      spectralDOptimality (fun j ↦ lam (Fin.castLE hr j)) := by
  have hC_det : IsUnit C_prior.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  have hprior : C_prior = W * Wᵀ := by
    rw [← Matrix.nonsing_inv_nonsing_inv C_prior hC_det, hW.inv_right_eq]
  have hdet_prior : C_prior.det = W.det * W.det := by
    conv_lhs => rw [hprior]
    rw [Matrix.det_mul, Matrix.det_transpose]
  have hprod_split : (∏ j : Fin d_m, (if j.val < r then (1 + lam j)⁻¹ else (1 : ℝ))) =
      (∏ k : Fin r, (1 + lam (Fin.castLE hr k)))⁻¹ := by
    rw [← Finset.prod_filter, ← Finset.prod_inv_distrib]
    refine Finset.prod_bij
      (fun (j : Fin d_m) (hj : j ∈ Finset.univ.filter (fun i ↦ i.val < r)) ↦
        (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ ↦ ⟨Fin.castLE hr k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hdet_trunc :
      (lowRankPostCov C_prior (W.submatrix id (Fin.castLE hr))
        (fun j ↦ lam (Fin.castLE hr j))).det =
        C_prior.det * (∏ k : Fin r, (1 + lam (Fin.castLE hr k)))⁻¹ := by
    rw [lowRankPostCov_castLE_eq_mul_diagonal_mul_transpose hW hlam hr, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, hprod_split, hdet_prior]; ring
  have hprod_pos : 0 < ∏ k : Fin r, (1 + lam (Fin.castLE hr k)) :=
    Finset.prod_pos fun k _ ↦ by linarith [hlam (Fin.castLE hr k)]
  have hratio : C_prior.det /
      (lowRankPostCov C_prior (W.submatrix id (Fin.castLE hr))
        (fun j ↦ lam (Fin.castLE hr j))).det =
        ∏ k : Fin r, (1 + lam (Fin.castLE hr k)) := by
    rw [hdet_trunc]; have hcne := hC.det_pos.ne'; field_simp [hcne, hprod_pos.ne']
  rw [covDOptimality_def, spectralDOptimality_def, hratio,
    Real.log_prod fun k _ ↦ by linarith [hlam (Fin.castLE hr k)]]
/-- **Exact full-spectrum D-optimality theorem**. -/
theorem covDOptimality_inv_add_eq_spectralDOptimality
    {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ} {lam : Fin d_m → ℝ}
    (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam) (hC : C_prior.PosDef)
    (hlam : ∀ j, 0 ≤ lam j) :
    covDOptimality C_prior (H_GN + C_prior⁻¹)⁻¹ = spectralDOptimality lam := by
  rw [← lowRankPostCov_full_eq_inv_add hW hlam]
  simpa using covDOptimality_lowRankPostCov_castLE_eq_spectralDOptimality hW hC hlam le_rfl
/-- Exact tail-sum representation of the D-optimality spectral truncation gap. -/
theorem covDOptimality_sub_spectralDOptimality_castLE_eq
    {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ} {lam : Fin d_m → ℝ}
    (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam) (hC : C_prior.PosDef)
    (hlam : ∀ j, 0 ≤ lam j) (hr : r ≤ d_m) :
    covDOptimality C_prior (H_GN + C_prior⁻¹)⁻¹ -
        spectralDOptimality (fun j : Fin r ↦ lam (Fin.castLE hr j)) =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin d_m ↦ r ≤ j.val),
        Real.log (1 + lam j) := by
  rw [covDOptimality_inv_add_eq_spectralDOptimality hW hC hlam, spectralDOptimality_def,
    spectralDOptimality_def, ← mul_sub]; congr 1
  have hhead : (∑ k : Fin r, Real.log (1 + lam (Fin.castLE hr k))) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d_m ↦ j.val < r), Real.log (1 + lam j) :=
    Finset.sum_bij (fun (k : Fin r) _ ↦ Fin.castLE hr k) (fun k _ ↦ by simp [k.isLt])
      (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hpart : (∑ j : Fin d_m, Real.log (1 + lam j)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin d_m ↦ j.val < r), Real.log (1 + lam j)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin d_m ↦ r ≤ j.val), Real.log (1 + lam j) := by
    have hcompl : Finset.univ.filter (fun j : Fin d_m ↦ r ≤ j.val) =
        Finset.univ.filter (fun j : Fin d_m ↦ ¬ j.val < r) := by ext j; simp [not_lt]
    rw [hcompl, Finset.sum_filter_add_sum_filter_not]
  rw [hhead, hpart]; ring
/-- **Nonnegativity of the rank-`r` D-optimality truncation error**. -/
theorem covDOptimality_sub_spectralDOptimality_castLE_nonneg
    {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ} {lam : Fin d_m → ℝ}
    (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam) (hC : C_prior.PosDef)
    (hlam : ∀ j, 0 ≤ lam j) (hr : r ≤ d_m) :
    0 ≤ covDOptimality C_prior (H_GN + C_prior⁻¹)⁻¹ -
      spectralDOptimality (fun j : Fin r ↦ lam (Fin.castLE hr j)) := by
  rw [covDOptimality_sub_spectralDOptimality_castLE_eq hW hC hlam hr]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun j _ ↦ Real.log_nonneg (by linarith [hlam j]))
private lemma card_filter_ge_fin {d_m r : ℕ} (hr : r ≤ d_m) :
    (Finset.univ.filter (fun j : Fin d_m ↦ r ≤ j.val)).card = d_m - r := by
  have hlt : (Finset.univ.filter (fun j : Fin d_m ↦ j.val < r)).card = r := by
    have heq : Finset.univ.filter (fun j : Fin d_m ↦ j.val < r) =
        Finset.map ⟨Fin.castLE hr, Fin.castLE_injective hr⟩ Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  have hcompl : Finset.univ.filter (fun j : Fin d_m ↦ r ≤ j.val) =
      Finset.univ.filter (fun j : Fin d_m ↦ ¬ j.val < r) := by ext j; simp [not_lt]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d_m)))
    (p := fun j : Fin d_m ↦ j.val < r)
  rw [Finset.card_fin, hlt, ← hcompl] at htot; omega
/-- **Sharp logarithmic truncation bound for D-optimality** under `Antitone lam` and `r < d_m`. -/
theorem covDOptimality_sub_spectralDOptimality_castLE_le_log
    {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ} {lam : Fin d_m → ℝ}
    (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam) (hC : C_prior.PosDef)
    (hlam : ∀ j, 0 ≤ lam j) (hanti : Antitone lam) (hr_lt : r < d_m) :
    covDOptimality C_prior (H_GN + C_prior⁻¹)⁻¹ -
        spectralDOptimality (fun j : Fin r ↦ lam (Fin.castLE hr_lt.le j)) ≤
      ((d_m - r : ℝ) / 2) * Real.log (1 + lam ⟨r, hr_lt⟩) := by
  rw [covDOptimality_sub_spectralDOptimality_castLE_eq hW hC hlam hr_lt.le]
  have hsum_le :
      (∑ j ∈ Finset.univ.filter (fun j : Fin d_m ↦ r ≤ j.val), Real.log (1 + lam j)) ≤
        ((d_m : ℝ) - (r : ℝ)) * Real.log (1 + lam ⟨r, hr_lt⟩) := by
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin d_m ↦ r ≤ j.val), Real.log (1 + lam j))
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin d_m ↦ r ≤ j.val),
            Real.log (1 + lam ⟨r, hr_lt⟩) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_ge : (⟨r, hr_lt⟩ : Fin d_m) ≤ j := Fin.le_def.mpr (Finset.mem_filter.mp hj).2
          exact Real.log_le_log (by linarith [hlam j]) (by linarith [hanti hj_ge])
      _ = ((d_m : ℝ) - (r : ℝ)) * Real.log (1 + lam ⟨r, hr_lt⟩) := by
          simp [card_filter_ge_fin hr_lt.le, Nat.cast_sub hr_lt.le]
  linarith
/-- **Linearized spectral truncation bound for D-optimality** under `Antitone lam` and `r < d_m`. -/
theorem covDOptimality_sub_spectralDOptimality_castLE_le_lam
    {C_prior H_GN W : Matrix (Fin d_m) (Fin d_m) ℝ} {lam : Fin d_m → ℝ}
    (hW : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam) (hC : C_prior.PosDef)
    (hlam : ∀ j, 0 ≤ lam j) (hanti : Antitone lam) (hr_lt : r < d_m) :
    covDOptimality C_prior (H_GN + C_prior⁻¹)⁻¹ -
        spectralDOptimality (fun j : Fin r ↦ lam (Fin.castLE hr_lt.le j)) ≤
      ((d_m - r : ℝ) / 2) * lam ⟨r, hr_lt⟩ := by
  refine (covDOptimality_sub_spectralDOptimality_castLE_le_log hW hC hlam hanti hr_lt).trans ?_
  have hlog : Real.log (1 + lam ⟨r, hr_lt⟩) ≤ lam ⟨r, hr_lt⟩ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith [hlam ⟨r, hr_lt⟩] : 0 < 1 + lam ⟨r, hr_lt⟩)]
  have hr_cast : (r : ℝ) ≤ (d_m : ℝ) := Nat.cast_le.mpr hr_lt.le
  exact mul_le_mul_of_nonneg_left hlog (by linarith)
private lemma fin_sum_sub_telescope {N : ℕ} (f : Fin (N + 1) → ℝ) :
    (∑ n : Fin N, (f (Fin.castSucc n) - f n.succ)) = f 0 - f (Fin.last N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k : Fin (N + 1) ↦ f (Fin.castSucc k))
    have hcomm : ∀ k : Fin N, (Fin.castSucc k).succ = Fin.castSucc k.succ := fun _ ↦ Fin.ext rfl
    simp only [Fin.castSucc_zero] at hprev; simp_rw [hcomm]
    have hstep : f (Fin.castSucc (Fin.last N)) - f (Fin.last (N + 1)) =
        f (Fin.castSucc (Fin.last N)) - f (Fin.last N).succ := by rw [Fin.succ_last]
    linarith [hprev, hstep]
/-- **Sequential log-determinant telescoping**: stagewise D-optimality rewards sum to terminal
`covDOptimality (C 0) (C (Fin.last N))`. -/
theorem sum_covDOptimality_telescope {N : ℕ}
    {C : Fin (N + 1) → Matrix (Fin d_m) (Fin d_m) ℝ} (hC : ∀ n, (C n).PosDef) :
    (∑ n : Fin N, covDOptimality (C (Fin.castSucc n)) (C n.succ)) =
      covDOptimality (C 0) (C (Fin.last N)) := by
  have hstep : ∀ n : Fin N, covDOptimality (C (Fin.castSucc n)) (C n.succ) =
      (1 / 2 : ℝ) * Real.log (C (Fin.castSucc n)).det -
        (1 / 2 : ℝ) * Real.log (C n.succ).det := fun n ↦ by
    rw [covDOptimality_def,
      Real.log_div (hC (Fin.castSucc n)).det_pos.ne' (hC n.succ).det_pos.ne', mul_sub]
  simp_rw [hstep]
  rw [fin_sum_sub_telescope (fun k ↦ (1 / 2 : ℝ) * Real.log (C k).det), covDOptimality_def,
    Real.log_div (hC 0).det_pos.ne' (hC (Fin.last N)).det_pos.ne', mul_sub]

/-! #### Linear-Gaussian Expected KL Divergence Bridge -/

/-- Closed-form Kullback–Leibler divergence formula from posterior
$\mathcal{N}(\boldsymbol{\mu}_{\mathrm{post}}, \mathbf{C}_{\mathrm{post}})$ to prior
$\mathcal{N}(\boldsymbol{\mu}_{\mathrm{prior}}, \mathbf{C}_{\mathrm{prior}})$. -/
def gaussianKLFormula (C_prior C_post : Matrix (Fin d_m) (Fin d_m) ℝ)
    (μ_prior μ_post : Fin d_m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((C_prior⁻¹ * C_post).trace - (d_m : ℝ) +
    quadForm C_prior⁻¹ (μ_post - μ_prior) + Real.log (C_prior.det / C_post.det))
/-- Definitional unfolding of `gaussianKLFormula`. -/
theorem gaussianKLFormula_def (C_prior C_post : Matrix (Fin d_m) (Fin d_m) ℝ)
    (μ_prior μ_post : Fin d_m → ℝ) :
    gaussianKLFormula C_prior C_post μ_prior μ_post =
      (1 / 2 : ℝ) * ((C_prior⁻¹ * C_post).trace - (d_m : ℝ) +
        quadForm C_prior⁻¹ (μ_post - μ_prior) + Real.log (C_prior.det / C_post.det)) := by rfl
/-- Exact bridge between `gaussianKLFormula` and `InformationTheory.klDiv`. -/
theorem gaussianKLFormula_eq_toReal_klDiv {C_prior C_post : Matrix (Fin d_m) (Fin d_m) ℝ}
    (hC_prior : C_prior.PosDef) (hC_post : C_post.PosDef) (μ_prior μ_post : Fin d_m → ℝ) :
    gaussianKLFormula C_prior C_post μ_prior μ_post =
      (InformationTheory.klDiv
        (multivariateGaussian (WithLp.toLp 2 μ_post) C_post)
        (multivariateGaussian (WithLp.toLp 2 μ_prior) C_prior)).toReal := by
  rw [InformationTheory.toReal_klDiv_multivariateGaussian (WithLp.toLp 2 μ_post)
      (WithLp.toLp 2 μ_prior) hC_post hC_prior, gaussianKLFormula_def, Fintype.card_fin]
  have hsub : (WithLp.toLp 2 μ_prior - WithLp.toLp 2 μ_post).ofLp = -(μ_post - μ_prior) := by
    ext i; simp
  have hquad : quadForm C_prior⁻¹ (μ_post - μ_prior) =
      ⟪WithLp.toLp 2 μ_prior - WithLp.toLp 2 μ_post,
        C_prior⁻¹.toEuclideanLin (WithLp.toLp 2 μ_prior - WithLp.toLp 2 μ_post)⟫_ℝ := by
    rw [← quadForm_eq_inner_toEuclideanLin, hsub, quadForm_neg]
  rw [hquad]; ring
/-- **Nonnegativity of `gaussianKLFormula`** via `Matrix.log_det_le_trace_sub_card`. -/
theorem gaussianKLFormula_nonneg {C_prior C_post : Matrix (Fin d_m) (Fin d_m) ℝ}
    (hC_prior : C_prior.PosDef) (hC_post : C_post.PosDef) (μ_prior μ_post : Fin d_m → ℝ) :
    0 ≤ gaussianKLFormula C_prior C_post μ_prior μ_post := by
  obtain ⟨P, d, hP, hPCP, hPPost, hd⟩ := hC_prior.exists_simultaneous_congruence_diag_pos hC_post
  have hbound := Matrix.log_det_le_trace_sub_card (Matrix.posDef_diagonal_iff.mpr hd)
  rw [Fintype.card_fin] at hbound
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hCinv : C_prior⁻¹ = P * Pᵀ := by
    refine Matrix.inv_eq_left_inv ?_
    calc (P * Pᵀ) * C_prior = (P * (Pᵀ * C_prior * P)) * P⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_det, Matrix.mul_one]
      _ = 1 := by rw [hPCP, Matrix.mul_one, Matrix.mul_nonsing_inv P hP_det]
  have htr : (Matrix.diagonal d).trace = (C_prior⁻¹ * C_post).trace := by
    calc (Matrix.diagonal d).trace = (Pᵀ * (C_post * P)).trace := by rw [← hPPost, Matrix.mul_assoc]
      _ = (C_post * P * Pᵀ).trace := Matrix.trace_mul_comm Pᵀ (C_post * P)
      _ = (C_prior⁻¹ * C_post).trace := by
          rw [Matrix.mul_assoc, ← hCinv, Matrix.trace_mul_comm C_post C_prior⁻¹]
  have hdet_P : P.det * P.det * C_prior.det = 1 := by
    have h1 := congrArg Matrix.det hPCP
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1; linarith
  have hdet_M : (Matrix.diagonal d).det = C_post.det / C_prior.det := by
    have h2 := congrArg Matrix.det hPPost
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h2
    rw [eq_div_iff hC_prior.det_pos.ne']
    calc (Matrix.diagonal d).det * C_prior.det
        = (P.det * P.det * C_prior.det) * C_post.det := by rw [← h2]; ring
      _ = C_post.det := by rw [hdet_P, one_mul]
  have hlog : Real.log (C_prior.det / C_post.det) = -Real.log (Matrix.diagonal d).det := by
    rw [hdet_M, Real.log_div hC_prior.det_pos.ne' hC_post.det_pos.ne',
      Real.log_div hC_post.det_pos.ne' hC_prior.det_pos.ne']; ring
  rw [gaussianKLFormula_def, ← htr, hlog]
  linarith [quadForm_nonneg_of_posSemidef hC_prior.inv.posSemidef (μ_post - μ_prior)]
/-- Marginal observation covariance $\mathbf{F} \mathbf{C}_{\mathrm{prior}} \mathbf{F}^\top +
\boldsymbol{\Gamma}_{\mathrm{noise}}$. -/
def linearMarginalDataCov (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (F : Matrix (Fin d_y) (Fin d_m) ℝ) :
    Matrix (Fin d_y) (Fin d_y) ℝ := F * C_prior * Fᵀ + Γ_noise
/-- Definitional unfolding of `linearMarginalDataCov`. -/
theorem linearMarginalDataCov_def (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (F : Matrix (Fin d_y) (Fin d_m) ℝ) :
    linearMarginalDataCov C_prior Γ_noise F = F * C_prior * Fᵀ + Γ_noise := by rfl
/-- Positive definiteness of `linearMarginalDataCov C_prior Γ_noise F`. -/
theorem posDef_linearMarginalDataCov {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hC : C_prior.PosDef) (hΓ : Γ_noise.PosDef)
    (F : Matrix (Fin d_y) (Fin d_m) ℝ) : (linearMarginalDataCov C_prior Γ_noise F).PosDef := by
  rw [linearMarginalDataCov_def, add_comm]; refine hΓ.add_posSemidef ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hC.posSemidef.conjTranspose_mul_mul_same Fᵀ
/-- Linear-Gaussian posterior covariance $(\mathbf{F}^\top \boldsymbol{\Gamma}_{\mathrm{noise}}^{-1}
\mathbf{F} + \mathbf{C}_{\mathrm{prior}}^{-1})^{-1}$. -/
def linearGaussianPostCov (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (F : Matrix (Fin d_y) (Fin d_m) ℝ) :
    Matrix (Fin d_m) (Fin d_m) ℝ := (Fᵀ * Γ_noise⁻¹ * F + C_prior⁻¹)⁻¹
/-- Definitional unfolding of `linearGaussianPostCov`. -/
theorem linearGaussianPostCov_def (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (F : Matrix (Fin d_y) (Fin d_m) ℝ) :
    linearGaussianPostCov C_prior Γ_noise F = (Fᵀ * Γ_noise⁻¹ * F + C_prior⁻¹)⁻¹ := by rfl
/-- Positive definiteness of `linearGaussianPostCov C_prior Γ_noise F`. -/
theorem posDef_linearGaussianPostCov {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hC : C_prior.PosDef) (hΓ : Γ_noise.PosDef)
    (F : Matrix (Fin d_y) (Fin d_m) ℝ) : (linearGaussianPostCov C_prior Γ_noise F).PosDef := by
  have hF : (Fᵀ * Γ_noise⁻¹ * F).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓ.inv.posSemidef.conjTranspose_mul_mul_same F
  exact (posDef_laplacePostCov hC hF).2
/-- Linear-Gaussian posterior mean $\mathbf{C}_{\mathrm{post}} (\mathbf{C}_{\mathrm{prior}}^{-1}
\boldsymbol{\mu}_{\mathrm{prior}} + \mathbf{F}^\top \boldsymbol{\Gamma}_{\mathrm{noise}}^{-1}
\mathbf{y})$. -/
def linearGaussianPostMean (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (F : Matrix (Fin d_y) (Fin d_m) ℝ)
    (μ_prior : Fin d_m → ℝ) (y : Fin d_y → ℝ) : Fin d_m → ℝ :=
  linearGaussianPostCov C_prior Γ_noise F *ᵥ (C_prior⁻¹ *ᵥ μ_prior + Fᵀ *ᵥ (Γ_noise⁻¹ *ᵥ y))
/-- Definitional unfolding of `linearGaussianPostMean`. -/
theorem linearGaussianPostMean_def (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (F : Matrix (Fin d_y) (Fin d_m) ℝ)
    (μ_prior : Fin d_m → ℝ) (y : Fin d_y → ℝ) :
    linearGaussianPostMean C_prior Γ_noise F μ_prior y =
      linearGaussianPostCov C_prior Γ_noise F *ᵥ
        (C_prior⁻¹ *ᵥ μ_prior + Fᵀ *ᵥ (Γ_noise⁻¹ *ᵥ y)) := by rfl
/-- Marginal data Gaussian distribution on `EuclideanSpace ℝ (Fin d_y)`. -/
def linearMarginalDataMeasure (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (F : Matrix (Fin d_y) (Fin d_m) ℝ)
    (μ_prior : Fin d_m → ℝ) : Measure (EuclideanSpace ℝ (Fin d_y)) :=
  multivariateGaussian (WithLp.toLp 2 (F *ᵥ μ_prior)) (linearMarginalDataCov C_prior Γ_noise F)
/-- Definitional unfolding of `linearMarginalDataMeasure`. -/
theorem linearMarginalDataMeasure_def (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (F : Matrix (Fin d_y) (Fin d_m) ℝ)
    (μ_prior : Fin d_m → ℝ) :
    linearMarginalDataMeasure C_prior Γ_noise F μ_prior =
      multivariateGaussian (WithLp.toLp 2 (F *ᵥ μ_prior))
        (linearMarginalDataCov C_prior Γ_noise F) := by rfl
/-- Kalman innovation shift formula for `linearGaussianPostMean - μ_prior`. -/
theorem linearGaussianPostMean_sub_prior {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hC : C_prior.PosDef) (hΓ : Γ_noise.PosDef)
    (F : Matrix (Fin d_y) (Fin d_m) ℝ) (μ_prior : Fin d_m → ℝ) (y : Fin d_y → ℝ) :
    linearGaussianPostMean C_prior Γ_noise F μ_prior y - μ_prior =
      (linearGaussianPostCov C_prior Γ_noise F * Fᵀ * Γ_noise⁻¹) *ᵥ (y - F *ᵥ μ_prior) := by
  let H := Fᵀ * Γ_noise⁻¹ * F + C_prior⁻¹
  have hF : (Fᵀ * Γ_noise⁻¹ * F).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓ.inv.posSemidef.conjTranspose_mul_mul_same F
  have hH_pd : H.PosDef := by dsimp only [H]; rw [add_comm]; exact hC.inv.add_posSemidef hF
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_pd.isUnit
  have hμ : H⁻¹ *ᵥ (H *ᵥ μ_prior) = μ_prior := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hH_det, Matrix.one_mulVec]
  have hrhs : C_prior⁻¹ *ᵥ μ_prior + Fᵀ *ᵥ (Γ_noise⁻¹ *ᵥ y) - H *ᵥ μ_prior =
      Fᵀ *ᵥ (Γ_noise⁻¹ *ᵥ (y - F *ᵥ μ_prior)) := by
    simp only [H, Matrix.add_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  calc linearGaussianPostMean C_prior Γ_noise F μ_prior y - μ_prior
      = H⁻¹ *ᵥ (C_prior⁻¹ *ᵥ μ_prior + Fᵀ *ᵥ (Γ_noise⁻¹ *ᵥ y)) - H⁻¹ *ᵥ (H *ᵥ μ_prior) := by
        rw [linearGaussianPostMean_def, linearGaussianPostCov_def, hμ]
    _ = H⁻¹ *ᵥ (Fᵀ *ᵥ (Γ_noise⁻¹ *ᵥ (y - F *ᵥ μ_prior))) := by rw [← Matrix.mulVec_sub, hrhs]
    _ = (linearGaussianPostCov C_prior Γ_noise F * Fᵀ * Γ_noise⁻¹) *ᵥ (y - F *ᵥ μ_prior) := by
        rw [linearGaussianPostCov_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
/-- **Law of total covariance matrix identity**: `K * Σ_y * Kᵀ = C_prior - C_post`. -/
theorem kalmanGain_mul_linearMarginalDataCov_mul_transpose
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    (hC : C_prior.PosDef) (hΓ : Γ_noise.PosDef) (F : Matrix (Fin d_y) (Fin d_m) ℝ) :
    let C_post := linearGaussianPostCov C_prior Γ_noise F
    let K := C_post * Fᵀ * Γ_noise⁻¹
    K * linearMarginalDataCov C_prior Γ_noise F * Kᵀ = C_prior - C_post := by
  intro C_post K; let J := Fᵀ * Γ_noise⁻¹ * F
  have hC_det : IsUnit C_prior.det := (Matrix.isUnit_iff_isUnit_det C_prior).mp hC.isUnit
  have hΓ_det : IsUnit Γ_noise.det := (Matrix.isUnit_iff_isUnit_det Γ_noise).mp hΓ.isUnit
  have hpost_pd : C_post.PosDef := posDef_linearGaussianPostCov hC hΓ F
  have hH_det : IsUnit (J + C_prior⁻¹).det := by
    have hJ : J.PosSemidef := by
      simpa only [J, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hΓ.inv.posSemidef.conjTranspose_mul_mul_same F
    exact (Matrix.isUnit_iff_isUnit_det _).mp (posDef_laplacePostCov hC hJ).1.isUnit
  have hKT : Kᵀ = Γ_noise⁻¹ * F * C_post := by
    simp only [K, Matrix.transpose_mul, Matrix.transpose_transpose,
      hpost_pd.isHermitian.isSymm.eq, hΓ.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hmid : Fᵀ * Γ_noise⁻¹ * (F * C_prior * Fᵀ + Γ_noise) * (Γ_noise⁻¹ * F) =
      J * C_prior * (J + C_prior⁻¹) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc J C_prior C_prior⁻¹,
      Matrix.mul_nonsing_inv C_prior hC_det, Matrix.mul_one]
    congr 1
    · simp only [J, Matrix.mul_assoc]
    · calc Fᵀ * Γ_noise⁻¹ * Γ_noise * (Γ_noise⁻¹ * F)
          = Fᵀ * (Γ_noise⁻¹ * Γ_noise) * (Γ_noise⁻¹ * F) := by simp only [Matrix.mul_assoc]
        _ = J := by
          rw [Matrix.nonsing_inv_mul Γ_noise hΓ_det, Matrix.mul_one]
          simp only [J, Matrix.mul_assoc]
  have hR : (J + C_prior⁻¹) * C_post = 1 := by
    rw [show C_post = (J + C_prior⁻¹)⁻¹ from linearGaussianPostCov_def C_prior Γ_noise F]
    exact Matrix.mul_nonsing_inv (J + C_prior⁻¹) hH_det
  have hL : C_post * (J + C_prior⁻¹) = 1 := by
    rw [show C_post = (J + C_prior⁻¹)⁻¹ from linearGaussianPostCov_def C_prior Γ_noise F]
    exact Matrix.nonsing_inv_mul (J + C_prior⁻¹) hH_det
  calc K * linearMarginalDataCov C_prior Γ_noise F * Kᵀ
      = C_post * (Fᵀ * Γ_noise⁻¹ * (F * C_prior * Fᵀ + Γ_noise) * (Γ_noise⁻¹ * F)) * C_post := by
        rw [hKT, linearMarginalDataCov_def]; simp only [K, Matrix.mul_assoc]
    _ = C_post * ((J * C_prior) * ((J + C_prior⁻¹) * C_post)) := by
        rw [hmid]; simp only [Matrix.mul_assoc]
    _ = C_post * ((J + C_prior⁻¹) - C_prior⁻¹) * C_prior := by
        rw [hR, Matrix.mul_one, add_sub_cancel_right]; simp only [Matrix.mul_assoc]
    _ = C_prior - C_post := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hL, Matrix.one_mul,
          Matrix.mul_assoc C_post C_prior⁻¹ C_prior, Matrix.nonsing_inv_mul C_prior hC_det,
          Matrix.mul_one]
private lemma quadForm_linearGaussianPostMean_integrable_and_integral
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    (hC : C_prior.PosDef) (hΓ : Γ_noise.PosDef) (F : Matrix (Fin d_y) (Fin d_m) ℝ)
    (μ_prior : Fin d_m → ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d_y) ↦
      quadForm C_prior⁻¹ (linearGaussianPostMean C_prior Γ_noise F μ_prior y.ofLp - μ_prior))
      (linearMarginalDataMeasure C_prior Γ_noise F μ_prior) ∧
    (∫ y : EuclideanSpace ℝ (Fin d_y),
        quadForm C_prior⁻¹ (linearGaussianPostMean C_prior Γ_noise F μ_prior y.ofLp - μ_prior)
        ∂(linearMarginalDataMeasure C_prior Γ_noise F μ_prior)) =
      (d_m : ℝ) - (C_prior⁻¹ * linearGaussianPostCov C_prior Γ_noise F).trace := by
  let C_post := linearGaussianPostCov C_prior Γ_noise F
  let K := C_post * Fᵀ * Γ_noise⁻¹
  let B : Matrix (Fin d_y) (Fin d_y) ℝ := Kᵀ * C_prior⁻¹ * K
  let c : EuclideanSpace ℝ (Fin d_y) := WithLp.toLp 2 (F *ᵥ μ_prior)
  have hB : B.IsHermitian := by
    simpa only [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul K hC.inv.isHermitian
  have hSig := posDef_linearMarginalDataCov hC hΓ F
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d_y),
      quadForm C_prior⁻¹ (linearGaussianPostMean C_prior Γ_noise F μ_prior y.ofLp - μ_prior) =
        ⟪y - c, B.toEuclideanLin (y - c)⟫_ℝ := fun y ↦ by
    rw [linearGaussianPostMean_sub_prior hC hΓ F μ_prior y.ofLp, ← quadForm_eq_inner_toEuclideanLin]
    have hsub : (y - c).ofLp = y.ofLp - F *ᵥ μ_prior := rfl
    rw [hsub, quadForm_def, quadForm_def, dotProduct_mulVec_left K]
    dsimp only [B, K, C_post]; simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  simp_rw [hpt, linearMarginalDataMeasure_def]
  refine ⟨InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
    IsGaussian.memLp_two_id B c, ?_⟩
  rw [InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
      IsGaussian.memLp_two_id hB c,
    integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian c hSig.posSemidef,
    sub_self, map_zero, inner_zero_right, add_zero]
  have hC_det : IsUnit C_prior.det := (Matrix.isUnit_iff_isUnit_det C_prior).mp hC.isUnit
  calc (B * linearMarginalDataCov C_prior Γ_noise F).trace
      = (Kᵀ * (C_prior⁻¹ * K * linearMarginalDataCov C_prior Γ_noise F)).trace := by
        simp only [B, Matrix.mul_assoc]
    _ = (C_prior⁻¹ * (K * linearMarginalDataCov C_prior Γ_noise F * Kᵀ)).trace := by
        rw [Matrix.trace_mul_comm Kᵀ]; simp only [Matrix.mul_assoc]
    _ = (C_prior⁻¹ * (C_prior - C_post)).trace := by
        rw [kalmanGain_mul_linearMarginalDataCov_mul_transpose hC hΓ F]
    _ = (d_m : ℝ) - (C_prior⁻¹ * C_post).trace := by
        rw [Matrix.mul_sub, Matrix.nonsing_inv_mul C_prior hC_det, Matrix.trace_sub,
          Matrix.trace_one, Fintype.card_fin]
/-- **Linear-Gaussian Expected KL Divergence Bridge** (closed-form formula). -/
theorem integral_gaussianKLFormula_linearMarginalDataMeasure
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    (hC : C_prior.PosDef) (hΓ : Γ_noise.PosDef) (F : Matrix (Fin d_y) (Fin d_m) ℝ)
    (μ_prior : Fin d_m → ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin d_y),
        gaussianKLFormula C_prior (linearGaussianPostCov C_prior Γ_noise F) μ_prior
          (linearGaussianPostMean C_prior Γ_noise F μ_prior y.ofLp)
        ∂(linearMarginalDataMeasure C_prior Γ_noise F μ_prior)) =
      covDOptimality C_prior (linearGaussianPostCov C_prior Γ_noise F) := by
  let C_post := linearGaussianPostCov C_prior Γ_noise F
  let P := linearMarginalDataMeasure C_prior Γ_noise F μ_prior
  have : IsProbabilityMeasure P := by
    rw [show P = _ from linearMarginalDataMeasure_def C_prior Γ_noise F μ_prior]; infer_instance
  obtain ⟨hint_q, hval_q⟩ :=
    quadForm_linearGaussianPostMean_integrable_and_integral hC hΓ F μ_prior
  have hsplit : (fun y : EuclideanSpace ℝ (Fin d_y) ↦
      gaussianKLFormula C_prior C_post μ_prior
        (linearGaussianPostMean C_prior Γ_noise F μ_prior y.ofLp)) =
      fun y ↦ (1 / 2 : ℝ) * (((C_prior⁻¹ * C_post).trace - (d_m : ℝ) +
        Real.log (C_prior.det / C_post.det)) +
          quadForm C_prior⁻¹
            (linearGaussianPostMean C_prior Γ_noise F μ_prior y.ofLp - μ_prior)) := by
    ext y; rw [gaussianKLFormula_def]; ring
  change ∫ y, gaussianKLFormula C_prior C_post μ_prior
      (linearGaussianPostMean C_prior Γ_noise F μ_prior y.ofLp) ∂P = covDOptimality C_prior C_post
  rw [hsplit, integral_const_mul, integral_add (integrable_const _) hint_q, integral_const,
    probReal_univ, one_smul, hval_q, covDOptimality_def]; ring
/-- **Linear-Gaussian Expected KL Divergence Bridge** (`InformationTheory.klDiv`). -/
theorem integral_toReal_klDiv_linearMarginalDataMeasure
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    (hC : C_prior.PosDef) (hΓ : Γ_noise.PosDef) (F : Matrix (Fin d_y) (Fin d_m) ℝ)
    (μ_prior : Fin d_m → ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin d_y),
        (InformationTheory.klDiv
          (multivariateGaussian
            (WithLp.toLp 2 (linearGaussianPostMean C_prior Γ_noise F μ_prior y.ofLp))
            (linearGaussianPostCov C_prior Γ_noise F))
          (multivariateGaussian (WithLp.toLp 2 μ_prior) C_prior)).toReal
        ∂(linearMarginalDataMeasure C_prior Γ_noise F μ_prior)) =
      covDOptimality C_prior (linearGaussianPostCov C_prior Γ_noise F) := by
  have hpost := posDef_linearGaussianPostCov hC hΓ F
  simp_rw [← gaussianKLFormula_eq_toReal_klDiv hC hpost μ_prior _]
  exact integral_gaussianKLFormula_linearMarginalDataMeasure hC hΓ F μ_prior

end DOptimalityAndKLBridge

/-! ### 6. Concrete Non-Degenerate Two-Dimensional Benchmark (`d_m = 2`) -/

section BenchmarkFinTwo
/-- **Comprehensive `d_m = 2` benchmark** verifying nodal FEM Kronecker recovery, off-diagonal
Matérn prior covariance, Gauss–Newton Hessian, sorted generalized eigenbasis `![4, 1]`, exact and
rank-1 posterior covariances, spectral D-optimality, and expected linear-Gaussian KL equivalence. -/
theorem benchmark_fin_two_laplace_dOpt :
    let ϕ : Fin 2 → ℝ → ℝ := ![fun x ↦ 1 - x, fun x ↦ x]
    let v : Fin 2 → ℝ := ![0, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 2]
    let C_prior : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
    let JF : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![2, -2; 0, 1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let Γ_noise : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H_GN := gaussNewtonHessian Γ_noise JF {0}
    let lam : Fin 2 → ℝ := ![4, 1]
    let hr : 1 ≤ 2 := by decide
    let W_1 := W.submatrix id (Fin.castLE hr)
    let lam_1 : Fin 1 → ℝ := fun j ↦ lam (Fin.castLE hr j)
    IsNodalLagrangeBasis v ϕ ∧ LinearIndependent ℝ ϕ ∧ femExpansion ϕ ![3, 7] (1 / 2) = 5 ∧
    maternCovAlphaTwo A A = C_prior ∧ C_prior.PosDef ∧ H_GN = !![4, -4; -4, 5] ∧
    Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam ∧ Antitone lam ∧
    (H_GN + C_prior⁻¹)⁻¹ = !![(7 / 10 : ℝ), 1 / 2; 1 / 2, 1 / 2] ∧
    lowRankPostCov C_prior W_1 lam_1 = !![(6 / 5 : ℝ), 1; 1, 1] ∧
    (lowRankPostCov C_prior W_1 lam_1).PosDef ∧
    covDOptimality C_prior (H_GN + C_prior⁻¹)⁻¹ = (1 / 2 : ℝ) * (Real.log 5 + Real.log 2) ∧
    covDOptimality C_prior (lowRankPostCov C_prior W_1 lam_1) = (1 / 2 : ℝ) * Real.log 5 ∧
    (∫ y : EuclideanSpace ℝ (Fin 2),
        gaussianKLFormula C_prior (linearGaussianPostCov C_prior Γ_noise (JF 0)) 0
          (linearGaussianPostMean C_prior Γ_noise (JF 0) 0 y.ofLp)
        ∂(linearMarginalDataMeasure C_prior Γ_noise (JF 0) 0)) =
      (1 / 2 : ℝ) * (Real.log 5 + Real.log 2) := by
  intro ϕ v A C_prior JF W Γ_noise H_GN lam hr W_1 lam_1
  have hnodal : IsNodalLagrangeBasis v ϕ := fun j j' ↦ by
    fin_cases j <;> fin_cases j' <;> simp [ϕ, v]
  have hfem : femExpansion ϕ ![3, 7] (1 / 2) = 5 := by
    rw [femExpansion_apply, Fin.sum_univ_two]; norm_num [ϕ]
  have hA_det : A.det = 1 := by rw [Matrix.det_fin_two]; norm_num [A]
  have hA_inv : A⁻¹ = C_prior := by
    refine Matrix.inv_eq_left_inv ?_; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, C_prior]
  have hmatern : maternCovAlphaTwo A A = C_prior := by
    rw [maternCovAlphaTwo_def, hA_inv]
    have hmul : C_prior * A = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, C_prior]
    rw [hmul, Matrix.one_mul]
  have hC_inv : C_prior⁻¹ = A := by
    rw [← hA_inv, Matrix.nonsing_inv_nonsing_inv A (by rw [hA_det]; exact isUnit_one)]
  have hH_eq : H_GN = !![4, -4; -4, 5] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [H_GN, gaussNewtonHessian_def, Γ_noise, JF, Matrix.mul_apply, Fin.sum_univ_two]
  have hbasis : Matrix.IsPencilEigenbasis H_GN C_prior⁻¹ W lam := by
    refine Matrix.isPencilEigenbasis_iff.mpr ⟨?_, ?_⟩
    · rw [hC_inv]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, W, A]
    · rw [hH_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, W, lam, Matrix.diagonal_apply]
  have hC_pd : C_prior.PosDef := by
    have hdetC : IsUnit C_prior.det := by rw [Matrix.det_fin_two]; norm_num [C_prior]
    simpa [Matrix.nonsing_inv_nonsing_inv C_prior hdetC] using hbasis.posDef_right.inv
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ by fin_cases j <;> norm_num [lam]
  have hanti : Antitone lam := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hpost_eq : (H_GN + C_prior⁻¹)⁻¹ = !![(7 / 10 : ℝ), 1 / 2; 1 / 2, 1 / 2] := by
    rw [hH_eq, hC_inv]; refine Matrix.inv_eq_left_inv ?_; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, A]
  have htrunc_eq : lowRankPostCov C_prior W_1 lam_1 = !![(6 / 5 : ℝ), 1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [lowRankPostCov_def, W_1, lam_1, lam, C_prior, W, Matrix.mul_apply,
        Matrix.diagonal_apply]
  have hdopt_full : covDOptimality C_prior (H_GN + C_prior⁻¹)⁻¹ =
      (1 / 2 : ℝ) * (Real.log 5 + Real.log 2) := by
    rw [covDOptimality_inv_add_eq_spectralDOptimality hbasis hC_pd hlam_nn, spectralDOptimality_def,
      Fin.sum_univ_two]; norm_num [lam]
  have hdopt_trunc : covDOptimality C_prior (lowRankPostCov C_prior W_1 lam_1) =
      (1 / 2 : ℝ) * Real.log 5 := by
    rw [covDOptimality_lowRankPostCov_castLE_eq_spectralDOptimality hbasis hC_pd hlam_nn hr,
      spectralDOptimality_def, Fin.sum_univ_one]; norm_num [lam_1, lam]
  have hlin_cov : linearGaussianPostCov C_prior Γ_noise (JF 0) = (H_GN + C_prior⁻¹)⁻¹ := by
    simp [linearGaussianPostCov_def, H_GN, gaussNewtonHessian_def]
  have hkl : (∫ y : EuclideanSpace ℝ (Fin 2),
        gaussianKLFormula C_prior (linearGaussianPostCov C_prior Γ_noise (JF 0)) 0
          (linearGaussianPostMean C_prior Γ_noise (JF 0) 0 y.ofLp)
        ∂(linearMarginalDataMeasure C_prior Γ_noise (JF 0) 0)) =
      (1 / 2 : ℝ) * (Real.log 5 + Real.log 2) := by
    rw [integral_gaussianKLFormula_linearMarginalDataMeasure hC_pd Matrix.PosDef.one (JF 0) 0,
      hlin_cov, hdopt_full]
  exact ⟨hnodal, hnodal.linearIndependent, hfem, hmatern, hC_pd, hH_eq, hbasis, hanti, hpost_eq,
    htrunc_eq, posDef_lowRankPostCov_castLE hbasis hlam_nn hr, hdopt_full, hdopt_trunc, hkl⟩

end BenchmarkFinTwo

end Papers.arxiv_2601_05868
