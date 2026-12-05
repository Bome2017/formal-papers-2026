module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo,
   "Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps",
   arXiv:2608.08246, https://arxiv.org/abs/2608.08246. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Sphere.RadonHurwitz
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions and APIs for Hilbertian Kahane--Salem--Zygmund Inequalities

This module develops the shared matrix norms, sign tensors, unimodular multilinear and trilinear
forms, matrix slice pencils, fourth-moment defect functionals, Hadamard orders, Hurwitz--Radon
functions and families, normalized spherical probability measures, higher-order coefficient maps
and averaged defects, and best rank-one approximation ratios for the Hilbertian
Kahane--Salem--Zygmund extremal problem.

## Main declarations

* `Papers.arxiv_2608_08246.matrixOpNorm`, `Papers.arxiv_2608_08246.matrixHSNorm`,
  `Papers.arxiv_2608_08246.matrixNorm2`: Euclidean operator norm, Hilbert--Schmidt norm, and
  dimension-normalized Hilbert--Schmidt norm on matrices.
* `Papers.arxiv_2608_08246.IsSignMatrix`, `Papers.arxiv_2608_08246.MultilinearForm`,
  `Papers.arxiv_2608_08246.IsSignTensor`, `Papers.arxiv_2608_08246.multilinearFormOfTensor`,
  `Papers.arxiv_2608_08246.tensorOfMultilinearForm`,
  `Papers.arxiv_2608_08246.IsUnimodularForm`: sign matrices, Euclidean multilinear forms, sign
  tensors, and unimodular forms.
* `Papers.arxiv_2608_08246.TrilinearForm`, `Papers.arxiv_2608_08246.trilinearArgs`,
  `Papers.arxiv_2608_08246.IsSignTensor3`, `Papers.arxiv_2608_08246.trilinearFormOfTensor`,
  `Papers.arxiv_2608_08246.sliceMatrix`, `Papers.arxiv_2608_08246.slicePencil`,
  `Papers.arxiv_2608_08246.trilinearFormOfSlices`: trilinear specializations and matrix slices.
* `Papers.arxiv_2608_08246.kszLambdaMulti`, `Papers.arxiv_2608_08246.kszLambda`,
  `Papers.arxiv_2608_08246.kszK`, `Papers.arxiv_2608_08246.kszKDiag`: Hilbertian
  Kahane--Salem--Zygmund extremal constants.
* `Papers.arxiv_2608_08246.diagDefect`, `Papers.arxiv_2608_08246.pairDefect`,
  `Papers.arxiv_2608_08246.sliceDefect`, `Papers.arxiv_2608_08246.IsHadamardOrder`,
  `Papers.arxiv_2608_08246.radonHurwitz_eq_of_two_pow_mul_odd`,
  `Papers.arxiv_2608_08246.IsHurwitzRadonFamily`,
  `Papers.arxiv_2608_08246.IsIntegralHurwitzRadonFamily`: fourth-moment defects, Hadamard orders,
  the canonical Hurwitz--Radon function `TauCeti.radonHurwitz`, and real/integral Hurwitz--Radon
  matrix families.
* `Papers.arxiv_2608_08246.sphereProbMeasure`, `Papers.arxiv_2608_08246.sphereProdMeasure`,
  `Papers.arxiv_2608_08246.higherDims`, `Papers.arxiv_2608_08246.higherArgs`,
  `Papers.arxiv_2608_08246.higherSliceMatrix`, `Papers.arxiv_2608_08246.higherCoeffMap`,
  `Papers.arxiv_2608_08246.higherDefect`, `Papers.arxiv_2608_08246.kszKMulti`: spherical
  measures and higher-order coefficient operator maps and normalized $L^2$ defects.
* `Papers.arxiv_2608_08246.tensorFrobeniusNorm`, `Papers.arxiv_2608_08246.tensorSpectralNorm`,
  `Papers.arxiv_2608_08246.IsOrthogonalTensor`,
  `Papers.arxiv_2608_08246.bestRankOneAppRatio`,
  `Papers.arxiv_2608_08246.signBestRankOneAppRatio`: tensor norms, orthogonal tensors, and best
  rank-one approximation ratios.

## Source correspondence

* Sections 1--2: Euclidean operator and Hilbert--Schmidt norms, sign tensors, unimodular forms,
  matrix slices, KSZ constants $\Lambda$, $K$, $K_{r,n}$, Hadamard orders, Hurwitz--Radon function
  $\rho(n)$ and families, spherical measure, and trilinear defect $\mathcal{D}(M_1, \dots, M_r)$.
* Section 4.2: normalized Hilbert--Schmidt norm $\|T\|_{2,d} = d^{-1/2} \|T\|_{\mathrm{HS}}$.
* Section 6: higher-order operator map $\Phi_A$, product spherical measure, normalized defect
  $\delta_k(A)$, and normalized constant $K_k(r_1, \dots, r_q; n)$.
* Appendix A: Frobenius and spectral tensor norms, orthogonal tensors, and unrestricted / sign
  best rank-one approximation ratios $\mathrm{App}_k$ and $\mathrm{App}_k^\pm$.

## Formalization Notes

None.
-/

public section

open scoped Matrix ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2608_08246

/-! ### 1. Matrix Euclidean operator norm, Hilbert--Schmidt norm, and normalized HS norm -/

section MatrixNorms

variable {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n]

/-- The Euclidean ($\ell_2 \to \ell_2$) operator norm of a matrix $T$, defined as the operator
norm of the associated continuous linear map `EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m`. -/
noncomputable def matrixOpNorm [DecidableEq n] (T : Matrix m n 𝕜) : ℝ :=
  ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap T‖

theorem matrixOpNorm_def [DecidableEq n] (T : Matrix m n 𝕜) :
    matrixOpNorm T =
      ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap T‖ := by rfl

open scoped Matrix.Norms.L2Operator in
/-- `matrixOpNorm` agrees with Mathlib's scoped `Matrix.Norms.L2Operator` norm. -/
theorem matrixOpNorm_eq_l2_opNorm [DecidableEq n] (T : Matrix m n 𝕜) : matrixOpNorm T = ‖T‖ := by
  rfl

/-- For square matrices, `matrixOpNorm` is the operator norm of `Matrix.toEuclideanCLM`. -/
theorem matrixOpNorm_eq_norm_toEuclideanCLM [DecidableEq n] (T : Matrix n n 𝕜) :
    matrixOpNorm T = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) T‖ := by rfl

@[simp, grind =]
theorem matrixOpNorm_zero [DecidableEq n] : matrixOpNorm (0 : Matrix m n 𝕜) = 0 := by
  open scoped Matrix.Norms.L2Operator in rw [matrixOpNorm_eq_l2_opNorm, norm_zero]

@[simp, grind =]
theorem matrixOpNorm_neg [DecidableEq n] (T : Matrix m n 𝕜) :
    matrixOpNorm (-T) = matrixOpNorm T := by
  open scoped Matrix.Norms.L2Operator in
  rw [matrixOpNorm_eq_l2_opNorm, matrixOpNorm_eq_l2_opNorm, norm_neg]

theorem matrixOpNorm_smul {α : Type*} [NormedDivisionRing α] [Module α 𝕜] [NormSMulClass α 𝕜]
    [IsScalarTower α 𝕜 𝕜] [DecidableEq n] (c : α) (T : Matrix m n 𝕜) :
    matrixOpNorm (c • T) = ‖c‖ * matrixOpNorm T := by
  open scoped Matrix.Norms.L2Operator in
  have hc : c • T = (c • (1 : 𝕜)) • T := by ext i j; simp [smul_one_mul]
  rw [hc, matrixOpNorm_eq_l2_opNorm, matrixOpNorm_eq_l2_opNorm, norm_smul, norm_smul, norm_one,
    mul_one]

theorem matrixOpNorm_nonneg [DecidableEq n] (T : Matrix m n 𝕜) : 0 ≤ matrixOpNorm T := by
  open scoped Matrix.Norms.L2Operator in rw [matrixOpNorm_eq_l2_opNorm]; exact norm_nonneg T

theorem matrixOpNorm_eq_zero_iff [DecidableEq n] {T : Matrix m n 𝕜} :
    matrixOpNorm T = 0 ↔ T = 0 := by
  open scoped Matrix.Norms.L2Operator in rw [matrixOpNorm_eq_l2_opNorm, norm_eq_zero]

theorem matrixOpNorm_add_le [DecidableEq n] (A B : Matrix m n 𝕜) :
    matrixOpNorm (A + B) ≤ matrixOpNorm A + matrixOpNorm B := by
  open scoped Matrix.Norms.L2Operator in
  simp only [matrixOpNorm_eq_l2_opNorm]; exact norm_add_le A B

theorem matrixOpNorm_sub_le [DecidableEq n] (A B : Matrix m n 𝕜) :
    matrixOpNorm (A - B) ≤ matrixOpNorm A + matrixOpNorm B := by
  open scoped Matrix.Norms.L2Operator in
  simp only [matrixOpNorm_eq_l2_opNorm]; exact norm_sub_le A B

theorem matrixOpNorm_sub_comm [DecidableEq n] (A B : Matrix m n 𝕜) :
    matrixOpNorm (A - B) = matrixOpNorm (B - A) := by
  open scoped Matrix.Norms.L2Operator in
  simp only [matrixOpNorm_eq_l2_opNorm]; exact norm_sub_rev A B

theorem matrixOpNorm_mul_le [DecidableEq m] [DecidableEq n]
    (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    matrixOpNorm (A * B) ≤ matrixOpNorm A * matrixOpNorm B := by
  open scoped Matrix.Norms.L2Operator in
  simp only [matrixOpNorm_eq_l2_opNorm]; exact Matrix.l2_opNorm_mul A B

theorem norm_toEuclideanLin_le_matrixOpNorm [DecidableEq n]
    (T : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖Matrix.toEuclideanLin T x‖ ≤ matrixOpNorm T * ‖x‖ := by
  rw [matrixOpNorm_def]
  exact ((Matrix.toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap T).le_opNorm x

theorem matrixOpNorm_le_iff [DecidableEq n] {T : Matrix m n 𝕜} {C : ℝ} (hC : 0 ≤ C) :
    matrixOpNorm T ≤ C ↔ ∀ x : EuclideanSpace 𝕜 n, ‖Matrix.toEuclideanLin T x‖ ≤ C * ‖x‖ := by
  rw [matrixOpNorm_def]; exact ContinuousLinearMap.opNorm_le_iff hC

theorem norm_apply_le_matrixOpNorm [DecidableEq n] (T : Matrix m n 𝕜) (i : m) (j : n) :
    ‖T i j‖ ≤ matrixOpNorm T := by
  open scoped Matrix.Norms.L2Operator in
  rw [matrixOpNorm_eq_l2_opNorm]; exact Matrix.norm_apply_le_l2_opNorm T i j

@[simp, grind =]
theorem matrixOpNorm_conjTranspose [DecidableEq m] [DecidableEq n] (T : Matrix m n 𝕜) :
    matrixOpNorm Tᴴ = matrixOpNorm T := by
  open scoped Matrix.Norms.L2Operator in
  simp only [matrixOpNorm_eq_l2_opNorm]; exact Matrix.l2_opNorm_conjTranspose T

@[simp, grind =]
theorem matrixOpNorm_transpose [DecidableEq m] [DecidableEq n] (T : Matrix m n ℝ) :
    matrixOpNorm Tᵀ = matrixOpNorm T := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using matrixOpNorm_conjTranspose T

theorem matrixOpNorm_conjTranspose_mul_self [DecidableEq n] (T : Matrix m n 𝕜) :
    matrixOpNorm (Tᴴ * T) = matrixOpNorm T ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  rw [matrixOpNorm_eq_l2_opNorm, matrixOpNorm_eq_l2_opNorm, sq]
  exact Matrix.l2_opNorm_conjTranspose_mul_self T

theorem matrixOpNorm_mul_conjTranspose_self [DecidableEq m] [DecidableEq n] (T : Matrix m n 𝕜) :
    matrixOpNorm (T * Tᴴ) = matrixOpNorm T ^ 2 := by
  simpa only [Matrix.conjTranspose_conjTranspose, matrixOpNorm_conjTranspose] using
    matrixOpNorm_conjTranspose_mul_self Tᴴ

theorem matrixOpNorm_transpose_mul_self [DecidableEq n] (T : Matrix m n ℝ) :
    matrixOpNorm (Tᵀ * T) = matrixOpNorm T ^ 2 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    matrixOpNorm_conjTranspose_mul_self T

theorem matrixOpNorm_mul_transpose_self [DecidableEq m] [DecidableEq n] (T : Matrix m n ℝ) :
    matrixOpNorm (T * Tᵀ) = matrixOpNorm T ^ 2 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    matrixOpNorm_mul_conjTranspose_self T

theorem matrixOpNorm_one [DecidableEq n] [Nonempty n] : matrixOpNorm (1 : Matrix n n 𝕜) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [matrixOpNorm_eq_l2_opNorm, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp

theorem matrixOpNorm_of_mem_unitaryGroup [DecidableEq n] [Nonempty n]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) : matrixOpNorm U = 1 := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : matrixOpNorm U ^ 2 = 1 := by
    rw [← matrixOpNorm_conjTranspose_mul_self, hUU, matrixOpNorm_one]
  nlinarith [matrixOpNorm_nonneg U]

/-- The Hilbert--Schmidt (Frobenius) norm $\|T\|_{\mathrm{HS}} = \sqrt{\sum_{i,j} \|T_{ij}\|^2}$. -/
noncomputable def matrixHSNorm (T : Matrix m n 𝕜) : ℝ := √(∑ i : m, ∑ j : n, ‖T i j‖ ^ 2)

theorem matrixHSNorm_def (T : Matrix m n 𝕜) :
    matrixHSNorm T = √(∑ i : m, ∑ j : n, ‖T i j‖ ^ 2) := by rfl

open scoped Matrix.Norms.Frobenius in
/-- `matrixHSNorm` agrees with Mathlib's scoped `Matrix.Norms.Frobenius` norm. -/
theorem matrixHSNorm_eq_frobenius_norm (T : Matrix m n 𝕜) : matrixHSNorm T = ‖T‖ := by
  rw [matrixHSNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp only [Real.rpow_two]

theorem matrixHSNorm_nonneg (T : Matrix m n 𝕜) : 0 ≤ matrixHSNorm T := Real.sqrt_nonneg _

theorem matrixHSNorm_sq (T : Matrix m n 𝕜) :
    matrixHSNorm T ^ 2 = ∑ i : m, ∑ j : n, ‖T i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem matrixHSNorm_sq_eq_re_trace_conjTranspose_mul (T : Matrix m n 𝕜) :
    matrixHSNorm T ^ 2 = RCLike.re (Tᴴ * T).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixHSNorm_eq_frobenius_norm, norm_sq_eq_re_inner (𝕜 := 𝕜),
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

theorem matrixHSNorm_sq_eq_re_trace_mul_conjTranspose (T : Matrix m n 𝕜) :
    matrixHSNorm T ^ 2 = RCLike.re (T * Tᴴ).trace := by
  rw [matrixHSNorm_sq_eq_re_trace_conjTranspose_mul, Matrix.trace_mul_comm]

theorem matrixHSNorm_sq_eq_trace_transpose_mul (T : Matrix m n ℝ) :
    matrixHSNorm T ^ 2 = (Tᵀ * T).trace := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    matrixHSNorm_sq_eq_re_trace_conjTranspose_mul T

theorem matrixHSNorm_sq_eq_trace_mul_transpose (T : Matrix m n ℝ) :
    matrixHSNorm T ^ 2 = (T * Tᵀ).trace := by
  rw [matrixHSNorm_sq_eq_trace_transpose_mul, Matrix.trace_mul_comm]

@[simp, grind =]
theorem matrixHSNorm_eq_zero_iff {T : Matrix m n 𝕜} : matrixHSNorm T = 0 ↔ T = 0 := by
  open scoped Matrix.Norms.Frobenius in rw [matrixHSNorm_eq_frobenius_norm, norm_eq_zero]

@[simp, grind =]
theorem matrixHSNorm_zero : matrixHSNorm (0 : Matrix m n 𝕜) = 0 := by
  simp [matrixHSNorm_eq_zero_iff]

@[simp, grind =]
theorem matrixHSNorm_neg (T : Matrix m n 𝕜) : matrixHSNorm (-T) = matrixHSNorm T := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixHSNorm_eq_frobenius_norm, matrixHSNorm_eq_frobenius_norm, norm_neg]

theorem matrixHSNorm_smul {α : Type*} [SeminormedRing α] [Module α 𝕜] [NormSMulClass α 𝕜]
    (c : α) (T : Matrix m n 𝕜) : matrixHSNorm (c • T) = ‖c‖ * matrixHSNorm T := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixHSNorm_eq_frobenius_norm, matrixHSNorm_eq_frobenius_norm, norm_smul]

@[simp, grind =]
theorem matrixHSNorm_transpose (T : Matrix m n 𝕜) : matrixHSNorm Tᵀ = matrixHSNorm T := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixHSNorm_eq_frobenius_norm, matrixHSNorm_eq_frobenius_norm,
    Matrix.frobenius_norm_transpose]

@[simp, grind =]
theorem matrixHSNorm_conjTranspose (T : Matrix m n 𝕜) : matrixHSNorm Tᴴ = matrixHSNorm T := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixHSNorm_eq_frobenius_norm, matrixHSNorm_eq_frobenius_norm,
    Matrix.frobenius_norm_conjTranspose]

theorem matrixHSNorm_add_le (A B : Matrix m n 𝕜) :
    matrixHSNorm (A + B) ≤ matrixHSNorm A + matrixHSNorm B := by
  open scoped Matrix.Norms.Frobenius in
  simp only [matrixHSNorm_eq_frobenius_norm]; exact norm_add_le A B

theorem matrixHSNorm_sub_le (A B : Matrix m n 𝕜) :
    matrixHSNorm (A - B) ≤ matrixHSNorm A + matrixHSNorm B := by
  open scoped Matrix.Norms.Frobenius in
  simp only [matrixHSNorm_eq_frobenius_norm]; exact norm_sub_le A B

theorem matrixHSNorm_sub_comm (A B : Matrix m n 𝕜) :
    matrixHSNorm (A - B) = matrixHSNorm (B - A) := by
  open scoped Matrix.Norms.Frobenius in
  simp only [matrixHSNorm_eq_frobenius_norm]; exact norm_sub_rev A B

theorem matrixHSNorm_mul_le_opNorm_mul_hsNorm [DecidableEq m]
    (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    matrixHSNorm (A * B) ≤ matrixOpNorm A * matrixHSNorm B := by
  have hcol : ∀ j : n, ∑ i : l, ‖(A * B) i j‖ ^ 2 ≤
      matrixOpNorm A ^ 2 * ∑ k : m, ‖B k j‖ ^ 2 := fun j ↦ by
    let bj : EuclideanSpace 𝕜 m := WithLp.toLp 2 (fun k ↦ B k j)
    have hAbj : ‖Matrix.toEuclideanLin A bj‖ ^ 2 = ∑ i : l, ‖(A * B) i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (Matrix.toEuclideanLin A bj).ofLp i = (A * B) i j := by
        simp [bj, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec,
          dotProduct]
      rw [hi]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_matrixOpNorm A bj) 2
    rwa [hAbj, mul_pow, EuclideanSpace.norm_sq_eq] at hsq
  have hsum : matrixHSNorm (A * B) ^ 2 ≤ (matrixOpNorm A * matrixHSNorm B) ^ 2 := calc
    matrixHSNorm (A * B) ^ 2 = ∑ j : n, ∑ i : l, ‖(A * B) i j‖ ^ 2 := by
      rw [matrixHSNorm_sq, Finset.sum_comm]
    _ ≤ ∑ j : n, matrixOpNorm A ^ 2 * ∑ k : m, ‖B k j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (matrixOpNorm A * matrixHSNorm B) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm, ← matrixHSNorm_sq, mul_pow]
  exact nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg (matrixOpNorm_nonneg A) (matrixHSNorm_nonneg B)) (by simpa [sq] using hsum)

theorem matrixHSNorm_mul_le_hsNorm_mul_opNorm [DecidableEq n]
    (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    matrixHSNorm (A * B) ≤ matrixHSNorm A * matrixOpNorm B := by
  classical
  calc
    matrixHSNorm (A * B) = matrixHSNorm (Bᴴ * Aᴴ)ᴴ := by simp
    _ = matrixHSNorm (Bᴴ * Aᴴ) := matrixHSNorm_conjTranspose _
    _ ≤ matrixOpNorm Bᴴ * matrixHSNorm Aᴴ := matrixHSNorm_mul_le_opNorm_mul_hsNorm Bᴴ Aᴴ
    _ = matrixHSNorm A * matrixOpNorm B := by
      rw [matrixOpNorm_conjTranspose, matrixHSNorm_conjTranspose, mul_comm]

theorem matrixHSNorm_unitary_mul [DecidableEq m] {U : Matrix m m 𝕜}
    (hU : U ∈ Matrix.unitaryGroup m 𝕜) (T : Matrix m n 𝕜) :
    matrixHSNorm (U * T) = matrixHSNorm T := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : matrixHSNorm (U * T) ^ 2 = matrixHSNorm T ^ 2 := by
    rw [matrixHSNorm_sq_eq_re_trace_conjTranspose_mul,
      matrixHSNorm_sq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U T, hUU, Matrix.one_mul]
  exact (nonneg_le_nonneg_of_sq_le_sq (matrixHSNorm_nonneg T) (by simpa [sq] using hsq.le)).antisymm
    (nonneg_le_nonneg_of_sq_le_sq (matrixHSNorm_nonneg (U * T)) (by simpa [sq] using hsq.ge))

theorem matrixHSNorm_mul_unitary [DecidableEq n] (T : Matrix m n 𝕜) {V : Matrix n n 𝕜}
    (hV : V ∈ Matrix.unitaryGroup n 𝕜) : matrixHSNorm (T * V) = matrixHSNorm T := by
  have hVh : Vᴴ ∈ Matrix.unitaryGroup n 𝕜 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hV
  rw [← matrixHSNorm_conjTranspose (T * V), Matrix.conjTranspose_mul,
    matrixHSNorm_unitary_mul hVh Tᴴ, matrixHSNorm_conjTranspose]

/-- Dimension-normalized Hilbert--Schmidt norm $\|T\|_{2,n} = n^{-1/2} \|T\|_{\mathrm{HS}}$. -/
noncomputable def matrixNorm2 (T : Matrix n n 𝕜) : ℝ := matrixHSNorm T / √(Fintype.card n : ℝ)

theorem matrixNorm2_def (T : Matrix n n 𝕜) :
    matrixNorm2 T = matrixHSNorm T / √(Fintype.card n : ℝ) := by rfl

theorem matrixNorm2_nonneg (T : Matrix n n 𝕜) : 0 ≤ matrixNorm2 T :=
  div_nonneg (matrixHSNorm_nonneg T) (Real.sqrt_nonneg _)

theorem matrixNorm2_sq (T : Matrix n n 𝕜) :
    matrixNorm2 T ^ 2 = matrixHSNorm T ^ 2 / (Fintype.card n : ℝ) := by
  rw [matrixNorm2_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

@[simp, grind =]
theorem matrixNorm2_zero : matrixNorm2 (0 : Matrix n n 𝕜) = 0 := by
  rw [matrixNorm2_def, matrixHSNorm_zero, zero_div]

@[simp, grind =]
theorem matrixNorm2_neg (T : Matrix n n 𝕜) : matrixNorm2 (-T) = matrixNorm2 T := by
  rw [matrixNorm2_def, matrixNorm2_def, matrixHSNorm_neg]

theorem matrixNorm2_smul {α : Type*} [SeminormedRing α] [Module α 𝕜] [NormSMulClass α 𝕜]
    (c : α) (T : Matrix n n 𝕜) : matrixNorm2 (c • T) = ‖c‖ * matrixNorm2 T := by
  rw [matrixNorm2_def, matrixNorm2_def, matrixHSNorm_smul, mul_div_assoc]

@[simp, grind =]
theorem matrixNorm2_conjTranspose (T : Matrix n n 𝕜) : matrixNorm2 Tᴴ = matrixNorm2 T := by
  rw [matrixNorm2_def, matrixNorm2_def, matrixHSNorm_conjTranspose]

@[simp, grind =]
theorem matrixNorm2_transpose (T : Matrix n n 𝕜) : matrixNorm2 Tᵀ = matrixNorm2 T := by
  rw [matrixNorm2_def, matrixNorm2_def, matrixHSNorm_transpose]

theorem matrixNorm2_add_le (A B : Matrix n n 𝕜) :
    matrixNorm2 (A + B) ≤ matrixNorm2 A + matrixNorm2 B := by
  rw [matrixNorm2_def, matrixNorm2_def, matrixNorm2_def, ← add_div]
  exact div_le_div_of_nonneg_right (matrixHSNorm_add_le A B) (Real.sqrt_nonneg _)

theorem matrixNorm2_sub_le (A B : Matrix n n 𝕜) :
    matrixNorm2 (A - B) ≤ matrixNorm2 A + matrixNorm2 B := by
  rw [matrixNorm2_def, matrixNorm2_def, matrixNorm2_def, ← add_div]
  exact div_le_div_of_nonneg_right (matrixHSNorm_sub_le A B) (Real.sqrt_nonneg _)

theorem matrixNorm2_sub_comm (A B : Matrix n n 𝕜) :
    matrixNorm2 (A - B) = matrixNorm2 (B - A) := by
  rw [matrixNorm2_def, matrixNorm2_def, matrixHSNorm_sub_comm]

theorem matrixNorm2_mul_le_opNorm_mul_norm2 [DecidableEq n] (A B : Matrix n n 𝕜) :
    matrixNorm2 (A * B) ≤ matrixOpNorm A * matrixNorm2 B := by
  rw [matrixNorm2_def, matrixNorm2_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (matrixHSNorm_mul_le_opNorm_mul_hsNorm A B) (Real.sqrt_nonneg _)

theorem matrixNorm2_mul_le_norm2_mul_opNorm [DecidableEq n] (A B : Matrix n n 𝕜) :
    matrixNorm2 (A * B) ≤ matrixNorm2 A * matrixOpNorm B := by
  rw [matrixNorm2_def, matrixNorm2_def, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (matrixHSNorm_mul_le_hsNorm_mul_opNorm A B) (Real.sqrt_nonneg _)

theorem matrixNorm2_unitary_mul [DecidableEq n] {U : Matrix n n 𝕜}
    (hU : U ∈ Matrix.unitaryGroup n 𝕜) (T : Matrix n n 𝕜) :
    matrixNorm2 (U * T) = matrixNorm2 T := by
  rw [matrixNorm2_def, matrixNorm2_def, matrixHSNorm_unitary_mul hU]

theorem matrixNorm2_mul_unitary [DecidableEq n] (T : Matrix n n 𝕜) {V : Matrix n n 𝕜}
    (hV : V ∈ Matrix.unitaryGroup n 𝕜) : matrixNorm2 (T * V) = matrixNorm2 T := by
  rw [matrixNorm2_def, matrixNorm2_def, matrixHSNorm_mul_unitary T hV]

theorem matrixHSNorm_one [DecidableEq n] :
    matrixHSNorm (1 : Matrix n n 𝕜) = √(Fintype.card n : ℝ) := by
  have hsq : matrixHSNorm (1 : Matrix n n 𝕜) ^ 2 = (Fintype.card n : ℝ) := by
    rw [matrixHSNorm_sq_eq_re_trace_conjTranspose_mul]; simp [Matrix.trace_one]
  rw [← Real.sqrt_sq (matrixHSNorm_nonneg (1 : Matrix n n 𝕜)), hsq]

theorem matrixNorm2_one [DecidableEq n] [Nonempty n] : matrixNorm2 (1 : Matrix n n 𝕜) = 1 := by
  have hpos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  rw [matrixNorm2_def, matrixHSNorm_one, div_self (Real.sqrt_ne_zero'.mpr hpos)]

theorem matrixNorm2_of_mem_unitaryGroup [DecidableEq n] [Nonempty n]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) : matrixNorm2 U = 1 := by
  simpa only [Matrix.mul_one] using
    (matrixNorm2_unitary_mul hU (1 : Matrix n n 𝕜)).trans matrixNorm2_one

end MatrixNorms

/-! ### 2. Sign matrices, sign tensors, unimodular multilinear forms, slices, and KSZ constants -/

section SignMatrix

/-- A real matrix is a sign matrix if all of its entries lie in $\{1, -1\}$. -/
def IsSignMatrix {m n : Type*} (M : Matrix m n ℝ) : Prop := ∀ i j, M i j = 1 ∨ M i j = -1

theorem isSignMatrix_def {m n : Type*} (M : Matrix m n ℝ) :
    IsSignMatrix M ↔ ∀ i j, M i j = 1 ∨ M i j = -1 := by rfl

@[simp, grind =]
theorem isSignMatrix_iff {m n : Type*} {M : Matrix m n ℝ} :
    IsSignMatrix M ↔ ∀ i j, M i j = 1 ∨ M i j = -1 := by rfl

theorem IsSignMatrix.abs_apply {m n : Type*} {M : Matrix m n ℝ} (hM : IsSignMatrix M)
    (i : m) (j : n) : |M i j| = 1 := by rcases hM i j with h | h <;> simp [h]

theorem IsSignMatrix.sq_apply {m n : Type*} {M : Matrix m n ℝ} (hM : IsSignMatrix M)
    (i : m) (j : n) : M i j ^ 2 = 1 := by rcases hM i j with h | h <;> simp [h]

theorem IsSignMatrix.norm_apply {m n : Type*} {M : Matrix m n ℝ} (hM : IsSignMatrix M)
    (i : m) (j : n) : ‖M i j‖ = 1 := by rw [Real.norm_eq_abs, hM.abs_apply]

theorem IsSignMatrix.matrixHSNorm_sq {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hM : IsSignMatrix M) :
    Papers.arxiv_2608_08246.matrixHSNorm M ^ 2 =
      (Fintype.card m : ℝ) * (Fintype.card n : ℝ) := by
  rw [Papers.arxiv_2608_08246.matrixHSNorm_sq]; simp [hM.norm_apply]

theorem IsSignMatrix.transpose {m n : Type*} {M : Matrix m n ℝ} (hM : IsSignMatrix M) :
    IsSignMatrix Mᵀ := fun i j ↦ hM j i

theorem IsSignMatrix.neg {m n : Type*} {M : Matrix m n ℝ} (hM : IsSignMatrix M) :
    IsSignMatrix (-M) := fun i j ↦ by
  rcases hM i j with h | h
  · right; simp [h]
  · left; simp [h]

theorem IsSignMatrix.submatrix {m n m' n' : Type*} {M : Matrix m n ℝ} (hM : IsSignMatrix M)
    (f : m' → m) (g : n' → n) : IsSignMatrix (M.submatrix f g) := fun i j ↦ hM (f i) (g j)

end SignMatrix

section MultilinearForms

/-- Real continuous $k$-linear forms on $\ell_2^{d_1} \times \cdots \times \ell_2^{d_k}$. -/
abbrev MultilinearForm (k : ℕ) (d : Fin k → ℕ) : Type :=
  ContinuousMultilinearMap ℝ (fun j : Fin k ↦ EuclideanSpace ℝ (Fin (d j))) ℝ

/-- A real $k$-tensor is a sign tensor if all of its canonical entries lie in $\{1, -1\}$. -/
def IsSignTensor {k : ℕ} {d : Fin k → ℕ} (E : (∀ j : Fin k, Fin (d j)) → ℝ) : Prop :=
  ∀ idx, E idx = 1 ∨ E idx = -1

theorem isSignTensor_def {k : ℕ} {d : Fin k → ℕ} (E : (∀ j : Fin k, Fin (d j)) → ℝ) :
    IsSignTensor E ↔ ∀ idx, E idx = 1 ∨ E idx = -1 := by rfl

@[simp, grind =]
theorem isSignTensor_iff {k : ℕ} {d : Fin k → ℕ} {E : (∀ j : Fin k, Fin (d j)) → ℝ} :
    IsSignTensor E ↔ ∀ idx, E idx = 1 ∨ E idx = -1 := by rfl

theorem IsSignTensor.abs_apply {k : ℕ} {d : Fin k → ℕ} {E : (∀ j : Fin k, Fin (d j)) → ℝ}
    (hE : IsSignTensor E) (idx : ∀ j : Fin k, Fin (d j)) : |E idx| = 1 := by
  rcases hE idx with h | h <;> simp [h]

theorem IsSignTensor.sq_apply {k : ℕ} {d : Fin k → ℕ} {E : (∀ j : Fin k, Fin (d j)) → ℝ}
    (hE : IsSignTensor E) (idx : ∀ j : Fin k, Fin (d j)) : E idx ^ 2 = 1 := by
  rcases hE idx with h | h <;> simp [h]

theorem isSignTensor_const_one {k : ℕ} {d : Fin k → ℕ} :
    IsSignTensor (fun _ : ∀ j : Fin k, Fin (d j) ↦ (1 : ℝ)) := fun _ ↦ Or.inl rfl

theorem finite_setOf_isSignTensor {k : ℕ} {d : Fin k → ℕ} :
    {E : (∀ j : Fin k, Fin (d j)) → ℝ | IsSignTensor E}.Finite := by
  have hpm : ({1, -1} : Set ℝ).Finite := (Set.finite_singleton (-1)).insert 1
  exact Set.Finite.subset (Set.Finite.pi fun _ : ∀ j : Fin k, Fin (d j) ↦ hpm)
    fun _ hE idx _ ↦ hE idx

private noncomputable def basisMonomial {k : ℕ} {d : Fin k → ℕ}
    (idx : ∀ j : Fin k, Fin (d j)) : MultilinearForm k d :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
    (fun j ↦ EuclideanSpace.proj (𝕜 := ℝ) (idx j))

private theorem basisMonomial_apply {k : ℕ} {d : Fin k → ℕ}
    (idx : ∀ j : Fin k, Fin (d j)) (z : ∀ j : Fin k, EuclideanSpace ℝ (Fin (d j))) :
    basisMonomial idx z = ∏ j : Fin k, (z j).ofLp (idx j) := by rfl

/-- The continuous $k$-linear form associated to a coordinate tensor $X$. -/
noncomputable def multilinearFormOfTensor {k : ℕ} {d : Fin k → ℕ}
    (X : (∀ j : Fin k, Fin (d j)) → ℝ) : MultilinearForm k d :=
  ∑ idx : ∀ j : Fin k, Fin (d j), X idx • basisMonomial idx

@[simp, grind =]
theorem multilinearFormOfTensor_apply {k : ℕ} {d : Fin k → ℕ}
    (X : (∀ j : Fin k, Fin (d j)) → ℝ) (z : ∀ j : Fin k, EuclideanSpace ℝ (Fin (d j))) :
    multilinearFormOfTensor X z =
      ∑ idx : ∀ j : Fin k, Fin (d j), X idx * ∏ j : Fin k, (z j).ofLp (idx j) := by
  simp [multilinearFormOfTensor, basisMonomial_apply]

@[simp, grind =]
theorem multilinearFormOfTensor_zero {k : ℕ} {d : Fin k → ℕ} :
    multilinearFormOfTensor (0 : (∀ j : Fin k, Fin (d j)) → ℝ) = 0 := by ext; simp

theorem multilinearFormOfTensor_add {k : ℕ} {d : Fin k → ℕ}
    (X Y : (∀ j : Fin k, Fin (d j)) → ℝ) :
    multilinearFormOfTensor (X + Y) =
      multilinearFormOfTensor X + multilinearFormOfTensor Y := by
  ext; simp [add_mul, Finset.sum_add_distrib]

theorem multilinearFormOfTensor_smul {k : ℕ} {d : Fin k → ℕ}
    (c : ℝ) (X : (∀ j : Fin k, Fin (d j)) → ℝ) :
    multilinearFormOfTensor (c • X) = c • multilinearFormOfTensor X := by
  ext; simp [mul_assoc, Finset.mul_sum]

/-- The coordinate tensor of a continuous $k$-linear form $A$ on canonical basis vectors. -/
noncomputable def tensorOfMultilinearForm {k : ℕ} {d : Fin k → ℕ}
    (A : MultilinearForm k d) (idx : ∀ j : Fin k, Fin (d j)) : ℝ :=
  A (fun j ↦ EuclideanSpace.single (idx j) 1)

theorem tensorOfMultilinearForm_apply {k : ℕ} {d : Fin k → ℕ}
    (A : MultilinearForm k d) (idx : ∀ j : Fin k, Fin (d j)) :
    tensorOfMultilinearForm A idx = A (fun j ↦ EuclideanSpace.single (idx j) 1) := by rfl

@[simp, grind =]
theorem tensorOfMultilinearForm_multilinearFormOfTensor {k : ℕ} {d : Fin k → ℕ}
    (X : (∀ j : Fin k, Fin (d j)) → ℝ) :
    tensorOfMultilinearForm (multilinearFormOfTensor X) = X := by
  ext idx
  rw [tensorOfMultilinearForm_apply, multilinearFormOfTensor_apply]
  refine (Finset.sum_eq_single idx ?_ ?_).trans ?_
  · intro idx' _ hne
    rcases Function.ne_iff.mp hne with ⟨j₀, hj₀⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀.symm]), mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ idx))
  · rw [Finset.prod_eq_one fun j _ ↦ by simp, mul_one]

@[simp, grind =]
theorem multilinearFormOfTensor_tensorOfMultilinearForm {k : ℕ} {d : Fin k → ℕ}
    (A : MultilinearForm k d) :
    multilinearFormOfTensor (tensorOfMultilinearForm A) = A := by
  ext z
  have hz : z = fun j ↦ ∑ i : Fin (d j), (z j).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    funext j; ext i; simp [Pi.single_apply]
  conv_rhs => rw [hz]
  rw [ContinuousMultilinearMap.map_sum, multilinearFormOfTensor_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [A.map_smul_univ, smul_eq_mul, mul_comm, tensorOfMultilinearForm_apply]

theorem multilinearFormOfTensor_injective {k : ℕ} {d : Fin k → ℕ} :
    Function.Injective (multilinearFormOfTensor (k := k) (d := d)) :=
  Function.LeftInverse.injective tensorOfMultilinearForm_multilinearFormOfTensor

theorem tensorOfMultilinearForm_injective {k : ℕ} {d : Fin k → ℕ} :
    Function.Injective (tensorOfMultilinearForm (k := k) (d := d)) :=
  Function.LeftInverse.injective multilinearFormOfTensor_tensorOfMultilinearForm

/-- A real continuous $k$-linear form is unimodular if its canonical coordinate tensor has all
entries in $\{1, -1\}$. -/
def IsUnimodularForm {k : ℕ} {d : Fin k → ℕ} (A : MultilinearForm k d) : Prop :=
  IsSignTensor (tensorOfMultilinearForm A)

theorem isUnimodularForm_def {k : ℕ} {d : Fin k → ℕ} (A : MultilinearForm k d) :
    IsUnimodularForm A ↔ IsSignTensor (tensorOfMultilinearForm A) := by rfl

@[simp, grind =]
theorem isUnimodularForm_iff {k : ℕ} {d : Fin k → ℕ} {A : MultilinearForm k d} :
    IsUnimodularForm A ↔
      ∀ idx : ∀ j : Fin k, Fin (d j),
        A (fun j ↦ EuclideanSpace.single (idx j) 1) = 1 ∨
          A (fun j ↦ EuclideanSpace.single (idx j) 1) = -1 := by rfl

theorem isUnimodularForm_iff_exists_signTensor {k : ℕ} {d : Fin k → ℕ}
    {A : MultilinearForm k d} :
    IsUnimodularForm A ↔ ∃ E, IsSignTensor E ∧ multilinearFormOfTensor E = A := by
  refine ⟨fun hA ↦ ⟨tensorOfMultilinearForm A, hA,
    multilinearFormOfTensor_tensorOfMultilinearForm A⟩, ?_⟩
  rintro ⟨E, hE, rfl⟩
  rwa [isUnimodularForm_def, tensorOfMultilinearForm_multilinearFormOfTensor]

theorem IsSignTensor.isUnimodularForm_multilinearFormOfTensor {k : ℕ} {d : Fin k → ℕ}
    {E : (∀ j : Fin k, Fin (d j)) → ℝ} (hE : IsSignTensor E) :
    IsUnimodularForm (multilinearFormOfTensor E) := by
  rwa [isUnimodularForm_def, tensorOfMultilinearForm_multilinearFormOfTensor]

theorem finite_setOf_isUnimodularForm {k : ℕ} {d : Fin k → ℕ} :
    {A : MultilinearForm k d | IsUnimodularForm A}.Finite := by
  have heq : {A : MultilinearForm k d | IsUnimodularForm A} =
      multilinearFormOfTensor '' {E | IsSignTensor E} := by
    ext A; rw [Set.mem_ofPred_eq, isUnimodularForm_iff_exists_signTensor]; rfl
  rw [heq]; exact finite_setOf_isSignTensor.image _

theorem nonempty_setOf_isUnimodularForm {k : ℕ} {d : Fin k → ℕ} :
    {A : MultilinearForm k d | IsUnimodularForm A}.Nonempty :=
  ⟨multilinearFormOfTensor (fun _ ↦ 1),
    isSignTensor_const_one.isUnimodularForm_multilinearFormOfTensor⟩

end MultilinearForms

section TrilinearForms

/-- Real continuous trilinear forms on $\ell_2^r \times \ell_2^m \times \ell_2^n$. -/
abbrev TrilinearForm (r m n : ℕ) : Type := MultilinearForm 3 ![r, m, n]

private def trilinearIdx {r m n : ℕ} (i : Fin r) (j : Fin m) (k : Fin n) :
    ∀ l : Fin 3, Fin (![r, m, n] l) :=
  Fin.cons (α := fun l : Fin 3 ↦ Fin (![r, m, n] l)) i
    (Fin.cons (α := fun l : Fin 2 ↦ Fin (![m, n] l)) j
      (Fin.cons (α := fun l : Fin 1 ↦ Fin (![n] l)) k finZeroElim))

private theorem trilinearIdx_zero {r m n : ℕ} (i : Fin r) (j : Fin m) (k : Fin n) :
    trilinearIdx i j k 0 = i := Fin.cons_zero _ _

private theorem trilinearIdx_one {r m n : ℕ} (i : Fin r) (j : Fin m) (k : Fin n) :
    trilinearIdx i j k 1 = j := (Fin.cons_succ _ _ 0).trans (Fin.cons_zero _ _)

private theorem trilinearIdx_two {r m n : ℕ} (i : Fin r) (j : Fin m) (k : Fin n) :
    trilinearIdx i j k 2 = k :=
  (Fin.cons_succ _ _ (Fin.succ 0)).trans ((Fin.cons_succ _ _ 0).trans (Fin.cons_zero _ _))

private theorem trilinearIdx_eta {r m n : ℕ} (idx : ∀ l : Fin 3, Fin (![r, m, n] l)) :
    trilinearIdx (idx 0) (idx 1) (idx 2) = idx := funext fun l ↦
  Fin.cases (trilinearIdx_zero _ _ _) (fun l₁ ↦ Fin.cases (trilinearIdx_one _ _ _)
    (fun l₂ ↦ Fin.cases (trilinearIdx_two _ _ _) finZeroElim l₂) l₁) l

/-- Argument tuple $(x, y, z)$ for `TrilinearForm r m n`. -/
def trilinearArgs {r m n : ℕ} (x : EuclideanSpace ℝ (Fin r)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : ∀ j : Fin 3, EuclideanSpace ℝ (Fin (![r, m, n] j)) :=
  Fin.cons (α := fun j : Fin 3 ↦ EuclideanSpace ℝ (Fin (![r, m, n] j))) x
    (Fin.cons (α := fun j : Fin 2 ↦ EuclideanSpace ℝ (Fin (![m, n] j))) y
      (Fin.cons (α := fun j : Fin 1 ↦ EuclideanSpace ℝ (Fin (![n] j))) z finZeroElim))

@[simp, grind =]
theorem trilinearArgs_zero {r m n : ℕ} (x : EuclideanSpace ℝ (Fin r))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    trilinearArgs x y z 0 = x := Fin.cons_zero _ _

@[simp, grind =]
theorem trilinearArgs_one {r m n : ℕ} (x : EuclideanSpace ℝ (Fin r))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    trilinearArgs x y z 1 = y := (Fin.cons_succ _ _ 0).trans (Fin.cons_zero _ _)

@[simp, grind =]
theorem trilinearArgs_two {r m n : ℕ} (x : EuclideanSpace ℝ (Fin r))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    trilinearArgs x y z 2 = z :=
  (Fin.cons_succ _ _ (Fin.succ 0)).trans ((Fin.cons_succ _ _ 0).trans (Fin.cons_zero _ _))

private theorem trilinearArgs_eta {r m n : ℕ}
    (v : ∀ j : Fin 3, EuclideanSpace ℝ (Fin (![r, m, n] j))) :
    trilinearArgs (v 0) (v 1) (v 2) = v := funext fun j ↦
  Fin.cases (trilinearArgs_zero _ _ _) (fun j₁ ↦ Fin.cases (trilinearArgs_one _ _ _)
    (fun j₂ ↦ Fin.cases (trilinearArgs_two _ _ _) finZeroElim j₂) j₁) j

private theorem trilinearArgs_single_eq {r m n : ℕ} (i : Fin r) (j : Fin m) (k : Fin n) :
    trilinearArgs (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) =
      (fun l : Fin 3 ↦ EuclideanSpace.single (trilinearIdx i j k l) (1 : ℝ)) := by
  funext l
  refine Fin.cases ?_ (fun l₁ ↦ Fin.cases ?_ (fun l₂ ↦ Fin.cases ?_ finZeroElim l₂) l₁) l
  · exact (trilinearArgs_zero _ _ _).trans
      (congrArg (EuclideanSpace.single · (1 : ℝ)) (trilinearIdx_zero i j k)).symm
  · exact (trilinearArgs_one _ _ _).trans
      (congrArg (EuclideanSpace.single · (1 : ℝ)) (trilinearIdx_one i j k)).symm
  · exact (trilinearArgs_two _ _ _).trans
      (congrArg (EuclideanSpace.single · (1 : ℝ)) (trilinearIdx_two i j k)).symm

theorem forall_trilinearArgs {r m n : ℕ}
    {P : (∀ j : Fin 3, EuclideanSpace ℝ (Fin (![r, m, n] j))) → Prop} :
    (∀ v, P v) ↔ ∀ x y z, P (trilinearArgs x y z) :=
  ⟨fun h x y z ↦ h (trilinearArgs x y z), fun h v ↦ trilinearArgs_eta v ▸ h (v 0) (v 1) (v 2)⟩

/-- Sign 3-tensors $E \in \{-1, 1\}^{r \times m \times n}$. -/
def IsSignTensor3 {r m n : ℕ} (E : Fin r → Fin m → Fin n → ℝ) : Prop :=
  ∀ i j k, E i j k = 1 ∨ E i j k = -1

theorem isSignTensor3_def {r m n : ℕ} (E : Fin r → Fin m → Fin n → ℝ) :
    IsSignTensor3 E ↔ ∀ i j k, E i j k = 1 ∨ E i j k = -1 := by rfl

@[simp, grind =]
theorem isSignTensor3_iff {r m n : ℕ} {E : Fin r → Fin m → Fin n → ℝ} :
    IsSignTensor3 E ↔ ∀ i j k, E i j k = 1 ∨ E i j k = -1 := by rfl

/-- Trilinear form on $\ell_2^r \times \ell_2^m \times \ell_2^n$ associated to a 3-tensor $E$. -/
noncomputable def trilinearFormOfTensor {r m n : ℕ}
    (E : Fin r → Fin m → Fin n → ℝ) : TrilinearForm r m n :=
  multilinearFormOfTensor (fun idx ↦
    E (Fin.cast rfl (idx 0)) (Fin.cast rfl (idx 1)) (Fin.cast rfl (idx 2)))

@[simp, grind =]
theorem trilinearFormOfTensor_trilinearArgs {r m n : ℕ}
    (E : Fin r → Fin m → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin r))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    trilinearFormOfTensor E (trilinearArgs x y z) =
      ∑ i : Fin r, ∑ j : Fin m, ∑ k : Fin n, E i j k * x.ofLp i * y.ofLp j * z.ofLp k := by
  rw [trilinearFormOfTensor, multilinearFormOfTensor_apply]
  let e : (Fin r × Fin m × Fin n) ≃ (∀ j : Fin 3, Fin (![r, m, n] j)) :=
    { toFun := fun p ↦ trilinearIdx p.1 p.2.1 p.2.2
      invFun := fun idx ↦ (Fin.cast rfl (idx 0), Fin.cast rfl (idx 1), Fin.cast rfl (idx 2))
      left_inv := fun ⟨_, _, _⟩ ↦ by simp [trilinearIdx_zero, trilinearIdx_one, trilinearIdx_two]
      right_inv := trilinearIdx_eta }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod : (∏ l : Fin 3, (trilinearArgs x y z l).ofLp (e (i, j, k) l)) =
      x.ofLp i * y.ofLp j * z.ofLp k := by
    rw [Fin.prod_univ_three]
    change (trilinearArgs x y z 0).ofLp (trilinearIdx i j k 0) *
        (trilinearArgs x y z 1).ofLp (trilinearIdx i j k 1) *
        (trilinearArgs x y z 2).ofLp (trilinearIdx i j k 2) = _
    rw [trilinearArgs_zero, trilinearArgs_one, trilinearArgs_two,
      trilinearIdx_zero, trilinearIdx_one, trilinearIdx_two]
  rw [hprod]; simp [e, trilinearIdx_zero, trilinearIdx_one, trilinearIdx_two, mul_assoc]

/-- Spectral norm $\|\mathcal{E}\|_\sigma = \|A_{\mathcal{E}}\|$ of a curried 3-tensor. -/
noncomputable def tensorSpectralNorm3 {r m n : ℕ} (E : Fin r → Fin m → Fin n → ℝ) : ℝ :=
  ‖trilinearFormOfTensor E‖

theorem tensorSpectralNorm3_def {r m n : ℕ} (E : Fin r → Fin m → Fin n → ℝ) :
    tensorSpectralNorm3 E = ‖trilinearFormOfTensor E‖ := by rfl

/-- Unimodular trilinear forms on $\ell_2^r \times \ell_2^m \times \ell_2^n$. -/
abbrev IsUnimodularTrilinearForm {r m n : ℕ} (A : TrilinearForm r m n) : Prop := IsUnimodularForm A

theorem isUnimodularTrilinearForm_iff_exists_signTensor3 {r m n : ℕ} {A : TrilinearForm r m n} :
    IsUnimodularTrilinearForm A ↔ ∃ E, IsSignTensor3 E ∧ trilinearFormOfTensor E = A := by
  change IsUnimodularForm A ↔ _; rw [isUnimodularForm_iff_exists_signTensor]
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨fun i j k ↦ X (trilinearIdx i j k), fun i j k ↦ hX _, ?_⟩
    rw [trilinearFormOfTensor]; congr 1; funext idx; exact congrArg X (trilinearIdx_eta idx)
  · rintro ⟨E, hE, rfl⟩
    exact ⟨fun idx ↦ E (Fin.cast rfl (idx 0)) (Fin.cast rfl (idx 1)) (Fin.cast rfl (idx 2)),
      fun idx ↦ hE _ _ _, rfl⟩

/-- The $i$-th $m \times n$ matrix slice $M_i$ of a trilinear form $A$. -/
noncomputable def sliceMatrix {r m n : ℕ} (A : TrilinearForm r m n) (i : Fin r) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    A (trilinearArgs (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1))

@[simp, grind =]
theorem sliceMatrix_apply {r m n : ℕ} (A : TrilinearForm r m n)
    (i : Fin r) (j : Fin m) (k : Fin n) :
    sliceMatrix A i j k =
      A (trilinearArgs (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) := by rfl

/-- Linear pencil $M(x) = \sum_{i=1}^r x_i M_i$ of matrix slices of a trilinear form $A$. -/
noncomputable def slicePencil {r m n : ℕ} (A : TrilinearForm r m n)
    (x : EuclideanSpace ℝ (Fin r)) : Matrix (Fin m) (Fin n) ℝ :=
  ∑ i : Fin r, x.ofLp i • sliceMatrix A i

theorem slicePencil_def {r m n : ℕ} (A : TrilinearForm r m n)
    (x : EuclideanSpace ℝ (Fin r)) : slicePencil A x = ∑ i : Fin r, x.ofLp i • sliceMatrix A i :=
  by rfl

@[simp, grind =]
theorem slicePencil_zero {r m n : ℕ} (A : TrilinearForm r m n) : slicePencil A 0 = 0 := by
  simp [slicePencil_def]

theorem slicePencil_smul {r m n : ℕ} (A : TrilinearForm r m n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin r)) : slicePencil A (c • x) = c • slicePencil A x := by
  simp [slicePencil_def, Finset.smul_sum, mul_smul]

theorem slicePencil_add {r m n : ℕ} (A : TrilinearForm r m n)
    (x₁ x₂ : EuclideanSpace ℝ (Fin r)) :
    slicePencil A (x₁ + x₂) = slicePencil A x₁ + slicePencil A x₂ := by
  simp [slicePencil_def, add_smul, Finset.sum_add_distrib]

@[simp, grind =]
theorem slicePencil_single {r m n : ℕ} (A : TrilinearForm r m n) (i : Fin r) :
    slicePencil A (EuclideanSpace.single i 1) = sliceMatrix A i := by
  rw [slicePencil_def, Finset.sum_eq_single i]
  · simp
  · intro i' _ hne; simp [hne.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

/-- Constructs a trilinear form from its family of $r$ matrix slices of size $m \times n$. -/
noncomputable def trilinearFormOfSlices {r m n : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin n) ℝ) : TrilinearForm r m n :=
  trilinearFormOfTensor (fun i j k ↦ M i j k)

@[simp, grind =]
theorem trilinearFormOfSlices_trilinearArgs {r m n : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin r))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    trilinearFormOfSlices M (trilinearArgs x y z) =
      ∑ i : Fin r, ∑ j : Fin m, ∑ k : Fin n, M i j k * x.ofLp i * y.ofLp j * z.ofLp k :=
  trilinearFormOfTensor_trilinearArgs (fun i j k ↦ M i j k) x y z

@[simp, grind =]
theorem sliceMatrix_trilinearFormOfSlices {r m n : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin n) ℝ) (i : Fin r) :
    sliceMatrix (trilinearFormOfSlices M) i = M i := by
  ext j k
  rw [sliceMatrix_apply, trilinearArgs_single_eq, trilinearFormOfSlices, trilinearFormOfTensor,
    ← tensorOfMultilinearForm_apply, tensorOfMultilinearForm_multilinearFormOfTensor]
  simp [trilinearIdx_zero, trilinearIdx_one, trilinearIdx_two]

@[simp, grind =]
theorem trilinearFormOfSlices_sliceMatrix {r m n : ℕ} (A : TrilinearForm r m n) :
    trilinearFormOfSlices (sliceMatrix A) = A := by
  rw [trilinearFormOfSlices, trilinearFormOfTensor]
  have hten : (fun idx : ∀ l : Fin 3, Fin (![r, m, n] l) ↦
      sliceMatrix A (Fin.cast rfl (idx 0)) (Fin.cast rfl (idx 1)) (Fin.cast rfl (idx 2))) =
      tensorOfMultilinearForm A := funext fun idx ↦ by
    rw [sliceMatrix_apply, trilinearArgs_single_eq, tensorOfMultilinearForm_apply]
    exact congrArg A (congrArg (fun f : ∀ l : Fin 3, Fin (![r, m, n] l) ↦
      fun l ↦ EuclideanSpace.single (f l) (1 : ℝ)) (trilinearIdx_eta idx))
  rw [hten, multilinearFormOfTensor_tensorOfMultilinearForm]

theorem isUnimodularTrilinearForm_iff_forall_isSignMatrix_sliceMatrix {r m n : ℕ}
    {A : TrilinearForm r m n} :
    IsUnimodularTrilinearForm A ↔ ∀ i : Fin r, IsSignMatrix (sliceMatrix A i) := by
  change IsUnimodularForm A ↔ _; rw [isUnimodularForm_iff]
  constructor
  · intro hA i j k; rw [sliceMatrix_apply, trilinearArgs_single_eq]; exact hA (trilinearIdx i j k)
  · intro hM idx
    let i : Fin r := Fin.cast rfl (idx 0)
    let j : Fin m := Fin.cast rfl (idx 1)
    let k : Fin n := Fin.cast rfl (idx 2)
    have h := hM i j k
    rw [sliceMatrix_apply, trilinearArgs_single_eq] at h
    have heval : A (fun l ↦ EuclideanSpace.single (trilinearIdx i j k l) (1 : ℝ)) =
        A (fun l ↦ EuclideanSpace.single (idx l) (1 : ℝ)) :=
      congrArg (fun f : ∀ l : Fin 3, Fin (![r, m, n] l) ↦
        A (fun l ↦ EuclideanSpace.single (f l) (1 : ℝ))) (trilinearIdx_eta idx)
    rwa [heval] at h

@[grind =]
theorem isUnimodularTrilinearForm_trilinearFormOfSlices {r m n : ℕ}
    {M : Fin r → Matrix (Fin m) (Fin n) ℝ} :
    IsUnimodularTrilinearForm (trilinearFormOfSlices M) ↔ ∀ i : Fin r, IsSignMatrix (M i) := by
  rw [isUnimodularTrilinearForm_iff_forall_isSignMatrix_sliceMatrix]; simp

end TrilinearForms

section KSZConstants

/-- The $k$-linear Hilbertian Kahane--Salem--Zygmund constant $\Lambda_k(d_1, \dots, d_k)$. -/
noncomputable def kszLambdaMulti {k : ℕ} (d : Fin k → ℕ) : ℝ :=
  sInf (Norm.norm '' {A : MultilinearForm k d | IsUnimodularForm A})

theorem kszLambdaMulti_def {k : ℕ} (d : Fin k → ℕ) :
    kszLambdaMulti d = sInf (Norm.norm '' {A : MultilinearForm k d | IsUnimodularForm A}) := by rfl

/-- The trilinear Hilbertian Kahane--Salem--Zygmund constant $\Lambda(r, m, n)$. -/
noncomputable def kszLambda (r m n : ℕ) : ℝ :=
  sInf (Norm.norm '' {A : TrilinearForm r m n | IsUnimodularTrilinearForm A})

theorem kszLambda_def (r m n : ℕ) :
    kszLambda r m n =
      sInf (Norm.norm '' {A : TrilinearForm r m n | IsUnimodularTrilinearForm A}) := by rfl

/-- Normalized trilinear Hilbertian KSZ constant $K(r, m, n) = \Lambda(r, m, n) / \sqrt{n}$. -/
noncomputable def kszK (r m n : ℕ) : ℝ := kszLambda r m n / √(n : ℝ)

theorem kszK_def (r m n : ℕ) : kszK r m n = kszLambda r m n / √(n : ℝ) := by rfl

/-- Square-slice normalized trilinear Hilbertian KSZ constant $K_{r, n} = K(r, n, n)$. -/
noncomputable def kszKDiag (r n : ℕ) : ℝ := kszK r n n

theorem kszKDiag_def (r n : ℕ) : kszKDiag r n = kszK r n n := by rfl

@[simp, grind =]
theorem kszLambdaMulti_three_eq_kszLambda (r m n : ℕ) :
    kszLambdaMulti ![r, m, n] = kszLambda r m n := by rfl

theorem kszLambdaMulti_le_norm {k : ℕ} {d : Fin k → ℕ} {A : MultilinearForm k d}
    (hA : IsUnimodularForm A) : kszLambdaMulti d ≤ ‖A‖ :=
  csInf_le ⟨0, by rintro _ ⟨B, _, rfl⟩; exact norm_nonneg B⟩ ⟨A, hA, rfl⟩

theorem kszLambda_le_norm {r m n : ℕ} {A : TrilinearForm r m n}
    (hA : IsUnimodularTrilinearForm A) : kszLambda r m n ≤ ‖A‖ := kszLambdaMulti_le_norm hA

theorem exists_isUnimodularForm_norm_eq_kszLambdaMulti {k : ℕ} (d : Fin k → ℕ) :
    ∃ A : MultilinearForm k d, IsUnimodularForm A ∧ ‖A‖ = kszLambdaMulti d := by
  have hfin : (Norm.norm '' {A : MultilinearForm k d | IsUnimodularForm A}).Finite :=
    finite_setOf_isUnimodularForm.image _
  have hne : (Norm.norm '' {A : MultilinearForm k d | IsUnimodularForm A}).Nonempty :=
    nonempty_setOf_isUnimodularForm.image _
  have hbdd : BddBelow (Norm.norm '' {A : MultilinearForm k d | IsUnimodularForm A}) :=
    ⟨0, by rintro _ ⟨B, _, rfl⟩; exact norm_nonneg B⟩
  rcases hfin.isClosed.csInf_mem hne hbdd with ⟨A, hA, hnorm⟩
  exact ⟨A, hA, hnorm⟩

theorem exists_isUnimodularTrilinearForm_norm_eq_kszLambda (r m n : ℕ) :
    ∃ A : TrilinearForm r m n, IsUnimodularTrilinearForm A ∧ ‖A‖ = kszLambda r m n :=
  exists_isUnimodularForm_norm_eq_kszLambdaMulti ![r, m, n]

theorem kszLambdaMulti_nonneg {k : ℕ} (d : Fin k → ℕ) : 0 ≤ kszLambdaMulti d := by
  rcases exists_isUnimodularForm_norm_eq_kszLambdaMulti d with ⟨A, _, hA⟩
  rw [← hA]; exact norm_nonneg A

theorem kszLambda_nonneg (r m n : ℕ) : 0 ≤ kszLambda r m n := kszLambdaMulti_nonneg ![r, m, n]

theorem kszK_nonneg (r m n : ℕ) : 0 ≤ kszK r m n :=
  div_nonneg (kszLambda_nonneg r m n) (Real.sqrt_nonneg _)

theorem kszKDiag_nonneg (r n : ℕ) : 0 ≤ kszKDiag r n := kszK_nonneg r n n

end KSZConstants

/-! ### 3. Defects, Hadamard orders, Hurwitz--Radon function and families -/

section Defects

/-- Diagonal Gram defect $C_i = M M^T - d I_m$ of a real $m \times n$ matrix $M$. -/
def diagDefect {m : Type*} [DecidableEq m] {n : Type*} [Fintype n]
    (d : ℕ) (M : Matrix m n ℝ) : Matrix m m ℝ := M * Mᵀ - (d : ℝ) • 1

theorem diagDefect_def {m : Type*} [DecidableEq m] {n : Type*} [Fintype n]
    (d : ℕ) (M : Matrix m n ℝ) : diagDefect d M = M * Mᵀ - (d : ℝ) • 1 := by rfl

/-- Off-diagonal Gram anticommutator defect $D_{ij} = M_1 M_2^T + M_2 M_1^T$ of two real
$m \times n$ matrices. -/
def pairDefect {m n : Type*} [Fintype n] (M₁ M₂ : Matrix m n ℝ) : Matrix m m ℝ :=
  M₁ * M₂ᵀ + M₂ * M₁ᵀ

theorem pairDefect_def {m n : Type*} [Fintype n] (M₁ M₂ : Matrix m n ℝ) :
    pairDefect M₁ M₂ = M₁ * M₂ᵀ + M₂ * M₁ᵀ := by rfl

/-- Total fourth-moment Gram defect $\mathcal{D}(M_1, \dots, M_r)$ of an $r$-tuple of $m \times n$
real matrices. -/
noncomputable def sliceDefect {r m n : ℕ} (M : Fin r → Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  2 * ∑ i : Fin r, matrixHSNorm (diagDefect n (M i)) ^ 2 +
    matrixHSNorm (∑ i : Fin r, diagDefect n (M i)) ^ 2 +
    ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), matrixHSNorm (pairDefect (M i) (M j)) ^ 2

theorem sliceDefect_def {r m n : ℕ} (M : Fin r → Matrix (Fin m) (Fin n) ℝ) :
    sliceDefect M =
      2 * ∑ i : Fin r, matrixHSNorm (diagDefect n (M i)) ^ 2 +
        matrixHSNorm (∑ i : Fin r, diagDefect n (M i)) ^ 2 +
        ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
          matrixHSNorm (pairDefect (M i) (M j)) ^ 2 := by rfl

theorem isSymm_diagDefect {m : Type*} [DecidableEq m] {n : Type*} [Fintype n]
    (d : ℕ) (M : Matrix m n ℝ) : (diagDefect d M).IsSymm := by
  rw [Matrix.IsSymm, diagDefect_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]

theorem isSymm_pairDefect {m n : Type*} [Fintype n] (M₁ M₂ : Matrix m n ℝ) :
    (pairDefect M₁ M₂).IsSymm := by
  rw [Matrix.IsSymm, pairDefect_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]

theorem pairDefect_comm {m n : Type*} [Fintype n] (M₁ M₂ : Matrix m n ℝ) :
    pairDefect M₁ M₂ = pairDefect M₂ M₁ := add_comm _ _

theorem pairDefect_self {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    pairDefect M M = (2 : ℝ) • (M * Mᵀ) := (two_smul ℝ (M * Mᵀ)).symm

theorem sliceDefect_nonneg {r m n : ℕ} (M : Fin r → Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ sliceDefect M := by
  rw [sliceDefect_def]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =]
theorem sliceDefect_eq_zero_iff {r m n : ℕ} {M : Fin r → Matrix (Fin m) (Fin n) ℝ} :
    sliceDefect M = 0 ↔
      (∀ i : Fin r, diagDefect n (M i) = 0) ∧
        ∀ i j : Fin r, i < j → pairDefect (M i) (M j) = 0 := by
  constructor
  · intro h0
    rw [sliceDefect_def] at h0
    have ha : 0 ≤ ∑ i : Fin r, matrixHSNorm (diagDefect n (M i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hb : 0 ≤ matrixHSNorm (∑ i : Fin r, diagDefect n (M i)) ^ 2 := sq_nonneg _
    have hc : 0 ≤ ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
        matrixHSNorm (pairDefect (M i) (M j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hdiag_all := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (show ∑ i : Fin r, matrixHSNorm (diagDefect n (M i)) ^ 2 = 0 by linarith)
    have hpair_all := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
      (show ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
        matrixHSNorm (pairDefect (M i) (M j)) ^ 2 = 0 by linarith)
    refine ⟨fun i ↦ matrixHSNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp
      (hdiag_all i (Finset.mem_univ i))), fun i j hij ↦ ?_⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (hpair_all i (Finset.mem_univ i))
    exact matrixHSNorm_eq_zero_iff.mp
      (sq_eq_zero_iff.mp (hi j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)))
  · rintro ⟨hdiag, hpair⟩
    rw [sliceDefect_def]
    have h1 : ∑ i : Fin r, matrixHSNorm (diagDefect n (M i)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hdiag i]
    have h2 : ∑ i : Fin r, diagDefect n (M i) = 0 := Finset.sum_eq_zero fun i _ ↦ hdiag i
    have h3 : ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
        matrixHSNorm (pairDefect (M i) (M j)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        simp [hpair i j (Finset.mem_filter.mp hj).2]
    simp [h1, h2, h3]

end Defects

section HadamardAndHurwitzRadon

/-- A positive integer $n$ is a Hadamard order if there exists an $n \times n$ Hadamard matrix over
$\mathbb{Z}$. -/
def IsHadamardOrder (n : ℕ) : Prop := 0 < n ∧ ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard

theorem isHadamardOrder_def (n : ℕ) :
    IsHadamardOrder n ↔ 0 < n ∧ ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard := by rfl

@[simp, grind =]
theorem isHadamardOrder_iff {n : ℕ} :
    IsHadamardOrder n ↔ 0 < n ∧ ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard := by rfl

theorem IsHadamardOrder.pos {n : ℕ} (hn : IsHadamardOrder n) : 0 < n := hn.1

theorem isHadamardOrder_iff_exists_real_signMatrix {n : ℕ} :
    IsHadamardOrder n ↔
      0 < n ∧ ∃ H : Matrix (Fin n) (Fin n) ℝ, IsSignMatrix H ∧ H * Hᵀ = (n : ℝ) • 1 := by
  rw [isHadamardOrder_def]
  refine and_congr_right fun hn ↦ ⟨?_, ?_⟩
  · rintro ⟨H, hH⟩
    refine ⟨H.map (Int.cast : ℤ → ℝ), fun i j ↦ ?_, ?_⟩
    · rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j) with h | h <;> simp [h]
    · ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hH.mul_conjTranspose i) j)
  · rintro ⟨H, hsign, hmul⟩
    classical
    let HZ : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ if H i j = 1 then 1 else -1
    have hcast : ∀ i j, (HZ i j : ℝ) = H i j := fun i j ↦ by
      rcases hsign i j with h | h
      · simp [HZ, h]
      · simp [HZ, h, (by norm_num : (-1 : ℝ) ≠ 1)]
    have hreg : IsRegular (Fintype.card (Fin n) : ℤ) := by
      rw [Fintype.card_fin]
      have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
      exact ⟨fun _ _ h ↦ mul_left_cancel₀ hn0 h, fun _ _ h ↦ mul_right_cancel₀ hn0 h⟩
    refine ⟨HZ, (Matrix.isHadamard_iff_mul_conjTranspose hreg).mpr ⟨fun i j ↦ ?_, ?_⟩⟩
    · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]; by_cases h : H i j = 1 <;> simp [HZ, h]
    · ext i j; apply Int.cast_injective (α := ℝ)
      simpa [Matrix.mul_apply, Matrix.one_apply, hcast] using congrFun (congrFun hmul i) j

/-- Evaluation of the canonical Hurwitz--Radon function `TauCeti.radonHurwitz` on
$n = 2^{4 a + b} u$ with $b < 4$ and $u$ odd. -/
theorem radonHurwitz_eq_of_two_pow_mul_odd {a b u : ℕ} (hb : b < 4) (hu : Odd u) :
    TauCeti.radonHurwitz (2 ^ (4 * a + b) * u) = 8 * a + 2 ^ b := by
  rw [mul_comm, TauCeti.radonHurwitz_mul_odd (Nat.odd_iff.mp hu), TauCeti.radonHurwitz_two_pow,
    TauCeti.radonHurwitzOfVal_four_mul_add a hb]

/-- Real Hurwitz--Radon family of $s$ skew-symmetric orthogonal anticommuting $n \times n$
matrices. -/
@[mk_iff]
structure IsHurwitzRadonFamily {n s : ℕ} (E : Fin s → Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- Every matrix in the family is skew-symmetric. -/
  transpose_eq_neg : ∀ i, (E i)ᵀ = -E i
  /-- Every matrix in the family is orthogonal. -/
  transpose_mul_self : ∀ i, (E i)ᵀ * E i = 1
  /-- Distinct matrices in the family anticommute. -/
  mul_anticomm : ∀ ⦃i j⦄, i ≠ j → E i * E j = -(E j * E i)

/-- Integral Hurwitz--Radon family of $s$ skew-symmetric orthogonal anticommuting $n \times n$
matrices over $\mathbb{Z}$. -/
@[mk_iff]
structure IsIntegralHurwitzRadonFamily {n s : ℕ}
    (E : Fin s → Matrix (Fin n) (Fin n) ℤ) : Prop where
  /-- Every matrix in the family is skew-symmetric. -/
  transpose_eq_neg : ∀ i, (E i)ᵀ = -E i
  /-- Every matrix in the family is orthogonal over $\mathbb{Z}$. -/
  transpose_mul_self : ∀ i, (E i)ᵀ * E i = 1
  /-- Distinct matrices in the family anticommute. -/
  mul_anticomm : ∀ ⦃i j⦄, i ≠ j → E i * E j = -(E j * E i)

theorem IsHurwitzRadonFamily.sq_eq_neg_one {n s : ℕ} {E : Fin s → Matrix (Fin n) (Fin n) ℝ}
    (hE : IsHurwitzRadonFamily E) (i : Fin s) : E i * E i = -1 := by
  have h := hE.transpose_mul_self i
  rw [hE.transpose_eq_neg i, Matrix.neg_mul] at h; exact neg_eq_iff_eq_neg.mp h

theorem IsHurwitzRadonFamily.mul_transpose_self {n s : ℕ} {E : Fin s → Matrix (Fin n) (Fin n) ℝ}
    (hE : IsHurwitzRadonFamily E) (i : Fin s) : E i * (E i)ᵀ = 1 := by
  rw [hE.transpose_eq_neg i, Matrix.mul_neg, hE.sq_eq_neg_one i, neg_neg]

theorem IsIntegralHurwitzRadonFamily.sq_eq_neg_one {n s : ℕ}
    {E : Fin s → Matrix (Fin n) (Fin n) ℤ}
    (hE : IsIntegralHurwitzRadonFamily E) (i : Fin s) : E i * E i = -1 := by
  have h := hE.transpose_mul_self i
  rw [hE.transpose_eq_neg i, Matrix.neg_mul] at h; exact neg_eq_iff_eq_neg.mp h

theorem IsIntegralHurwitzRadonFamily.mul_transpose_self {n s : ℕ}
    {E : Fin s → Matrix (Fin n) (Fin n) ℤ}
    (hE : IsIntegralHurwitzRadonFamily E) (i : Fin s) : E i * (E i)ᵀ = 1 := by
  rw [hE.transpose_eq_neg i, Matrix.mul_neg, hE.sq_eq_neg_one i, neg_neg]

theorem IsIntegralHurwitzRadonFamily.toReal {n s : ℕ} {E : Fin s → Matrix (Fin n) (Fin n) ℤ}
    (hE : IsIntegralHurwitzRadonFamily E) :
    IsHurwitzRadonFamily (fun i ↦ (E i).map (Int.castRingHom ℝ)) where
  transpose_eq_neg i := by
    ext a b
    simpa using congrArg (Int.castRingHom ℝ) (congrFun (congrFun (hE.transpose_eq_neg i) a) b)
  transpose_mul_self i := by
    ext a b; simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (Int.castRingHom ℝ) (congrFun (congrFun (hE.transpose_mul_self i) a) b)
  mul_anticomm i j hij := by
    ext a b; simpa [Matrix.mul_apply] using
      congrArg (Int.castRingHom ℝ) (congrFun (congrFun (hE.mul_anticomm hij) a) b)

end HadamardAndHurwitzRadon

/-! ### 4. Spherical measures, higher-order operator map & defect, and approximation ratios -/

section SphericalAndHigherOrder

/-- The normalized rotation-invariant surface probability measure on $S^{r-1} \subset \ell_2^r$. -/
noncomputable def sphereProbMeasure (r : ℕ) :
    MeasureTheory.Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) :=
  ((MeasureTheory.Measure.toSphere
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin r)))) Set.univ)⁻¹ •
    MeasureTheory.Measure.toSphere MeasureTheory.volume

theorem sphereProbMeasure_def (r : ℕ) :
    sphereProbMeasure r =
      ((MeasureTheory.Measure.toSphere
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin r)))) Set.univ)⁻¹ •
        MeasureTheory.Measure.toSphere MeasureTheory.volume := by rfl

/-- In positive ambient dimension, `sphereProbMeasure r` is a probability measure. -/
instance isProbabilityMeasure_sphereProbMeasure (r : ℕ) [NeZero r] :
    MeasureTheory.IsProbabilityMeasure (sphereProbMeasure r) := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (NeZero.pos r)
  let μ := MeasureTheory.Measure.toSphere
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin r)))
  have : NeZero μ := ⟨MeasureTheory.Measure.toSphere_ne_zero _⟩
  rw [sphereProbMeasure_def]; exact MeasureTheory.isProbabilityMeasureSMul (μ := μ)

/-- `sphereProbMeasure r` is positive on nonempty open sets. -/
instance isOpenPosMeasure_sphereProbMeasure (r : ℕ) :
    (sphereProbMeasure r).IsOpenPosMeasure := by
  let μ := MeasureTheory.Measure.toSphere
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin r)))
  rw [sphereProbMeasure_def]
  exact MeasureTheory.Measure.isOpenPosMeasure_smul μ
    (ENNReal.inv_ne_zero.mpr (MeasureTheory.measure_ne_top μ Set.univ))

/-- Product probability measure $\mu = \sigma_{r_1} \times \cdots \times \sigma_{r_q}$ on
$S^{r_1 - 1} \times \cdots \times S^{r_q - 1}$. -/
noncomputable def sphereProdMeasure {q : ℕ} (r : Fin q → ℕ) :
    MeasureTheory.Measure (∀ ν : Fin q, Metric.sphere (0 : EuclideanSpace ℝ (Fin (r ν))) 1) :=
  MeasureTheory.Measure.pi (fun ν ↦ sphereProbMeasure (r ν))

theorem sphereProdMeasure_def {q : ℕ} (r : Fin q → ℕ) :
    sphereProdMeasure r = MeasureTheory.Measure.pi (fun ν ↦ sphereProbMeasure (r ν)) := by rfl

/-- When all mode dimensions $r_\nu$ are positive, `sphereProdMeasure r` is a probability
measure. -/
instance isProbabilityMeasure_sphereProdMeasure {q : ℕ} (r : Fin q → ℕ) [∀ ν, NeZero (r ν)] :
    MeasureTheory.IsProbabilityMeasure (sphereProdMeasure r) := by
  rw [sphereProdMeasure_def]; infer_instance

/-- When all mode dimensions $r_\nu$ are positive, `sphereProdMeasure r` is positive on nonempty
open sets. -/
instance isOpenPosMeasure_sphereProdMeasure {q : ℕ} (r : Fin q → ℕ) [∀ ν, NeZero (r ν)] :
    (sphereProdMeasure r).IsOpenPosMeasure := by
  rw [sphereProdMeasure_def]; infer_instance

/-- Dimension tuple $(r_1, \dots, r_q, m, n) : \mathrm{Fin}(q + 2) \to \mathbb{N}$. -/
def higherDims {q : ℕ} (r : Fin q → ℕ) (m n : ℕ) : Fin (q + 2) → ℕ := Fin.snoc (Fin.snoc r m) n

private theorem castAdd_two_eq_castSucc_castSucc {q : ℕ} (ν : Fin q) :
    Fin.castAdd 2 ν = ν.castSucc.castSucc := by ext; rfl

@[simp, grind =]
theorem higherDims_castAdd_two {q : ℕ} (r : Fin q → ℕ) (m n : ℕ) (ν : Fin q) :
    higherDims r m n (Fin.castAdd 2 ν) = r ν := by
  rw [higherDims, castAdd_two_eq_castSucc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

private theorem higherDims_castSucc_castSucc {q : ℕ} (r : Fin q → ℕ) (m n : ℕ) (ν : Fin q) :
    higherDims r m n ν.castSucc.castSucc = r ν := by
  rw [← castAdd_two_eq_castSucc_castSucc, higherDims_castAdd_two]

@[simp, grind =]
theorem higherDims_penultimate {q : ℕ} (r : Fin q → ℕ) (m n : ℕ) :
    higherDims r m n (Fin.castSucc (Fin.last q)) = m := by
  rw [higherDims, Fin.snoc_castSucc, Fin.snoc_last]

@[simp, grind =]
theorem higherDims_last {q : ℕ} (r : Fin q → ℕ) (m n : ℕ) :
    higherDims r m n (Fin.last (q + 1)) = n := by rw [higherDims, Fin.snoc_last]

/-- Packages $(x^{(1)}, \dots, x^{(q)})$, $y \in \ell_2^m$, and $z \in \ell_2^n$ into an argument
tuple for `MultilinearForm (q + 2) (higherDims r m n)`. -/
def higherArgs {q m n : ℕ} {r : Fin q → ℕ}
    (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    ∀ j : Fin (q + 2), EuclideanSpace ℝ (Fin (higherDims r m n j)) :=
  Fin.snoc (α := fun j : Fin (q + 2) ↦ EuclideanSpace ℝ (Fin (higherDims r m n j)))
    (Fin.snoc (α := fun j : Fin (q + 1) ↦ EuclideanSpace ℝ (Fin (higherDims r m n j.castSucc)))
      (fun ν : Fin q ↦ _root_.cast (by rw [higherDims_castSucc_castSucc]) (x ν))
      (_root_.cast (by rw [higherDims_penultimate]) y))
    (_root_.cast (by rw [higherDims_last]) z)

@[simp, grind =]
theorem higherArgs_castAdd_two {q m n : ℕ} {r : Fin q → ℕ}
    (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) (ν : Fin q) :
    higherArgs x y z (Fin.castAdd 2 ν) =
      _root_.cast (by rw [higherDims_castAdd_two]) (x ν) := by
  have h : ∀ (j₁ j₂ : Fin (q + 2)), j₁ = j₂ → HEq (higherArgs x y z j₁) (higherArgs x y z j₂) := by
    rintro j₁ _ rfl; exact HEq.rfl
  apply eq_of_heq
  refine (h _ _ (castAdd_two_eq_castSucc_castSucc ν)).trans ?_
  rw [higherArgs, Fin.snoc_castSucc, Fin.snoc_castSucc]

@[simp, grind =]
theorem higherArgs_penultimate {q m n : ℕ} {r : Fin q → ℕ}
    (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    higherArgs x y z (Fin.castSucc (Fin.last q)) =
      _root_.cast (by rw [higherDims_penultimate]) y := by
  rw [higherArgs, Fin.snoc_castSucc, Fin.snoc_last]

@[simp, grind =]
theorem higherArgs_last {q m n : ℕ} {r : Fin q → ℕ}
    (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    higherArgs x y z (Fin.last (q + 1)) = _root_.cast (by rw [higherDims_last]) z := by
  rw [higherArgs, Fin.snoc_last]

/-- The $m \times n$ coefficient slice matrix $T_\alpha$ of a $(q + 2)$-linear form $A$. -/
noncomputable def higherSliceMatrix {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n)) (α : ∀ ν : Fin q, Fin (r ν)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j s ↦
    A (higherArgs (fun ν ↦ EuclideanSpace.single (α ν) 1)
      (EuclideanSpace.single j 1) (EuclideanSpace.single s 1))

@[simp, grind =]
theorem higherSliceMatrix_apply {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n)) (α : ∀ ν : Fin q, Fin (r ν))
    (j : Fin m) (s : Fin n) :
    higherSliceMatrix A α j s =
      A (higherArgs (fun ν ↦ EuclideanSpace.single (α ν) 1)
        (EuclideanSpace.single j 1) (EuclideanSpace.single s 1)) := by rfl

/-- Higher-order coefficient operator map $\Phi_A(x^{(1)}, \dots, x^{(q)})$. -/
noncomputable def higherCoeffMap {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n))
    (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν))) : Matrix (Fin m) (Fin n) ℝ :=
  ∑ α : ∀ ν : Fin q, Fin (r ν), (∏ ν : Fin q, (x ν).ofLp (α ν)) • higherSliceMatrix A α

theorem higherCoeffMap_def {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n))
    (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν))) :
    higherCoeffMap A x =
      ∑ α : ∀ ν : Fin q, Fin (r ν), (∏ ν : Fin q, (x ν).ofLp (α ν)) • higherSliceMatrix A α := by
  rfl

theorem higherCoeffMap_single {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n)) (α : ∀ ν : Fin q, Fin (r ν)) :
    higherCoeffMap A (fun ν ↦ EuclideanSpace.single (α ν) 1) = higherSliceMatrix A α := by
  rw [higherCoeffMap_def, Finset.sum_eq_single α]
  · rw [Finset.prod_eq_one fun _ _ ↦ by simp, one_smul]
  · intro β _ hne
    rcases Function.ne_iff.mp hne with ⟨ν₀, hν₀⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ ν₀) (by simp [hν₀.symm]), zero_smul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ α))

/-- Higher-order normalized spherical $L^2$ Gram defect $\delta_k(A)$. -/
noncomputable def higherDefect {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n)) : ℝ :=
  ((m : ℝ) * (n : ℝ) ^ 2)⁻¹ *
    ∫ x, matrixHSNorm
      (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))) *
        (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))))ᵀ -
        (n : ℝ) • 1) ^ 2 ∂sphereProdMeasure r

theorem higherDefect_def {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n)) :
    higherDefect A =
      ((m : ℝ) * (n : ℝ) ^ 2)⁻¹ *
        ∫ x, matrixHSNorm
          (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))) *
            (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))))ᵀ -
            (n : ℝ) • 1) ^ 2 ∂sphereProdMeasure r := by rfl

/-- Normalized higher-order Hilbertian KSZ constant $K_k(r_1, \dots, r_q; n)$. -/
noncomputable def kszKMulti {q : ℕ} (r : Fin q → ℕ) (n : ℕ) : ℝ :=
  kszLambdaMulti (higherDims r n n) / √(n : ℝ)

theorem kszKMulti_def {q : ℕ} (r : Fin q → ℕ) (n : ℕ) :
    kszKMulti r n = kszLambdaMulti (higherDims r n n) / √(n : ℝ) := by rfl

end SphericalAndHigherOrder

section RankOneApproximation

/-- Euclidean (Frobenius) norm $\|\mathcal{X}\|_2$ of a real $k$-tensor. -/
noncomputable def tensorFrobeniusNorm {k : ℕ} {d : Fin k → ℕ}
    (X : (∀ j : Fin k, Fin (d j)) → ℝ) : ℝ := √(∑ idx : ∀ j : Fin k, Fin (d j), |X idx| ^ 2)

theorem tensorFrobeniusNorm_def {k : ℕ} {d : Fin k → ℕ}
    (X : (∀ j : Fin k, Fin (d j)) → ℝ) :
    tensorFrobeniusNorm X = √(∑ idx : ∀ j : Fin k, Fin (d j), |X idx| ^ 2) := by rfl

theorem tensorFrobeniusNorm_nonneg {k : ℕ} {d : Fin k → ℕ}
    (X : (∀ j : Fin k, Fin (d j)) → ℝ) : 0 ≤ tensorFrobeniusNorm X := Real.sqrt_nonneg _

theorem tensorFrobeniusNorm_sq {k : ℕ} {d : Fin k → ℕ}
    (X : (∀ j : Fin k, Fin (d j)) → ℝ) :
    tensorFrobeniusNorm X ^ 2 = ∑ idx : ∀ j : Fin k, Fin (d j), X idx ^ 2 := by
  rw [tensorFrobeniusNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [sq_abs]

@[simp, grind =]
theorem tensorFrobeniusNorm_eq_zero_iff {k : ℕ} {d : Fin k → ℕ}
    {X : (∀ j : Fin k, Fin (d j)) → ℝ} : tensorFrobeniusNorm X = 0 ↔ X = 0 := by
  have hsum_nonneg : 0 ≤ ∑ idx : ∀ j : Fin k, Fin (d j), |X idx| ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [tensorFrobeniusNorm_def, Real.sqrt_eq_zero hsum_nonneg,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

@[simp, grind =]
theorem tensorFrobeniusNorm_zero {k : ℕ} {d : Fin k → ℕ} :
    tensorFrobeniusNorm (0 : (∀ j : Fin k, Fin (d j)) → ℝ) = 0 := by
  simp [tensorFrobeniusNorm_eq_zero_iff]

theorem tensorFrobeniusNorm_smul {k : ℕ} {d : Fin k → ℕ}
    (c : ℝ) (X : (∀ j : Fin k, Fin (d j)) → ℝ) :
    tensorFrobeniusNorm (c • X) = |c| * tensorFrobeniusNorm X := by
  have hsq : tensorFrobeniusNorm (c • X) ^ 2 = (|c| * tensorFrobeniusNorm X) ^ 2 := by
    rw [tensorFrobeniusNorm_sq, mul_pow, sq_abs, tensorFrobeniusNorm_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_pow]
  have hrhs : 0 ≤ |c| * tensorFrobeniusNorm X :=
    mul_nonneg (abs_nonneg c) (tensorFrobeniusNorm_nonneg X)
  exact (nonneg_le_nonneg_of_sq_le_sq hrhs (by simpa [sq] using hsq.le)).antisymm
    (nonneg_le_nonneg_of_sq_le_sq (tensorFrobeniusNorm_nonneg _) (by simpa [sq] using hsq.ge))

theorem IsSignTensor.tensorFrobeniusNorm {k : ℕ} {d : Fin k → ℕ}
    {E : (∀ j : Fin k, Fin (d j)) → ℝ} (hE : IsSignTensor E) :
    Papers.arxiv_2608_08246.tensorFrobeniusNorm E = √(∏ j : Fin k, (d j : ℝ)) := by
  rw [tensorFrobeniusNorm_def]; congr 1; simp [hE.abs_apply]

/-- Spectral norm $\|\mathcal{X}\|_\sigma = \|A_{\mathcal{X}}\|$ of a real $k$-tensor. -/
noncomputable def tensorSpectralNorm {k : ℕ} {d : Fin k → ℕ}
    (X : (∀ j : Fin k, Fin (d j)) → ℝ) : ℝ := ‖multilinearFormOfTensor X‖

theorem tensorSpectralNorm_def {k : ℕ} {d : Fin k → ℕ}
    (X : (∀ j : Fin k, Fin (d j)) → ℝ) : tensorSpectralNorm X = ‖multilinearFormOfTensor X‖ := by
  rfl

theorem tensorSpectralNorm_nonneg {k : ℕ} {d : Fin k → ℕ}
    (X : (∀ j : Fin k, Fin (d j)) → ℝ) : 0 ≤ tensorSpectralNorm X := norm_nonneg _

@[simp, grind =]
theorem tensorSpectralNorm_zero {k : ℕ} {d : Fin k → ℕ} :
    tensorSpectralNorm (0 : (∀ j : Fin k, Fin (d j)) → ℝ) = 0 := by simp [tensorSpectralNorm_def]

theorem tensorSpectralNorm_smul {k : ℕ} {d : Fin k → ℕ}
    (c : ℝ) (X : (∀ j : Fin k, Fin (d j)) → ℝ) :
    tensorSpectralNorm (c • X) = |c| * tensorSpectralNorm X := by
  rw [tensorSpectralNorm_def, tensorSpectralNorm_def, multilinearFormOfTensor_smul, norm_smul,
    Real.norm_eq_abs]

/-- A real $k$-tensor $\mathcal{U}$ is an orthogonal tensor if there exists a mode $\nu$ such that
contracting $\mathcal{U}$ along all modes $\mu \ne \nu$ defines a multilinear orthogonal
multiplication preserving the product of Euclidean norms. -/
def IsOrthogonalTensor {k : ℕ} {d : Fin k → ℕ}
    (U : (∀ j : Fin k, Fin (d j)) → ℝ) : Prop :=
  ∃ ν : Fin k, ∀ u : ∀ μ : Fin k, EuclideanSpace ℝ (Fin (d μ)),
    ∑ i : Fin (d ν),
      (∑ idx : {idx : ∀ μ : Fin k, Fin (d μ) // idx ν = i},
        U idx.1 * ∏ μ ∈ Finset.univ.erase ν, (u μ).ofLp (idx.1 μ)) ^ 2 =
      ∏ μ ∈ Finset.univ.erase ν, ‖u μ‖ ^ 2

theorem isOrthogonalTensor_def {k : ℕ} {d : Fin k → ℕ}
    (U : (∀ j : Fin k, Fin (d j)) → ℝ) :
    IsOrthogonalTensor U ↔
      ∃ ν : Fin k, ∀ u : ∀ μ : Fin k, EuclideanSpace ℝ (Fin (d μ)),
        ∑ i : Fin (d ν),
          (∑ idx : {idx : ∀ μ : Fin k, Fin (d μ) // idx ν = i},
            U idx.1 * ∏ μ ∈ Finset.univ.erase ν, (u μ).ofLp (idx.1 μ)) ^ 2 =
          ∏ μ ∈ Finset.univ.erase ν, ‖u μ‖ ^ 2 := by rfl

/-- Unrestricted best rank-one approximation ratio $\mathrm{App}_k(\mathbb{R}; d_1, \dots, d_k)$. -/
noncomputable def bestRankOneAppRatio {k : ℕ} (d : Fin k → ℕ) : ℝ :=
  sInf ((fun X ↦ tensorSpectralNorm X / tensorFrobeniusNorm X) ''
    {X : (∀ j : Fin k, Fin (d j)) → ℝ | X ≠ 0})

theorem bestRankOneAppRatio_def {k : ℕ} (d : Fin k → ℕ) :
    bestRankOneAppRatio d =
      sInf ((fun X ↦ tensorSpectralNorm X / tensorFrobeniusNorm X) ''
        {X : (∀ j : Fin k, Fin (d j)) → ℝ | X ≠ 0}) := by rfl

/-- Sign-restricted best rank-one approximation ratio $\mathrm{App}_k^\pm(d_1, \dots, d_k)$. -/
noncomputable def signBestRankOneAppRatio {k : ℕ} (d : Fin k → ℕ) : ℝ :=
  sInf ((fun E ↦ tensorSpectralNorm E / tensorFrobeniusNorm E) ''
    {E : (∀ j : Fin k, Fin (d j)) → ℝ | IsSignTensor E})

theorem signBestRankOneAppRatio_def {k : ℕ} (d : Fin k → ℕ) :
    signBestRankOneAppRatio d =
      sInf ((fun E ↦ tensorSpectralNorm E / tensorFrobeniusNorm E) ''
        {E : (∀ j : Fin k, Fin (d j)) → ℝ | IsSignTensor E}) := by rfl

end RankOneApproximation

end Papers.arxiv_2608_08246
