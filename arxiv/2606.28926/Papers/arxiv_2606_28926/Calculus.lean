module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Liu, Huaze Tang, Shao-Lun Huang, "A
   Theoretical Interpretation of In-Context Learning via Probabilistic Modeling",
   arXiv:2606.28926 (v1), https://arxiv.org/abs/2606.28926. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.SingularValues

/-!
# Vector/Matrix Norms, Singular Value Inverse Bounds, Coordinate Calculus, and Taylor Theorems

Provides canonical norm bridges (`WithLp 1`, `EuclideanSpace ℝ (Fin K)`,
`Matrix.frobeniusNormedAddCommGroup`, and `Matrix.minSingularValue`), matrix inverse bounds,
coordinate partial derivatives, gradient, Hessian, Jacobian, Hessian symmetry, and multivariable
1st-, 2nd-, and 3rd-order Taylor expansions with Lagrange remainder on line segments for *A
Theoretical Interpretation of In-Context Learning via Probabilistic Modeling* (Zhenyu Liu, Huaze
Tang, Shao-Lun Huang, `arXiv:2606.28926v1`).

## Main declarations

* `vecL1Norm`, `vecNorm`, `frobeniusNorm`: canonical bridges to `WithLp 1`,
  `EuclideanSpace ℝ (Fin K)`, and `Matrix.frobeniusNormedAddCommGroup`.
* `minSingularValue_transpose`, `minSingularValue_neg`, `isUnit_det_of_le_minSingularValue`,
  `vecNorm_inv_mulVec_le_of_le_minSingularValue`,
  `frobeniusNorm_inv_mul_le_of_le_minSingularValue`,
  `frobeniusNorm_mul_inv_le_of_le_minSingularValue`: matrix inverse bounds via
  `Matrix.minSingularValue`.
* `partialDeriv`, `grad`, `hessian`, `jacobian`, `partialDeriv3`, `MemLineSegment`: coordinate
  calculus, `isSymm_hessian_of_contDiffOn`, and 1st-, 2nd-, and 3rd-order segment Taylor theorems.
-/

@[expose] public section

namespace Papers.arxiv_2606_28926

open Matrix
open scoped Real InnerProductSpace ContDiff BigOperators

/-! ### Section I: Canonical Vector and Matrix Norm Bridges -/

/-- The $\ell_1$ norm $\|a\|_1 = \sum_{k=1}^K |a_k|$ of a vector $a \in \mathbb{R}^K$, defined via
Mathlib's `WithLp 1 (Fin K → ℝ)`. -/
noncomputable abbrev vecL1Norm {K : ℕ} (a : Fin K → ℝ) : ℝ :=
  ‖WithLp.toLp 1 a‖

/-- Expansion of `vecL1Norm` as the sum of absolute entries. -/
theorem vecL1Norm_def {K : ℕ} (a : Fin K → ℝ) :
    vecL1Norm a = ∑ k : Fin K, |a k| := by
  change ‖WithLp.toLp 1 a‖ = ∑ k : Fin K, |a k|
  rw [PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

/-- The $\ell_1$ norm of a vector is nonnegative. -/
theorem vecL1Norm_nonneg {K : ℕ} (a : Fin K → ℝ) : 0 ≤ vecL1Norm a := norm_nonneg _

/-- The $\ell_1$ norm of the zero vector is zero. -/
theorem vecL1Norm_zero {K : ℕ} : vecL1Norm (0 : Fin K → ℝ) = 0 := by simp [vecL1Norm_def]

/-- The $\ell_1$ norm is invariant under negation. -/
theorem vecL1Norm_neg {K : ℕ} (a : Fin K → ℝ) : vecL1Norm (-a) = vecL1Norm a := by
  simp [vecL1Norm_def]

/-- The $\ell_1$ norm scales homogeneously under scalar multiplication. -/
theorem vecL1Norm_smul {K : ℕ} (c : ℝ) (a : Fin K → ℝ) :
    vecL1Norm (c • a) = |c| * vecL1Norm a := by
  simp [vecL1Norm_def, abs_mul, ← Finset.mul_sum]

/-- Triangle inequality for `vecL1Norm`. -/
theorem vecL1Norm_add_le {K : ℕ} (a b : Fin K → ℝ) :
    vecL1Norm (a + b) ≤ vecL1Norm a + vecL1Norm b := by
  rw [vecL1Norm_def, vecL1Norm_def, vecL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ abs_add_le (a k) (b k)

/-- The Euclidean norm $\|a\| = \sqrt{\sum_{k=1}^K a_k^2}$ of a vector $a \in \mathbb{R}^K$,
defined via Mathlib's `EuclideanSpace ℝ (Fin K)`. -/
noncomputable abbrev vecNorm {K : ℕ} (a : Fin K → ℝ) : ℝ :=
  ‖WithLp.toLp 2 a‖

/-- Expansion of `vecNorm` as the square root of the sum of squared entries. -/
theorem vecNorm_def {K : ℕ} (a : Fin K → ℝ) :
    vecNorm a = Real.sqrt (∑ k : Fin K, (a k) ^ 2) := by
  change ‖WithLp.toLp 2 a‖ = Real.sqrt (∑ k : Fin K, (a k) ^ 2)
  rw [EuclideanSpace.norm_eq]; simp

/-- The Euclidean norm of a vector is nonnegative. -/
theorem vecNorm_nonneg {K : ℕ} (a : Fin K → ℝ) : 0 ≤ vecNorm a := norm_nonneg _

/-- The squared Euclidean norm equals the sum of squared entries. -/
theorem sq_vecNorm {K : ℕ} (a : Fin K → ℝ) : vecNorm a ^ 2 = ∑ k : Fin K, (a k) ^ 2 := by
  rw [vecNorm_def]; exact Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (a k))

/-- Identification of `vecNorm` with the norm on `EuclideanSpace ℝ (Fin K)`. -/
theorem vecNorm_eq_norm_toLp {K : ℕ} (a : Fin K → ℝ) : vecNorm a = ‖WithLp.toLp 2 a‖ := rfl

/-- The Euclidean norm of the zero vector is zero. -/
theorem vecNorm_zero {K : ℕ} : vecNorm (0 : Fin K → ℝ) = 0 := by simp [vecNorm_def]

/-- The Euclidean norm is invariant under negation. -/
theorem vecNorm_neg {K : ℕ} (a : Fin K → ℝ) : vecNorm (-a) = vecNorm a := by
  simp [vecNorm_def]

/-- Symmetry of the Euclidean distance `vecNorm (a - b) = vecNorm (b - a)`. -/
theorem vecNorm_sub_comm {K : ℕ} (a b : Fin K → ℝ) : vecNorm (a - b) = vecNorm (b - a) := by
  rw [← neg_sub, vecNorm_neg]

/-- The Euclidean norm scales homogeneously under scalar multiplication. -/
theorem vecNorm_smul {K : ℕ} (c : ℝ) (a : Fin K → ℝ) : vecNorm (c • a) = |c| * vecNorm a := by
  have h : (∑ k : Fin K, (c * a k) ^ 2) = c ^ 2 * ∑ k : Fin K, (a k) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
  rw [vecNorm_def, vecNorm_def]
  change Real.sqrt (∑ k : Fin K, (c * a k) ^ 2) = |c| * Real.sqrt (∑ k : Fin K, (a k) ^ 2)
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for the Euclidean vector norm `vecNorm`. -/
theorem vecNorm_add_le {K : ℕ} (a b : Fin K → ℝ) : vecNorm (a + b) ≤ vecNorm a + vecNorm b :=
  norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)

/-- Each coordinate of a vector is bounded in absolute value by its Euclidean norm. -/
theorem abs_apply_le_vecNorm {K : ℕ} (a : Fin K → ℝ) (k : Fin K) : |a k| ≤ vecNorm a := by
  rw [← Real.sqrt_sq_eq_abs, vecNorm_def]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg (a i)) (Finset.mem_univ k))

/-- Cauchy–Schwarz inequality for the dot product on `Fin K → ℝ`. -/
theorem abs_dotProduct_le_vecNorm_mul_vecNorm {K : ℕ} (a b : Fin K → ℝ) :
    |a ⬝ᵥ b| ≤ vecNorm a * vecNorm b := by
  have hinner : a ⬝ᵥ b = ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner]; exact abs_real_inner_le_norm (WithLp.toLp 2 a) (WithLp.toLp 2 b)

/-- Cauchy–Schwarz bound $\|a\|_1 \le \sqrt{K} \|a\|$ comparing the $\ell_1$ and Euclidean norms. -/
theorem vecL1Norm_le_sqrt_mul_vecNorm {K : ℕ} (a : Fin K → ℝ) :
    vecL1Norm a ≤ Real.sqrt K * vecNorm a := by
  have hdot : vecL1Norm a = (fun _ : Fin K ↦ (1 : ℝ)) ⬝ᵥ (fun k : Fin K ↦ |a k|) := by
    simp [vecL1Norm_def, dotProduct]
  have hle := abs_dotProduct_le_vecNorm_mul_vecNorm
    (fun _ : Fin K ↦ (1 : ℝ)) (fun k : Fin K ↦ |a k|)
  have h1 : vecNorm (fun _ : Fin K ↦ (1 : ℝ)) = Real.sqrt K := by simp [vecNorm_def]
  have h2 : vecNorm (fun k : Fin K ↦ |a k|) = vecNorm a := by simp [vecNorm_def]
  rw [h1, h2] at hle; exact (le_abs_self _).trans (hdot ▸ hle)

/-- The Frobenius norm $\|A\|_{\mathrm{F}} = \sqrt{\sum_{j=1}^K \sum_{k=1}^K A_{jk}^2}$ of a
$K \times K$ real matrix, defined via Mathlib's `Matrix.frobeniusNormedAddCommGroup`. -/
noncomputable abbrev frobeniusNorm {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  @norm (Matrix (Fin K) (Fin K) ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A

/-- Expansion of `frobeniusNorm` as the square root of the sum of squared entries. -/
theorem frobeniusNorm_def {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    frobeniusNorm A = Real.sqrt (∑ j : Fin K, ∑ k : Fin K, (A j k) ^ 2) := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin K) (n := Fin K) (α := ℝ)
  change ‖A‖ = _
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

/-- The Frobenius norm of a matrix is nonnegative. -/
theorem frobeniusNorm_nonneg {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : 0 ≤ frobeniusNorm A := by
  rw [frobeniusNorm_def]; exact Real.sqrt_nonneg _

/-- The squared Frobenius norm equals the sum of squared matrix entries. -/
theorem sq_frobeniusNorm {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    frobeniusNorm A ^ 2 = ∑ j : Fin K, ∑ k : Fin K, (A j k) ^ 2 := by
  rw [frobeniusNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg (A j k))

/-- The squared Frobenius norm equals $\mathrm{tr}(A^{\mathrm{T}} A)$. -/
theorem sq_frobeniusNorm_eq_trace_transpose_mul {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    frobeniusNorm A ^ 2 = (Aᵀ * A).trace := by
  rw [sq_frobeniusNorm, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [sq]

/-- The Frobenius norm is invariant under matrix transposition. -/
theorem frobeniusNorm_transpose {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    frobeniusNorm Aᵀ = frobeniusNorm A := by
  simp only [frobeniusNorm_def, transpose_apply]; rw [Finset.sum_comm]

/-- The Frobenius norm is invariant under negation. -/
theorem frobeniusNorm_neg {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    frobeniusNorm (-A) = frobeniusNorm A := by simp [frobeniusNorm_def]

/-- The Frobenius norm of the zero matrix is zero. -/
theorem frobeniusNorm_zero {K : ℕ} :
    frobeniusNorm (0 : Matrix (Fin K) (Fin K) ℝ) = 0 := by simp [frobeniusNorm_def]

/-- The Frobenius norm scales homogeneously under scalar multiplication. -/
theorem frobeniusNorm_smul {K : ℕ} (c : ℝ) (A : Matrix (Fin K) (Fin K) ℝ) :
    frobeniusNorm (c • A) = |c| * frobeniusNorm A := by
  have h : (∑ j : Fin K, ∑ k : Fin K, (c * A j k) ^ 2) =
      c ^ 2 * ∑ j : Fin K, ∑ k : Fin K, (A j k) ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
  rw [frobeniusNorm_def, frobeniusNorm_def]
  change Real.sqrt (∑ j : Fin K, ∑ k : Fin K, (c * A j k) ^ 2) =
    |c| * Real.sqrt (∑ j : Fin K, ∑ k : Fin K, (A j k) ^ 2)
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Cauchy–Schwarz inequality $|\mathrm{tr}(A B)| \le \|A\|_{\mathrm{F}} \|B\|_{\mathrm{F}}$. -/
theorem abs_trace_mul_le_frobeniusNorm_mul_frobeniusNorm {K : ℕ}
    (A B : Matrix (Fin K) (Fin K) ℝ) :
    |(A * B).trace| ≤ frobeniusNorm A * frobeniusNorm B := by
  let e : Fin K × Fin K ≃ Fin (K * K) := finProdFinEquiv
  let a : Fin (K * K) → ℝ := fun i ↦ A (e.symm i).1 (e.symm i).2
  let b : Fin (K * K) → ℝ := fun i ↦ B (e.symm i).2 (e.symm i).1
  have htr : (A * B).trace = a ⬝ᵥ b := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, a, b]
    rw [← e.sum_comp, Fintype.sum_prod_type]; simp
  have ha : vecNorm a = frobeniusNorm A := by
    simp only [vecNorm_def, frobeniusNorm_def, a]; congr 1
    rw [← e.sum_comp, Fintype.sum_prod_type]; simp
  have hb : vecNorm b = frobeniusNorm B := by
    simp only [vecNorm_def, frobeniusNorm_def, b]; congr 1
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]; simp
  rw [htr, ← ha, ← hb]; exact abs_dotProduct_le_vecNorm_mul_vecNorm a b

/-- Triangle inequality for the Frobenius norm. -/
theorem frobeniusNorm_add_le {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  let e : Fin K × Fin K ≃ Fin (K * K) := finProdFinEquiv
  let a : Fin (K * K) → ℝ := fun i ↦ A (e.symm i).1 (e.symm i).2
  let b : Fin (K * K) → ℝ := fun i ↦ B (e.symm i).1 (e.symm i).2
  have ha : frobeniusNorm A = vecNorm a := by
    simp only [vecNorm_def, frobeniusNorm_def, a]; congr 1
    rw [← e.sum_comp, Fintype.sum_prod_type]; simp
  have hb : frobeniusNorm B = vecNorm b := by
    simp only [vecNorm_def, frobeniusNorm_def, b]; congr 1
    rw [← e.sum_comp, Fintype.sum_prod_type]; simp
  have hab : frobeniusNorm (A + B) = vecNorm (a + b) := by
    simp only [vecNorm_def, frobeniusNorm_def, a, b, Pi.add_apply]; congr 1
    rw [← e.sum_comp, Fintype.sum_prod_type]; simp
  rw [hab, ha, hb]; exact vecNorm_add_le a b

/-- The Frobenius norm of a rank-one outer product $u v^{\mathrm{T}}$ equals $\|u\| \|v\|$. -/
theorem frobeniusNorm_vecMulVec {K : ℕ} (u v : Fin K → ℝ) :
    frobeniusNorm (Matrix.vecMulVec u v) = vecNorm u * vecNorm v := by
  have h : (∑ j : Fin K, ∑ k : Fin K, (u j * v k) ^ 2) =
      (∑ j : Fin K, u j ^ 2) * (∑ k : Fin K, v k ^ 2) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [frobeniusNorm_def, vecNorm_def, vecNorm_def,
    ← Real.sqrt_mul (Finset.sum_nonneg fun j _ ↦ sq_nonneg (u j))]
  simp only [vecMulVec_apply, h]

/-- The squared Frobenius norm of $u u^{\mathrm{T}}$ equals $\|u\|^4$. -/
theorem sq_frobeniusNorm_vecMulVec_self {K : ℕ} (u : Fin K → ℝ) :
    frobeniusNorm (Matrix.vecMulVec u u) ^ 2 = vecNorm u ^ 4 := by
  rw [frobeniusNorm_vecMulVec]; ring

/-- Operator norm bound $\|A v\| \le \|A\|_{\mathrm{F}} \|v\|$. -/
theorem vecNorm_mulVec_le_frobeniusNorm_mul_vecNorm {K : ℕ}
    (A : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) :
    vecNorm (A *ᵥ v) ≤ frobeniusNorm A * vecNorm v := by
  rw [← Real.sqrt_sq (vecNorm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (frobeniusNorm_nonneg A) (vecNorm_nonneg v))]
  apply Real.sqrt_le_sqrt
  rw [sq_vecNorm, mul_pow, sq_frobeniusNorm, sq_vecNorm, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcs := abs_dotProduct_le_vecNorm_mul_vecNorm (fun k ↦ A j k) v
  have hsq : ((A *ᵥ v) j) ^ 2 ≤ (vecNorm (fun k ↦ A j k) * vecNorm v) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  simpa [mul_pow, sq_vecNorm] using hsq

/-! ### Minimum Singular Value (`Matrix.minSingularValue`) and Matrix Inverse Bounds -/

/-- A square matrix and its transpose have the same minimum singular value. -/
theorem minSingularValue_transpose {K : ℕ} (H : Matrix (Fin K) (Fin K) ℝ) :
    Hᵀ.minSingularValue = H.minSingularValue := by
  have hadj : Matrix.toEuclideanLin Hᵀ = LinearMap.adjoint (Matrix.toEuclideanLin H) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp [Matrix.minSingularValue_def, hadj]

/-- The minimum singular value is invariant under negation. -/
theorem minSingularValue_neg {K : ℕ} (H : Matrix (Fin K) (Fin K) ℝ) :
    (-H).minSingularValue = H.minSingularValue := by
  rw [Matrix.minSingularValue_def, Matrix.minSingularValue_def]
  congr 1
  exact LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by simp

/-- The minimum singular value lower-bounds Euclidean stretching:
$\sigma_{\min}(H) \|v\| \le \|H v\|$. -/
theorem minSingularValue_mul_vecNorm_le {K : ℕ}
    (H : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) :
    H.minSingularValue * vecNorm v ≤ vecNorm (H *ᵥ v) :=
  H.minSingularValue_mul_norm_le (WithLp.toLp 2 v)

/-- A matrix whose minimum singular value is bounded below by $c_2 > 0$ has invertible
determinant. -/
theorem isUnit_det_of_le_minSingularValue {K : ℕ}
    {H : Matrix (Fin K) (Fin K) ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂) (hH : c₂ ≤ H.minSingularValue) :
    IsUnit H.det := by
  rw [isUnit_iff_ne_zero]; intro hdet0
  obtain ⟨v, hv, hHv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hpos : 0 < vecNorm v := by
    rw [vecNorm_eq_norm_toLp, norm_pos_iff]; exact fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  have hle := minSingularValue_mul_vecNorm_le H v
  rw [hHv, vecNorm_zero] at hle
  exact not_lt_of_ge hle (mul_pos (lt_of_lt_of_le hc₂ hH) hpos)

/-- A matrix whose minimum singular value is bounded below by $c_2 > 0$ is invertible. -/
theorem isUnit_of_le_minSingularValue {K : ℕ}
    {H : Matrix (Fin K) (Fin K) ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂) (hH : c₂ ≤ H.minSingularValue) :
    IsUnit H := (Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_det_of_le_minSingularValue hc₂ hH)

/-- If $\sigma_{\min}(H) \ge c_2 > 0$, then $\|H^{-1} v\| \le c_2^{-1} \|v\|$ for all $v$. -/
theorem vecNorm_inv_mulVec_le_of_le_minSingularValue {K : ℕ}
    {H : Matrix (Fin K) (Fin K) ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂) (hH : c₂ ≤ H.minSingularValue)
    (v : Fin K → ℝ) : vecNorm (H⁻¹ *ᵥ v) ≤ c₂⁻¹ * vecNorm v := by
  have hdet : IsUnit H.det := isUnit_det_of_le_minSingularValue hc₂ hH
  have hmul : H *ᵥ (H⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
  have h1 : c₂ * vecNorm (H⁻¹ *ᵥ v) ≤ vecNorm v := by
    calc c₂ * vecNorm (H⁻¹ *ᵥ v)
        ≤ H.minSingularValue * vecNorm (H⁻¹ *ᵥ v) :=
          mul_le_mul_of_nonneg_right hH (vecNorm_nonneg _)
      _ ≤ vecNorm (H *ᵥ (H⁻¹ *ᵥ v)) := minSingularValue_mul_vecNorm_le H (H⁻¹ *ᵥ v)
      _ = vecNorm v := by rw [hmul]
  calc vecNorm (H⁻¹ *ᵥ v)
      = c₂⁻¹ * (c₂ * vecNorm (H⁻¹ *ᵥ v)) := by rw [← mul_assoc, inv_mul_cancel₀ hc₂.ne', one_mul]
    _ ≤ c₂⁻¹ * vecNorm v := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₂.le)

/-- Decomposition of the squared Frobenius norm into the sum of squared column norms. -/
theorem sq_frobeniusNorm_eq_sum_sq_vecNorm_col {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    frobeniusNorm A ^ 2 = ∑ k : Fin K, vecNorm (fun j ↦ A j k) ^ 2 := by
  simp_rw [sq_frobeniusNorm, sq_vecNorm]; rw [Finset.sum_comm]

/-- If $\sigma_{\min}(H) \ge c_2 > 0$, then
$\|H^{-1} A\|_{\mathrm{F}} \le c_2^{-1} \|A\|_{\mathrm{F}}$. -/
theorem frobeniusNorm_inv_mul_le_of_le_minSingularValue {K : ℕ}
    {H : Matrix (Fin K) (Fin K) ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂) (hH : c₂ ≤ H.minSingularValue)
    (A : Matrix (Fin K) (Fin K) ℝ) : frobeniusNorm (H⁻¹ * A) ≤ c₂⁻¹ * frobeniusNorm A := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg (H⁻¹ * A)),
    ← Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr hc₂.le) (frobeniusNorm_nonneg A))]
  apply Real.sqrt_le_sqrt
  rw [sq_frobeniusNorm_eq_sum_sq_vecNorm_col, mul_pow, sq_frobeniusNorm_eq_sum_sq_vecNorm_col,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcol : (fun j ↦ (H⁻¹ * A) j k) = H⁻¹ *ᵥ (fun j ↦ A j k) := by
    ext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, ← mul_pow]
  exact pow_le_pow_left₀ (vecNorm_nonneg _)
    (vecNorm_inv_mulVec_le_of_le_minSingularValue hc₂ hH (fun j ↦ A j k)) 2

/-- If $\sigma_{\min}(H) \ge c_2 > 0$, then
$\|A H^{-1}\|_{\mathrm{F}} \le c_2^{-1} \|A\|_{\mathrm{F}}$. -/
theorem frobeniusNorm_mul_inv_le_of_le_minSingularValue {K : ℕ}
    {H : Matrix (Fin K) (Fin K) ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂) (hH : c₂ ≤ H.minSingularValue)
    (A : Matrix (Fin K) (Fin K) ℝ) : frobeniusNorm (A * H⁻¹) ≤ c₂⁻¹ * frobeniusNorm A := by
  have hHT : c₂ ≤ Hᵀ.minSingularValue := by rwa [minSingularValue_transpose]
  calc frobeniusNorm (A * H⁻¹)
      = frobeniusNorm (A * H⁻¹)ᵀ := (frobeniusNorm_transpose _).symm
    _ = frobeniusNorm ((Hᵀ)⁻¹ * Aᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    _ ≤ c₂⁻¹ * frobeniusNorm Aᵀ := frobeniusNorm_inv_mul_le_of_le_minSingularValue hc₂ hHT Aᵀ
    _ = c₂⁻¹ * frobeniusNorm A := by rw [frobeniusNorm_transpose]

/-- If a $K \times K$ real matrix $H$ ($K \ge 1$) stretches every vector by at least $c_2 \ge 0$ in
the Euclidean norm ($c_2 \|v\| \le \|H v\|$), then $c_2 \le \sigma_{\min}(H)$. -/
theorem le_minSingularValue_of_le_vecNorm_mulVec {K : ℕ}
    {H : Matrix (Fin K) (Fin K) ℝ} {c₂ : ℝ} [NeZero K] (hc₂ : 0 ≤ c₂)
    (h : ∀ v : Fin K → ℝ, c₂ * vecNorm v ≤ vecNorm (H *ᵥ v)) :
    c₂ ≤ H.minSingularValue := by
  let A := Matrix.toEuclideanLin H
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) = K := finrank_euclideanSpace_fin
  have hlt : K - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) := by
    rw [hfin]
    exact Nat.sub_one_lt (NeZero.ne K)
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin K))) := ⟨K - 1, hlt⟩
  let w : EuclideanSpace ℝ (Fin K) := A.rightSingularBasis idx
  let u : Fin K → ℝ := WithLp.ofLp w
  have hnorm_u : vecNorm u = 1 := by
    rw [vecNorm_eq_norm_toLp]
    exact A.rightSingularBasis.norm_eq_one idx
  have hnorm_Hu : vecNorm (H *ᵥ u) = H.minSingularValue := by
    rw [vecNorm_eq_norm_toLp, Matrix.minSingularValue_def, Fintype.card_fin]
    have hAu : WithLp.toLp 2 (H *ᵥ u) = A (A.rightSingularBasis idx) := rfl
    rw [hAu, A.norm_apply_rightSingularBasis idx]
  have hsq : (c₂ * vecNorm u) ^ 2 ≤ vecNorm (H *ᵥ u) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc₂ (vecNorm_nonneg u)) (h u) 2
  rw [hnorm_u, mul_one, hnorm_Hu] at hsq
  exact (pow_le_pow_iff_left₀ hc₂ H.minSingularValue_nonneg two_ne_zero).mp hsq

/-- If $A - c_2 I$ is positive semidefinite ($A \succeq c_2 I$), then $A$ stretches every vector
by at least $c_2$ in the Euclidean norm: $c_2 \|v\| \le \|A v\|$. -/
theorem mul_vecNorm_le_vecNorm_mulVec_of_posSemidef_sub {K : ℕ}
    {A : Matrix (Fin K) (Fin K) ℝ} {c₂ : ℝ}
    (hA : (A - c₂ • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef) (v : Fin K → ℝ) :
    c₂ * vecNorm v ≤ vecNorm (A *ᵥ v) := by
  by_cases hv : vecNorm v = 0
  · rw [hv, mul_zero]
    exact vecNorm_nonneg (A *ᵥ v)
  · have hv_pos : 0 < vecNorm v := lt_of_le_of_ne (vecNorm_nonneg v) (Ne.symm hv)
    have hdot_v : v ⬝ᵥ v = vecNorm v ^ 2 := by
      rw [sq_vecNorm, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hq := hA.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq
    have hlb : c₂ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by linarith
    have hcs := (le_abs_self (v ⬝ᵥ (A *ᵥ v))).trans
      (abs_dotProduct_le_vecNorm_mul_vecNorm v (A *ᵥ v))
    have hineq : (c₂ * vecNorm v) * vecNorm v ≤ vecNorm (A *ᵥ v) * vecNorm v := by
      calc (c₂ * vecNorm v) * vecNorm v
          = c₂ * (v ⬝ᵥ v) := by rw [hdot_v]; ring
        _ ≤ v ⬝ᵥ (A *ᵥ v) := hlb
        _ ≤ vecNorm v * vecNorm (A *ᵥ v) := hcs
        _ = vecNorm (A *ᵥ v) * vecNorm v := mul_comm _ _
    exact le_of_mul_le_mul_right hineq hv_pos

/-- If $A \succeq c_2 I$ with $c_2 \ge 0$ and $K \ge 1$, then $c_2 \le \sigma_{\min}(A)$. -/
theorem le_minSingularValue_of_posSemidef_sub {K : ℕ} [NeZero K]
    {A : Matrix (Fin K) (Fin K) ℝ} {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hA : (A - c₂ • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef) :
    c₂ ≤ A.minSingularValue :=
  le_minSingularValue_of_le_vecNorm_mulVec hc₂ (mul_vecNorm_le_vecNorm_mulVec_of_posSemidef_sub hA)

/-- If $A \succeq c_2 I$ with $c_2 \ge 0$ and $K \ge 1$, then $c_2 \le \sigma_{\min}(-A)$. -/
theorem le_minSingularValue_neg_of_posSemidef_sub {K : ℕ} [NeZero K]
    {A : Matrix (Fin K) (Fin K) ℝ} {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hA : (A - c₂ • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef) :
    c₂ ≤ (-A).minSingularValue := by
  rw [minSingularValue_neg]
  exact le_minSingularValue_of_posSemidef_sub hc₂ hA

/-! ### Coordinate Partial Derivatives, Gradient, Hessian, Jacobian, and Segment Taylor Theorems -/

/-- The $k$-th coordinate partial derivative $\frac{\partial \varphi}{\partial \alpha_k}(\alpha)$ of
a scalar function $\varphi : \mathbb{R}^K \to \mathbb{R}$. -/
noncomputable def partialDeriv {K : ℕ} (k : Fin K) (φ : (Fin K → ℝ) → ℝ) (α : Fin K → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ φ (Function.update α k t)) (α k)

/-- Definitional expansion of `partialDeriv`. -/
@[simp, grind =] theorem partialDeriv_def {K : ℕ} (k : Fin K) (φ : (Fin K → ℝ) → ℝ)
    (α : Fin K → ℝ) : partialDeriv k φ α = deriv (fun t : ℝ ↦ φ (Function.update α k t)) (α k) :=
  rfl

/-- Partial differentiation commutes with negation. -/
theorem partialDeriv_neg {K : ℕ} (k : Fin K) (φ : (Fin K → ℝ) → ℝ) (α : Fin K → ℝ) :
    partialDeriv k (fun α' ↦ -φ α') α = -partialDeriv k φ α := by simp [partialDeriv]

/-- Partial differentiation is invariant under adding a constant. -/
theorem partialDeriv_const_add {K : ℕ} (k : Fin K) (c : ℝ) (φ : (Fin K → ℝ) → ℝ)
    (α : Fin K → ℝ) : partialDeriv k (fun α' ↦ c + φ α') α = partialDeriv k φ α := by
  simp [partialDeriv]

/-- Partial differentiation of a constant minus a function negates the partial derivative. -/
theorem partialDeriv_const_sub {K : ℕ} (k : Fin K) (c : ℝ) (φ : (Fin K → ℝ) → ℝ)
    (α : Fin K → ℝ) : partialDeriv k (fun α' ↦ c - φ α') α = -partialDeriv k φ α := by
  simp [partialDeriv, sub_eq_add_neg]

/-- Partial differentiation commutes with scalar multiplication. -/
theorem partialDeriv_const_mul {K : ℕ} (k : Fin K) (c : ℝ) (φ : (Fin K → ℝ) → ℝ)
    (α : Fin K → ℝ) : partialDeriv k (fun α' ↦ c * φ α') α = c * partialDeriv k φ α := by
  simp [partialDeriv, deriv_const_mul_field]

/-- Two functions agreeing on a neighborhood of $\alpha$ have the same partial derivative at
$\alpha$. -/
theorem partialDeriv_congr_of_eventuallyEq {K : ℕ} (k : Fin K) {φ ψ : (Fin K → ℝ) → ℝ}
    {α : Fin K → ℝ} (h : φ =ᶠ[nhds α] ψ) : partialDeriv k φ α = partialDeriv k ψ α := by
  have hcont : Filter.Tendsto (fun t : ℝ ↦ Function.update α k t) (nhds (α k)) (nhds α) := by
    simpa only [Function.update_eq_self] using
      (_root_.hasDerivAt_update α k (α k)).continuousAt.tendsto
  exact Filter.EventuallyEq.deriv_eq (hcont.eventually h)

/-- The coordinate gradient $\nabla \varphi(\alpha) \in \mathbb{R}^K$ of $\varphi$. -/
noncomputable def grad {K : ℕ} (φ : (Fin K → ℝ) → ℝ) (α : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ partialDeriv k φ α

/-- Definitional expansion of `grad`. -/
@[simp, grind =] theorem grad_apply {K : ℕ} (φ : (Fin K → ℝ) → ℝ) (α : Fin K → ℝ) (k : Fin K) :
    grad φ α k = partialDeriv k φ α := rfl

/-- The coordinate Hessian matrix $\nabla^2 \varphi(\alpha) \in \mathbb{R}^{K \times K}$. -/
noncomputable def hessian {K : ℕ} (φ : (Fin K → ℝ) → ℝ) (α : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ := fun j k ↦ partialDeriv k (partialDeriv j φ) α

/-- Definitional expansion of `hessian`. -/
@[simp, grind =] theorem hessian_apply {K : ℕ} (φ : (Fin K → ℝ) → ℝ) (α : Fin K → ℝ)
    (j k : Fin K) : hessian φ α j k = partialDeriv k (partialDeriv j φ) α := rfl

/-- The Jacobian matrix $\nabla^{\mathrm{T}} F(\alpha) \in \mathbb{R}^{K \times K}$ of
$F : \mathbb{R}^K \to \mathbb{R}^K$. -/
noncomputable def jacobian {K : ℕ} (F : (Fin K → ℝ) → (Fin K → ℝ)) (α : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ := fun j k ↦ partialDeriv k (fun α' ↦ F α' j) α

/-- Definitional expansion of `jacobian`. -/
@[simp, grind =] theorem jacobian_apply {K : ℕ} (F : (Fin K → ℝ) → (Fin K → ℝ)) (α : Fin K → ℝ)
    (j k : Fin K) : jacobian F α j k = partialDeriv k (fun α' ↦ F α' j) α := rfl

/-- The Jacobian of the gradient of $\varphi$ is the Hessian of $\varphi$. -/
@[simp] theorem jacobian_grad_eq_hessian {K : ℕ} (φ : (Fin K → ℝ) → ℝ) (α : Fin K → ℝ) :
    jacobian (grad φ) α = hessian φ α := rfl

/-- The third-order coordinate partial derivative
$\frac{\partial^3 \varphi}{\partial \alpha_l \partial \alpha_k \partial \alpha_j}(\alpha)$. -/
noncomputable def partialDeriv3 {K : ℕ} (j k l : Fin K) (φ : (Fin K → ℝ) → ℝ)
    (α : Fin K → ℝ) : ℝ := partialDeriv l (partialDeriv k (partialDeriv j φ)) α

/-- Definitional expansion of `partialDeriv3`. -/
@[simp, grind =] theorem partialDeriv3_def {K : ℕ} (j k l : Fin K) (φ : (Fin K → ℝ) → ℝ)
    (α : Fin K → ℝ) :
    partialDeriv3 j k l φ α = partialDeriv l (partialDeriv k (partialDeriv j φ)) α := rfl

/-- Membership of $\xi \in \mathbb{R}^K$ on the closed line segment between $\alpha_0$ and
$\alpha_1$. -/
def MemLineSegment {K : ℕ} (α₀ α₁ ξ : Fin K → ℝ) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) 1, ξ = (1 - t) • α₀ + t • α₁

/-- Definitional expansion of `MemLineSegment`. -/
theorem memLineSegment_iff {K : ℕ} (α₀ α₁ ξ : Fin K → ℝ) :
    MemLineSegment α₀ α₁ ξ ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, ξ = (1 - t) • α₀ + t • α₁ := Iff.rfl

/-- Parameterization $\xi = \alpha_0 + t (\alpha_1 - \alpha_0)$ of a point on the line segment. -/
theorem memLineSegment_iff_add_smul_sub {K : ℕ} (α₀ α₁ ξ : Fin K → ℝ) :
    MemLineSegment α₀ α₁ ξ ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, ξ = α₀ + t • (α₁ - α₀) := by
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have h : (1 - t) • α₀ + t • α₁ = α₀ + t • (α₁ - α₀) := by ext k; simp; ring
  rw [h]

/-- Points on the closed line segment between two elements of a convex set remain in the set. -/
theorem mem_of_memLineSegment {K : ℕ} {𝒜 : Set (Fin K → ℝ)} (hConv : Convex ℝ 𝒜)
    {α₀ α₁ ξ : Fin K → ℝ} (h₀ : α₀ ∈ 𝒜) (h₁ : α₁ ∈ 𝒜) (hξ : MemLineSegment α₀ α₁ ξ) :
    ξ ∈ 𝒜 := by
  rcases hξ with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  exact hConv h₀ h₁ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- Euclidean distance bound $\|\xi - \alpha_0\| \le \|\alpha_1 - \alpha_0\|$ on a line segment. -/
theorem vecNorm_sub_le_of_memLineSegment {K : ℕ} {α₀ α₁ ξ : Fin K → ℝ}
    (hξ : MemLineSegment α₀ α₁ ξ) : vecNorm (ξ - α₀) ≤ vecNorm (α₁ - α₀) := by
  rcases (memLineSegment_iff_add_smul_sub α₀ α₁ ξ).mp hξ with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [add_sub_cancel_left, vecNorm_smul, abs_of_nonneg ht0]
  exact mul_le_of_le_one_left (vecNorm_nonneg _) ht1

/-- $\ell_1$ distance bound $\|\xi - \alpha_0\|_1 \le \|\alpha_1 - \alpha_0\|_1$ on a line
segment. -/
theorem vecL1Norm_sub_le_of_memLineSegment {K : ℕ} {α₀ α₁ ξ : Fin K → ℝ}
    (hξ : MemLineSegment α₀ α₁ ξ) : vecL1Norm (ξ - α₀) ≤ vecL1Norm (α₁ - α₀) := by
  rcases (memLineSegment_iff_add_smul_sub α₀ α₁ ξ).mp hξ with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [add_sub_cancel_left, vecL1Norm_smul, abs_of_nonneg ht0]
  exact mul_le_of_le_one_left (vecL1Norm_nonneg _) ht1

/-- The dot product $t \mapsto \mathrm{update}(\alpha, k, t) \cdot v$ has derivative $v_k$. -/
theorem hasDerivAt_update_dotProduct {K : ℕ} (α v : Fin K → ℝ) (k : Fin K) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update α k s ⬝ᵥ v) (v k) t := by
  have h : ∀ j : Fin K, HasDerivAt (fun s : ℝ ↦ Function.update α k s j * v j)
      ((Pi.single k (1 : ℝ) : Fin K → ℝ) j * v j) t := by
    intro j; by_cases hjk : j = k
    · subst hjk
      simpa [Function.update_self, Pi.single_eq_same] using (hasDerivAt_id t).mul_const (v j)
    · simpa [Function.update_of_ne hjk, Pi.single_eq_of_ne hjk] using
        hasDerivAt_const t (α j * v j)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ h j)
  simpa [dotProduct, Pi.single_apply] using hsum

/-- If $\varphi$ is differentiable at $\alpha$, its $k$-th partial derivative equals the Fréchet
derivative evaluated on the $k$-th standard basis vector. -/
theorem partialDeriv_eq_fderiv_single {K : ℕ} (k : Fin K) {φ : (Fin K → ℝ) → ℝ}
    {α : Fin K → ℝ} (hφ : DifferentiableAt ℝ φ α) :
    partialDeriv k φ α = fderiv ℝ φ α (Pi.single k 1) := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ α) (Function.update α k (α k)) := by
    simpa [Function.update_eq_self] using hφ.hasFDerivAt
  exact (h1.comp_hasDerivAt (α k) (_root_.hasDerivAt_update α k (α k))).deriv

/-- If $\varphi$ is differentiable at $\alpha$, the slice $t \mapsto \varphi(\mathrm{update}(\alpha,
k, t))$ has derivative $\frac{\partial \varphi}{\partial \alpha_k}(\alpha)$ at $t = \alpha_k$. -/
theorem hasDerivAt_update_of_differentiableAt {K : ℕ} (k : Fin K) {φ : (Fin K → ℝ) → ℝ}
    {α : Fin K → ℝ} (hφ : DifferentiableAt ℝ φ α) :
    HasDerivAt (fun t : ℝ ↦ φ (Function.update α k t)) (partialDeriv k φ α) (α k) := by
  rw [partialDeriv_eq_fderiv_single k hφ]
  have h1 : HasFDerivAt φ (fderiv ℝ φ α) (Function.update α k (α k)) := by
    simpa [Function.update_eq_self] using hφ.hasFDerivAt
  exact h1.comp_hasDerivAt (α k) (_root_.hasDerivAt_update α k (α k))

/-- If $\varphi$ is differentiable at $\alpha$, its Fréchet derivative in direction $v$ equals
$\nabla \varphi(\alpha) \cdot v$. -/
theorem fderiv_apply_eq_grad_dotProduct {K : ℕ} {φ : (Fin K → ℝ) → ℝ} {α : Fin K → ℝ}
    (hφ : DifferentiableAt ℝ φ α) (v : Fin K → ℝ) : fderiv ℝ φ α v = grad φ α ⬝ᵥ v := by
  have hv : v = ∑ k : Fin K, v k • (Pi.single k (1 : ℝ) : Fin K → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, grad_apply, partialDeriv_eq_fderiv_single k hφ]

/-- Directional derivative along a line $t \mapsto \alpha_0 + t v$ via the coordinate gradient. -/
theorem hasDerivAt_line_eq_grad_dotProduct {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    (α₀ v : Fin K → ℝ) (t : ℝ) (hφ : DifferentiableAt ℝ φ (α₀ + t • v)) :
    HasDerivAt (fun s : ℝ ↦ φ (α₀ + s • v)) (grad φ (α₀ + t • v) ⬝ᵥ v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ α₀ + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add α₀
  rw [← fderiv_apply_eq_grad_dotProduct hφ v]
  exact hφ.hasFDerivAt.comp_hasDerivAt t hline

/-- Coordinate partial differentiation reduces `ContDiffOn` regularity order by one on an open
set. -/
theorem contDiffOn_partialDeriv {K : ℕ} {n : ℕ∞ω} (k : Fin K) {φ : (Fin K → ℝ) → ℝ}
    {𝒜 : Set (Fin K → ℝ)} (hOpen : IsOpen 𝒜) (hφ : ContDiffOn ℝ (n + 1) φ 𝒜) :
    ContDiffOn ℝ n (partialDeriv k φ) 𝒜 := by
  have hdiff : ∀ α ∈ 𝒜, DifferentiableAt ℝ φ α :=
    fun α hα ↦ (hφ.differentiableOn (by simp)).differentiableAt (hOpen.mem_nhds hα)
  have hfderiv : ContDiffOn ℝ n (fderiv ℝ φ) 𝒜 := by
    have h1 := hφ.fderivWithin hOpen.uniqueDiffOn (m := n) (by simp)
    exact h1.congr fun α hα ↦ (fderivWithin_of_isOpen hOpen hα).symm
  let evalk : ((Fin K → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))
  have hcomp : ContDiffOn ℝ n (evalk ∘ fderiv ℝ φ) 𝒜 :=
    evalk.contDiff.contDiffOn.comp hfderiv (Set.mapsTo_univ _ _)
  exact hcomp.congr fun α hα ↦ partialDeriv_eq_fderiv_single k (hdiff α hα)

/-- Coordinate partial differentiation reduces global `ContDiff` regularity order by one. -/
theorem contDiff_partialDeriv {K : ℕ} {n : ℕ∞ω} (k : Fin K) {φ : (Fin K → ℝ) → ℝ}
    (hφ : ContDiff ℝ (n + 1) φ) : ContDiff ℝ n (partialDeriv k φ) := by
  rw [← contDiffOn_univ] at hφ ⊢
  exact contDiffOn_partialDeriv k isOpen_univ hφ

/-- Symmetry of the coordinate Hessian on an open set for a $C^2$ function. -/
theorem isSymm_hessian_of_contDiffOn {K : ℕ} {φ : (Fin K → ℝ) → ℝ} {𝒜 : Set (Fin K → ℝ)}
    (hOpen : IsOpen 𝒜) (hφ : ContDiffOn ℝ 2 φ 𝒜) {α : Fin K → ℝ} (hα : α ∈ 𝒜) :
    (hessian φ α).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, hessian_apply]
  have hφ_at : ContDiffAt ℝ 2 φ α := hφ.contDiffAt (hOpen.mem_nhds hα)
  have hdiff_ev : ∀ᶠ x in nhds α, DifferentiableAt ℝ φ x := by
    filter_upwards [hOpen.mem_nhds hα] with x hx
    exact (hφ.differentiableOn (by decide)).differentiableAt (hOpen.mem_nhds hx)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) α := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ φ) 𝒜 := by
      have h2 := hφ.fderivWithin hOpen.uniqueDiffOn (m := 1) (by decide)
      exact h2.congr fun x hx ↦ (fderivWithin_of_isOpen hOpen hx).symm
    exact (h1.differentiableOn (by decide)).differentiableAt (hOpen.mem_nhds hα)
  let e : Fin K → (Fin K → ℝ) := fun i ↦ Pi.single i (1 : ℝ)
  have hpd_ev : ∀ i : Fin K,
      partialDeriv i φ =ᶠ[nhds α]
        ((ContinuousLinearMap.apply ℝ ℝ (e i)) ∘ (fderiv ℝ φ)) := by
    intro i
    filter_upwards [hdiff_ev] with x hx
    exact partialDeriv_eq_fderiv_single i hx
  have hcomp : ∀ i m : Fin K,
      partialDeriv m (partialDeriv i φ) α = fderiv ℝ (fderiv ℝ φ) α (e m) (e i) := by
    intro i m
    rw [partialDeriv_congr_of_eventuallyEq m (hpd_ev i),
      partialDeriv_eq_fderiv_single m
        ((ContinuousLinearMap.apply ℝ ℝ (e i)).differentiableAt.comp α hfd_diff),
      fderiv_comp α (ContinuousLinearMap.apply ℝ ℝ (e i)).differentiableAt hfd_diff,
      ContinuousLinearMap.fderiv]
    rfl
  rw [hcomp j k, hcomp k j]
  exact (hφ_at.isSymmSndFDerivAt (by simp)).eq (e j) (e k)

/-- First-order multivariable mean-value theorem on a line segment (requiring only
differentiability along the segment). -/
theorem exists_memLineSegment_sub_eq_grad_dotProduct_of_segment {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    {α₀ α₁ : Fin K → ℝ}
    (hφ : ∀ ξ, MemLineSegment α₀ α₁ ξ → DifferentiableAt ℝ φ ξ) :
    ∃ ξ, MemLineSegment α₀ α₁ ξ ∧ φ α₁ - φ α₀ = grad φ ξ ⬝ᵥ (α₁ - α₀) := by
  let v := α₁ - α₀
  let f₀ : ℝ → ℝ := fun t ↦ φ (α₀ + t • v)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, MemLineSegment α₀ α₁ (α₀ + t • v) :=
    fun t ht ↦ (memLineSegment_iff_add_smul_sub α₀ α₁ _).mpr ⟨t, ht, rfl⟩
  have hf₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₀ (grad φ (α₀ + t • v) ⬝ᵥ v) t :=
    fun t ht ↦ hasDerivAt_line_eq_grad_dotProduct α₀ v t (hφ _ (hseg t ht))
  have hcont : ContinuousOn f₀ (Set.Icc 0 1) :=
    fun t ht ↦ (hf₀ t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hmv⟩ := exists_hasDerivAt_eq_slope f₀ (fun t ↦ grad φ (α₀ + t • v) ⬝ᵥ v)
    zero_lt_one hcont (fun t ht ↦ hf₀ t (Set.Ioo_subset_Icc_self ht))
  refine ⟨α₀ + t • v, hseg t (Set.Ioo_subset_Icc_self ht), ?_⟩
  have h0 : f₀ 0 = φ α₀ := by simp [f₀]
  have h1 : f₀ 1 = φ α₁ := by simp [f₀, v]
  rw [h0, h1, sub_zero, div_one] at hmv; exact hmv.symm

/-- First-order multivariable mean-value theorem on a line segment. -/
theorem exists_memLineSegment_sub_eq_grad_dotProduct {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    (hφ : Differentiable ℝ φ) (α₀ α₁ : Fin K → ℝ) :
    ∃ ξ, MemLineSegment α₀ α₁ ξ ∧ φ α₁ - φ α₀ = grad φ ξ ⬝ᵥ (α₁ - α₀) :=
  exists_memLineSegment_sub_eq_grad_dotProduct_of_segment fun ξ _ ↦ hφ ξ

private theorem hasDerivAt_grad_dotProduct_line {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    (α₀ v : Fin K → ℝ) (t : ℝ)
    (hdiff₁ : ∀ j : Fin K, DifferentiableAt ℝ (partialDeriv j φ) (α₀ + t • v)) :
    HasDerivAt (fun s : ℝ ↦ grad φ (α₀ + s • v) ⬝ᵥ v)
      (v ⬝ᵥ (hessian φ (α₀ + t • v) *ᵥ v)) t := by
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : Fin K, partialDeriv j φ (α₀ + s • v) * v j)
      (∑ j : Fin K, (grad (partialDeriv j φ) (α₀ + t • v) ⬝ᵥ v) * v j) t :=
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_line_eq_grad_dotProduct α₀ v t (hdiff₁ j)).mul_const (v j)
  have hrew : (∑ j : Fin K, (grad (partialDeriv j φ) (α₀ + t • v) ⬝ᵥ v) * v j) =
      v ⬝ᵥ (hessian φ (α₀ + t • v) *ᵥ v) := by
    simp only [dotProduct, mulVec, grad_apply, hessian_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [hrew] at hsum

/-- Second-order multivariable Taylor theorem with Lagrange remainder on a line segment, requiring
only first- and second-order differentiability along the segment. -/
theorem exists_memLineSegment_taylor_second_order_of_segment {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    {α₀ α₁ : Fin K → ℝ}
    (hdiff₀ : ∀ ξ, MemLineSegment α₀ α₁ ξ → DifferentiableAt ℝ φ ξ)
    (hdiff₁ : ∀ ξ, MemLineSegment α₀ α₁ ξ → ∀ j : Fin K, DifferentiableAt ℝ (partialDeriv j φ) ξ) :
    ∃ ξ, MemLineSegment α₀ α₁ ξ ∧
      φ α₁ - φ α₀ - grad φ α₀ ⬝ᵥ (α₁ - α₀) =
        (1 / 2) * ((α₁ - α₀) ⬝ᵥ (hessian φ ξ *ᵥ (α₁ - α₀))) := by
  let v := α₁ - α₀
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, MemLineSegment α₀ α₁ (α₀ + t • v) :=
    fun t ht ↦ (memLineSegment_iff_add_smul_sub α₀ α₁ _).mpr ⟨t, ht, rfl⟩
  let f₀ : ℝ → ℝ := fun t ↦ φ (α₀ + t • v)
  let f₁ : ℝ → ℝ := fun t ↦ grad φ (α₀ + t • v) ⬝ᵥ v
  let f₂ : ℝ → ℝ := fun t ↦ v ⬝ᵥ (hessian φ (α₀ + t • v) *ᵥ v)
  have hf₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₀ (f₁ t) t :=
    fun t ht ↦ hasDerivAt_line_eq_grad_dotProduct α₀ v t (hdiff₀ _ (hseg t ht))
  have hf₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t :=
    fun t ht ↦ hasDerivAt_grad_dotProduct_line α₀ v t (fun j ↦ hdiff₁ _ (hseg t ht) j)
  let R₁ : ℝ → ℝ := fun t ↦ f₀ t + f₁ t * (1 - t)
  let G₂ : ℝ → ℝ := fun t ↦ -(1 - t) ^ 2
  have hR₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt R₁ (f₂ t * (1 - t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert (hf₀ t ht).add ((hf₁ t ht).mul h1) using 1; ring
  have hG₂ : ∀ t : ℝ, HasDerivAt G₂ (2 * (1 - t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert (h1.pow 2).neg using 1; ring
  obtain ⟨t, ht, hcauchy⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R₁ (fun t ↦ f₂ t * (1 - t))
    zero_lt_one (fun t ht ↦ (hR₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hR₁ t (Set.Ioo_subset_Icc_self ht))
    G₂ (fun t ↦ 2 * (1 - t)) (fun t _ ↦ (hG₂ t).continuousAt.continuousWithinAt) (fun t _ ↦ hG₂ t)
  refine ⟨α₀ + t • v, hseg t (Set.Ioo_subset_Icc_self ht), ?_⟩
  have hR1 : R₁ 1 = φ α₁ := by simp [R₁, f₀, v]
  have hR0 : R₁ 0 = φ α₀ + grad φ α₀ ⬝ᵥ v := by simp [R₁, f₀, f₁]
  have hG1 : G₂ 1 = 0 := by simp [G₂]
  have hG0 : G₂ 0 = -1 := by simp [G₂]
  rw [hR1, hR0, hG1, hG0] at hcauchy
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht.2)
  have hlin : (φ α₁ - (φ α₀ + grad φ α₀ ⬝ᵥ v)) * 2 * (1 - t) = f₂ t * (1 - t) := by
    linear_combination -hcauchy
  have hcancel := mul_right_cancel₀ hne hlin
  dsimp [f₂, v] at hcancel ⊢; linarith

/-- Second-order multivariable Taylor theorem with Lagrange remainder on a line segment. -/
theorem exists_memLineSegment_taylor_second_order {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (α₀ α₁ : Fin K → ℝ) :
    ∃ ξ, MemLineSegment α₀ α₁ ξ ∧
      φ α₁ - φ α₀ - grad φ α₀ ⬝ᵥ (α₁ - α₀) =
        (1 / 2) * ((α₁ - α₀) ⬝ᵥ (hessian φ ξ *ᵥ (α₁ - α₀))) := by
  have hφ1 : ContDiff ℝ (1 + 1) φ := hφ
  exact exists_memLineSegment_taylor_second_order_of_segment
    (fun ξ _ ↦ (hφ.differentiable (by decide)) ξ)
    (fun ξ _ j ↦ ((contDiff_partialDeriv j hφ1).differentiable (by decide)) ξ)

/-- Third-order multivariable Taylor theorem with Lagrange remainder on a line segment, requiring
only differentiability of $\varphi$ and its first and second partial derivatives along the
segment. -/
theorem exists_memLineSegment_taylor_third_order_of_segment {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    {α₀ α₁ : Fin K → ℝ}
    (hdiff₀ : ∀ ξ, MemLineSegment α₀ α₁ ξ → DifferentiableAt ℝ φ ξ)
    (hdiff₁ : ∀ ξ, MemLineSegment α₀ α₁ ξ → ∀ j : Fin K, DifferentiableAt ℝ (partialDeriv j φ) ξ)
    (hdiff₂ : ∀ ξ, MemLineSegment α₀ α₁ ξ → ∀ j k : Fin K,
      DifferentiableAt ℝ (partialDeriv k (partialDeriv j φ)) ξ) :
    ∃ ξ, MemLineSegment α₀ α₁ ξ ∧
      φ α₁ - φ α₀ - grad φ α₀ ⬝ᵥ (α₁ - α₀) -
          (1 / 2) * ((α₁ - α₀) ⬝ᵥ (hessian φ α₀ *ᵥ (α₁ - α₀))) =
        (1 / 6) * ∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K,
          partialDeriv3 j k l φ ξ * (α₁ - α₀) j * (α₁ - α₀) k * (α₁ - α₀) l := by
  let v := α₁ - α₀
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, MemLineSegment α₀ α₁ (α₀ + t • v) :=
    fun t ht ↦ (memLineSegment_iff_add_smul_sub α₀ α₁ _).mpr ⟨t, ht, rfl⟩
  let f₀ : ℝ → ℝ := fun t ↦ φ (α₀ + t • v)
  let f₁ : ℝ → ℝ := fun t ↦ grad φ (α₀ + t • v) ⬝ᵥ v
  let f₂ : ℝ → ℝ := fun t ↦ v ⬝ᵥ (hessian φ (α₀ + t • v) *ᵥ v)
  let f₃ : ℝ → ℝ := fun t ↦ ∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K,
    partialDeriv3 j k l φ (α₀ + t • v) * v j * v k * v l
  have hf₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₀ (f₁ t) t :=
    fun t ht ↦ hasDerivAt_line_eq_grad_dotProduct α₀ v t (hdiff₀ _ (hseg t ht))
  have hf₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t :=
    fun t ht ↦ hasDerivAt_grad_dotProduct_line α₀ v t (fun j ↦ hdiff₁ _ (hseg t ht) j)
  have hf₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ t) t := by
    intro t ht
    have hfeq : f₂ = fun s : ℝ ↦ ∑ j : Fin K, ∑ k : Fin K,
        partialDeriv k (partialDeriv j φ) (α₀ + s • v) * (v j * v k) := by
      ext s; simp only [f₂, dotProduct, mulVec, hessian_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfeq]
    have hsum : HasDerivAt
        (fun s : ℝ ↦ ∑ j : Fin K, ∑ k : Fin K,
          partialDeriv k (partialDeriv j φ) (α₀ + s • v) * (v j * v k))
        (∑ j : Fin K, ∑ k : Fin K,
          (grad (partialDeriv k (partialDeriv j φ)) (α₀ + t • v) ⬝ᵥ v) * (v j * v k)) t :=
      HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦
        (hasDerivAt_line_eq_grad_dotProduct α₀ v t
          (hdiff₂ _ (hseg t ht) j k)).mul_const (v j * v k)
    have hrew : (∑ j : Fin K, ∑ k : Fin K,
        (grad (partialDeriv k (partialDeriv j φ)) (α₀ + t • v) ⬝ᵥ v) * (v j * v k)) = f₃ t := by
      simp only [f₃, dotProduct, grad_apply, partialDeriv3_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    rwa [hrew] at hsum
  let R₂ : ℝ → ℝ := fun t ↦ f₀ t + f₁ t * (1 - t) + (1 / 2) * f₂ t * (1 - t) ^ 2
  let G₃ : ℝ → ℝ := fun t ↦ -(1 - t) ^ 3
  have hR₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt R₂ ((1 / 2) * f₃ t * (1 - t) ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert ((hf₀ t ht).add ((hf₁ t ht).mul h1)).add
      (((hf₂ t ht).const_mul (1 / 2)).mul (h1.pow 2)) using 1
    dsimp; ring
  have hG₃ : ∀ t : ℝ, HasDerivAt G₃ (3 * (1 - t) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert (h1.pow 3).neg using 1; ring
  obtain ⟨t, ht, hcauchy⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R₂
    (fun t ↦ (1 / 2) * f₃ t * (1 - t) ^ 2) zero_lt_one
    (fun t ht ↦ (hR₂ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hR₂ t (Set.Ioo_subset_Icc_self ht))
    G₃ (fun t ↦ 3 * (1 - t) ^ 2)
    (fun t _ ↦ (hG₃ t).continuousAt.continuousWithinAt) (fun t _ ↦ hG₃ t)
  refine ⟨α₀ + t • v, hseg t (Set.Ioo_subset_Icc_self ht), ?_⟩
  have hR1 : R₂ 1 = φ α₁ := by simp [R₂, f₀, v]
  have hR0 : R₂ 0 = φ α₀ + grad φ α₀ ⬝ᵥ v + (1 / 2) * (v ⬝ᵥ (hessian φ α₀ *ᵥ v)) := by
    simp [R₂, f₀, f₁, f₂]
  have hG1 : G₃ 1 = 0 := by simp [G₃]
  have hG0 : G₃ 0 = -1 := by simp [G₃]
  rw [hR1, hR0, hG1, hG0] at hcauchy
  have hne : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt ht.2))
  have hlin :
      (φ α₁ - (φ α₀ + grad φ α₀ ⬝ᵥ v + (1 / 2) * (v ⬝ᵥ (hessian φ α₀ *ᵥ v)))) * 3 *
        (1 - t) ^ 2 = (1 / 2) * f₃ t * (1 - t) ^ 2 := by
    linear_combination -hcauchy
  have hcancel := mul_right_cancel₀ hne hlin
  dsimp [f₃, v] at hcancel ⊢; linarith

/-- Third-order multivariable Taylor theorem with Lagrange remainder on a line segment. -/
theorem exists_memLineSegment_taylor_third_order {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    (hφ : ContDiff ℝ 3 φ) (α₀ α₁ : Fin K → ℝ) :
    ∃ ξ, MemLineSegment α₀ α₁ ξ ∧
      φ α₁ - φ α₀ - grad φ α₀ ⬝ᵥ (α₁ - α₀) -
          (1 / 2) * ((α₁ - α₀) ⬝ᵥ (hessian φ α₀ *ᵥ (α₁ - α₀))) =
        (1 / 6) * ∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K,
          partialDeriv3 j k l φ ξ * (α₁ - α₀) j * (α₁ - α₀) k * (α₁ - α₀) l := by
  have hφ2 : ContDiff ℝ (2 + 1) φ := hφ
  have hφ_pd1 : ∀ j : Fin K, ContDiff ℝ (1 + 1) (partialDeriv j φ) :=
    fun j ↦ contDiff_partialDeriv j hφ2
  exact exists_memLineSegment_taylor_third_order_of_segment
    (fun ξ _ ↦ (hφ.differentiable (by decide)) ξ)
    (fun ξ _ j ↦ ((hφ_pd1 j).differentiable (by decide)) ξ)
    (fun ξ _ j k ↦ ((contDiff_partialDeriv k (hφ_pd1 j)).differentiable (by decide)) ξ)

private lemma sqrt_natCast_pow_three (K : ℕ) :
    Real.sqrt (K : ℝ) ^ 3 = (K : ℝ) ^ (1.5 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg K)]; norm_num

/-- Helper identity $K \sqrt{K} = K^{1.5}$. -/
theorem natCast_mul_sqrt_natCast (K : ℕ) :
    (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) ^ (1.5 : ℝ) := by
  have h : (K : ℝ) * Real.sqrt (K : ℝ) = Real.sqrt (K : ℝ) ^ 3 := by
    calc (K : ℝ) * Real.sqrt (K : ℝ)
        = Real.sqrt (K : ℝ) ^ 2 * Real.sqrt (K : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg K)]
      _ = Real.sqrt (K : ℝ) ^ 3 := by ring
  rw [h, sqrt_natCast_pow_three]

/-- Cubic third-order Taylor remainder bound in terms of the $\ell_1$ norm $\|v\|_1^3$. -/
theorem abs_third_order_remainder_le_vecL1Norm {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    {ξ : Fin K → ℝ} {c₃ : ℝ} (h₃ : ∀ j k l : Fin K, |partialDeriv3 j k l φ ξ| ≤ c₃)
    (v : Fin K → ℝ) :
    |(1 / 6 : ℝ) * ∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K,
        partialDeriv3 j k l φ ξ * v j * v k * v l| ≤ (1 / 6) * c₃ * vecL1Norm v ^ 3 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), mul_assoc]; gcongr
  calc |∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K, partialDeriv3 j k l φ ξ * v j * v k * v l|
      ≤ ∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K,
          |partialDeriv3 j k l φ ξ * v j * v k * v l| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K, c₃ * |v j| * |v k| * |v l| := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun l _ ↦ ?_
        simp only [abs_mul]; gcongr; exact h₃ j k l
    _ = c₃ * vecL1Norm v ^ 3 := by
        simp only [vecL1Norm_def, pow_three, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun l _ ↦ by ring

/-- Cubic third-order Taylor remainder bound:
$\bigl|\frac{1}{6} \sum_{j,k,l} \partial^3_{jkl} \varphi(\xi) v_j v_k v_l\bigr| \le
\frac{1}{6} c_3 K^{1.5} \|v\|^3$. -/
theorem abs_third_order_remainder_le {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    {ξ : Fin K → ℝ} {c₃ : ℝ} (hc₃ : 0 ≤ c₃)
    (h₃ : ∀ j k l : Fin K, |partialDeriv3 j k l φ ξ| ≤ c₃) (v : Fin K → ℝ) :
    |(1 / 6 : ℝ) * ∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K,
        partialDeriv3 j k l φ ξ * v j * v k * v l| ≤
      (1 / 6) * c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm v ^ 3 := by
  calc |(1 / 6 : ℝ) * ∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K,
          partialDeriv3 j k l φ ξ * v j * v k * v l|
      ≤ (1 / 6) * c₃ * vecL1Norm v ^ 3 := abs_third_order_remainder_le_vecL1Norm h₃ v
    _ ≤ (1 / 6) * c₃ * (Real.sqrt K * vecNorm v) ^ 3 := by
        gcongr
        exact vecL1Norm_le_sqrt_mul_vecNorm v
    _ = (1 / 6) * c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm v ^ 3 := by
        rw [mul_pow, sqrt_natCast_pow_three]; ring

/-- Entrywise Lipschitz bound on the Hessian from bounded third partial derivatives on a line
segment (requiring only differentiability of the Hessian entry along the segment). -/
theorem abs_hessian_sub_le_of_segment {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    {α₀ α₁ : Fin K → ℝ} {c₃ : ℝ} (j k : Fin K)
    (hdiff : ∀ ξ, MemLineSegment α₀ α₁ ξ → DifferentiableAt ℝ (partialDeriv k (partialDeriv j φ)) ξ)
    (h₃ : ∀ ξ, MemLineSegment α₀ α₁ ξ → ∀ l : Fin K, |partialDeriv3 j k l φ ξ| ≤ c₃) :
    |hessian φ α₁ j k - hessian φ α₀ j k| ≤ c₃ * vecL1Norm (α₁ - α₀) := by
  obtain ⟨ξ, hξ, hmv⟩ := exists_memLineSegment_sub_eq_grad_dotProduct_of_segment hdiff
  change hessian φ α₁ j k - hessian φ α₀ j k =
    ∑ l : Fin K, partialDeriv3 j k l φ ξ * (α₁ - α₀) l at hmv
  rw [hmv, vecL1Norm_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h₃ ξ hξ l) (abs_nonneg _)

/-- Frobenius-norm Lipschitz bound on the Hessian from bounded third partial derivatives on a line
segment. -/
theorem frobeniusNorm_hessian_sub_le_of_segment {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    {α₀ α₁ : Fin K → ℝ} {c₃ : ℝ} (hc₃ : 0 ≤ c₃)
    (hdiff : ∀ ξ, MemLineSegment α₀ α₁ ξ → ∀ j k : Fin K,
      DifferentiableAt ℝ (partialDeriv k (partialDeriv j φ)) ξ)
    (h₃ : ∀ ξ, MemLineSegment α₀ α₁ ξ → ∀ j k l : Fin K, |partialDeriv3 j k l φ ξ| ≤ c₃) :
    frobeniusNorm (hessian φ α₁ - hessian φ α₀) ≤
      c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (α₁ - α₀) := by
  have hrhs_nonneg : 0 ≤ c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (α₁ - α₀) :=
    mul_nonneg (mul_nonneg hc₃ (Real.rpow_nonneg (Nat.cast_nonneg K) _)) (vecNorm_nonneg _)
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), ← Real.sqrt_sq hrhs_nonneg]
  apply Real.sqrt_le_sqrt; rw [sq_frobeniusNorm]
  have hentry : ∀ j k : Fin K, ((hessian φ α₁ - hessian φ α₀) j k) ^ 2 ≤
      (c₃ * Real.sqrt K * vecNorm (α₁ - α₀)) ^ 2 := by
    intro j k
    change (hessian φ α₁ j k - hessian φ α₀ j k) ^ 2 ≤ (c₃ * Real.sqrt K * vecNorm (α₁ - α₀)) ^ 2
    rw [← sq_abs]
    have h1 := abs_hessian_sub_le_of_segment j k (fun ξ hξ ↦ hdiff ξ hξ j k)
      (fun ξ hξ l ↦ h₃ ξ hξ j k l)
    have h2 : c₃ * vecL1Norm (α₁ - α₀) ≤ c₃ * (Real.sqrt K * vecNorm (α₁ - α₀)) :=
      mul_le_mul_of_nonneg_left (vecL1Norm_le_sqrt_mul_vecNorm (α₁ - α₀)) hc₃
    exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans (by linarith)) 2
  calc ∑ j : Fin K, ∑ k : Fin K, ((hessian φ α₁ - hessian φ α₀) j k) ^ 2
      ≤ ∑ _j : Fin K, ∑ _k : Fin K, (c₃ * Real.sqrt K * vecNorm (α₁ - α₀)) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hentry j k
    _ = (K : ℝ) * ((K : ℝ) * (c₃ * Real.sqrt K * vecNorm (α₁ - α₀)) ^ 2) := by simp
    _ = (c₃ * ((K : ℝ) * Real.sqrt K) * vecNorm (α₁ - α₀)) ^ 2 := by ring
    _ = (c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (α₁ - α₀)) ^ 2 := by rw [natCast_mul_sqrt_natCast]

end Papers.arxiv_2606_28926

end
