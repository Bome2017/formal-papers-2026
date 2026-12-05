module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Aurèle Gilles, "Convergence rates for
   pivoted QR and LU", arXiv:2607.26863, https://arxiv.org/abs/2607.26863. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Pivoted LU Iteration and Geometric-Mean Singular-Value Bounds

This module formalizes the matrix background, pivoted LU Gaussian elimination iteration,
pivot-product determinant identity, submatrix singular-value monotonicity, and geometric-mean
convergence bounds for approximate greedy pivoted LU from `arXiv:2607.26863` (Marc Aurèle Gilles,
*Convergence rates for pivoted QR and LU*, Sections 2.1–2.2).

## Main declarations

* `Papers.arxiv_2607_26863.luStep`, `luResidual`, `luApprox`, `luPivot`, `IsApproxGreedyLU`:
  the rank-one Gaussian elimination step, residual sequence `E^{(k)}`, low-rank approximation
  `\widehat{A}^{(k)}`, pivot entries `p_{k+1}`, and approximate greedy pivoting condition, together
  with the decomposition `luApprox_add_luResidual`.
* `Papers.arxiv_2607_26863.singularValues_submatrix_le` and
  `abs_det_submatrix_le_prod_singularValues`: monotonicity of singular values under injective row
  and column restriction and the resulting submatrix determinant bound.
* `Papers.arxiv_2607_26863.lu_pivot_row_injective`, `lu_pivot_col_injective`, and
  `lu_det_eq_prod_pivots`: distinctness of selected pivot rows and columns and the identity
  `\det A_n = \prod_{j=1}^n p_j`.
* `Papers.arxiv_2607_26863.lu_min_maxNorm_le_det`, `lu_min_maxNorm_le_singularValues`,
  `lu_smallest_pivot_maxNorm_le`, `exists_lu_smallest_pivot_maxNorm_le`, and
  `exists_lu_convergence_witness`: geometric-mean determinant and singular-value upper bounds on
  the minimum max-norm residual and on the iterate preceding the smallest pivot, together with a
  concrete `3 × 2` witness.

## Source correspondence

* `lu.tex`, Section 2.1 (`sec:background`) and Section 2.2
  (`subsec:matrix-lu-geometric-mean`, `lem:algorithmic-reduction`, `thm:matrix-convergence`, and
  smallest-pivot iterate estimate).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix.Norms.Elementwise NNReal

namespace Papers.arxiv_2607_26863

/-! ### Pivoted LU iteration -/

/-- One step of rank-one Gaussian elimination with pivot `(i, j)` applied to `E`. -/
noncomputable def luStep {M N : ℕ} (E : Matrix (Fin M) (Fin N) ℝ) (i : Fin M) (j : Fin N) :
    Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun r c ↦ E r c - E r j * E i c / E i j

/-- Entrywise evaluation of `luStep`. -/
@[simp]
theorem luStep_apply {M N : ℕ} (E : Matrix (Fin M) (Fin N) ℝ) (i : Fin M) (j : Fin N)
    (r : Fin M) (c : Fin N) :
    luStep E i j r c = E r c - E r j * E i c / E i j :=
  rfl

/-- Residual matrix after `k` steps of pivoted LU on `A` with pivot sequences `I` and `J`. -/
noncomputable def luResidual {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) : ℕ → Matrix (Fin M) (Fin N) ℝ
  | 0 => A
  | k + 1 => luStep (luResidual A I J k) (I k) (J k)

/-- Initial LU residual `E^{(0)} = A`. -/
@[simp]
theorem luResidual_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) :
    luResidual A I J 0 = A :=
  rfl

/-- Recurrence step for the LU residual `E^{(k+1)}`. -/
@[simp]
theorem luResidual_succ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (k : ℕ) :
    luResidual A I J (k + 1) = luStep (luResidual A I J k) (I k) (J k) :=
  rfl

/-- Low-rank LU approximation after `k` steps of pivoted LU on `A`. -/
noncomputable def luApprox {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) : ℕ → Matrix (Fin M) (Fin N) ℝ
  | 0 => 0
  | k + 1 =>
    luApprox A I J k +
      Matrix.of fun r c ↦
        (luResidual A I J k r (J k) * luResidual A I J k (I k) c) /
          luResidual A I J k (I k) (J k)

/-- Initial LU approximation `\widehat{A}^{(0)} = 0`. -/
@[simp]
theorem luApprox_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) :
    luApprox A I J 0 = 0 :=
  rfl

/-- Recurrence step for the LU approximation `\widehat{A}^{(k+1)}`. -/
@[simp]
theorem luApprox_succ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (k : ℕ) :
    luApprox A I J (k + 1) =
      luApprox A I J k +
        Matrix.of fun r c ↦
          (luResidual A I J k r (J k) * luResidual A I J k (I k) c) /
            luResidual A I J k (I k) (J k) :=
  rfl

/-- At every step `k`, the LU approximation and residual sum to the original matrix `A`. -/
theorem luApprox_add_luResidual {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (k : ℕ) :
    luApprox A I J k + luResidual A I J k = A := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext r c
    have hrc := congrArg (fun M : Matrix (Fin M) (Fin N) ℝ ↦ M r c) ih
    simp only [Matrix.add_apply, luApprox_succ, luResidual_succ, Matrix.of_apply, luStep_apply]
      at hrc ⊢
    linarith

/-- The `k`-th pivot entry `E^{(k)}_{I_k, J_k}` (zero-indexed). -/
noncomputable def luPivot {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (k : ℕ) : ℝ :=
  luResidual A I J k (I k) (J k)

/-- Unfolding lemma for `luPivot`. -/
theorem luPivot_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (I : ℕ → Fin M) (J : ℕ → Fin N)
    (k : ℕ) :
    luPivot A I J k = luResidual A I J k (I k) (J k) :=
  rfl

/-- Approximate greedy pivoting condition for pivoted LU with parameter `γ ∈ (0, 1]` over `n`
steps. -/
def IsApproxGreedyLU {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (I : ℕ → Fin M) (J : ℕ → Fin N)
    (γ : ℝ) (n : ℕ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ ∀ k < n, γ * Matrix.maxNorm (luResidual A I J k) ≤ |luPivot A I J k|

/-- Characterization of `IsApproxGreedyLU`. -/
theorem isApproxGreedyLU_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (γ : ℝ) (n : ℕ) :
    IsApproxGreedyLU A I J γ n ↔
      0 < γ ∧ γ ≤ 1 ∧ ∀ k < n, γ * Matrix.maxNorm (luResidual A I J k) ≤ |luPivot A I J k| :=
  Iff.rfl

/-! ### Submatrix singular-value monotonicity and determinant bound -/

/-- Coordinate restriction on `EuclideanSpace ℝ` along an index map `I : Fin r → Fin M`. -/
private def rowRestrict {M r : ℕ} (I : Fin r → Fin M) :
    EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun y := WithLp.toLp 2 (fun a ↦ y (I a))
  map_add' y₁ y₂ := by ext a; rfl
  map_smul' c y := by ext a; rfl

private theorem norm_rowRestrict_le {M r : ℕ} (I : Fin r → Fin M) (hI : Function.Injective I)
    (y : EuclideanSpace ℝ (Fin M)) :
    ‖rowRestrict I y‖ ≤ 1 * ‖y‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  change (∑ a : Fin r, y (I a) ^ 2) ≤ ∑ m : Fin M, y m ^ 2
  rw [← Finset.sum_image (f := fun m : Fin M ↦ y m ^ 2) (fun a _ b _ hab ↦ hI hab)]
  exact Finset.sum_le_univ_sum_of_nonneg (fun m ↦ sq_nonneg (y m))

/-- Zero-padding coordinate extension on `EuclideanSpace ℝ` along an index map
`J : Fin s → Fin N`. -/
private def colExtend {N s : ℕ} (J : Fin s → Fin N) :
    EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := WithLp.toLp 2 (fun n ↦ ∑ b : Fin s, if J b = n then x b else 0)
  map_add' x₁ x₂ := by
    ext n
    change (∑ b : Fin s, if J b = n then x₁ b + x₂ b else 0) =
      (∑ b : Fin s, if J b = n then x₁ b else 0) + ∑ b : Fin s, if J b = n then x₂ b else 0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  map_smul' c x := by
    ext n
    change (∑ b : Fin s, if J b = n then c * x b else 0) =
      c * ∑ b : Fin s, if J b = n then x b else 0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp

private theorem adjoint_colExtend {N s : ℕ} (J : Fin s → Fin N) :
    LinearMap.adjoint (colExtend J) = rowRestrict J := by
  refine ((LinearMap.eq_adjoint_iff (rowRestrict J) (colExtend J)).mpr fun y x ↦ ?_).symm
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, colExtend, rowRestrict,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [mul_comm]

private theorem toEuclideanLin_submatrix {M N r s : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : Fin r → Fin M) (J : Fin s → Fin N) :
    (A.submatrix I J).toEuclideanLin = rowRestrict I ∘ₗ A.toEuclideanLin ∘ₗ colExtend J := by
  ext x a
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, LinearMap.comp_apply, rowRestrict, colExtend, LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.toLp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp

/-- Passing to a submatrix indexed by injective row and column maps does not increase any
singular value. -/
theorem singularValues_submatrix_le {M N r s : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : Fin r → Fin M) (hI : Function.Injective I)
    (J : Fin s → Fin N) (hJ : Function.Injective J) (k : ℕ) :
    (A.submatrix I J).toEuclideanLin.singularValues k ≤ A.toEuclideanLin.singularValues k := by
  rw [toEuclideanLin_submatrix]
  have h1 : (rowRestrict I ∘ₗ (A.toEuclideanLin ∘ₗ colExtend J)).singularValues k ≤
      1 * (A.toEuclideanLin ∘ₗ colExtend J).singularValues k :=
    LinearMap.singularValues_comp_le (rowRestrict I) (A.toEuclideanLin ∘ₗ colExtend J)
      (norm_rowRestrict_le I hI) k
  have h2 : (A.toEuclideanLin ∘ₗ colExtend J).singularValues k ≤
      1 * A.toEuclideanLin.singularValues k := by
    rw [← LinearMap.singularValues_adjoint, LinearMap.adjoint_comp, adjoint_colExtend]
    calc (rowRestrict J ∘ₗ LinearMap.adjoint A.toEuclideanLin).singularValues k
        ≤ 1 * (LinearMap.adjoint A.toEuclideanLin).singularValues k :=
          LinearMap.singularValues_comp_le (rowRestrict J) (LinearMap.adjoint A.toEuclideanLin)
            (norm_rowRestrict_le J hJ) k
      _ = 1 * A.toEuclideanLin.singularValues k := by
          rw [LinearMap.singularValues_adjoint]
  linarith

/-- The absolute value of the determinant of any `n × n` submatrix of `A` is at most the product
of the first `n` singular values of `A`. -/
theorem abs_det_submatrix_le_prod_singularValues {M N n : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : Fin n → Fin M) (J : Fin n → Fin N) :
    |(A.submatrix I J).det| ≤ ∏ k ∈ Finset.range n, A.toEuclideanLin.singularValues k := by
  by_cases hI : Function.Injective I
  swap
  · obtain ⟨k₁, k₂, hIk, hk⟩ := Function.not_injective_iff.mp hI
    have hdet : (A.submatrix I J).det = 0 :=
      Matrix.det_zero_of_row_eq hk (funext fun c ↦ by simp [hIk])
    rw [hdet, abs_zero]
    exact Finset.prod_nonneg fun k _ ↦ LinearMap.singularValues_nonneg _ k
  by_cases hJ : Function.Injective J
  swap
  · obtain ⟨k₁, k₂, hJk, hk⟩ := Function.not_injective_iff.mp hJ
    have hdet : (A.submatrix I J).det = 0 :=
      Matrix.det_zero_of_column_eq hk (fun r ↦ by simp [hJk])
    rw [hdet, abs_zero]
    exact Finset.prod_nonneg fun k _ ↦ LinearMap.singularValues_nonneg _ k
  set B : Matrix (Fin n) (Fin n) ℝ := A.submatrix I J
  obtain ⟨U, V, hB⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary B
  have hU : |(U : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
    have hu := Matrix.det_of_mem_unitary U.2
    rw [Unitary.mem_iff, star_trivial, ← sq] at hu
    rw [← pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero, sq_abs, hu.1]
  have hV : |(V : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
    have hv := Matrix.det_of_mem_unitary V.2
    rw [Unitary.mem_iff, star_trivial, ← sq] at hv
    rw [← pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero, sq_abs, hv.1]
  have hdetB : |B.det| = ∏ k ∈ Finset.range n, B.toEuclideanLin.singularValues k := by
    conv_lhs => rw [hB]
    rw [Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, hU, hV, one_mul, mul_one,
      Matrix.det_diagonal]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [Fin.prod_univ_eq_prod_range,
      abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ LinearMap.singularValues_nonneg _ k)]
  rw [hdetB]
  exact Finset.prod_le_prod₀ (fun k _ ↦ LinearMap.singularValues_nonneg _ k)
    (fun k _ ↦ singularValues_submatrix_le A I hI J hJ k)

/-! ### Pivot-product identity and distinctness of pivot indices -/

private theorem luResidual_row_eq_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (k : ℕ) (hk : luPivot A I J k ≠ 0) (d : ℕ) (c : Fin N) :
    luResidual A I J (k + 1 + d) (I k) c = 0 := by
  induction d generalizing c with
  | zero =>
    rw [add_zero, luResidual_succ, luStep_apply]
    have hp : luResidual A I J k (I k) (J k) ≠ 0 := hk
    rw [mul_div_cancel_left₀ _ hp, sub_self]
  | succ d ih =>
    rw [← add_assoc, luResidual_succ, luStep_apply, ih (J (k + 1 + d)), zero_mul, zero_div,
      sub_zero, ih c]

private theorem luResidual_col_eq_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (k : ℕ) (hk : luPivot A I J k ≠ 0) (d : ℕ) (r : Fin M) :
    luResidual A I J (k + 1 + d) r (J k) = 0 := by
  induction d generalizing r with
  | zero =>
    rw [add_zero, luResidual_succ, luStep_apply]
    have hp : luResidual A I J k (I k) (J k) ≠ 0 := hk
    rw [mul_div_cancel_right₀ _ hp, sub_self]
  | succ d ih =>
    rw [← add_assoc, luResidual_succ, luStep_apply, ih (I (k + 1 + d)), mul_zero, zero_div,
      sub_zero, ih r]

/-- If the first `n` pivots of pivoted LU are nonzero, then the first `n` pivot row indices
are pairwise distinct. -/
theorem lu_pivot_row_injective {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (n : ℕ) (hpiv : ∀ k < n, luPivot A I J k ≠ 0) :
    Set.InjOn I (Finset.range n) := by
  intro a ha b hb hab
  rw [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases lt_trichotomy a b with h | rfl | h
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h0 := luResidual_row_eq_zero A I J a (hpiv a ha) d (J (a + 1 + d))
    rw [hab] at h0
    exact hpiv (a + 1 + d) hb h0
  · rfl
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h0 := luResidual_row_eq_zero A I J b (hpiv b hb) d (J (b + 1 + d))
    rw [← hab] at h0
    exact hpiv (b + 1 + d) ha h0

/-- If the first `n` pivots of pivoted LU are nonzero, then the first `n` pivot column indices
are pairwise distinct. -/
theorem lu_pivot_col_injective {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (n : ℕ) (hpiv : ∀ k < n, luPivot A I J k ≠ 0) :
    Set.InjOn J (Finset.range n) := by
  intro a ha b hb hab
  rw [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases lt_trichotomy a b with h | rfl | h
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h0 := luResidual_col_eq_zero A I J a (hpiv a ha) d (I (a + 1 + d))
    rw [hab] at h0
    exact hpiv (a + 1 + d) hb h0
  · rfl
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h0 := luResidual_col_eq_zero A I J b (hpiv b hb) d (I (b + 1 + d))
    rw [← hab] at h0
    exact hpiv (b + 1 + d) ha h0

private theorem luResidual_add_one {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (k : ℕ) :
    luResidual A I J (k + 1) =
      luResidual (luStep A (I 0) (J 0)) (fun i ↦ I (i + 1)) (fun j ↦ J (j + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [luResidual_succ, ih, ← luResidual_succ]

private theorem luPivot_add_one {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (k : ℕ) :
    luPivot A I J (k + 1) =
      luPivot (luStep A (I 0) (J 0)) (fun i ↦ I (i + 1)) (fun j ↦ J (j + 1)) k := by
  simp only [luPivot, luResidual_add_one]

/-- For any sequence of `n` nonzero pivots in pivoted LU, the determinant of the `n × n`
submatrix formed from the selected pivot rows and columns equals the product of the pivots. -/
theorem lu_det_eq_prod_pivots {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (n : ℕ) (hpiv : ∀ k < n, luPivot A I J k ≠ 0) :
    (A.submatrix (fun k : Fin n ↦ I k) (fun k : Fin n ↦ J k)).det =
      ∏ k ∈ Finset.range n, luPivot A I J k := by
  induction n generalizing A I J with
  | zero => simp
  | succ m ih =>
    have hp0 : luPivot A I J 0 ≠ 0 := hpiv 0 (Nat.zero_lt_succ m)
    set E₁ := luStep A (I 0) (J 0)
    set I' : ℕ → Fin M := fun k ↦ I (k + 1)
    set J' : ℕ → Fin N := fun k ↦ J (k + 1)
    have hpiv' : ∀ k < m, luPivot E₁ I' J' k ≠ 0 := fun k hk ↦ by
      rw [← luPivot_add_one]
      exact hpiv (k + 1) (Nat.succ_lt_succ hk)
    have him := ih E₁ I' J' hpiv'
    set B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      A.submatrix (fun k : Fin (m + 1) ↦ I k) (fun k : Fin (m + 1) ↦ J k)
    let c : Fin (m + 1) → ℝ := Fin.cases 0 (fun k ↦ -(B k.succ 0 / B 0 0))
    let B' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun r col ↦ B r col + c r * B 0 col
    have hdetB : B.det = B'.det :=
      (Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 rfl (fun _ _ ↦ rfl)).symm
    have hB'0 : B' 0 0 = luPivot A I J 0 := by
      simp [B', B, c, luPivot]
    have hB'col0 : ∀ k : Fin m, B' k.succ 0 = 0 := fun k ↦ by
      have hB00 : B 0 0 ≠ 0 := by simpa [B, luPivot] using hp0
      simp [B', c, div_mul_cancel₀ _ hB00]
    have hB'sub : B'.submatrix Fin.succ Fin.succ =
        E₁.submatrix (fun k : Fin m ↦ I' k) (fun k : Fin m ↦ J' k) := by
      ext k₁ k₂
      simp only [B', B, E₁, I', J', c, Matrix.submatrix_apply, Matrix.of_apply,
        Fin.cases_succ, luStep_apply, Fin.val_succ, Fin.val_zero]
      ring
    rw [hdetB, Matrix.det_succ_column_zero B', Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hB'0, hB'sub, him,
      hB'col0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.prod_range_succ']
    simp only [luPivot_add_one, E₁, I', J']
    ring

/-! ### Geometric-mean bounds for approximate greedy pivoted LU -/

private theorem rpow_nat_inv_eq_self {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ n) ^ (1 / (n : ℝ)) = x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, mul_one_div_cancel hn0, Real.rpow_one]

/-- Under approximate greedy pivoting with parameter `γ ∈ (0, 1]`, the minimum max-norm residual
over the first `n ≥ 1` steps is bounded above by `γ⁻¹ |\det A_n|^{1/n}`. -/
theorem lu_min_maxNorm_le_det {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (γ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hpiv : ∀ k < n, luPivot A I J k ≠ 0) (hgreedy : IsApproxGreedyLU A I J γ n) :
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦ Matrix.maxNorm (luResidual A I J k)) ≤
      γ⁻¹ * |(A.submatrix (fun k : Fin n ↦ I k) (fun k : Fin n ↦ J k)).det| ^ (1 / (n : ℝ)) := by
  have ⟨hγ0, _, hgreedy'⟩ := hgreedy
  let H : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let μ : ℝ := Finset.univ.inf' H (fun k : Fin n ↦ Matrix.maxNorm (luResidual A I J k))
  have hμ0 : 0 ≤ μ := Finset.le_inf' H _ fun k _ ↦ Matrix.maxNorm_nonneg _
  have hprod : γ ^ n * μ ^ n ≤
      |(A.submatrix (fun k : Fin n ↦ I k) (fun k : Fin n ↦ J k)).det| := by
    rw [lu_det_eq_prod_pivots A I J n hpiv, ← Fin.prod_univ_eq_prod_range, Finset.abs_prod,
      ← mul_pow]
    calc (γ * μ) ^ n
        = ∏ k : Fin n, (γ * μ) := by simp
      _ ≤ ∏ k : Fin n, |luPivot A I J k| := by
          refine Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg hγ0.le hμ0) fun k _ ↦ ?_
          calc γ * μ
              ≤ γ * Matrix.maxNorm (luResidual A I J k) :=
                mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ k)) hγ0.le
            _ ≤ |luPivot A I J k| := hgreedy' k k.isLt
  have hrpow : γ * μ ≤
      |(A.submatrix (fun k : Fin n ↦ I k) (fun k : Fin n ↦ J k)).det| ^ (1 / (n : ℝ)) := by
    have h1 := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hγ0.le n) (pow_nonneg hμ0 n)) hprod
      (one_div_nonneg.mpr (Nat.cast_nonneg n))
    rwa [Real.mul_rpow (pow_nonneg hγ0.le n) (pow_nonneg hμ0 n),
      rpow_nat_inv_eq_self hγ0.le hn, rpow_nat_inv_eq_self hμ0 hn] at h1
  exact (le_inv_mul_iff₀ hγ0).mpr hrpow

/-- Under approximate greedy pivoting with parameter `γ ∈ (0, 1]`, the minimum max-norm residual
over the first `n ≥ 1` steps is bounded by `γ⁻¹ |\det A_n|^{1/n}`, which in turn is bounded by
`γ⁻¹ (\prod_{j=1}^n \sigma_j(A))^{1/n}`. -/
theorem lu_min_maxNorm_le_singularValues {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (γ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hpiv : ∀ k < n, luPivot A I J k ≠ 0) (hgreedy : IsApproxGreedyLU A I J γ n) :
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦ Matrix.maxNorm (luResidual A I J k)) ≤
        γ⁻¹ * |(A.submatrix (fun k : Fin n ↦ I k) (fun k : Fin n ↦ J k)).det| ^ (1 / (n : ℝ)) ∧
      γ⁻¹ * |(A.submatrix (fun k : Fin n ↦ I k) (fun k : Fin n ↦ J k)).det| ^ (1 / (n : ℝ)) ≤
        γ⁻¹ * (∏ j ∈ Finset.range n, A.toEuclideanLin.singularValues j) ^ (1 / (n : ℝ)) := by
  refine ⟨lu_min_maxNorm_le_det A I J γ n hn hpiv hgreedy, ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hgreedy.1.le)
  exact Real.rpow_le_rpow (abs_nonneg _)
    (abs_det_submatrix_le_prod_singularValues A (fun k : Fin n ↦ I k) (fun k : Fin n ↦ J k))
    (one_div_nonneg.mpr (Nat.cast_nonneg n))

/-- If `l` is an index attaining the smallest pivot magnitude among the first `n` pivots of
approximate greedy pivoted LU, then the residual before step `l` satisfies both the determinant
and singular-value geometric-mean upper bounds. -/
theorem lu_smallest_pivot_maxNorm_le {M N n : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (γ : ℝ)
    (hpiv : ∀ k < n, luPivot A I J k ≠ 0) (hgreedy : IsApproxGreedyLU A I J γ n)
    (l : Fin n) (hl : ∀ j : Fin n, |luPivot A I J l| ≤ |luPivot A I J j|) :
    Matrix.maxNorm (luResidual A I J l) ≤
        γ⁻¹ * |(A.submatrix (fun k : Fin n ↦ I k) (fun k : Fin n ↦ J k)).det| ^ (1 / (n : ℝ)) ∧
      Matrix.maxNorm (luResidual A I J l) ≤
        γ⁻¹ * (∏ j ∈ Finset.range n, A.toEuclideanLin.singularValues j) ^ (1 / (n : ℝ)) := by
  have ⟨hγ0, _, hgreedy'⟩ := hgreedy
  have hn : 1 ≤ n := l.pos
  have hprod : |luPivot A I J l| ^ n ≤
      |(A.submatrix (fun k : Fin n ↦ I k) (fun k : Fin n ↦ J k)).det| := by
    rw [lu_det_eq_prod_pivots A I J n hpiv, ← Fin.prod_univ_eq_prod_range, Finset.abs_prod]
    calc |luPivot A I J l| ^ n
        = ∏ j : Fin n, |luPivot A I J l| := by simp
      _ ≤ ∏ j : Fin n, |luPivot A I J j| :=
          Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) (fun j _ ↦ hl j)
  have hpiv_le : |luPivot A I J l| ≤
      |(A.submatrix (fun k : Fin n ↦ I k) (fun k : Fin n ↦ J k)).det| ^ (1 / (n : ℝ)) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) n) hprod
      (one_div_nonneg.mpr (Nat.cast_nonneg n))
    rwa [rpow_nat_inv_eq_self (abs_nonneg _) hn] at h1
  have hdet : Matrix.maxNorm (luResidual A I J l) ≤
      γ⁻¹ * |(A.submatrix (fun k : Fin n ↦ I k) (fun k : Fin n ↦ J k)).det| ^ (1 / (n : ℝ)) :=
    (le_inv_mul_iff₀ hγ0).mpr ((hgreedy' l l.isLt).trans hpiv_le)
  exact ⟨hdet, hdet.trans (lu_min_maxNorm_le_singularValues A I J γ n hn hpiv hgreedy).2⟩

/-- There exists an index `l : Fin n` (attaining the smallest pivot magnitude) whose preceding
residual satisfies both the determinant and singular-value geometric-mean upper bounds. -/
theorem exists_lu_smallest_pivot_maxNorm_le {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (γ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hpiv : ∀ k < n, luPivot A I J k ≠ 0) (hgreedy : IsApproxGreedyLU A I J γ n) :
    ∃ l : Fin n,
      Matrix.maxNorm (luResidual A I J l) ≤
        γ⁻¹ * |(A.submatrix (fun k : Fin n ↦ I k) (fun k : Fin n ↦ J k)).det| ^ (1 / (n : ℝ)) ∧
      Matrix.maxNorm (luResidual A I J l) ≤
        γ⁻¹ * (∏ j ∈ Finset.range n, A.toEuclideanLin.singularValues j) ^ (1 / (n : ℝ)) := by
  let H : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_inf' H (fun j : Fin n ↦ |luPivot A I J j|)
  refine ⟨l, lu_smallest_pivot_maxNorm_le A I J γ hpiv hgreedy l fun j ↦ ?_⟩
  rw [← hl]
  exact Finset.inf'_le _ (Finset.mem_univ j)

/-! ### Non-degenerate `3 × 2` pivoted LU witness -/

/-- Non-degenerate `3 × 2` witness verifying joint satisfiability of exact greedy pivoted LU
(`γ = 1`), nonzero pivots, the pivot-product determinant identity, and the singular-value
geometric-mean residual bound. -/
theorem exists_lu_convergence_witness :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (I : ℕ → Fin 3) (J : ℕ → Fin 2),
      (∀ k < 2, luPivot A I J k ≠ 0) ∧
      IsApproxGreedyLU A I J 1 2 ∧
      (A.submatrix (fun k : Fin 2 ↦ I k) (fun k : Fin 2 ↦ J k)).det = 8 ∧
      Finset.univ.inf' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
          (fun k : Fin 2 ↦ Matrix.maxNorm (luResidual A I J k)) ≤
        (1 : ℝ)⁻¹ * (∏ j ∈ Finset.range 2, A.toEuclideanLin.singularValues j) ^ (1 / (2 : ℝ)) := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 4
    | 0, 1 => 2
    | 1, 0 => 1
    | 1, 1 => 2
    | 2, 0 => 2
    | _, _ => 3
  let I : ℕ → Fin 3 := fun k ↦ if k = 0 then 0 else 2
  let J : ℕ → Fin 2 := fun k ↦ if k = 0 then 0 else 1
  have hp0 : luPivot A I J 0 = 4 := by simp [luPivot, A, I, J]
  have hnorm0 : Matrix.maxNorm (luResidual A I J 0) ≤ 4 := by
    rw [Matrix.maxNorm_le_iff (by norm_num)]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  have hres1 : ∀ i : Fin 3, ∀ j : Fin 2,
      luResidual A I J 1 i j =
        match i.val, j.val with
        | 1, 1 => 3 / 2
        | 2, 1 => 2
        | _, _ => 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [luStep_apply, A, I, J] <;> norm_num
  have hp1 : luPivot A I J 1 = 2 := by
    rw [luPivot_def, hres1]
    simp [I, J]
  have hnorm1 : Matrix.maxNorm (luResidual A I J 1) ≤ 2 := by
    rw [Matrix.maxNorm_le_iff (by norm_num)]
    intro i j
    rw [hres1 i j]
    fin_cases i <;> fin_cases j <;> norm_num
  have hpiv : ∀ k < 2, luPivot A I J k ≠ 0 := by
    intro k hk
    interval_cases k
    · rw [hp0]; norm_num
    · rw [hp1]; norm_num
  have hgreedy : IsApproxGreedyLU A I J 1 2 := by
    refine ⟨zero_lt_one, le_rfl, fun k hk ↦ ?_⟩
    interval_cases k
    · rw [one_mul, hp0, abs_of_pos (by norm_num)]
      exact hnorm0
    · rw [one_mul, hp1, abs_of_pos (by norm_num)]
      exact hnorm1
  have hdet : (A.submatrix (fun k : Fin 2 ↦ I k) (fun k : Fin 2 ↦ J k)).det = 8 := by
    rw [lu_det_eq_prod_pivots A I J 2 hpiv, Finset.prod_range_succ, Finset.prod_range_one, hp0, hp1]
    norm_num
  have hbound := lu_min_maxNorm_le_singularValues A I J 1 2 (by decide) hpiv hgreedy
  exact ⟨A, I, J, hpiv, hgreedy, hdet, hbound.1.trans hbound.2⟩

end Papers.arxiv_2607_26863
