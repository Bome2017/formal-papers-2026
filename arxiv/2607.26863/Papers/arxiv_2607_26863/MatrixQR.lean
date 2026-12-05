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

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2607_26863.MatrixLU
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Column-Pivoted QR Iteration and Singular-Value Geometric-Mean Bounds

This module formalizes the column `2,∞`-norm, column-pivoted QR residual and low-rank
approximation sequences, Gram determinant pivot-product identity, and geometric-mean singular-value
bound for approximate greedy column-pivoted QR from `arXiv:2607.26863` (Marc Aurèle Gilles,
*Convergence rates for pivoted QR and LU*, Section 2.3).

## Main declarations

* `Papers.arxiv_2607_26863.colTwoInfNorm`: column `2,∞`-norm `\max_j \|A_{:,j}\|_2` on real
  matrices, with `colTwoInfNorm_def`, `colTwoInfNorm_nonneg`, `norm_col_le_colTwoInfNorm`, and
  `colTwoInfNorm_le_iff`.
* `Papers.arxiv_2607_26863.qrResidual`, `qrPivotNorm`, `qrPivotVec`, `qrApprox`,
  `IsApproxGreedyQR`, `qrGram`: column-pivoted QR iteration, selected residual column norms
  `\rho_{k+1}`, orthonormal directions `q_{k+1}`, low-rank approximations `\widehat{A}^{(k)}`,
  approximate greedy pivoting condition, and selected column Gram matrix
  `G_n = A_{:,J_n}^\top A_{:,J_n}`.
* `Papers.arxiv_2607_26863.norm_qrPivotVec_eq_one`, `inner_qrPivotVec_qrResidual_eq_zero`,
  `orthonormal_qrPivotVec`, `qr_pivot_col_injective`, `qr_submatrix_eq_mul_upperTriangular`, and
  `qr_gram_det_rpow_eq_prod`: orthogonality of selected directions, distinctness of pivot columns,
  thin `Q_n R_n` factorization of `A_{:,J_n}`, and the identity
  `(\det G_n)^{1/2} = \prod_{j=1}^n \rho_j`.
* `Papers.arxiv_2607_26863.colTwoInfNorm_qrResidual_succ_le`,
  `qr_gram_det_rpow_le_prod_singularValues`, `qr_colTwoInfNorm_le_gram_det`,
  `qr_colTwoInfNorm_le_gram_det_and_singularValues`, and `exists_qr_convergence_witness`:
  monotonicity of residual column norms, geometric-mean Gram determinant and singular-value bounds
  for approximate greedy pivoted QR, and a concrete non-degenerate `3 × 2` witness.

## Source correspondence

* `lu.tex`, Section 2.3 (`subsec:matrix-qr-geometric-mean`,
  `\eqref{eq:qr-update}`, `\eqref{eq:weak-qr-pivot}`, `lem:qr-pivot-product`, `thm:pivoted-qr`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2607_26863

/-! ### Column `2,∞`-norm -/

/-- The column `2,∞`-norm `\max_j \|A_{:,j}\|_2` of an `M × N` real matrix `A`. -/
noncomputable def colTwoInfNorm {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) : ℝ :=
  ((Finset.univ.sup (fun j : Fin N ↦ ‖WithLp.toLp 2 (fun i : Fin M ↦ A i j)‖₊) : ℝ≥0) : ℝ)

/-- Unfolding lemma for `colTwoInfNorm`. -/
theorem colTwoInfNorm_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    colTwoInfNorm A =
      ((Finset.univ.sup (fun j : Fin N ↦ ‖WithLp.toLp 2 (fun i : Fin M ↦ A i j)‖₊) : ℝ≥0) : ℝ) :=
  rfl

/-- The column `2,∞`-norm of a real matrix is nonnegative. -/
@[simp]
theorem colTwoInfNorm_nonneg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    0 ≤ colTwoInfNorm A :=
  NNReal.coe_nonneg _

/-- The Euclidean norm of every column of `A` is bounded by `colTwoInfNorm A`. -/
theorem norm_col_le_colTwoInfNorm {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (j : Fin N) :
    ‖WithLp.toLp 2 (fun i : Fin M ↦ A i j)‖ ≤ colTwoInfNorm A := by
  have h : ‖WithLp.toLp 2 (fun i : Fin M ↦ A i j)‖₊ ≤
      Finset.univ.sup (fun c : Fin N ↦ ‖WithLp.toLp 2 (fun i : Fin M ↦ A i c)‖₊) :=
    Finset.le_sup (f := fun c : Fin N ↦ ‖WithLp.toLp 2 (fun i : Fin M ↦ A i c)‖₊)
      (Finset.mem_univ j)
  simpa [colTwoInfNorm, coe_nnNorm] using NNReal.coe_le_coe.mpr h

/-- The column `2,∞`-norm of `A` is at most a nonnegative bound `r` if and only if every column
has Euclidean norm at most `r`. -/
theorem colTwoInfNorm_le_iff {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {r : ℝ} (hr : 0 ≤ r) :
    colTwoInfNorm A ≤ r ↔ ∀ j : Fin N, ‖WithLp.toLp 2 (fun i : Fin M ↦ A i j)‖ ≤ r := by
  rw [colTwoInfNorm_def, ← Real.coe_toNNReal r hr, NNReal.coe_le_coe, Finset.sup_le_iff]
  simp [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal r hr]

/-! ### Column-pivoted QR iteration -/

/-- Residual matrix after `k` steps of column-pivoted QR on `A` with column sequence `J`. -/
noncomputable def qrResidual {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) : ℕ → Matrix (Fin M) (Fin N) ℝ
  | 0 => A
  | k + 1 =>
    let v : EuclideanSpace ℝ (Fin M) :=
      WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J k i (J k))
    let q : EuclideanSpace ℝ (Fin M) := ‖v‖⁻¹ • v
    Matrix.of fun i j ↦ qrResidual A J k i j - q i * (∑ r : Fin M, q r * qrResidual A J k r j)

/-- Initial QR residual `\widehat{E}^{(0)} = A`. -/
@[simp]
theorem qrResidual_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (J : ℕ → Fin N) :
    qrResidual A J 0 = A :=
  rfl

/-- Euclidean norm `\rho_{k+1}` of the `k`-th selected QR residual column (zero-indexed). -/
noncomputable def qrPivotNorm {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (k : ℕ) : ℝ :=
  ‖WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J k i (J k))‖

/-- Unfolding lemma for `qrPivotNorm`. -/
theorem qrPivotNorm_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (k : ℕ) :
    qrPivotNorm A J k = ‖WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J k i (J k))‖ :=
  rfl

/-- Selected QR pivot column norms are nonnegative. -/
@[simp]
theorem qrPivotNorm_nonneg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (k : ℕ) :
    0 ≤ qrPivotNorm A J k :=
  norm_nonneg _

/-- Normalized direction `q_{k+1}` of the `k`-th selected QR residual column (zero-indexed). -/
noncomputable def qrPivotVec {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (k : ℕ) : EuclideanSpace ℝ (Fin M) :=
  (qrPivotNorm A J k)⁻¹ • WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J k i (J k))

/-- Unfolding lemma for `qrPivotVec`. -/
theorem qrPivotVec_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (k : ℕ) :
    qrPivotVec A J k =
      (qrPivotNorm A J k)⁻¹ • WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J k i (J k)) :=
  rfl

/-- Recurrence step for the QR residual `\widehat{E}^{(k+1)}`. -/
@[simp]
theorem qrResidual_succ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (k : ℕ) :
    qrResidual A J (k + 1) =
      Matrix.of fun i j ↦
        qrResidual A J k i j -
          qrPivotVec A J k i * (∑ r : Fin M, qrPivotVec A J k r * qrResidual A J k r j) :=
  rfl

/-- Low-rank QR approximation `\widehat{A}^{(k)}` after `k` steps of column-pivoted QR on `A`. -/
noncomputable def qrApprox {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) : ℕ → Matrix (Fin M) (Fin N) ℝ
  | 0 => 0
  | k + 1 =>
    qrApprox A J k +
      Matrix.of fun i j ↦
        qrPivotVec A J k i * (∑ r : Fin M, qrPivotVec A J k r * qrResidual A J k r j)

/-- Initial QR approximation `\widehat{A}^{(0)} = 0`. -/
@[simp]
theorem qrApprox_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (J : ℕ → Fin N) :
    qrApprox A J 0 = 0 :=
  rfl

/-- Recurrence step for the QR approximation `\widehat{A}^{(k+1)}`. -/
@[simp]
theorem qrApprox_succ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (k : ℕ) :
    qrApprox A J (k + 1) =
      qrApprox A J k +
        Matrix.of fun i j ↦
          qrPivotVec A J k i * (∑ r : Fin M, qrPivotVec A J k r * qrResidual A J k r j) :=
  rfl

/-- At every step `k`, the QR approximation and residual sum to the original matrix `A`. -/
theorem qrApprox_add_qrResidual {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (k : ℕ) :
    qrApprox A J k + qrResidual A J k = A := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext i j
    have hij := congrArg (fun M : Matrix (Fin M) (Fin N) ℝ ↦ M i j) ih
    simp only [Matrix.add_apply, qrApprox_succ, qrResidual_succ, Matrix.of_apply] at hij ⊢
    linarith

/-- Approximate greedy pivoting condition for column-pivoted QR with parameter `γ ∈ (0, 1]`
over `n` steps. -/
def IsApproxGreedyQR {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (J : ℕ → Fin N)
    (γ : ℝ) (n : ℕ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ ∀ k < n, γ * colTwoInfNorm (qrResidual A J k) ≤ qrPivotNorm A J k

/-- Characterization of `IsApproxGreedyQR`. -/
theorem isApproxGreedyQR_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (J : ℕ → Fin N)
    (γ : ℝ) (n : ℕ) :
    IsApproxGreedyQR A J γ n ↔
      0 < γ ∧ γ ≤ 1 ∧ ∀ k < n, γ * colTwoInfNorm (qrResidual A J k) ≤ qrPivotNorm A J k :=
  Iff.rfl

/-- Gram matrix `G_n = A_{:,J_n}^\top A_{:,J_n}` of the first `n` selected columns of `A`. -/
noncomputable def qrGram {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (J : ℕ → Fin N)
    (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (A.submatrix id (fun k : Fin n ↦ J k))ᵀ * A.submatrix id (fun k : Fin n ↦ J k)

/-- Unfolding lemma for `qrGram`. -/
theorem qrGram_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (J : ℕ → Fin N) (n : ℕ) :
    qrGram A J n =
      (A.submatrix id (fun k : Fin n ↦ J k))ᵀ * A.submatrix id (fun k : Fin n ↦ J k) :=
  rfl

/-! ### Orthogonality, thin QR factorization, and Gram determinant identity -/

private noncomputable def qrCol {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (k : ℕ) (j : Fin N) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J k i j)

private theorem qrCol_succ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (k : ℕ) (j : Fin N) :
    qrCol A J (k + 1) j =
      qrCol A J k j - ⟪qrPivotVec A J k, qrCol A J k j⟫_ℝ • qrPivotVec A J k := by
  ext i
  simp only [qrCol, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply,
    qrResidual_succ, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    mul_comm]

private theorem norm_qrPivotVec_eq_one_of_ne_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) {k : ℕ} (hk : qrPivotNorm A J k ≠ 0) :
    ‖qrPivotVec A J k‖ = 1 := by
  rw [qrPivotVec_def, norm_smul, Real.norm_eq_abs, ← qrPivotNorm_def]
  rw [abs_of_nonneg (inv_nonneg.mpr (qrPivotNorm_nonneg A J k))]
  exact inv_mul_cancel₀ hk

private theorem inner_qrPivotVec_self_col {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) {k : ℕ} (hk : qrPivotNorm A J k ≠ 0) :
    ⟪qrPivotVec A J k, qrCol A J k (J k)⟫_ℝ = qrPivotNorm A J k := by
  rw [qrPivotVec_def, qrCol, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  change (qrPivotNorm A J k)⁻¹ * (qrPivotNorm A J k) ^ 2 = qrPivotNorm A J k
  field_simp [hk]

private theorem qrCol_self_succ_eq_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) {k : ℕ} (hk : qrPivotNorm A J k ≠ 0) :
    qrCol A J (k + 1) (J k) = 0 := by
  rw [qrCol_succ, inner_qrPivotVec_self_col A J hk, qrPivotVec_def]
  change qrCol A J k (J k) - qrPivotNorm A J k • (qrPivotNorm A J k)⁻¹ • qrCol A J k (J k) = 0
  rw [smul_inv_smul₀ hk, sub_self]

private theorem qrResidual_col_eq_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) {a : ℕ} (ha : qrPivotNorm A J a ≠ 0) (d : ℕ) (i : Fin M) :
    qrResidual A J (a + 1 + d) i (J a) = 0 := by
  have hcol : ∀ d : ℕ, qrCol A J (a + 1 + d) (J a) = 0 := by
    intro d
    induction d with
    | zero => simpa using qrCol_self_succ_eq_zero A J ha
    | succ d ih => simp [← add_assoc, qrCol_succ, ih]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v i) (hcol d)

/-- If the first `n` selected QR residual columns are nonzero, then each corresponding normalized
direction vector `q_k` has unit Euclidean norm. -/
theorem norm_qrPivotVec_eq_one {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (n : ℕ) (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0) :
    ∀ k < n, ‖qrPivotVec A J k‖ = 1 :=
  fun k hk ↦ norm_qrPivotVec_eq_one_of_ne_zero A J (hpiv k hk)

/-- If the first `n` selected QR residual columns are nonzero, then for `a < b ≤ n`, every
column of the `b`-th residual is orthogonal to the `a`-th pivot direction `q_a`. -/
theorem inner_qrPivotVec_qrResidual_eq_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (n : ℕ) (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0)
    (a b : ℕ) (hab : a < b) (hb : b ≤ n) (j : Fin N) :
    ⟪qrPivotVec A J a, WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J b i j)⟫_ℝ = 0 := by
  change ⟪qrPivotVec A J a, qrCol A J b j⟫_ℝ = 0
  induction b generalizing a j with
  | zero => omega
  | succ m ih =>
    rw [qrCol_succ, inner_sub_right, inner_smul_right]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with ham | rfl
    · have hm_le : m ≤ n := Nat.le_of_succ_le hb
      have h1 : ⟪qrPivotVec A J a, qrCol A J m j⟫_ℝ = 0 := ih a ham hm_le j
      have h2 : ⟪qrPivotVec A J a, qrPivotVec A J m⟫_ℝ = 0 := by
        rw [qrPivotVec_def A J m, inner_smul_right]
        change (qrPivotNorm A J m)⁻¹ * ⟪qrPivotVec A J a, qrCol A J m (J m)⟫_ℝ = 0
        rw [ih a ham hm_le (J m), mul_zero]
      rw [h1, h2, mul_zero, sub_zero]
    · have hnorm : ‖qrPivotVec A J a‖ = 1 := norm_qrPivotVec_eq_one_of_ne_zero A J (hpiv a hb)
      have hself : ⟪qrPivotVec A J a, qrPivotVec A J a⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
      rw [hself, mul_one, sub_self]

/-- If the first `n` selected QR residual columns are nonzero, then the first `n` normalized
pivot direction vectors form an orthonormal family in `EuclideanSpace ℝ (Fin M)`. -/
theorem orthonormal_qrPivotVec {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (n : ℕ) (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0) :
    Orthonormal ℝ (fun k : Fin n ↦ qrPivotVec A J k) := by
  refine ⟨fun k ↦ norm_qrPivotVec_eq_one A J n hpiv k k.isLt, fun a b hab ↦ ?_⟩
  dsimp only
  rcases lt_trichotomy a.val b.val with h | h | h
  · rw [qrPivotVec_def A J b, inner_smul_right]
    rw [inner_qrPivotVec_qrResidual_eq_zero A J n hpiv a.val b.val h b.isLt.le (J b.val), mul_zero]
  · exact absurd (Fin.ext h) hab
  · rw [real_inner_comm, qrPivotVec_def A J a, inner_smul_right]
    rw [inner_qrPivotVec_qrResidual_eq_zero A J n hpiv b.val a.val h a.isLt.le (J a.val), mul_zero]

/-- If the first `n` selected QR residual columns are nonzero, then the first `n` selected
column indices are pairwise distinct. -/
theorem qr_pivot_col_injective {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (n : ℕ) (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0) :
    Set.InjOn J (Finset.range n) := by
  intro a ha b hb hab
  rw [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases lt_trichotomy a b with h | rfl | h
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hcol :
        WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J (a + 1 + d) i (J (a + 1 + d))) = 0 := by
      ext i
      rw [PiLp.toLp_apply, PiLp.zero_apply, ← hab]
      exact qrResidual_col_eq_zero A J (hpiv a ha) d i
    have hnorm : qrPivotNorm A J (a + 1 + d) = 0 := by
      rw [qrPivotNorm_def, hcol, norm_zero]
    exact hpiv (a + 1 + d) hb hnorm
  · rfl
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hcol :
        WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J (b + 1 + d) i (J (b + 1 + d))) = 0 := by
      ext i
      rw [PiLp.toLp_apply, PiLp.zero_apply, hab]
      exact qrResidual_col_eq_zero A J (hpiv b hb) d i
    have hnorm : qrPivotNorm A J (b + 1 + d) = 0 := by
      rw [qrPivotNorm_def, hcol, norm_zero]
    exact hpiv (b + 1 + d) ha hnorm

private theorem qrApprox_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (m : ℕ) (i : Fin M) (j : Fin N) :
    qrApprox A J m i j =
      ∑ a ∈ Finset.range m,
        qrPivotVec A J a i *
          ⟪qrPivotVec A J a, WithLp.toLp 2 (fun r : Fin M ↦ qrResidual A J a r j)⟫_ℝ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qrApprox_succ, Matrix.add_apply, Matrix.of_apply, ih, Finset.sum_range_succ]
    congr 2
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Thin `Q_n R_n` factorization of the selected column submatrix `A_{:,J_n}`: when the first `n`
selected residual columns are nonzero, `A_{:,J_n} = Q_n R_n` where `Q_n` has orthonormal columns
(`Q_n^\top Q_n = 1`) and `R_n` is upper triangular with diagonal entries `\rho_1, \ldots, \rho_n`.
-/
theorem qr_submatrix_eq_mul_upperTriangular {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (n : ℕ) (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0) :
    let Q_n : Matrix (Fin M) (Fin n) ℝ := Matrix.of fun i k ↦ qrPivotVec A J k i
    let R_n : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
      if a.val ≤ b.val then
        ⟪qrPivotVec A J a, WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J a i (J b))⟫_ℝ
      else 0
    Q_nᵀ * Q_n = 1 ∧ R_n.IsUpperTriangular ∧
      (∀ k : Fin n, R_n k k = qrPivotNorm A J k) ∧
      A.submatrix id (fun k : Fin n ↦ J k) = Q_n * R_n := by
  intro Q_n R_n
  have horth : Orthonormal ℝ (fun k : Fin n ↦ qrPivotVec A J k) :=
    orthonormal_qrPivotVec A J n hpiv
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner :
        (∑ i : Fin M, Q_nᵀ a i * Q_n i b) = ⟪qrPivotVec A J a, qrPivotVec A J b⟫_ℝ := by
      simp only [Q_n, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp horth a b]
  · intro a b hab
    simp [R_n, not_le.mpr (show b < a from hab)]
  · intro k
    simp only [R_n, Matrix.of_apply, le_refl, ↓reduceIte]
    exact inner_qrPivotVec_self_col A J (hpiv k.val k.isLt)
  · ext i b
    rw [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    have hdecomp := congrArg (fun X : Matrix (Fin M) (Fin N) ℝ ↦ X i (J b))
      (qrApprox_add_qrResidual A J n)
    rw [Matrix.add_apply, qrApprox_apply] at hdecomp
    have hres_zero : qrResidual A J n i (J b) = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le b.isLt
      have hn_eq : n = b.val + 1 + d := by omega
      convert qrResidual_col_eq_zero A J (hpiv b.val b.isLt) d i using 2
    rw [← hdecomp, hres_zero, add_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Q_n, R_n, Matrix.of_apply]
    split_ifs with hab
    · rfl
    · have hba : b.val < a.val := Nat.lt_of_not_ge hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hba
      have ha_eq : a.val = b.val + 1 + d := by omega
      have hcol_zero : WithLp.toLp 2 (fun r : Fin M ↦ qrResidual A J a.val r (J b)) = 0 := by
        ext r
        rw [PiLp.toLp_apply, PiLp.zero_apply, ha_eq]
        exact qrResidual_col_eq_zero A J (hpiv b.val b.isLt) d r
      rw [hcol_zero, inner_zero_right, mul_zero]

private theorem qrGram_eq_upperTriangular_sq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (n : ℕ) (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0) :
    let R_n : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
      if a.val ≤ b.val then
        ⟪qrPivotVec A J a, WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J a i (J b))⟫_ℝ
      else 0
    qrGram A J n = R_nᵀ * R_n := by
  intro R_n
  obtain ⟨hQtQ, _, _, hQR⟩ := qr_submatrix_eq_mul_upperTriangular A J n hpiv
  rw [qrGram_def, hQR, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ R_n, hQtQ,
    Matrix.one_mul]

/-- The determinant of the selected column Gram matrix `G_n` is nonnegative when the first `n`
selected residual columns are nonzero. -/
theorem qrGram_det_nonneg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (n : ℕ) (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0) :
    0 ≤ (qrGram A J n).det := by
  rw [qrGram_eq_upperTriangular_sq A J n hpiv, Matrix.det_mul, Matrix.det_transpose, ← sq]
  exact sq_nonneg _

/-- For any sequence of `n` nonzero selected residual columns in column-pivoted QR, the square root
of the determinant of the selected column Gram matrix equals the product of the selected residual
column norms. -/
theorem qr_gram_det_rpow_eq_prod {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (n : ℕ) (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0) :
    (qrGram A J n).det ^ (1 / 2 : ℝ) = ∏ k ∈ Finset.range n, qrPivotNorm A J k := by
  obtain ⟨_, hRtri, hRdiag, _⟩ := qr_submatrix_eq_mul_upperTriangular A J n hpiv
  set R_n : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
    if a.val ≤ b.val then
      ⟪qrPivotVec A J a, WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J a i (J b))⟫_ℝ
    else 0
  have hgram : (qrGram A J n).det = R_n.det ^ 2 := by
    rw [qrGram_eq_upperTriangular_sq A J n hpiv, Matrix.det_mul, Matrix.det_transpose, sq]
  have hRdet : R_n.det = ∏ k ∈ Finset.range n, qrPivotNorm A J k := by
    rw [Matrix.det_of_isUpperTriangular hRtri]
    simp_rw [hRdiag]
    exact Fin.prod_univ_eq_prod_range (fun k ↦ qrPivotNorm A J k) n
  have hRnonneg : 0 ≤ R_n.det := by
    rw [hRdet]
    exact Finset.prod_nonneg fun k _ ↦ qrPivotNorm_nonneg A J k
  rw [hgram, ← Real.rpow_natCast R_n.det 2, ← Real.rpow_mul hRnonneg]
  norm_num [hRdet]

/-! ### Geometric-mean bound for approximate greedy pivoted QR -/

private theorem rpow_nat_inv_eq_self {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ n) ^ (1 / (n : ℝ)) = x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, mul_one_div_cancel hn0, Real.rpow_one]

/-- When the `k`-th selected residual column is nonzero, one step of column-pivoted QR does not
increase the column `2,∞`-norm of the residual. -/
theorem colTwoInfNorm_qrResidual_succ_le {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (k : ℕ) (hk : qrPivotNorm A J k ≠ 0) :
    colTwoInfNorm (qrResidual A J (k + 1)) ≤ colTwoInfNorm (qrResidual A J k) := by
  rw [colTwoInfNorm_le_iff _ (colTwoInfNorm_nonneg _)]
  intro j
  have hq : ‖qrPivotVec A J k‖ = 1 := norm_qrPivotVec_eq_one_of_ne_zero A J hk
  set q : EuclideanSpace ℝ (Fin M) := qrPivotVec A J k
  set v : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J k i j)
  have hcol : WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J (k + 1) i j) = v - ⟪q, v⟫_ℝ • q :=
    qrCol_succ A J k j
  have hnorm_le : ‖v - ⟪q, v⟫_ℝ • q‖ ≤ ‖v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, inner_smul_right,
      real_inner_comm q v, norm_smul, Real.norm_eq_abs, hq, mul_one, sq_abs]
    linarith [sq_nonneg ⟪q, v⟫_ℝ]
  rw [hcol]
  exact hnorm_le.trans (norm_col_le_colTwoInfNorm (qrResidual A J k) j)

/-- When the first `n` selected residual columns are nonzero, the column `2,∞`-norm of the QR
residual is nonincreasing along steps `a ≤ b ≤ n`. -/
theorem colTwoInfNorm_qrResidual_le_of_le {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) {a b n : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0) :
    colTwoInfNorm (qrResidual A J b) ≤ colTwoInfNorm (qrResidual A J a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have had : a + d < n := by omega
    exact (colTwoInfNorm_qrResidual_succ_le A J (a + d) (hpiv (a + d) had)).trans
      (ih (by omega) (by omega))

private theorem abs_det_eq_prod_singularValues {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    |B.det| = ∏ k ∈ Finset.range n, B.toEuclideanLin.singularValues k := by
  obtain ⟨U, V, hB⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary B
  have hU : |(U : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
    have hu := Matrix.det_of_mem_unitary U.2
    rw [Unitary.mem_iff, star_trivial, ← sq] at hu
    rw [← pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero, sq_abs, hu.1]
  have hV : |(V : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
    have hv := Matrix.det_of_mem_unitary V.2
    rw [Unitary.mem_iff, star_trivial, ← sq] at hv
    rw [← pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero, sq_abs, hv.1]
  conv_lhs => rw [hB]
  rw [Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, hU, hV, one_mul, mul_one,
    Matrix.det_diagonal]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Fin.prod_univ_eq_prod_range,
    abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ LinearMap.singularValues_nonneg _ k)]

/-- When the first `n` selected residual columns are nonzero, the square root of the determinant
of the selected column Gram matrix `G_n` is at most the product of the first `n` singular values
of `A`. -/
theorem qr_gram_det_rpow_le_prod_singularValues {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (n : ℕ) (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0) :
    (qrGram A J n).det ^ (1 / 2 : ℝ) ≤
      ∏ j ∈ Finset.range n, A.toEuclideanLin.singularValues j := by
  obtain ⟨_, _, _, hQR⟩ := qr_submatrix_eq_mul_upperTriangular A J n hpiv
  set Q_n : Matrix (Fin M) (Fin n) ℝ := Matrix.of fun i k ↦ qrPivotVec A J k i
  set R_n : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
    if a.val ≤ b.val then
      ⟪qrPivotVec A J a, WithLp.toLp 2 (fun i : Fin M ↦ qrResidual A J a i (J b))⟫_ℝ
    else 0
  set A_cols : Matrix (Fin M) (Fin n) ℝ := A.submatrix id (fun k : Fin n ↦ J k)
  have horth : Orthonormal ℝ (fun k : Fin n ↦ qrPivotVec A J k) :=
    orthonormal_qrPivotVec A J n hpiv
  let E_n : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin M) :=
    { toLinearMap := Q_n.toEuclideanLin
      norm_map' := fun x ↦ by
        have hQx : Q_n.toEuclideanLin x = ∑ k : Fin n, x k • qrPivotVec A J k := by
          ext i
          simp [Q_n, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Finset.sum_apply, smul_eq_mul, mul_comm]
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, hQx,
          horth.inner_sum x x Finset.univ, EuclideanSpace.real_norm_sq_eq]
        simp [sq] }
  have hlin : A_cols.toEuclideanLin = E_n.toLinearMap ∘ₗ R_n.toEuclideanLin := by
    rw [hQR, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hsv_eq : A_cols.toEuclideanLin.singularValues = R_n.toEuclideanLin.singularValues := by
    rw [hlin]
    exact LinearMap.singularValues_linearIsometry_comp E_n R_n.toEuclideanLin
  have hgram_det : (qrGram A J n).det = R_n.det ^ 2 := by
    rw [qrGram_eq_upperTriangular_sq A J n hpiv, Matrix.det_mul, Matrix.det_transpose, sq]
  have hgram_abs : (qrGram A J n).det ^ (1 / 2 : ℝ) = |R_n.det| := by
    rw [hgram_det, ← sq_abs R_n.det]
    exact rpow_nat_inv_eq_self (abs_nonneg _) (by decide)
  have hJ_inj : Function.Injective (fun k : Fin n ↦ J k) := by
    intro a b hab
    have ha : (a : ℕ) ∈ Finset.range n := Finset.mem_range.mpr a.isLt
    have hb : (b : ℕ) ∈ Finset.range n := Finset.mem_range.mpr b.isLt
    exact Fin.ext (qr_pivot_col_injective A J n hpiv ha hb hab)
  rw [hgram_abs, abs_det_eq_prod_singularValues R_n]
  simp_rw [← hsv_eq]
  exact Finset.prod_le_prod₀ (fun k _ ↦ LinearMap.singularValues_nonneg _ k)
    (fun k _ ↦ singularValues_submatrix_le A id Function.injective_id (fun k : Fin n ↦ J k)
      hJ_inj k)

/-- Under approximate greedy pivoting with parameter `γ ∈ (0, 1]`, the column `2,∞`-norm of the
QR residual after `n - 1` steps (`n ≥ 1`) is bounded above by `γ⁻¹ (\det G_n)^{1/(2n)}`. -/
theorem qr_colTwoInfNorm_le_gram_det {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (γ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0)
    (hgreedy : IsApproxGreedyQR A J γ n) :
    colTwoInfNorm (qrResidual A J (n - 1)) ≤
      γ⁻¹ * (qrGram A J n).det ^ (1 / (2 * (n : ℝ))) := by
  have ⟨hγ0, _, hgreedy'⟩ := hgreedy
  set μ : ℝ := colTwoInfNorm (qrResidual A J (n - 1))
  have hμ0 : 0 ≤ μ := colTwoInfNorm_nonneg _
  have hprod : (γ * μ) ^ n ≤ (qrGram A J n).det ^ (1 / 2 : ℝ) := by
    rw [qr_gram_det_rpow_eq_prod A J n hpiv]
    calc (γ * μ) ^ n
        = ∏ k ∈ Finset.range n, (γ * μ) := by simp
      _ ≤ ∏ k ∈ Finset.range n, qrPivotNorm A J k := by
          refine Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg hγ0.le hμ0) fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          calc γ * μ
              ≤ γ * colTwoInfNorm (qrResidual A J k) :=
                mul_le_mul_of_nonneg_left
                  (colTwoInfNorm_qrResidual_le_of_le A J (by omega) (by omega) hpiv) hγ0.le
            _ ≤ qrPivotNorm A J k := hgreedy' k hk
  have hrpow : γ * μ ≤ (qrGram A J n).det ^ (1 / (2 * (n : ℝ))) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg (mul_nonneg hγ0.le hμ0) n) hprod
      (one_div_nonneg.mpr (Nat.cast_nonneg n))
    rw [rpow_nat_inv_eq_self (mul_nonneg hγ0.le hμ0) hn,
      ← Real.rpow_mul (qrGram_det_nonneg A J n hpiv), one_div_mul_one_div 2 (n : ℝ)] at h1
    exact h1
  exact (le_inv_mul_iff₀ hγ0).mpr hrpow

/-- Under approximate greedy pivoting with parameter `γ ∈ (0, 1]`, the column `2,∞`-norm of the
QR residual after `n - 1` steps (`n ≥ 1`) is bounded by `γ⁻¹ (\det G_n)^{1/(2n)}`, which in turn
is bounded by `γ⁻¹ (\prod_{j=1}^n \sigma_j(A))^{1/n}`. -/
theorem qr_colTwoInfNorm_le_gram_det_and_singularValues {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (J : ℕ → Fin N) (γ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0)
    (hgreedy : IsApproxGreedyQR A J γ n) :
    colTwoInfNorm (qrResidual A J (n - 1)) ≤
        γ⁻¹ * (qrGram A J n).det ^ (1 / (2 * (n : ℝ))) ∧
      γ⁻¹ * (qrGram A J n).det ^ (1 / (2 * (n : ℝ))) ≤
        γ⁻¹ * (∏ j ∈ Finset.range n, A.toEuclideanLin.singularValues j) ^ (1 / (n : ℝ)) := by
  refine ⟨qr_colTwoInfNorm_le_gram_det A J γ n hn hpiv hgreedy, ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hgreedy.1.le)
  have h1 := Real.rpow_le_rpow
    (Real.rpow_nonneg (qrGram_det_nonneg A J n hpiv) (1 / 2 : ℝ))
    (qr_gram_det_rpow_le_prod_singularValues A J n hpiv)
    (one_div_nonneg.mpr (Nat.cast_nonneg n))
  rwa [← Real.rpow_mul (qrGram_det_nonneg A J n hpiv), one_div_mul_one_div 2 (n : ℝ)] at h1

/-! ### Non-degenerate `3 × 2` column-pivoted QR witness -/

/-- Non-degenerate `3 × 2` witness verifying joint satisfiability of exact greedy column-pivoted
QR (`γ = 1`), nonzero pivot column norms, the Gram determinant pivot-product identity, and the
singular-value geometric-mean residual bound. -/
theorem exists_qr_convergence_witness :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (J : ℕ → Fin 2),
      (∀ k < 2, qrPivotNorm A J k ≠ 0) ∧
      IsApproxGreedyQR A J 1 2 ∧
      (qrGram A J 2).det = 17 ∧
      (qrGram A J 2).det ^ (1 / 2 : ℝ) = ∏ k ∈ Finset.range 2, qrPivotNorm A J k ∧
      colTwoInfNorm (qrResidual A J 1) ≤
        (1 : ℝ)⁻¹ * (∏ j ∈ Finset.range 2, A.toEuclideanLin.singularValues j) ^ (1 / (2 : ℝ)) := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 2; 2, 1; 2, 2]
  let J : ℕ → Fin 2 := fun k ↦ if k = 0 then 0 else 1
  have hcol0_norm : ‖WithLp.toLp 2 (fun i : Fin 3 ↦ A i 0)‖ = 3 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin 3, ‖A i 0‖ ^ 2) = 3 ^ 2 := by
      norm_num [A, Fin.sum_univ_three]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hcol1_norm : ‖WithLp.toLp 2 (fun i : Fin 3 ↦ A i 1)‖ = 3 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin 3, ‖A i 1‖ ^ 2) = 3 ^ 2 := by
      norm_num [A, Fin.sum_univ_three]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hp0 : qrPivotNorm A J 0 = 3 := by
    simpa [qrPivotNorm, J] using hcol0_norm
  have hnorm0 : colTwoInfNorm (qrResidual A J 0) = 3 := by
    refine le_antisymm ?_ ?_
    · rw [colTwoInfNorm_le_iff _ (by norm_num)]
      intro j
      fin_cases j
      · exact hcol0_norm.le
      · exact hcol1_norm.le
    · simpa [hcol0_norm] using norm_col_le_colTwoInfNorm A 0
  have hres1_col0 : ‖WithLp.toLp 2 (fun i : Fin 3 ↦ qrResidual A J 1 i 0)‖ = 0 := by
    rw [EuclideanSpace.norm_eq]
    simp only [qrResidual_succ, qrResidual_zero, Matrix.of_apply, qrPivotVec_def, hp0,
      PiLp.smul_apply, smul_eq_mul, J, ↓reduceIte]
    norm_num [A, Fin.sum_univ_three]
  have hres1_col1 : ‖WithLp.toLp 2 (fun i : Fin 3 ↦ qrResidual A J 1 i 1)‖ = √(17 / 9) := by
    rw [EuclideanSpace.norm_eq]
    simp only [qrResidual_succ, qrResidual_zero, Matrix.of_apply, qrPivotVec_def, hp0,
      PiLp.smul_apply, smul_eq_mul, J, ↓reduceIte]
    norm_num [A, Fin.sum_univ_three]
  have hp1 : qrPivotNorm A J 1 = √(17 / 9) := by
    simpa [qrPivotNorm, J] using hres1_col1
  have hnorm1 : colTwoInfNorm (qrResidual A J 1) = √(17 / 9) := by
    refine le_antisymm ?_ ?_
    · rw [colTwoInfNorm_le_iff _ (Real.sqrt_nonneg _)]
      intro j
      rcases j with ⟨j, hj⟩
      interval_cases j
      · exact hres1_col0.le.trans (Real.sqrt_nonneg _)
      · exact hres1_col1.le
    · exact hres1_col1.symm.trans_le (norm_col_le_colTwoInfNorm (qrResidual A J 1) 1)
  have hpiv : ∀ k < 2, qrPivotNorm A J k ≠ 0 := by
    intro k hk
    interval_cases k
    · rw [hp0]
      norm_num
    · rw [hp1]
      positivity
  have hgreedy : IsApproxGreedyQR A J 1 2 := by
    refine ⟨zero_lt_one, le_rfl, fun k hk ↦ ?_⟩
    interval_cases k
    · rw [one_mul, hnorm0, hp0]
    · rw [one_mul, hnorm1, hp1]
  have hdet : (qrGram A J 2).det = 17 := by
    rw [qrGram_def, Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, J,
      Fin.sum_univ_three]
    norm_num [A]
  have hbound :=
    qr_colTwoInfNorm_le_gram_det_and_singularValues A J 1 2 (by decide) hpiv hgreedy
  exact ⟨A, J, hpiv, hgreedy, hdet, qr_gram_det_rpow_eq_prod A J 2 hpiv, hbound.1.trans hbound.2⟩

end Papers.arxiv_2607_26863
