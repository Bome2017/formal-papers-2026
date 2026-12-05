module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Santacreu, Pablo Sevilla-Peris,
   "Transference of ergodic properties of operators via matrix actions", arXiv:2605.25684,
   https://arxiv.org/abs/2605.25684v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.Basic
public import PaperLib.Analysis.SequenceSpace.MatrixClass
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Tactic.TFAE

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Matrix Boundedness, Matrix Ergodicity, and Matrix-Pair Transference

This module formalizes Sections 2 and 3 of Daniel Santacreu and Pablo Sevilla-Peris,
*"Transference of ergodic properties of operators via matrix actions"* (`arXiv:2605.25684v1`).

## Main declarations

* **Probability matrices and matrix actions**: `IsProbabilityMatrix`, `matrixOpSeq`,
  `matrixOpSeq_triMatrixMul`, `matrixOpSeq_pow_comm`, `matrixOpSeq_comm_sub_id`,
  `cesaroMatrix`, `isProbabilityMatrix_cesaroMatrix`.
* **Matrix boundedness and ergodicity**: `IsMatrixBounded`, `IsAbsMatrixBounded`,
  `IsMatrixErgodic`, `IsUniformlyMatrixErgodic`, `IsMatrixNull`, single-operator specializations
  `IsOpMatrixBounded`, `IsOpAbsMatrixBounded`, `IsOpMatrixErgodic`,
  `IsOpUniformlyMatrixErgodic`, `IsOpMatrixNull`, `isMatrixBounded_iff_equicontinuous`,
  `isMatrixBounded_iff_bddAbove_norm`, `IsMatrixNull.isMatrixErgodic`,
  `IsMatrixErgodic.isMatrixBounded`.
* **Matrix-pair conditions and transference**: `HasRowSumBounded`, `HasColTendstoZero`,
  `HasRowSumTendstoZero`, `PairPropC`, `PairProp2C`, `PairProp3C`, `schubert_bounded`,
  `schubert_null_of_null`, `schubert_null_of_bounded`, `schubert`, `cpeb_matrix_bounded`,
  `cpeb_matrix_c0`, `cpeb_matrix_compact`, `cpeb_of_isTriangleMatrix_bounded`,
  `cpeb_of_isTriangleMatrix_c0`, `cpeb_of_isTriangleMatrix_compact`, `pairProp_trans_C`,
  `pairProp_trans_2C`, `pairProp_trans_3C_of_C`, `pairProp_trans_3C_of_2C`, `pairProp_trans`,
  `backwardShiftCLM`, `cohen_tfae`, `c0CoordProjCLM`, `c0CoordZeroCLM`, `pato_tfae`,
  `pato_forward_original`, `triIndex`, `leonard_tfae`, `schurMul`, `IsAbsMatrixBounded.schurMul`.

## Source correspondence

* **Section 2** (*Matrix boundedness and ergodicity*, `SantacreuSevilla_final.tex` lines 91–159):
  - Probability matrices: `IsProbabilityMatrix`, `isProbabilityMatrix_idMatrix`,
    `IsProbabilityMatrix.triMatrixMul`, `IsProbabilityMatrix.norm_eq_re`,
    `IsProbabilityMatrix.sum_norm_eq_one`.
  - Matrix action `(A 𝒯)_n`: `matrixOpSeq`, `matrixOpSeq_idMatrix`, `matrixOpSeq_pow_comm`,
    `matrixOpSeq_comm_sub_id`.
  - Boundedness & ergodicity: `IsMatrixBounded`, `IsAbsMatrixBounded`, `IsMatrixErgodic`,
    `IsUniformlyMatrixErgodic`, `IsMatrixNull`, `isMatrixBounded_iff_equicontinuous`,
    `isMatrixBounded_iff_bddAbove_norm`, `IsMatrixNull.isMatrixErgodic`,
    `IsMatrixErgodic.isMatrixBounded`, single-operator `IsOpMatrix*`, `cesaroMatrix`,
    `isProbabilityMatrix_cesaroMatrix`, `matrixOpSeq_cesaroMatrix_apply`.
* **Section 3** (*Pairs of matrices*, `SantacreuSevilla_final.tex` lines 161–445):
  - Associativity & pair conditions: `matrixOpSeq_triMatrixMul`, `HasRowSumBounded`,
    `HasColTendstoZero`, `HasRowSumTendstoZero`, `PairPropC`, `PairProp2C`, `PairProp3C`,
    `pairPropC_iff_triMatrixMul_triMatrixInv`, `pairProp2C_iff_triMatrixMul_triMatrixInv`,
    `pairProp3C_iff_triMatrixMul_triMatrixInv`.
  - Transference & sequence spaces: `schubert_bounded`, `schubert_null_of_null`,
    `schubert_null_of_bounded`, `schubert`, `schubert_op_*`, `cpeb_matrix_*`,
    `cpeb_of_isTriangleMatrix_*`, `pairProp_trans_*`.
  - Invertible `A` & Schur product: `backwardShiftCLM`, `cohen_tfae`, `c0CoordProjCLM`,
    `c0CoordZeroCLM`, `pato_tfae`, `pato_forward_original`, `triIndex`, `leonard_tfae`,
    `schurMul`, `IsAbsMatrixBounded.schurMul`.

## Formalization Notes

* **Matrix-operator equivalence (`cpeb`)**: The source statement asserts that for any lower
  triangular matrices `A`, `B`, and `C` with `C A = B`, `(A, B)` satisfies `(*C)` (resp. `(*2C)`,
  `(*3C)`) iff `C` is continuous on `ℓ_∞` (resp. continuous on `c₀`, compact from `ℓ_∞` to `c₀`).
  When `A` is not invertible (e.g., `A = B = 0`, where `C₁ = 0` witnesses `(*3C)` for `(0, 0)`
  while `C₂ = I` also satisfies `C₂ A = B` yet fails to map `ℓ_∞` into `c₀`), `C` is not
  uniquely determined by `C A = B`. We formalize both the unconditional matrix-level equivalences
  (`cpeb_matrix_*`) and the repaired pair-level equivalences for invertible `A`
  (`cpeb_of_isTriangleMatrix_*`).
* **Coordinate-projection characterization of `(*2C)` (`pato`)**: The source proof of `(iv) ⇒ (i)`
  evaluates `‖∑_{i=0}^n c_{ni} ⟨e_i, z(n)⟩ e_i‖_∞` in `c₀` as `|∑_{i=0}^n c_{ni} z(n)_i|`,
  whereas in `c₀` the sup-norm of `∑_{i=0}^n c_{ni} z(n)_i e_i` is
  `max_{0 ≤ i ≤ n} |c_{ni} z(n)_i|`. For `A = I` and `B_{n,k} = (n + 1)⁻¹/²` (`k ≤ n`),
  `B (A⁻¹ ℰ)` is `B`-null on `c₀` while `(A, B)` fails `(*C)` and `(*2C)`. Replacing
  `ℰ_n x = x_n e_n` (`c0CoordProjCLM`) by `ℱ_n x = x_n e_0` (`c0CoordZeroCLM`) restores the full
  4-way equivalence (`pato_tfae`), while `(i) ⇒ (iv)` remains valid for `ℰ_n`
  (`pato_forward_original`).
-/

@[expose] public section

open Filter Topology Bornology
open scoped ZeroAtInfty ENNReal

namespace Papers.arxiv_2605_25684

/-! ### Section 2: Matrix boundedness and ergodicity -/

section ProbabilityMatrix

/-- An infinite matrix `A : ℕ → ℕ → 𝕜` is a **probability matrix** if it is lower triangular,
has nonnegative real entries, and each row sums to `1`. -/
structure IsProbabilityMatrix {𝕜 : Type*} [RCLike 𝕜] (A : ℕ → ℕ → 𝕜) : Prop where
  /-- `A` is lower triangular (`A n k = 0` whenever `n < k`). -/
  lowerTriangular : SequenceSpace.IsLowerTriangularMatrix A
  /-- Every entry of `A` is a nonnegative real scalar. -/
  nonneg_real : ∀ n k, 0 ≤ RCLike.re (A n k) ∧ RCLike.im (A n k) = 0
  /-- Every row of `A` sums to `1`. -/
  row_sum_one : ∀ n, ∑ i ∈ Finset.range (n + 1), A n i = 1

/-- Definitional unfolding of `IsProbabilityMatrix`. -/
theorem isProbabilityMatrix_def {𝕜 : Type*} [RCLike 𝕜] (A : ℕ → ℕ → 𝕜) :
    IsProbabilityMatrix A = (SequenceSpace.IsLowerTriangularMatrix A ∧
      (∀ n k, 0 ≤ RCLike.re (A n k) ∧ RCLike.im (A n k) = 0) ∧
      (∀ n, ∑ i ∈ Finset.range (n + 1), A n i = 1)) := by
  ext; exact ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Characterization of `IsProbabilityMatrix`. -/
@[simp, grind =]
theorem isProbabilityMatrix_iff {𝕜 : Type*} [RCLike 𝕜] (A : ℕ → ℕ → 𝕜) :
    IsProbabilityMatrix A ↔ SequenceSpace.IsLowerTriangularMatrix A ∧
      (∀ n k, 0 ≤ RCLike.re (A n k) ∧ RCLike.im (A n k) = 0) ∧
      (∀ n, ∑ i ∈ Finset.range (n + 1), A n i = 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Embedding a real lower-triangular stochastic matrix into `𝕜` produces a probability matrix. -/
theorem IsProbabilityMatrix.of_real {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    (hTri : SequenceSpace.IsLowerTriangularMatrix A) (hNonneg : ∀ n k, 0 ≤ A n k)
    (hSum : ∀ n, ∑ i ∈ Finset.range (n + 1), A n i = 1) :
    IsProbabilityMatrix (fun n k ↦ (A n k : 𝕜)) where
  lowerTriangular := (SequenceSpace.isLowerTriangularMatrix_def _).2 fun n k hnk ↦ by
    rw [(SequenceSpace.isLowerTriangularMatrix_def A).1 hTri n k hnk, RCLike.ofReal_zero]
  nonneg_real n k := by simp [hNonneg n k]
  row_sum_one n := by rw [← RCLike.ofReal_sum, hSum n, RCLike.ofReal_one]

/-- Every entry of a probability matrix equals the scalar coercion of its real part. -/
theorem IsProbabilityMatrix.eq_re {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → 𝕜}
    (hA : IsProbabilityMatrix A) (n k : ℕ) : A n k = (RCLike.re (A n k) : 𝕜) := by
  have him : RCLike.im (A n k) = 0 := (hA.nonneg_real n k).2
  conv_lhs => rw [← RCLike.re_add_im (A n k)]
  simp [him]

/-- The norm of each entry of a probability matrix equals its real part. -/
theorem IsProbabilityMatrix.norm_eq_re {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → 𝕜}
    (hA : IsProbabilityMatrix A) (n k : ℕ) : ‖A n k‖ = RCLike.re (A n k) := by
  conv_lhs => rw [hA.eq_re n k]
  rw [RCLike.norm_ofReal, abs_of_nonneg (hA.nonneg_real n k).1]

/-- The row `ℓ^1`-norms of a probability matrix all equal `1`. -/
theorem IsProbabilityMatrix.sum_norm_eq_one {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → 𝕜}
    (hA : IsProbabilityMatrix A) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), ‖A n i‖ = 1 := by
  simp_rw [hA.norm_eq_re]; rw [← map_sum RCLike.re, hA.row_sum_one n, RCLike.one_re]

/-- The identity matrix `idMatrix` is a probability matrix. -/
theorem isProbabilityMatrix_idMatrix {𝕜 : Type*} [RCLike 𝕜] :
    IsProbabilityMatrix (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) where
  lowerTriangular := (SequenceSpace.isLowerTriangularMatrix_def _).2 fun _ _ hnk ↦ by
    simp [hnk.ne]
  nonneg_real n k := by by_cases h : n = k <;> simp [h]
  row_sum_one n := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn.symm]
    · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim

/-- The triangular product of two probability matrices is again a probability matrix. -/
theorem IsProbabilityMatrix.triMatrixMul {𝕜 : Type*} [RCLike 𝕜] {C A : ℕ → ℕ → 𝕜}
    (hC : IsProbabilityMatrix C) (hA : IsProbabilityMatrix A) :
    IsProbabilityMatrix (SequenceSpace.triMatrixMul C A) where
  lowerTriangular := hA.lowerTriangular.triMatrixMul C
  nonneg_real n k := by
    have hfn : SequenceSpace.triMatrixMul C A n k =
        ((∑ j ∈ Finset.range (n + 1), RCLike.re (C n j) * RCLike.re (A j k) : ℝ) : 𝕜) := by
      rw [SequenceSpace.triMatrixMul_apply, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [hC.eq_re n j, hA.eq_re j k]
      rw [← RCLike.ofReal_mul]
    rw [hfn, RCLike.ofReal_re, RCLike.ofReal_im]
    exact ⟨Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hC.nonneg_real n j).1 (hA.nonneg_real j k).1, rfl⟩
  row_sum_one n := by
    simp_rw [SequenceSpace.triMatrixMul_apply]
    rw [Finset.sum_comm]
    have hrow : ∀ j ∈ Finset.range (n + 1),
        ∑ i ∈ Finset.range (n + 1), C n j * A j i = C n j := fun j hj ↦ by
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      rw [← Finset.mul_sum]
      have hsub : ∑ i ∈ Finset.range (n + 1), A j i = ∑ i ∈ Finset.range (j + 1), A j i := by
        refine (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hjn 1)) ?_).symm
        intro i _ hi
        exact (SequenceSpace.isLowerTriangularMatrix_def A).1 hA.lowerTriangular j i
          (by rw [Finset.mem_range] at hi; omega)
      rw [hsub, hA.row_sum_one j, mul_one]
    rw [Finset.sum_congr rfl hrow, hC.row_sum_one n]

end ProbabilityMatrix

section MatrixOpSeq

section Semiring

variable {𝕜 E : Type*} [CommSemiring 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

/-- The action `(A 𝒯)_n = ∑_{i = 0}^n A_{n, i} • T_i` of an infinite matrix `A` on a sequence of
continuous linear operators `T : ℕ → E →L[𝕜] E`. -/
def matrixOpSeq (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) (n : ℕ) : E →L[𝕜] E :=
  ∑ i ∈ Finset.range (n + 1), A n i • T i

/-- Definitional unfolding of `matrixOpSeq`. -/
theorem matrixOpSeq_def (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) (n : ℕ) :
    matrixOpSeq A T n = ∑ i ∈ Finset.range (n + 1), A n i • T i := rfl

/-- Pointwise evaluation of `(A 𝒯)_n`. -/
@[simp]
theorem matrixOpSeq_apply (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) (n : ℕ) (x : E) :
    matrixOpSeq A T n x = ∑ i ∈ Finset.range (n + 1), A n i • T i x := by simp [matrixOpSeq]

/-- The identity matrix acts trivially on any sequence of continuous linear operators. -/
@[simp]
theorem matrixOpSeq_idMatrix (T : ℕ → E →L[𝕜] E) :
    matrixOpSeq (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) T = T := by
  ext n x
  rw [matrixOpSeq_apply, Finset.sum_eq_single n]
  · simp
  · intro i _ hin; simp [hin.symm]
  · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim

/-- Associativity of matrix action on operator sequences: `(C (A 𝒯))_n = ((C A) 𝒯)_n` whenever
`A` is lower triangular. -/
theorem matrixOpSeq_triMatrixMul (C : ℕ → ℕ → 𝕜) {A : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsLowerTriangularMatrix A) (T : ℕ → E →L[𝕜] E) (n : ℕ) :
    matrixOpSeq C (matrixOpSeq A T) n = matrixOpSeq (SequenceSpace.triMatrixMul C A) T n := by
  ext x
  simp only [matrixOpSeq_apply, SequenceSpace.triMatrixMul_apply, Finset.smul_sum]
  simp_rw [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hjn 1)) fun i _ hi ↦ ?_
  have hji : j < i := by simp only [Finset.mem_range, not_lt] at hi; omega
  rw [(SequenceSpace.isLowerTriangularMatrix_def A).1 hA j i hji, zero_smul, smul_zero]

/-- Any continuous linear operator `T` commutes with `(A (T^k))_n`. -/
theorem matrixOpSeq_pow_comm (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) (n : ℕ) :
    T.comp (matrixOpSeq A (fun k ↦ T ^ k) n) = (matrixOpSeq A (fun k ↦ T ^ k) n).comp T := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, matrixOpSeq_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; change (T * T ^ i) x = (T ^ i * T) x; rw [← pow_succ', pow_succ]

/-- Pointwise form of `matrixOpSeq_pow_comm`. -/
theorem matrixOpSeq_pow_comm_apply (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) (n : ℕ) (x : E) :
    T (matrixOpSeq A (fun k ↦ T ^ k) n x) = matrixOpSeq A (fun k ↦ T ^ k) n (T x) :=
  DFunLike.congr_fun (matrixOpSeq_pow_comm A T n) x

end Semiring

section Ring

variable {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

/-- The operator `T - Id` commutes with `(A (T^k))_n`. -/
theorem matrixOpSeq_comm_sub_id (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) (n : ℕ) :
    (T - ContinuousLinearMap.id 𝕜 E).comp (matrixOpSeq A (fun k ↦ T ^ k) n) =
      (matrixOpSeq A (fun k ↦ T ^ k) n).comp (T - ContinuousLinearMap.id 𝕜 E) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub,
    matrixOpSeq_pow_comm_apply A T n x]

/-- Pointwise form of `matrixOpSeq_comm_sub_id`. -/
theorem matrixOpSeq_comm_sub_id_apply (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) (n : ℕ) (x : E) :
    (T - ContinuousLinearMap.id 𝕜 E) (matrixOpSeq A (fun k ↦ T ^ k) n x) =
      matrixOpSeq A (fun k ↦ T ^ k) n ((T - ContinuousLinearMap.id 𝕜 E) x) :=
  DFunLike.congr_fun (matrixOpSeq_comm_sub_id A T n) x

end Ring

end MatrixOpSeq

section AbsMatrixBoundedDefs

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A sequence of operators `T` is **absolutely $A$-bounded** if for every continuous seminorm `p`
on `E`, there is a continuous seminorm `q` on `E` with
`∑ i ∈ Finset.range (n + 1), p (A n i • T i x) ≤ q x` for all `n` and `x`. -/
def IsAbsMatrixBounded (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) : Prop :=
  ∀ p : Seminorm 𝕜 E, Continuous p → ∃ q : Seminorm 𝕜 E, Continuous q ∧
    ∀ n x, ∑ i ∈ Finset.range (n + 1), p (A n i • T i x) ≤ q x

/-- Definitional unfolding of `IsAbsMatrixBounded`. -/
theorem isAbsMatrixBounded_def (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) :
    IsAbsMatrixBounded A T = (∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ q : Seminorm 𝕜 E, Continuous q ∧
        ∀ n x, ∑ i ∈ Finset.range (n + 1), p (A n i • T i x) ≤ q x) := rfl

/-- Characterization of `IsAbsMatrixBounded`. -/
theorem isAbsMatrixBounded_iff (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) :
    IsAbsMatrixBounded A T ↔ ∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ q : Seminorm 𝕜 E, Continuous q ∧
        ∀ n x, ∑ i ∈ Finset.range (n + 1), p (A n i • T i x) ≤ q x := Iff.rfl

/-- Single-operator specialization of `IsAbsMatrixBounded` to `n ↦ T ^ n`. -/
def IsOpAbsMatrixBounded (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) : Prop :=
  IsAbsMatrixBounded A (fun n ↦ T ^ n)

/-- Definitional unfolding of `IsOpAbsMatrixBounded`. -/
theorem isOpAbsMatrixBounded_def (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) :
    IsOpAbsMatrixBounded A T = IsAbsMatrixBounded A (fun n ↦ T ^ n) := rfl

/-- Characterization of `IsOpAbsMatrixBounded`. -/
@[simp]
theorem isOpAbsMatrixBounded_iff (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) :
    IsOpAbsMatrixBounded A T ↔ IsAbsMatrixBounded A (fun n ↦ T ^ n) := Iff.rfl

end AbsMatrixBoundedDefs

section MatrixErgodicDefs

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

/-- A sequence of operators `T` is **$A$-bounded** if `{ (A 𝒯)_n : n ∈ ℕ }` is equicontinuous. -/
def IsMatrixBounded (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) : Prop :=
  ∀ p : Seminorm 𝕜 E, Continuous p →
    ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∀ n x, p (matrixOpSeq A T n x) ≤ q x

/-- Definitional unfolding of `IsMatrixBounded`. -/
theorem isMatrixBounded_def (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) :
    IsMatrixBounded A T = (∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∀ n x, p (matrixOpSeq A T n x) ≤ q x) := rfl

/-- Characterization of `IsMatrixBounded`. -/
theorem isMatrixBounded_iff (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) :
    IsMatrixBounded A T ↔ ∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∀ n x, p (matrixOpSeq A T n x) ≤ q x := Iff.rfl

/-- Every absolutely `A`-bounded sequence of operators is `A`-bounded. -/
theorem IsAbsMatrixBounded.isMatrixBounded {A : ℕ → ℕ → 𝕜} {T : ℕ → E →L[𝕜] E}
    (hT : IsAbsMatrixBounded A T) : IsMatrixBounded A T := by
  intro p hp
  obtain ⟨q, hq, hbound⟩ := hT p hp
  refine ⟨q, hq, fun n x ↦ ?_⟩
  rw [matrixOpSeq_apply]
  exact (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans
    (hbound n x)

/-- A sequence of operators `T` is **$A$-ergodic** if `(A 𝒯)_n` converges pointwise on `E` to
some continuous linear operator `P : E →L[𝕜] E`. -/
def IsMatrixErgodic (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) : Prop :=
  ∃ P : E →L[𝕜] E, ∀ x : E, Tendsto (fun n ↦ matrixOpSeq A T n x) atTop (𝓝 (P x))

/-- Definitional unfolding of `IsMatrixErgodic`. -/
theorem isMatrixErgodic_def (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) :
    IsMatrixErgodic A T =
      (∃ P : E →L[𝕜] E, ∀ x : E, Tendsto (fun n ↦ matrixOpSeq A T n x) atTop (𝓝 (P x))) := rfl

/-- Characterization of `IsMatrixErgodic`. -/
theorem isMatrixErgodic_iff (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) :
    IsMatrixErgodic A T ↔
      ∃ P : E →L[𝕜] E, ∀ x : E, Tendsto (fun n ↦ matrixOpSeq A T n x) atTop (𝓝 (P x)) := Iff.rfl

/-- A sequence of operators `T` is **uniformly $A$-ergodic** if `(A 𝒯)_n` converges to some
continuous linear operator `P : E →L[𝕜] E` uniformly on bounded subsets of `E`. -/
def IsUniformlyMatrixErgodic (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) : Prop :=
  ∃ P : E →L[𝕜] E, Tendsto (matrixOpSeq A T) atTop (𝓝 P)

/-- Definitional unfolding of `IsUniformlyMatrixErgodic`. -/
theorem isUniformlyMatrixErgodic_def (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) :
    IsUniformlyMatrixErgodic A T =
      (∃ P : E →L[𝕜] E, Tendsto (matrixOpSeq A T) atTop (𝓝 P)) := rfl

/-- Characterization of `IsUniformlyMatrixErgodic`. -/
theorem isUniformlyMatrixErgodic_iff (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) :
    IsUniformlyMatrixErgodic A T ↔
      ∃ P : E →L[𝕜] E, Tendsto (matrixOpSeq A T) atTop (𝓝 P) := Iff.rfl

/-- A sequence of operators `T` is **$A$-null** if `(A 𝒯)_n x → 0` for every `x ∈ E`. -/
def IsMatrixNull (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) : Prop :=
  ∀ x : E, Tendsto (fun n ↦ matrixOpSeq A T n x) atTop (𝓝 0)

/-- Definitional unfolding of `IsMatrixNull`. -/
theorem isMatrixNull_def (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) :
    IsMatrixNull A T = (∀ x : E, Tendsto (fun n ↦ matrixOpSeq A T n x) atTop (𝓝 0)) := rfl

/-- Characterization of `IsMatrixNull`. -/
theorem isMatrixNull_iff (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) :
    IsMatrixNull A T ↔ ∀ x : E, Tendsto (fun n ↦ matrixOpSeq A T n x) atTop (𝓝 0) := Iff.rfl

/-- Every `A`-null sequence of operators is `A`-ergodic (with limit `0`). -/
theorem IsMatrixNull.isMatrixErgodic {A : ℕ → ℕ → 𝕜} {T : ℕ → E →L[𝕜] E}
    (hT : IsMatrixNull A T) : IsMatrixErgodic A T := ⟨0, fun x ↦ by simpa using hT x⟩

/-- Every uniformly `A`-ergodic sequence of operators is `A`-ergodic. -/
theorem IsUniformlyMatrixErgodic.isMatrixErgodic [ContinuousSMul 𝕜 E]
    {A : ℕ → ℕ → 𝕜} {T : ℕ → E →L[𝕜] E} (hT : IsUniformlyMatrixErgodic A T) :
    IsMatrixErgodic A T :=
  let ⟨P, hP⟩ := hT; ⟨P, fun x ↦ ((continuous_eval_const x).tendsto P).comp hP⟩

/-- Single-operator specialization of `IsMatrixBounded` to `n ↦ T ^ n`. -/
def IsOpMatrixBounded (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) : Prop := IsMatrixBounded A (fun n ↦ T ^ n)

/-- Definitional unfolding of `IsOpMatrixBounded`. -/
theorem isOpMatrixBounded_def (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) :
    IsOpMatrixBounded A T = IsMatrixBounded A (fun n ↦ T ^ n) := rfl

/-- Characterization of `IsOpMatrixBounded`. -/
@[simp] theorem isOpMatrixBounded_iff (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) :
    IsOpMatrixBounded A T ↔ IsMatrixBounded A (fun n ↦ T ^ n) := Iff.rfl

/-- Single-operator specialization of `IsMatrixErgodic` to `n ↦ T ^ n`. -/
def IsOpMatrixErgodic (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) : Prop := IsMatrixErgodic A (fun n ↦ T ^ n)

/-- Definitional unfolding of `IsOpMatrixErgodic`. -/
theorem isOpMatrixErgodic_def (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) :
    IsOpMatrixErgodic A T = IsMatrixErgodic A (fun n ↦ T ^ n) := rfl

/-- Characterization of `IsOpMatrixErgodic`. -/
@[simp] theorem isOpMatrixErgodic_iff (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) :
    IsOpMatrixErgodic A T ↔ IsMatrixErgodic A (fun n ↦ T ^ n) := Iff.rfl

/-- Single-operator specialization of `IsUniformlyMatrixErgodic` to `n ↦ T ^ n`. -/
def IsOpUniformlyMatrixErgodic (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) : Prop :=
  IsUniformlyMatrixErgodic A (fun n ↦ T ^ n)

/-- Definitional unfolding of `IsOpUniformlyMatrixErgodic`. -/
theorem isOpUniformlyMatrixErgodic_def (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) :
    IsOpUniformlyMatrixErgodic A T = IsUniformlyMatrixErgodic A (fun n ↦ T ^ n) := rfl

/-- Characterization of `IsOpUniformlyMatrixErgodic`. -/
@[simp] theorem isOpUniformlyMatrixErgodic_iff (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) :
    IsOpUniformlyMatrixErgodic A T ↔ IsUniformlyMatrixErgodic A (fun n ↦ T ^ n) := Iff.rfl

/-- Single-operator specialization of `IsMatrixNull` to `n ↦ T ^ n`. -/
def IsOpMatrixNull (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) : Prop := IsMatrixNull A (fun n ↦ T ^ n)

/-- Definitional unfolding of `IsOpMatrixNull`. -/
theorem isOpMatrixNull_def (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) :
    IsOpMatrixNull A T = IsMatrixNull A (fun n ↦ T ^ n) := rfl

/-- Characterization of `IsOpMatrixNull`. -/
@[simp] theorem isOpMatrixNull_iff (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) :
    IsOpMatrixNull A T ↔ IsMatrixNull A (fun n ↦ T ^ n) := Iff.rfl

end MatrixErgodicDefs

section MatrixBoundedEquivalences

/-- On a polynormable locally convex space, `A`-boundedness of `T` is equivalent to
equicontinuity of the family `(A 𝒯)_n`. -/
theorem isMatrixBounded_iff_equicontinuous {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul 𝕜 E] [PolynormableSpace 𝕜 E]
    (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) :
    IsMatrixBounded A T ↔ Equicontinuous (fun n (x : E) ↦ matrixOpSeq A T n x) := by
  have hws : WithSeminorms (fun p : {p : Seminorm 𝕜 E // Continuous p} ↦ p.1) :=
    PolynormableSpace.withSeminorms 𝕜 E
  have htfae := (hws.equicontinuous_tfae (fun n ↦ (matrixOpSeq A T n).toLinearMap)).out 4 2
  rw [isMatrixBounded_iff]
  exact ⟨fun h ↦ htfae.1 fun p ↦ h p.1 p.2, fun h p hp ↦ htfae.2 h ⟨p, hp⟩⟩

/-- On a normed space, `A`-boundedness of `T` is equivalent to uniform boundedness of the
operator norms `‖(A 𝒯)_n‖`. -/
theorem isMatrixBounded_iff_bddAbove_norm {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : ℕ → ℕ → 𝕜) (T : ℕ → E →L[𝕜] E) :
    IsMatrixBounded A T ↔ BddAbove (Set.range fun n ↦ ‖matrixOpSeq A T n‖) := by
  constructor
  · intro hT
    obtain ⟨q, hq, hbound⟩ := hT (normSeminorm 𝕜 E) continuous_norm
    obtain ⟨C, hCpos, hC⟩ := Seminorm.bound_of_continuous_normedSpace q hq
    exact ⟨C, Set.forall_mem_range.2 fun n ↦
      ContinuousLinearMap.opNorm_le_bound _ hCpos.le fun x ↦ (hbound n x).trans (hC x)⟩
  · rintro ⟨C, hC⟩ p hp
    obtain ⟨K, hKpos, hK⟩ := Seminorm.bound_of_continuous_normedSpace p hp
    let c : NNReal := ⟨K * max C 0, by positivity⟩
    refine ⟨c • normSeminorm 𝕜 E, continuous_norm.const_smul (c : ℝ), fun n x ↦ ?_⟩
    calc p (matrixOpSeq A T n x)
        ≤ K * ‖matrixOpSeq A T n x‖ := hK _
      _ ≤ K * (‖matrixOpSeq A T n‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((matrixOpSeq A T n).le_opNorm x) hKpos.le
      _ ≤ K * (max C 0 * ‖x‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((hC ⟨n, rfl⟩).trans (le_max_left C 0)) (norm_nonneg x))
          hKpos.le
      _ = (c • normSeminorm 𝕜 E) x := (mul_assoc K (max C 0) ‖x‖).symm

/-- On a barrelled locally convex space, every `A`-ergodic sequence of operators is `A`-bounded.
-/
theorem IsMatrixErgodic.isMatrixBounded {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [PolynormableSpace 𝕜 E] [BarrelledSpace 𝕜 E]
    {A : ℕ → ℕ → 𝕜} {T : ℕ → E →L[𝕜] E} (hT : IsMatrixErgodic A T) :
    IsMatrixBounded A T := by
  obtain ⟨P, hP⟩ := hT
  let uE : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have huE : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact (isMatrixBounded_iff_equicontinuous A T).2
    (PolynormableSpace.banach_steinhaus (𝓕 := matrixOpSeq A T)
      fun x ↦ (hP x).isVonNBounded_range 𝕜).equicontinuous

end MatrixBoundedEquivalences

section ClassicalRemarks

/-- For the identity matrix, `A`-boundedness of `T^n` is power boundedness of `T`. -/
theorem isOpMatrixBounded_idMatrix_iff {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (T : E →L[𝕜] E) :
    IsOpMatrixBounded (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) T ↔
      BddAbove (Set.range fun n ↦ ‖T ^ n‖) := by
  rw [isOpMatrixBounded_iff, isMatrixBounded_iff_bddAbove_norm, matrixOpSeq_idMatrix]

/-- For the identity matrix, `A`-ergodicity of `T` is pointwise convergence of `T^n`. -/
theorem isOpMatrixErgodic_idMatrix_iff {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E] (T : E →L[𝕜] E) :
    IsOpMatrixErgodic (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) T ↔
      ∃ P : E →L[𝕜] E, ∀ x : E, Tendsto (fun n ↦ (T ^ n) x) atTop (𝓝 (P x)) := by
  rw [isOpMatrixErgodic_iff, isMatrixErgodic_iff, matrixOpSeq_idMatrix]

/-- For the identity matrix, uniform `A`-ergodicity of `T` is convergence of `T^n` uniformly on
bounded sets. -/
theorem isOpUniformlyMatrixErgodic_idMatrix_iff {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E] (T : E →L[𝕜] E) :
    IsOpUniformlyMatrixErgodic (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) T ↔
      ∃ P : E →L[𝕜] E, Tendsto (fun n ↦ T ^ n) atTop (𝓝 P) := by
  rw [isOpUniformlyMatrixErgodic_iff, isUniformlyMatrixErgodic_iff, matrixOpSeq_idMatrix]

/-- The Cesàro summation matrix `M_{n, k} = (n + 1)⁻¹` for `k ≤ n` and `0` otherwise. -/
noncomputable def cesaroMatrix {𝕜 : Type*} [DivisionRing 𝕜] (n k : ℕ) : 𝕜 :=
  if k ≤ n then ((n : 𝕜) + 1)⁻¹ else 0

/-- Definitional unfolding of `cesaroMatrix`. -/
theorem cesaroMatrix_def {𝕜 : Type*} [DivisionRing 𝕜] (n k : ℕ) :
    (cesaroMatrix n k : 𝕜) = if k ≤ n then ((n : 𝕜) + 1)⁻¹ else 0 := rfl

/-- Evaluation of `cesaroMatrix`. -/
@[simp] theorem cesaroMatrix_apply {𝕜 : Type*} [DivisionRing 𝕜] (n k : ℕ) :
    (cesaroMatrix n k : 𝕜) = if k ≤ n then ((n : 𝕜) + 1)⁻¹ else 0 := rfl

/-- The Cesàro matrix is a probability matrix. -/
theorem isProbabilityMatrix_cesaroMatrix {𝕜 : Type*} [RCLike 𝕜] :
    IsProbabilityMatrix (cesaroMatrix : ℕ → ℕ → 𝕜) where
  lowerTriangular := (SequenceSpace.isLowerTriangularMatrix_def _).2 fun n k hnk ↦ by
    simp [not_le.2 hnk]
  nonneg_real n k := by
    by_cases hkn : k ≤ n
    · have hinv : (((n : 𝕜) + 1)⁻¹) = ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) := by simp
      rw [cesaroMatrix_apply, ite_eq_left hkn, hinv, RCLike.ofReal_re, RCLike.ofReal_im]
      exact ⟨by positivity, rfl⟩
    · simp [hkn]
  row_sum_one n := by
    have hcongr : ∑ i ∈ Finset.range (n + 1), (cesaroMatrix n i : 𝕜) =
        ∑ _i ∈ Finset.range (n + 1), ((n : 𝕜) + 1)⁻¹ :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Nat.le_of_lt_succ (Finset.mem_range.1 hi)]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ (Nat.cast_add_one_ne_zero n)

/-- Applying the Cesàro matrix to `T` yields the Cesàro means `(n + 1)⁻¹ • ∑_{i=0}^n T_i x`. -/
theorem matrixOpSeq_cesaroMatrix_apply {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E] (T : ℕ → E →L[𝕜] E) (n : ℕ) (x : E) :
    matrixOpSeq (cesaroMatrix : ℕ → ℕ → 𝕜) T n x =
      ((n : 𝕜) + 1)⁻¹ • ∑ i ∈ Finset.range (n + 1), T i x := by
  rw [matrixOpSeq_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [cesaroMatrix_apply, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.1 hi))]

end ClassicalRemarks

/-! ### Section 3: Pairs of matrices -/

section PairConditions

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isLowerTriangularMatrix_tsum_norm {C : ℕ → ℕ → 𝕜}
    (hC : SequenceSpace.IsLowerTriangularMatrix C) :
    (∀ n, Summable fun k ↦ ‖C n k‖) ∧
      ∀ n, ∑' k, ‖C n k‖ = ∑ k ∈ Finset.range (n + 1), ‖C n k‖ := by
  have hzero (n k : ℕ) (hk : k ∉ Finset.range (n + 1)) : ‖C n k‖ = 0 := by
    rw [(SequenceSpace.isLowerTriangularMatrix_def C).1 hC n k
      (by rw [Finset.mem_range] at hk; omega), norm_zero]
  exact ⟨fun n ↦ summable_of_ne_finset_zero (s := Finset.range (n + 1)) (hzero n),
    fun n ↦ tsum_eq_sum (hzero n)⟩

/-- Uniform `ℓ^1`-boundedness of the rows of a matrix `C`. -/
def HasRowSumBounded (C : ℕ → ℕ → 𝕜) : Prop := SequenceSpace.HasBoundedRowL1 C

/-- Definitional unfolding of `HasRowSumBounded`. -/
theorem hasRowSumBounded_def (C : ℕ → ℕ → 𝕜) :
    HasRowSumBounded C = SequenceSpace.HasBoundedRowL1 C := rfl

/-- Characterization of `HasRowSumBounded`. -/
theorem hasRowSumBounded_iff (C : ℕ → ℕ → 𝕜) : HasRowSumBounded C ↔
    (∀ n, Summable fun k ↦ ‖C n k‖) ∧ ∃ M : ℝ, ∀ n, ∑' k, ‖C n k‖ ≤ M :=
  SequenceSpace.hasBoundedRowL1_def C

/-- For a lower triangular matrix, `HasRowSumBounded` reduces to finite row `ℓ^1`-sums. -/
theorem hasRowSumBounded_iff_of_isLowerTriangular {C : ℕ → ℕ → 𝕜}
    (hC : SequenceSpace.IsLowerTriangularMatrix C) :
    HasRowSumBounded C ↔ ∃ M : ℝ, ∀ n, ∑ k ∈ Finset.range (n + 1), ‖C n k‖ ≤ M := by
  rw [hasRowSumBounded_iff]
  obtain ⟨hsum, htsum⟩ := isLowerTriangularMatrix_tsum_norm hC
  simp_rw [htsum]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hsum, h⟩⟩

/-- Every column of `C` converges to `0`. -/
def HasColTendstoZero (C : ℕ → ℕ → 𝕜) : Prop :=
  ∀ k : ℕ, Tendsto (fun n ↦ C n k) atTop (𝓝 0)

/-- Definitional unfolding of `HasColTendstoZero`. -/
theorem hasColTendstoZero_def (C : ℕ → ℕ → 𝕜) :
    HasColTendstoZero C = (∀ k : ℕ, Tendsto (fun n ↦ C n k) atTop (𝓝 0)) := rfl

/-- Characterization of `HasColTendstoZero`. -/
theorem hasColTendstoZero_iff (C : ℕ → ℕ → 𝕜) :
    HasColTendstoZero C ↔ ∀ k : ℕ, Tendsto (fun n ↦ C n k) atTop (𝓝 0) := Iff.rfl

/-- Every row of `C` is absolutely summable and the row `ℓ^1`-norms converge to `0`. -/
def HasRowSumTendstoZero (C : ℕ → ℕ → 𝕜) : Prop :=
  (∀ n, Summable fun k ↦ ‖C n k‖) ∧ Tendsto (fun n ↦ ∑' k, ‖C n k‖) atTop (𝓝 0)

/-- Definitional unfolding of `HasRowSumTendstoZero`. -/
theorem hasRowSumTendstoZero_def (C : ℕ → ℕ → 𝕜) : HasRowSumTendstoZero C =
    ((∀ n, Summable fun k ↦ ‖C n k‖) ∧ Tendsto (fun n ↦ ∑' k, ‖C n k‖) atTop (𝓝 0)) := rfl

/-- Characterization of `HasRowSumTendstoZero`. -/
theorem hasRowSumTendstoZero_iff (C : ℕ → ℕ → 𝕜) : HasRowSumTendstoZero C ↔
    (∀ n, Summable fun k ↦ ‖C n k‖) ∧ Tendsto (fun n ↦ ∑' k, ‖C n k‖) atTop (𝓝 0) := Iff.rfl

/-- For a lower triangular matrix, `HasRowSumTendstoZero` reduces to finite row `ℓ^1`-sums. -/
theorem hasRowSumTendstoZero_iff_of_isLowerTriangular {C : ℕ → ℕ → 𝕜}
    (hC : SequenceSpace.IsLowerTriangularMatrix C) :
    HasRowSumTendstoZero C ↔
      Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ‖C n k‖) atTop (𝓝 0) := by
  rw [hasRowSumTendstoZero_iff]
  obtain ⟨hsum, htsum⟩ := isLowerTriangularMatrix_tsum_norm hC
  simp_rw [htsum]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hsum, h⟩⟩

/-- If row `ℓ^1`-norms tend to `0`, they are uniformly bounded. -/
theorem HasRowSumTendstoZero.hasRowSumBounded {C : ℕ → ℕ → 𝕜}
    (hC : HasRowSumTendstoZero C) : HasRowSumBounded C := by
  obtain ⟨hsum, htend⟩ := (hasRowSumTendstoZero_iff C).1 hC
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ htend)
  exact (hasRowSumBounded_iff C).2 ⟨hsum, M, fun n ↦ (Real.le_norm_self _).trans (hM _ ⟨n, rfl⟩)⟩

/-- If row `ℓ^1`-norms tend to `0`, every column tends to `0`. -/
theorem HasRowSumTendstoZero.hasColTendstoZero {C : ℕ → ℕ → 𝕜}
    (hC : HasRowSumTendstoZero C) : HasColTendstoZero C := by
  obtain ⟨hsum, htend⟩ := (hasRowSumTendstoZero_iff C).1 hC
  exact fun k ↦ squeeze_zero_norm (fun n ↦ (hsum n).le_tsum k fun _ _ ↦ norm_nonneg _) htend

/-- Pair property `(*C)`: there is a lower triangular `C` with `C A = B` and bounded rows. -/
def PairPropC (A B : ℕ → ℕ → 𝕜) : Prop :=
  ∃ C : ℕ → ℕ → 𝕜, SequenceSpace.IsLowerTriangularMatrix C ∧
    SequenceSpace.triMatrixMul C A = B ∧ HasRowSumBounded C

/-- Definitional unfolding of `PairPropC`. -/
theorem pairPropC_def (A B : ℕ → ℕ → 𝕜) : PairPropC A B = (∃ C : ℕ → ℕ → 𝕜,
    SequenceSpace.IsLowerTriangularMatrix C ∧
      SequenceSpace.triMatrixMul C A = B ∧ HasRowSumBounded C) := rfl

/-- Characterization of `PairPropC`. -/
theorem pairPropC_iff (A B : ℕ → ℕ → 𝕜) : PairPropC A B ↔ ∃ C : ℕ → ℕ → 𝕜,
    SequenceSpace.IsLowerTriangularMatrix C ∧
      SequenceSpace.triMatrixMul C A = B ∧ HasRowSumBounded C := Iff.rfl

/-- Pair property `(*2C)`: `(*C)` together with columns of `C` converging to `0`. -/
def PairProp2C (A B : ℕ → ℕ → 𝕜) : Prop :=
  ∃ C : ℕ → ℕ → 𝕜, SequenceSpace.IsLowerTriangularMatrix C ∧
    SequenceSpace.triMatrixMul C A = B ∧ HasRowSumBounded C ∧ HasColTendstoZero C

/-- Definitional unfolding of `PairProp2C`. -/
theorem pairProp2C_def (A B : ℕ → ℕ → 𝕜) : PairProp2C A B = (∃ C : ℕ → ℕ → 𝕜,
    SequenceSpace.IsLowerTriangularMatrix C ∧ SequenceSpace.triMatrixMul C A = B ∧
      HasRowSumBounded C ∧ HasColTendstoZero C) := rfl

/-- Characterization of `PairProp2C`. -/
theorem pairProp2C_iff (A B : ℕ → ℕ → 𝕜) : PairProp2C A B ↔ ∃ C : ℕ → ℕ → 𝕜,
    SequenceSpace.IsLowerTriangularMatrix C ∧ SequenceSpace.triMatrixMul C A = B ∧
      HasRowSumBounded C ∧ HasColTendstoZero C := Iff.rfl

/-- Pair property `(*3C)`: there is a lower triangular `C` with `C A = B` and row `ℓ^1`-norms
tending to `0`. -/
def PairProp3C (A B : ℕ → ℕ → 𝕜) : Prop :=
  ∃ C : ℕ → ℕ → 𝕜, SequenceSpace.IsLowerTriangularMatrix C ∧
    SequenceSpace.triMatrixMul C A = B ∧ HasRowSumTendstoZero C

/-- Definitional unfolding of `PairProp3C`. -/
theorem pairProp3C_def (A B : ℕ → ℕ → 𝕜) : PairProp3C A B = (∃ C : ℕ → ℕ → 𝕜,
    SequenceSpace.IsLowerTriangularMatrix C ∧
      SequenceSpace.triMatrixMul C A = B ∧ HasRowSumTendstoZero C) := rfl

/-- Characterization of `PairProp3C`. -/
theorem pairProp3C_iff (A B : ℕ → ℕ → 𝕜) : PairProp3C A B ↔ ∃ C : ℕ → ℕ → 𝕜,
    SequenceSpace.IsLowerTriangularMatrix C ∧
      SequenceSpace.triMatrixMul C A = B ∧ HasRowSumTendstoZero C := Iff.rfl

/-- Property `(*2C)` implies property `(*C)`. -/
theorem PairProp2C.toPairPropC {A B : ℕ → ℕ → 𝕜} (h : PairProp2C A B) : PairPropC A B :=
  let ⟨C, hC, hCA, hbdd, _⟩ := h; ⟨C, hC, hCA, hbdd⟩

/-- Property `(*3C)` implies property `(*2C)`. -/
theorem PairProp3C.toPairProp2C {A B : ℕ → ℕ → 𝕜} (h : PairProp3C A B) : PairProp2C A B :=
  let ⟨C, hC, hCA, h0⟩ := h; ⟨C, hC, hCA, h0.hasRowSumBounded, h0.hasColTendstoZero⟩

private lemma exists_triMatrixMul_iff_of_isTriangleMatrix {A B : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsTriangleMatrix A) (hB : SequenceSpace.IsLowerTriangularMatrix B)
    (P : (ℕ → ℕ → 𝕜) → Prop) :
    (∃ C : ℕ → ℕ → 𝕜, SequenceSpace.IsLowerTriangularMatrix C ∧
        SequenceSpace.triMatrixMul C A = B ∧ P C) ↔
      P (SequenceSpace.triMatrixMul B (SequenceSpace.triMatrixInv A)) := by
  have hAtri := ((SequenceSpace.isTriangleMatrix_def A).1 hA).1
  have hInvTri := ((SequenceSpace.isTriangleMatrix_def _).1 hA.triMatrixInv_isTriangleMatrix).1
  constructor
  · rintro ⟨C, hC, rfl, hPC⟩
    rwa [SequenceSpace.triMatrixMul_assoc hAtri, hA.triMatrixMul_triMatrixInv_right,
      hC.triMatrixMul_id_right]
  · intro hP
    refine ⟨SequenceSpace.triMatrixMul B (SequenceSpace.triMatrixInv A),
      hInvTri.triMatrixMul B, ?_, hP⟩
    rw [SequenceSpace.triMatrixMul_assoc hInvTri, hA.triMatrixMul_triMatrixInv_left,
      hB.triMatrixMul_id_right]

/-- Invertible-`A` characterization of `(*C)`. -/
theorem pairPropC_iff_triMatrixMul_triMatrixInv {A B : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsTriangleMatrix A) (hB : SequenceSpace.IsLowerTriangularMatrix B) :
    PairPropC A B ↔
      HasRowSumBounded (SequenceSpace.triMatrixMul B (SequenceSpace.triMatrixInv A)) :=
  exists_triMatrixMul_iff_of_isTriangleMatrix hA hB HasRowSumBounded

/-- Invertible-`A` characterization of `(*2C)`. -/
theorem pairProp2C_iff_triMatrixMul_triMatrixInv {A B : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsTriangleMatrix A) (hB : SequenceSpace.IsLowerTriangularMatrix B) :
    PairProp2C A B ↔
      HasRowSumBounded (SequenceSpace.triMatrixMul B (SequenceSpace.triMatrixInv A)) ∧
        HasColTendstoZero (SequenceSpace.triMatrixMul B (SequenceSpace.triMatrixInv A)) :=
  exists_triMatrixMul_iff_of_isTriangleMatrix hA hB
    fun C ↦ HasRowSumBounded C ∧ HasColTendstoZero C

/-- Invertible-`A` characterization of `(*3C)`. -/
theorem pairProp3C_iff_triMatrixMul_triMatrixInv {A B : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsTriangleMatrix A) (hB : SequenceSpace.IsLowerTriangularMatrix B) :
    PairProp3C A B ↔
      HasRowSumTendstoZero (SequenceSpace.triMatrixMul B (SequenceSpace.triMatrixInv A)) :=
  exists_triMatrixMul_iff_of_isTriangleMatrix hA hB HasRowSumTendstoZero

end PairConditions

private lemma tendsto_zero_sum_mul_of_col_zero {𝕜 : Type*} [RCLike 𝕜] {C : ℕ → ℕ → 𝕜}
    (hsum : ∀ n, Summable fun j ↦ ‖C n j‖) {K : ℝ} (hK : ∀ n, ∑' j, ‖C n j‖ ≤ K)
    (hCol : HasColTendstoZero C) {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j)
    (hatend : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 1), ‖C n j‖ * a j) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K₁ : ℝ := max K 0 + 1
  have hK₁ : 0 < K₁ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hatend (ε / (2 * K₁)) (by positivity)
  have hpref : Tendsto (fun n ↦ ∑ j ∈ Finset.range N, ‖C n j‖ * a j) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _j ∈ Finset.range N, (0 : ℝ) by simp]
    exact tendsto_finsetSum _ fun j _ ↦ by simpa using (hCol j).norm.mul_const (a j)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hpref (ε / 2) (half_pos hε)
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N M).trans hn
  have hadd : N + (n + 1 - N) = n + 1 := by omega
  have hsplit : ∑ j ∈ Finset.range (n + 1), ‖C n j‖ * a j =
      (∑ j ∈ Finset.range N, ‖C n j‖ * a j) +
        ∑ k ∈ Finset.range (n + 1 - N), ‖C n (N + k)‖ * a (N + k) := by
    conv_lhs => rw [← hadd, Finset.sum_range_add]
  have h1 : ∑ j ∈ Finset.range N, ‖C n j‖ * a j < ε / 2 := by
    have h := hM n ((le_max_right N M).trans hn)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (ha0 _))] at h
  have htail : ∑ k ∈ Finset.range (n + 1 - N), ‖C n (N + k)‖ ≤ K₁ := by
    have hle : (∑ j ∈ Finset.range N, ‖C n j‖) +
        ∑ k ∈ Finset.range (n + 1 - N), ‖C n (N + k)‖ = ∑ j ∈ Finset.range (n + 1), ‖C n j‖ := by
      conv_rhs => rw [← hadd, Finset.sum_range_add]
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range N, ‖C n j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith [hK n, le_max_left K 0, (hsum n).sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦
      norm_nonneg _]
  have h2 : ∑ k ∈ Finset.range (n + 1 - N), ‖C n (N + k)‖ * a (N + k) ≤ ε / 2 := by
    calc ∑ k ∈ Finset.range (n + 1 - N), ‖C n (N + k)‖ * a (N + k)
        ≤ ∑ k ∈ Finset.range (n + 1 - N), ‖C n (N + k)‖ * (ε / (2 * K₁)) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by
              have hk := hN (N + k) (Nat.le_add_right N k)
              simpa [Real.dist_eq, abs_of_nonneg (ha0 _)] using hk.le) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range (n + 1 - N), ‖C n (N + k)‖) * (ε / (2 * K₁)) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ K₁ * (ε / (2 * K₁)) := mul_le_mul_of_nonneg_right htail (by positivity)
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (ha0 _))]
  linarith

section SchubertTransference

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

private lemma seminorm_matrixOpSeq_triMatrixMul_le (C : ℕ → ℕ → 𝕜) {A : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsLowerTriangularMatrix A) (T : ℕ → E →L[𝕜] E)
    (p : Seminorm 𝕜 E) (n : ℕ) (x : E) :
    p (matrixOpSeq (SequenceSpace.triMatrixMul C A) T n x) ≤
      ∑ j ∈ Finset.range (n + 1), ‖C n j‖ * p (matrixOpSeq A T j x) := by
  rw [← matrixOpSeq_triMatrixMul C hA T n, matrixOpSeq_apply]
  exact (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans
    (Finset.sum_le_sum fun j _ ↦ by rw [map_smul_eq_mul])

/-- Transference of `A`-boundedness to `B`-boundedness under `(*C)`. -/
theorem schubert_bounded {A B : ℕ → ℕ → 𝕜} (hA : SequenceSpace.IsLowerTriangularMatrix A)
    (hAB : PairPropC A B) {T : ℕ → E →L[𝕜] E} (hT : IsMatrixBounded A T) :
    IsMatrixBounded B T := by
  obtain ⟨C, _, rfl, hRow⟩ := hAB
  obtain ⟨hsum, K, hK⟩ := (hasRowSumBounded_iff C).1 hRow
  intro p hp
  obtain ⟨q, hq, hbound⟩ := hT p hp
  let c : NNReal := ⟨max K 0, le_max_right K 0⟩
  refine ⟨c • q, hq.const_smul (c : ℝ), fun n x ↦ ?_⟩
  calc p (matrixOpSeq (SequenceSpace.triMatrixMul C A) T n x)
      ≤ ∑ j ∈ Finset.range (n + 1), ‖C n j‖ * p (matrixOpSeq A T j x) :=
          seminorm_matrixOpSeq_triMatrixMul_le C hA T p n x
    _ ≤ ∑ j ∈ Finset.range (n + 1), ‖C n j‖ * q x :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbound j x) (norm_nonneg _)
    _ = (∑ j ∈ Finset.range (n + 1), ‖C n j‖) * q x := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑' j, ‖C n j‖) * q x := mul_le_mul_of_nonneg_right
          ((hsum n).sum_le_tsum _ fun _ _ ↦ norm_nonneg _) (apply_nonneg q x)
    _ ≤ (c • q) x := mul_le_mul_of_nonneg_right ((hK n).trans (le_max_left K 0)) (apply_nonneg q x)

omit [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E] in
private lemma tendsto_zero_of_seminorm_bound [PolynormableSpace 𝕜 E]
    (u : ℕ → E) (hu : ∀ p : Seminorm 𝕜 E, Continuous p → ∀ ε > 0, ∃ N, ∀ n ≥ N, p (u n) < ε) :
    Tendsto u atTop (𝓝 0) := by
  rw [(PolynormableSpace.withSeminorms 𝕜 E).tendsto_nhds_atTop]
  rintro ⟨p, hp⟩ ε hε
  simpa only [sub_zero] using hu p hp ε hε

/-- Transference of `A`-nullness to `B`-nullness under `(*2C)` on a polynormable space. -/
theorem schubert_null_of_null [PolynormableSpace 𝕜 E]
    {A B : ℕ → ℕ → 𝕜} (hA : SequenceSpace.IsLowerTriangularMatrix A)
    (hAB : PairProp2C A B) {T : ℕ → E →L[𝕜] E} (hT : IsMatrixNull A T) :
    IsMatrixNull B T := by
  obtain ⟨C, _, rfl, hRow, hCol⟩ := hAB
  obtain ⟨hsum, K, hK⟩ := (hasRowSumBounded_iff C).1 hRow
  intro x
  refine tendsto_zero_of_seminorm_bound (𝕜 := 𝕜) _ fun p hp ε hε ↦ ?_
  have hp0 : Tendsto (fun j ↦ p (matrixOpSeq A T j x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (hp.tendsto 0).comp (hT x)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    (tendsto_zero_sum_mul_of_col_zero hsum hK hCol (fun j ↦ apply_nonneg p _) hp0) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h := hN n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg p _))] at h
  exact (seminorm_matrixOpSeq_triMatrixMul_le C hA T p n x).trans_lt h

/-- Transference of `A`-boundedness to `B`-nullness under `(*3C)` on a polynormable space. -/
theorem schubert_null_of_bounded [PolynormableSpace 𝕜 E]
    {A B : ℕ → ℕ → 𝕜} (hA : SequenceSpace.IsLowerTriangularMatrix A)
    (hAB : PairProp3C A B) {T : ℕ → E →L[𝕜] E} (hT : IsMatrixBounded A T) :
    IsMatrixNull B T := by
  obtain ⟨C, _, rfl, hsum, htend⟩ := hAB
  intro x
  refine tendsto_zero_of_seminorm_bound (𝕜 := 𝕜) _ fun p hp ε hε ↦ ?_
  obtain ⟨q, hq, hbound⟩ := hT p hp
  let M : ℝ := q x + 1
  have hM : 0 < M := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend (ε / M) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hts : ∑' j, ‖C n j‖ < ε / M := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at h
  calc p (matrixOpSeq (SequenceSpace.triMatrixMul C A) T n x)
      ≤ ∑ j ∈ Finset.range (n + 1), ‖C n j‖ * p (matrixOpSeq A T j x) :=
          seminorm_matrixOpSeq_triMatrixMul_le C hA T p n x
    _ ≤ ∑ j ∈ Finset.range (n + 1), ‖C n j‖ * q x :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbound j x) (norm_nonneg _)
    _ = (∑ j ∈ Finset.range (n + 1), ‖C n j‖) * q x := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑' j, ‖C n j‖) * M := mul_le_mul ((hsum n).sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
          (by linarith) (apply_nonneg q x) (tsum_nonneg fun _ ↦ norm_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hts hM
    _ = ε := by field_simp

/-- Combined matrix-pair transference theorem for operator sequences. -/
theorem schubert [PolynormableSpace 𝕜 E]
    {A B : ℕ → ℕ → 𝕜} (hA : SequenceSpace.IsLowerTriangularMatrix A) :
    (PairPropC A B → ∀ T : ℕ → E →L[𝕜] E, IsMatrixBounded A T → IsMatrixBounded B T) ∧
    (PairProp2C A B → ∀ T : ℕ → E →L[𝕜] E, IsMatrixNull A T → IsMatrixNull B T) ∧
    (PairProp3C A B → ∀ T : ℕ → E →L[𝕜] E, IsMatrixBounded A T → IsMatrixNull B T) :=
  ⟨fun h _ ↦ schubert_bounded hA h, fun h _ ↦ schubert_null_of_null hA h,
    fun h _ ↦ schubert_null_of_bounded hA h⟩

/-- Single-operator transference of `A`-boundedness to `B`-boundedness under `(*C)`. -/
theorem schubert_op_bounded {A B : ℕ → ℕ → 𝕜} (hA : SequenceSpace.IsLowerTriangularMatrix A)
    (hAB : PairPropC A B) {T : E →L[𝕜] E} (hT : IsOpMatrixBounded A T) :
    IsOpMatrixBounded B T := schubert_bounded hA hAB hT

/-- Single-operator transference of `A`-nullness to `B`-nullness under `(*2C)`. -/
theorem schubert_op_null_of_null [PolynormableSpace 𝕜 E]
    {A B : ℕ → ℕ → 𝕜} (hA : SequenceSpace.IsLowerTriangularMatrix A)
    (hAB : PairProp2C A B) {T : E →L[𝕜] E} (hT : IsOpMatrixNull A T) :
    IsOpMatrixNull B T := schubert_null_of_null hA hAB hT

/-- Single-operator transference of `A`-boundedness to `B`-nullness under `(*3C)`. -/
theorem schubert_op_null_of_bounded [PolynormableSpace 𝕜 E]
    {A B : ℕ → ℕ → 𝕜} (hA : SequenceSpace.IsLowerTriangularMatrix A)
    (hAB : PairProp3C A B) {T : E →L[𝕜] E} (hT : IsOpMatrixBounded A T) :
    IsOpMatrixNull B T := schubert_null_of_bounded hA hAB hT

end SchubertTransference

section CpebAndTransitivity

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Matrix-level `(ℓ_∞, ℓ_∞)` characterization of `HasRowSumBounded`. -/
theorem cpeb_matrix_bounded (C : ℕ → ℕ → 𝕜) : HasRowSumBounded C ↔
    SequenceSpace.MemMatrixClass C
      {x | SequenceSpace.MemLInftySeq x} {x | SequenceSpace.MemLInftySeq x} :=
  (SequenceSpace.memMatrixClass_lInfty_lInfty_iff C).symm

private lemma memMatrixClass_iff_exists_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {φ : E →ₗ[𝕜] ℕ → 𝕜} {ψ : F →ₗ[𝕜] ℕ → 𝕜}
    (hφ : SequenceSpace.IsBKSpace φ) (hψ : SequenceSpace.IsBKSpace ψ)
    {C : ℕ → ℕ → 𝕜} (hC : SequenceSpace.IsLowerTriangularMatrix C) :
    SequenceSpace.MemMatrixClass C (Set.range φ) (Set.range ψ) ↔
      ∃ L : E →L[𝕜] F, ∀ x n, ψ (L x) n = SequenceSpace.matrixTransform C (φ x) n := by
  refine ⟨fun hMem ↦ ⟨SequenceSpace.matrixTransformCLM hφ hψ hMem,
    fun x n ↦ congrFun (SequenceSpace.matrixTransformCLM_apply hφ hψ hMem x) n⟩, ?_⟩
  rintro ⟨L, hL⟩
  refine (SequenceSpace.memMatrixClass_iff).2 ⟨fun n ↦
    (SequenceSpace.mem_betaDual_iff).2 fun _ _ ↦ hC.memCSSeq_mul _ n, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨L x, funext fun n ↦ hL x n⟩

/-- Continuous-linear-map `(ℓ_∞, ℓ_∞)` characterization of `HasRowSumBounded`. -/
theorem cpeb_matrix_bounded_clm {C : ℕ → ℕ → 𝕜} (hC : SequenceSpace.IsLowerTriangularMatrix C) :
    HasRowSumBounded C ↔ ∃ L : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞,
      ∀ x n, (L x : ℕ → 𝕜) n = SequenceSpace.matrixTransform C (x : ℕ → 𝕜) n := by
  rw [cpeb_matrix_bounded, ← SequenceSpace.range_lpToSeqLM_infty 𝕜]
  have hlp (y : lp (fun _ : ℕ ↦ 𝕜) ∞) : SequenceSpace.lpToSeqLM 𝕜 ∞ y = (y : ℕ → 𝕜) :=
    funext fun k ↦ SequenceSpace.lpToSeqLM_apply 𝕜 ∞ y k
  simpa only [hlp] using memMatrixClass_iff_exists_clm
    (SequenceSpace.isBKSpace_lp_infty 𝕜) (SequenceSpace.isBKSpace_lp_infty 𝕜) hC

/-- Matrix-level `(c_0, c_0)` characterization of `HasRowSumBounded ∧ HasColTendstoZero`. -/
theorem cpeb_matrix_c0 (C : ℕ → ℕ → 𝕜) : HasRowSumBounded C ∧ HasColTendstoZero C ↔
    SequenceSpace.MemMatrixClass C
      {x | SequenceSpace.MemC0Seq x} {x | SequenceSpace.MemC0Seq x} := by
  simp_rw [hasRowSumBounded_def, hasColTendstoZero_def, ← SequenceSpace.memC0Seq_def]
  exact (SequenceSpace.memMatrixClass_c0_c0_iff C).symm

/-- Continuous-linear-map `(c_0, c_0)` characterization for lower triangular matrices. -/
theorem cpeb_matrix_c0_clm {C : ℕ → ℕ → 𝕜} (hC : SequenceSpace.IsLowerTriangularMatrix C) :
    HasRowSumBounded C ∧ HasColTendstoZero C ↔ ∃ L : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜),
      ∀ x n, L x n = SequenceSpace.matrixTransform C (x : ℕ → 𝕜) n := by
  rw [cpeb_matrix_c0, ← SequenceSpace.range_c0ToSeqLM 𝕜]
  have hc0 (y : C₀(ℕ, 𝕜)) : SequenceSpace.c0ToSeqLM 𝕜 y = (y : ℕ → 𝕜) :=
    funext fun k ↦ SequenceSpace.c0ToSeqLM_apply 𝕜 y k
  simpa only [hc0] using
    memMatrixClass_iff_exists_clm (SequenceSpace.isBKSpace_c0 𝕜) (SequenceSpace.isBKSpace_c0 𝕜) hC

/-- Compact-operator `(ℓ_∞, c_0)` characterization of `HasRowSumTendstoZero`. -/
theorem cpeb_matrix_compact {C : ℕ → ℕ → 𝕜}
    (hC : SequenceSpace.IsLowerTriangularMatrix C) :
    HasRowSumTendstoZero C ↔
      ∃ T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] C₀(ℕ, 𝕜),
        (∀ x n, T x n = SequenceSpace.matrixTransform C (x : ℕ → 𝕜) n) ∧
          IsCompactOperator T := by
  have hc0 (y : C₀(ℕ, 𝕜)) : SequenceSpace.c0ToSeqLM 𝕜 y = (y : ℕ → 𝕜) :=
    funext fun k ↦ SequenceSpace.c0ToSeqLM_apply 𝕜 y k
  have hlp (x : lp (fun _ : ℕ ↦ 𝕜) ∞) : SequenceSpace.lpToSeqLM 𝕜 ∞ x = (x : ℕ → 𝕜) :=
    funext fun k ↦ SequenceSpace.lpToSeqLM_apply 𝕜 ∞ x k
  have hMemIff : HasRowSumTendstoZero C ↔ SequenceSpace.MemMatrixClass C
      (Set.range (SequenceSpace.lpToSeqLM 𝕜 ∞)) (Set.range (SequenceSpace.c0ToSeqLM 𝕜)) := by
    rw [SequenceSpace.range_lpToSeqLM_infty 𝕜, SequenceSpace.range_c0ToSeqLM 𝕜]
    exact (SequenceSpace.memMatrixClass_lInfty_c0_iff C).symm
  constructor
  · intro h0
    have hMem := hMemIff.1 h0
    refine ⟨SequenceSpace.matrixTransformCLM
      (SequenceSpace.isBKSpace_lp_infty 𝕜) (SequenceSpace.isBKSpace_c0 𝕜) hMem, fun x n ↦ ?_, ?_⟩
    · simpa only [hc0, hlp] using congrFun (SequenceSpace.matrixTransformCLM_apply
        (SequenceSpace.isBKSpace_lp_infty 𝕜) (SequenceSpace.isBKSpace_c0 𝕜) hMem x) n
    · rw [SequenceSpace.isCompactOperator_matrixTransformCLM_c0_iff
        (SequenceSpace.isBKSpace_lp_infty 𝕜) hMem]
      obtain ⟨hsum, htend⟩ := (hasRowSumTendstoZero_iff C).1 h0
      refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend (ε / 2) (half_pos hε)
      refine ⟨N, fun r hr ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (SequenceSpace.opTailBetaDualNorm_nonneg _ C r),
        SequenceSpace.opTailBetaDualNorm_def]
      refine (ciSup_le fun n ↦ ?_).trans_lt (half_lt_self hε)
      rw [SequenceSpace.betaDualNorm_lp_infty_eq_tsum (hsum n.1)]
      simpa [Real.dist_eq, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] using
        (hN n.1 (hr.trans_lt n.2).le).le
  · rintro ⟨T, hT, _⟩
    exact hMemIff.2 ((memMatrixClass_iff_exists_clm (SequenceSpace.isBKSpace_lp_infty 𝕜)
      (SequenceSpace.isBKSpace_c0 𝕜) hC).2 ⟨T, fun x n ↦ by rw [hc0 (T x), hlp x, hT x n]⟩)

private lemma uniqueness_of_triMatrixMul_eq {A B C : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsTriangleMatrix A) (hC : SequenceSpace.IsLowerTriangularMatrix C)
    (hCA : SequenceSpace.triMatrixMul C A = B) :
    C = SequenceSpace.triMatrixMul B (SequenceSpace.triMatrixInv A) := by
  have hAtri := ((SequenceSpace.isTriangleMatrix_def A).1 hA).1
  rw [← hCA, SequenceSpace.triMatrixMul_assoc hAtri, hA.triMatrixMul_triMatrixInv_right,
    hC.triMatrixMul_id_right]

/-- Repaired `(ℓ_∞, ℓ_∞)` pair characterization under invertibility of `A`. -/
theorem cpeb_of_isTriangleMatrix_bounded {A B C : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsTriangleMatrix A) (hB : SequenceSpace.IsLowerTriangularMatrix B)
    (hC : SequenceSpace.IsLowerTriangularMatrix C) (hCA : SequenceSpace.triMatrixMul C A = B) :
    PairPropC A B ↔ SequenceSpace.MemMatrixClass C
      {x | SequenceSpace.MemLInftySeq x} {x | SequenceSpace.MemLInftySeq x} := by
  rw [pairPropC_iff_triMatrixMul_triMatrixInv hA hB,
    ← uniqueness_of_triMatrixMul_eq hA hC hCA, cpeb_matrix_bounded C]

/-- Repaired CLM `(ℓ_∞, ℓ_∞)` pair characterization under invertibility of `A`. -/
theorem cpeb_of_isTriangleMatrix_bounded_clm {A B C : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsTriangleMatrix A) (hB : SequenceSpace.IsLowerTriangularMatrix B)
    (hC : SequenceSpace.IsLowerTriangularMatrix C) (hCA : SequenceSpace.triMatrixMul C A = B) :
    PairPropC A B ↔ ∃ L : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞,
      ∀ x n, (L x : ℕ → 𝕜) n = SequenceSpace.matrixTransform C (x : ℕ → 𝕜) n := by
  rw [pairPropC_iff_triMatrixMul_triMatrixInv hA hB,
    ← uniqueness_of_triMatrixMul_eq hA hC hCA, cpeb_matrix_bounded_clm hC]

/-- Repaired `(c_0, c_0)` pair characterization under invertibility of `A`. -/
theorem cpeb_of_isTriangleMatrix_c0 {A B C : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsTriangleMatrix A) (hB : SequenceSpace.IsLowerTriangularMatrix B)
    (hC : SequenceSpace.IsLowerTriangularMatrix C) (hCA : SequenceSpace.triMatrixMul C A = B) :
    PairProp2C A B ↔ SequenceSpace.MemMatrixClass C
      {x | SequenceSpace.MemC0Seq x} {x | SequenceSpace.MemC0Seq x} := by
  rw [pairProp2C_iff_triMatrixMul_triMatrixInv hA hB,
    ← uniqueness_of_triMatrixMul_eq hA hC hCA, cpeb_matrix_c0 C]

/-- Repaired CLM `(c_0, c_0)` pair characterization under invertibility of `A`. -/
theorem cpeb_of_isTriangleMatrix_c0_clm {A B C : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsTriangleMatrix A) (hB : SequenceSpace.IsLowerTriangularMatrix B)
    (hC : SequenceSpace.IsLowerTriangularMatrix C) (hCA : SequenceSpace.triMatrixMul C A = B) :
    PairProp2C A B ↔ ∃ L : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜),
      ∀ x n, L x n = SequenceSpace.matrixTransform C (x : ℕ → 𝕜) n := by
  rw [pairProp2C_iff_triMatrixMul_triMatrixInv hA hB,
    ← uniqueness_of_triMatrixMul_eq hA hC hCA, cpeb_matrix_c0_clm hC]

/-- Repaired compact-operator `(ℓ_∞, c_0)` pair characterization under invertibility of `A`. -/
theorem cpeb_of_isTriangleMatrix_compact {A B C : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsTriangleMatrix A) (hB : SequenceSpace.IsLowerTriangularMatrix B)
    (hC : SequenceSpace.IsLowerTriangularMatrix C) (hCA : SequenceSpace.triMatrixMul C A = B) :
    PairProp3C A B ↔ ∃ T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] C₀(ℕ, 𝕜),
      (∀ x n, T x n = SequenceSpace.matrixTransform C (x : ℕ → 𝕜) n) ∧ IsCompactOperator T := by
  rw [pairProp3C_iff_triMatrixMul_triMatrixInv hA hB,
    ← uniqueness_of_triMatrixMul_eq hA hC hCA, cpeb_matrix_compact hC]

private lemma memMatrixClass_triMatrixMul {C₁ C₂ : ℕ → ℕ → 𝕜} {X Y Z : Set (ℕ → 𝕜)}
    (hC₁_tri : SequenceSpace.IsLowerTriangularMatrix C₁)
    (hC₂_tri : SequenceSpace.IsLowerTriangularMatrix C₂)
    (hC₁ : SequenceSpace.MemMatrixClass C₁ X Y)
    (hC₂ : SequenceSpace.MemMatrixClass C₂ Y Z) :
    SequenceSpace.MemMatrixClass (SequenceSpace.triMatrixMul C₂ C₁) X Z := by
  have hprod_tri := hC₁_tri.triMatrixMul C₂
  refine (SequenceSpace.memMatrixClass_iff).2 ⟨fun n ↦
    (SequenceSpace.mem_betaDual_iff).2 fun _ _ ↦ hprod_tri.memCSSeq_mul _ n, fun x hx ↦ ?_⟩
  rw [← hC₂_tri.matrixTransform_comp hC₁_tri x]
  exact (SequenceSpace.memMatrixClass_iff.1 hC₂).2 _
    ((SequenceSpace.memMatrixClass_iff.1 hC₁).2 x hx)

private lemma exists_triMatrixMul_trans {A B D : ℕ → ℕ → 𝕜} {X Y Z : Set (ℕ → 𝕜)}
    {P₁ P₂ P₃ : (ℕ → ℕ → 𝕜) → Prop}
    (h₁ : ∀ C, P₁ C ↔ SequenceSpace.MemMatrixClass C X Y)
    (h₂ : ∀ C, P₂ C ↔ SequenceSpace.MemMatrixClass C Y Z)
    (h₃ : ∀ C, P₃ C ↔ SequenceSpace.MemMatrixClass C X Z)
    (hAB : ∃ C₁, SequenceSpace.IsLowerTriangularMatrix C₁ ∧
      SequenceSpace.triMatrixMul C₁ A = B ∧ P₁ C₁)
    (hBD : ∃ C₂, SequenceSpace.IsLowerTriangularMatrix C₂ ∧
      SequenceSpace.triMatrixMul C₂ B = D ∧ P₂ C₂) :
    ∃ C, SequenceSpace.IsLowerTriangularMatrix C ∧
      SequenceSpace.triMatrixMul C A = D ∧ P₃ C := by
  obtain ⟨C₁, hC₁_tri, rfl, hC₁⟩ := hAB
  obtain ⟨C₂, hC₂_tri, rfl, hC₂⟩ := hBD
  exact ⟨SequenceSpace.triMatrixMul C₂ C₁, hC₁_tri.triMatrixMul C₂,
    SequenceSpace.triMatrixMul_assoc hC₁_tri,
    (h₃ _).2 (memMatrixClass_triMatrixMul hC₁_tri hC₂_tri ((h₁ _).1 hC₁) ((h₂ _).1 hC₂))⟩

/-- Transitivity of `(*C)` for lower triangular matrices. -/
theorem pairProp_trans_C {A B D : ℕ → ℕ → 𝕜}
    (hAB : PairPropC A B) (hBD : PairPropC B D) : PairPropC A D :=
  exists_triMatrixMul_trans (cpeb_matrix_bounded (𝕜 := 𝕜)) (cpeb_matrix_bounded (𝕜 := 𝕜))
    (cpeb_matrix_bounded (𝕜 := 𝕜)) hAB hBD

/-- Transitivity of `(*2C)` for lower triangular matrices. -/
theorem pairProp_trans_2C {A B D : ℕ → ℕ → 𝕜}
    (hAB : PairProp2C A B) (hBD : PairProp2C B D) : PairProp2C A D :=
  exists_triMatrixMul_trans (cpeb_matrix_c0 (𝕜 := 𝕜)) (cpeb_matrix_c0 (𝕜 := 𝕜))
    (cpeb_matrix_c0 (𝕜 := 𝕜)) hAB hBD

/-- Mixed transitivity: `(*C)` followed by `(*3C)` yields `(*3C)`. -/
theorem pairProp_trans_3C_of_C {A B D : ℕ → ℕ → 𝕜}
    (hAB : PairPropC A B) (hBD : PairProp3C B D) : PairProp3C A D :=
  exists_triMatrixMul_trans (cpeb_matrix_bounded (𝕜 := 𝕜))
    (fun C ↦ (SequenceSpace.memMatrixClass_lInfty_c0_iff C).symm)
    (fun C ↦ (SequenceSpace.memMatrixClass_lInfty_c0_iff C).symm) hAB hBD

/-- Mixed transitivity: `(*3C)` followed by `(*2C)` yields `(*3C)`. -/
theorem pairProp_trans_3C_of_2C {A B D : ℕ → ℕ → 𝕜}
    (hAB : PairProp3C A B) (hBD : PairProp2C B D) : PairProp3C A D :=
  exists_triMatrixMul_trans
    (fun C ↦ (SequenceSpace.memMatrixClass_lInfty_c0_iff C).symm) (cpeb_matrix_c0 (𝕜 := 𝕜))
    (fun C ↦ (SequenceSpace.memMatrixClass_lInfty_c0_iff C).symm) hAB hBD

/-- Combined transitivity theorem for `(*C)`, `(*2C)`, and `(*3C)`. -/
theorem pairProp_trans (A B D : ℕ → ℕ → 𝕜) :
    (PairPropC A B → PairPropC B D → PairPropC A D) ∧
    (PairProp2C A B → PairProp2C B D → PairProp2C A D) ∧
    ((PairPropC A B ∨ PairProp3C A B) → PairProp3C B D → PairProp3C A D) ∧
    (PairProp3C A B → PairProp2C B D → PairProp3C A D) :=
  ⟨pairProp_trans_C, pairProp_trans_2C,
    fun h hBD ↦ h.elim (fun h1 ↦ pairProp_trans_3C_of_C h1 hBD)
      (fun h3 ↦ pairProp_trans_3C_of_C h3.toPairProp2C.toPairPropC hBD),
    pairProp_trans_3C_of_2C⟩

end CpebAndTransitivity

section InvertibleCharacterizations

universe u

variable {𝕜 : Type u} [RCLike 𝕜]

private def phaseUnit (w : 𝕜) : 𝕜 := star w / (‖w‖ : 𝕜)

private lemma norm_phaseUnit_le_one (w : 𝕜) : ‖phaseUnit w‖ ≤ 1 := by
  simpa [phaseUnit] using div_self_le_one ‖w‖

private lemma mul_phaseUnit_eq_norm (w : 𝕜) : w * phaseUnit w = (‖w‖ : 𝕜) := by
  simp only [phaseUnit, mul_div_assoc']
  rcases eq_or_ne (‖w‖ : 𝕜) 0 with hw | hw
  · simp [hw]
  · have hconj : w * star w = (‖w‖ : 𝕜) ^ 2 := by
      simpa [RCLike.star_def] using RCLike.mul_conj w
    rw [hconj]
    field_simp

private lemma sum_norm_le_max_of_coord_le {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {s : Finset ℕ} {f : ℕ → 𝕜} {y : E} {z : F} {opNorm K : ℝ}
    (hcoord : ∑ i ∈ s, ‖f i‖ ≤ ‖y‖) (hy : ‖y‖ ≤ opNorm * ‖z‖)
    (hop : opNorm ≤ K) (hz : ‖z‖ ≤ 1) : ∑ i ∈ s, ‖f i‖ ≤ max K 0 :=
  calc ∑ i ∈ s, ‖f i‖
      ≤ ‖y‖ := hcoord
    _ ≤ opNorm * ‖z‖ := hy
    _ ≤ max K 0 * 1 :=
        mul_le_mul (hop.trans (le_max_left K 0)) hz (norm_nonneg z) (le_max_right K 0)
    _ = max K 0 := mul_one _

private noncomputable def unitLpInfty (g : ℕ → 𝕜) (hg : ∀ m, ‖g m‖ ≤ 1) :
    lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  ⟨g, memℓp_infty ⟨1, Set.forall_mem_range.2 hg⟩⟩

private lemma norm_unitLpInfty_le_one (g : ℕ → 𝕜) (hg : ∀ m, ‖g m‖ ≤ 1) :
    ‖unitLpInfty g hg‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one hg

/-- The backward shift operator `S(x_0, x_1, …) = (x_1, x_2, …)` on `ℓ_∞`. -/
noncomputable def backwardShiftCLM : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun n ↦ (x : ℕ → 𝕜) (n + 1), memℓp_infty ⟨‖x‖,
        Set.forall_mem_range.2 fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero x (n + 1)⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1
    fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero x (n + 1)

@[simp] theorem backwardShiftCLM_apply (x : lp (fun _ : ℕ ↦ 𝕜) ∞) (n : ℕ) :
    ((backwardShiftCLM (𝕜 := 𝕜) x : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) n = (x : ℕ → 𝕜) (n + 1) := rfl

private lemma backwardShiftCLM_pow_apply (i : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) ∞) (n : ℕ) :
    (((backwardShiftCLM (𝕜 := 𝕜) ^ i) x : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) n =
      (x : ℕ → 𝕜) (n + i) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, backwardShiftCLM_apply, ih (n + 1), Nat.add_assoc,
      Nat.add_comm 1 i]

private lemma isMatrixBounded_backwardShift_inv (A : ℕ → ℕ → 𝕜)
    (hA : SequenceSpace.IsTriangleMatrix A) :
    IsMatrixBounded A (matrixOpSeq (SequenceSpace.triMatrixInv A)
      fun i ↦ (backwardShiftCLM (𝕜 := 𝕜)) ^ i) := by
  have hInvTri := ((SequenceSpace.isTriangleMatrix_def _).1 hA.triMatrixInv_isTriangleMatrix).1
  rw [isMatrixBounded_iff_bddAbove_norm]
  refine ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩
  rw [matrixOpSeq_triMatrixMul A hInvTri, hA.triMatrixMul_triMatrixInv_right, matrixOpSeq_idMatrix]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact lp.norm_le_of_forall_le (norm_nonneg x) fun k ↦ by
    rw [backwardShiftCLM_pow_apply]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x (k + n)

private lemma backwardShift_triMatrixMul_eval {A B : ℕ → ℕ → 𝕜}
    (hInvTri : SequenceSpace.IsLowerTriangularMatrix (SequenceSpace.triMatrixInv A))
    (g : ℕ → 𝕜) (hg : ∀ m, ‖g m‖ ≤ 1) (n j : ℕ) :
    ((matrixOpSeq B (matrixOpSeq (SequenceSpace.triMatrixInv A)
      fun i ↦ (backwardShiftCLM (𝕜 := 𝕜)) ^ i) n (unitLpInfty g hg) :
        lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) j =
      ∑ i ∈ Finset.range (n + 1),
        SequenceSpace.triMatrixMul B (SequenceSpace.triMatrixInv A) n i * g (j + i) := by
  rw [matrixOpSeq_triMatrixMul B hInvTri, matrixOpSeq_apply, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lp.coeFn_smul, Pi.smul_apply, backwardShiftCLM_pow_apply]; rfl

/-- Four-way equivalence for property `(*C)` when `A` is invertible (`cohen`). -/
theorem cohen_tfae {A B : ℕ → ℕ → 𝕜} (hA : SequenceSpace.IsTriangleMatrix A)
    (hB : SequenceSpace.IsLowerTriangularMatrix B) :
    List.TFAE
      [ PairPropC A B,
        ∀ {E : Type u} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
          [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [PolynormableSpace 𝕜 E] [T2Space E]
          (T : ℕ → E →L[𝕜] E), IsMatrixBounded A T → IsMatrixBounded B T,
        ∀ T : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞,
          IsMatrixBounded A T → IsMatrixBounded B T,
        IsMatrixBounded B (matrixOpSeq (SequenceSpace.triMatrixInv A)
          fun i ↦ (backwardShiftCLM (𝕜 := 𝕜)) ^ i) ] := by
  have hAtri := ((SequenceSpace.isTriangleMatrix_def A).1 hA).1
  have hInvTri := ((SequenceSpace.isTriangleMatrix_def _).1 hA.triMatrixInv_isTriangleMatrix).1
  tfae_have 1 → 2 := fun h _ _ _ _ _ _ _ _ T hT ↦ schubert_bounded hAtri h hT
  tfae_have 2 → 3 := fun h T hT ↦ h T hT
  tfae_have 3 → 4 := fun h ↦ h _ (isMatrixBounded_backwardShift_inv A hA)
  tfae_have 4 → 1 := by
    intro hBdd
    rw [pairPropC_iff_triMatrixMul_triMatrixInv hA hB]
    set C := SequenceSpace.triMatrixMul B (SequenceSpace.triMatrixInv A)
    rw [hasRowSumBounded_iff_of_isLowerTriangular (hInvTri.triMatrixMul B)]
    obtain ⟨K, hK⟩ := (isMatrixBounded_iff_bddAbove_norm _ _).1 hBdd
    refine ⟨max K 0, fun n ↦ ?_⟩
    have hg : ∀ k, ‖if k ≤ n then phaseUnit (C n k) else 0‖ ≤ 1 := fun k ↦ by
      split_ifs; exacts [norm_phaseUnit_le_one _, by simp]
    let z := unitLpInfty (fun k ↦ if k ≤ n then phaseUnit (C n k) else 0) hg
    let L := matrixOpSeq B
      (matrixOpSeq (SequenceSpace.triMatrixInv A) fun i ↦ (backwardShiftCLM (𝕜 := 𝕜)) ^ i) n
    have heval : ((L z : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) 0 =
        ((∑ i ∈ Finset.range (n + 1), ‖C n i‖ : ℝ) : 𝕜) := by
      rw [backwardShift_triMatrixMul_eval hInvTri _ hg n 0, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [zero_add, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.1 hi)), mul_phaseUnit_eq_norm]
    have hle : ∑ i ∈ Finset.range (n + 1), ‖C n i‖ ≤
        ‖((L z : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) 0‖ := by
      rw [heval, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact sum_norm_le_max_of_coord_le hle
      ((lp.norm_apply_le_norm ENNReal.top_ne_zero (L z) 0).trans (L.le_opNorm z))
      (hK ⟨n, rfl⟩) (norm_unitLpInfty_le_one _ hg)
  tfae_finish

/-- The coordinate projection operator `ℰ_n x = x_n e_n` on `c_0`. -/
noncomputable def c0CoordProjCLM (n : ℕ) : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  (ZeroAtInftyContinuousMap.evalCLM 𝕜 n).smulRight (ZeroAtInftyContinuousMap.single n (1 : 𝕜))

@[simp] theorem c0CoordProjCLM_apply (n : ℕ) (x : C₀(ℕ, 𝕜)) (k : ℕ) :
    c0CoordProjCLM (𝕜 := 𝕜) n x k = if k = n then x n else 0 := by
  simp [c0CoordProjCLM, ZeroAtInftyContinuousMap.single_apply]

/-- The rank-one coordinate shift operator `ℱ_n x = x_n e_0` on `c_0`. -/
noncomputable def c0CoordZeroCLM (n : ℕ) : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  (ZeroAtInftyContinuousMap.evalCLM 𝕜 n).smulRight (ZeroAtInftyContinuousMap.single 0 (1 : 𝕜))

@[simp] theorem c0CoordZeroCLM_apply (n : ℕ) (x : C₀(ℕ, 𝕜)) (k : ℕ) :
    c0CoordZeroCLM (𝕜 := 𝕜) n x k = if k = 0 then x n else 0 := by
  simp [c0CoordZeroCLM, ZeroAtInftyContinuousMap.single_apply]

private lemma isMatrixNull_c0Coord_inv (A : ℕ → ℕ → 𝕜) (hA : SequenceSpace.IsTriangleMatrix A)
    (F : ℕ → C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜)) (hF : ∀ n (x : C₀(ℕ, 𝕜)), ‖F n x‖ = ‖x n‖) :
    IsMatrixNull A (matrixOpSeq (SequenceSpace.triMatrixInv A) F) := by
  have hInvTri := ((SequenceSpace.isTriangleMatrix_def _).1 hA.triMatrixInv_isTriangleMatrix).1
  intro x
  rw [tendsto_zero_iff_norm_tendsto_zero, show (fun n ↦
    ‖matrixOpSeq A (matrixOpSeq (SequenceSpace.triMatrixInv A) F) n x‖) = fun n ↦ ‖x n‖ from
    funext fun n ↦ by rw [matrixOpSeq_triMatrixMul A hInvTri, hA.triMatrixMul_triMatrixInv_right,
      matrixOpSeq_idMatrix, hF n x]]
  have hx0 := (Nat.cofinite_eq_atTop ▸ x.tendsto_cofinite).norm
  simpa only [norm_zero] using hx0

/-- Repaired four-way equivalence for property `(*2C)` when `A` is invertible (`pato`). -/
theorem pato_tfae {A B : ℕ → ℕ → 𝕜} (hA : SequenceSpace.IsTriangleMatrix A)
    (hB : SequenceSpace.IsLowerTriangularMatrix B) :
    List.TFAE
      [ PairProp2C A B,
        ∀ {E : Type u} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
          [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [PolynormableSpace 𝕜 E] [T2Space E]
          (T : ℕ → E →L[𝕜] E), IsMatrixNull A T → IsMatrixNull B T,
        ∀ T : ℕ → C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜), IsMatrixNull A T → IsMatrixNull B T,
        IsMatrixNull B (matrixOpSeq (SequenceSpace.triMatrixInv A)
          (c0CoordZeroCLM (𝕜 := 𝕜))) ] := by
  have hAtri := ((SequenceSpace.isTriangleMatrix_def A).1 hA).1
  have hInvTri := ((SequenceSpace.isTriangleMatrix_def _).1 hA.triMatrixInv_isTriangleMatrix).1
  tfae_have 1 → 2 := fun h _ _ _ _ _ _ _ _ T hT ↦ schubert_null_of_null hAtri h hT
  tfae_have 2 → 3 := fun h T hT ↦ h T hT
  tfae_have 3 → 4 := fun h ↦ h _ (isMatrixNull_c0Coord_inv A hA c0CoordZeroCLM fun n x ↦ by
    simp [c0CoordZeroCLM, norm_smul])
  tfae_have 4 → 1 := by
    intro hNull
    rw [pairProp2C_iff_triMatrixMul_triMatrixInv hA hB]
    set C := SequenceSpace.triMatrixMul B (SequenceSpace.triMatrixInv A)
    obtain ⟨K, hK⟩ :=
      (isMatrixBounded_iff_bddAbove_norm _ _).1 hNull.isMatrixErgodic.isMatrixBounded
    refine ⟨(hasRowSumBounded_iff_of_isLowerTriangular (hInvTri.triMatrixMul B)).2
      ⟨max K 0, fun n ↦ ?_⟩, fun k ↦ ?_⟩
    · let z : C₀(ℕ, 𝕜) :=
        ∑ i ∈ Finset.range (n + 1), ZeroAtInftyContinuousMap.single i (phaseUnit (C n i))
      have hz_apply (m : ℕ) : z m = if m ≤ n then phaseUnit (C n m) else 0 := by
        dsimp only [z]
        rw [← ZeroAtInftyContinuousMap.evalCLM_apply 𝕜 m, map_sum]
        simp only [ZeroAtInftyContinuousMap.evalCLM_apply]
        by_cases hm : m ≤ n
        · rw [ite_eq_left hm, Finset.sum_eq_single m]
          · simp
          · intro i _ him; simp [ZeroAtInftyContinuousMap.single_apply, him.symm]
          · intro hmem; exact (hmem (Finset.mem_range.2 (Nat.lt_succ_of_le hm))).elim
        · rw [ite_eq_right hm, Finset.sum_eq_zero]
          intro i hi; simp [ZeroAtInftyContinuousMap.single_apply,
            show m ≠ i by rw [Finset.mem_range] at hi; omega]
      have hz_norm : ‖z‖ ≤ 1 := (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun m ↦ by
        rw [hz_apply]; split_ifs; exacts [norm_phaseUnit_le_one _, by simp]
      let L := matrixOpSeq B
        (matrixOpSeq (SequenceSpace.triMatrixInv A) (c0CoordZeroCLM (𝕜 := 𝕜))) n
      have heval : L z 0 = ((∑ i ∈ Finset.range (n + 1), ‖C n i‖ : ℝ) : 𝕜) := by
        dsimp only [L]
        rw [matrixOpSeq_triMatrixMul B hInvTri, matrixOpSeq_apply,
          ← ZeroAtInftyContinuousMap.evalCLM_apply 𝕜 0, map_sum, RCLike.ofReal_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [ZeroAtInftyContinuousMap.evalCLM_apply, smul_apply, c0CoordZeroCLM_apply,
          ↓reduceIte, smul_eq_mul, hz_apply i,
          ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.1 hi))]
        exact mul_phaseUnit_eq_norm (C n i)
      have hle : ∑ i ∈ Finset.range (n + 1), ‖C n i‖ ≤ ‖L z 0‖ := by
        rw [heval, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      exact sum_norm_le_max_of_coord_le hle
        ((ZeroAtInftyContinuousMap.norm_coe_le_norm (L z) 0).trans (L.le_opNorm z))
        (hK ⟨n, rfl⟩) hz_norm
    · have htend := ((ZeroAtInftyContinuousMap.evalCLM 𝕜 0).continuous.tendsto 0).comp
        (hNull (ZeroAtInftyContinuousMap.single k (1 : 𝕜)))
      simp only [map_zero] at htend
      refine htend.congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [Function.comp_apply, matrixOpSeq_triMatrixMul B hInvTri, matrixOpSeq_apply,
        map_sum, Finset.sum_eq_single k]
      · simp [C]
      · intro i _ hik; simp [ZeroAtInftyContinuousMap.single_apply, hik]
      · intro hk; exact (hk (Finset.mem_range.2 (Nat.lt_succ_of_le hn))).elim
  tfae_finish

/-- Forward implication `(i) ⇒ (iv)` for the original coordinate projections `ℰ_n x = x_n e_n`. -/
theorem pato_forward_original {A B : ℕ → ℕ → 𝕜} (hA : SequenceSpace.IsTriangleMatrix A)
    (hAB : PairProp2C A B) :
    IsMatrixNull B (matrixOpSeq (SequenceSpace.triMatrixInv A) (c0CoordProjCLM (𝕜 := 𝕜))) := by
  have hAtri := ((SequenceSpace.isTriangleMatrix_def A).1 hA).1
  exact schubert_null_of_null hAtri hAB
    (isMatrixNull_c0Coord_inv A hA c0CoordProjCLM fun n x ↦ by simp [c0CoordProjCLM, norm_smul])

/-- Diagonal enumeration `triIndex n i = n * (n + 1) / 2 + i` of lower-triangular indices. -/
def triIndex (n i : ℕ) : ℕ := n * (n + 1) / 2 + i

private def triRowCol : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 => let p := triRowCol m; if p.2 < p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

private lemma triRowCol_spec (m : ℕ) :
    (triRowCol m).2 ≤ (triRowCol m).1 ∧ triIndex (triRowCol m).1 (triRowCol m).2 = m := by
  induction m with
  | zero => simp [triRowCol, triIndex]
  | succ m ih =>
    obtain ⟨hle, heq⟩ := ih
    dsimp only [triRowCol]
    split_ifs with hlt
    · exact ⟨hlt, by dsimp only [triIndex] at heq ⊢; omega⟩
    · have hge : (triRowCol m).2 = (triRowCol m).1 := le_antisymm hle (not_lt.1 hlt)
      refine ⟨Nat.zero_le _, ?_⟩
      dsimp only [triIndex] at heq ⊢
      have hmul : ((triRowCol m).1 + 1) * ((triRowCol m).1 + 1 + 1) =
          (triRowCol m).1 * ((triRowCol m).1 + 1) + 2 * ((triRowCol m).1 + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ zero_lt_two]; omega

private lemma triIndex_lt_of_lt {n₁ i₁ n₂ i₂ : ℕ} (hi₁ : i₁ ≤ n₁) (hn : n₁ < n₂) :
    triIndex n₁ i₁ < triIndex n₂ i₂ := by
  have h1 : n₁ * (n₁ + 1) + 2 * i₁ ≤ n₁ * (n₁ + 1) + 2 * n₁ := by omega
  have h2 : n₁ * (n₁ + 1) + 2 * n₁ + 2 = (n₁ + 1) * (n₁ + 2) := by ring
  have h3 : (n₁ + 1) * (n₁ + 2) ≤ n₂ * (n₂ + 1) := Nat.mul_le_mul hn (Nat.add_le_add_right hn 1)
  dsimp only [triIndex]; omega

private lemma triRowCol_triIndex {n i : ℕ} (hi : i ≤ n) : triRowCol (triIndex n i) = (n, i) := by
  obtain ⟨hle, heq⟩ := triRowCol_spec (triIndex n i)
  rcases lt_trichotomy (triRowCol (triIndex n i)).1 n with hlt | hne | hgt
  · exact absurd heq (triIndex_lt_of_lt hle hlt).ne
  · ext
    · exact hne
    · rw [hne] at heq; dsimp only [triIndex] at heq; exact Nat.add_left_cancel heq
  · exact absurd heq.symm (triIndex_lt_of_lt hi hgt).ne

/-- Four-way equivalence for property `(*3C)` when `A` is invertible (`leonard`). -/
theorem leonard_tfae {A B : ℕ → ℕ → 𝕜} (hA : SequenceSpace.IsTriangleMatrix A)
    (hB : SequenceSpace.IsLowerTriangularMatrix B) :
    List.TFAE
      [ PairProp3C A B,
        ∀ {E : Type u} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
          [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [PolynormableSpace 𝕜 E] [T2Space E]
          (T : ℕ → E →L[𝕜] E), IsMatrixBounded A T → IsMatrixNull B T,
        ∀ T : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞,
          IsMatrixBounded A T → IsMatrixNull B T,
        IsMatrixNull B (matrixOpSeq (SequenceSpace.triMatrixInv A)
          fun i ↦ (backwardShiftCLM (𝕜 := 𝕜)) ^ i) ] := by
  have hAtri := ((SequenceSpace.isTriangleMatrix_def A).1 hA).1
  have hInvTri := ((SequenceSpace.isTriangleMatrix_def _).1 hA.triMatrixInv_isTriangleMatrix).1
  tfae_have 1 → 2 := fun h _ _ _ _ _ _ _ _ T hT ↦ schubert_null_of_bounded hAtri h hT
  tfae_have 2 → 3 := fun h T hT ↦ h T hT
  tfae_have 3 → 4 := fun h ↦ h _ (isMatrixBounded_backwardShift_inv A hA)
  tfae_have 4 → 1 := by
    intro hNull
    rw [pairProp3C_iff_triMatrixMul_triMatrixInv hA hB]
    set C := SequenceSpace.triMatrixMul B (SequenceSpace.triMatrixInv A)
    rw [hasRowSumTendstoZero_iff_of_isLowerTriangular (hInvTri.triMatrixMul B)]
    have hg : ∀ m, ‖let p := triRowCol m; phaseUnit (C p.1 p.2)‖ ≤ 1 :=
      fun _ ↦ norm_phaseUnit_le_one _
    let z := unitLpInfty (fun m ↦ let p := triRowCol m; phaseUnit (C p.1 p.2)) hg
    let L := matrixOpSeq B
      (matrixOpSeq (SequenceSpace.triMatrixInv A) fun i ↦ (backwardShiftCLM (𝕜 := 𝕜)) ^ i)
    have heval (n : ℕ) : ((L n z : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) (triIndex n 0) =
        ((∑ i ∈ Finset.range (n + 1), ‖C n i‖ : ℝ) : 𝕜) := by
      rw [backwardShift_triMatrixMul_eval hInvTri _ hg n (triIndex n 0), RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hidx : triIndex n 0 + i = triIndex n i := by simp [triIndex]
      dsimp only
      rw [hidx, triRowCol_triIndex (Nat.le_of_lt_succ (Finset.mem_range.1 hi)),
        mul_phaseUnit_eq_norm]
    refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.1 (hNull z))
    have hcoord := lp.norm_apply_le_norm ENNReal.top_ne_zero (L n z) (triIndex n 0)
    rwa [heval n, RCLike.norm_ofReal,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hcoord
  tfae_finish

end InvertibleCharacterizations

section SchurProduct

/-- Entrywise (Schur/Hadamard) product `(D × A)_{n, k} = D_{n, k} * A_{n, k}`. -/
def schurMul {𝕜 : Type*} [Mul 𝕜] (D A : ℕ → ℕ → 𝕜) (n k : ℕ) : 𝕜 := D n k * A n k

/-- Definitional unfolding of `schurMul`. -/
theorem schurMul_def {𝕜 : Type*} [Mul 𝕜] (D A : ℕ → ℕ → 𝕜) :
    schurMul D A = fun n k ↦ D n k * A n k := rfl

/-- Pointwise evaluation of `schurMul`. -/
@[simp] theorem schurMul_apply {𝕜 : Type*} [Mul 𝕜] (D A : ℕ → ℕ → 𝕜) (n k : ℕ) :
    schurMul D A n k = D n k * A n k := rfl

/-- The Schur product with a lower triangular right factor is lower triangular. -/
theorem schurMul_isLowerTriangular {𝕜 : Type*} [MulZeroClass 𝕜]
    {A : ℕ → ℕ → 𝕜} (hA : SequenceSpace.IsLowerTriangularMatrix A) (D : ℕ → ℕ → 𝕜) :
    SequenceSpace.IsLowerTriangularMatrix (schurMul D A) :=
  (SequenceSpace.isLowerTriangularMatrix_def _).2 fun n k hnk ↦ by
    rw [schurMul_apply, (SequenceSpace.isLowerTriangularMatrix_def A).1 hA n k hnk, mul_zero]

/-- If `D` has uniformly bounded entries and `T` is absolutely `A`-bounded, then `T` is
absolutely `(D × A)`-bounded. -/
theorem IsAbsMatrixBounded.schurMul {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {D A : ℕ → ℕ → 𝕜} {T : ℕ → E →L[𝕜] E}
    (hD : ∃ K : ℝ, ∀ n i, ‖D n i‖ ≤ K) (hT : IsAbsMatrixBounded A T) :
    IsAbsMatrixBounded (Papers.arxiv_2605_25684.schurMul D A) T := by
  obtain ⟨K, hK⟩ := hD
  intro p hp
  obtain ⟨q, hq, hbound⟩ := hT p hp
  let c : NNReal := ⟨max K 0, le_max_right K 0⟩
  refine ⟨c • q, hq.const_smul (c : ℝ), fun n x ↦ ?_⟩
  calc ∑ i ∈ Finset.range (n + 1), p ((Papers.arxiv_2605_25684.schurMul D A n i) • T i x)
      = ∑ i ∈ Finset.range (n + 1), ‖D n i‖ * p (A n i • T i x) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [schurMul_apply, mul_smul, map_smul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range (n + 1), (c : ℝ) * p (A n i • T i x) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right ((hK n i).trans (le_max_left K 0)) (apply_nonneg p _)
    _ = (c : ℝ) * ∑ i ∈ Finset.range (n + 1), p (A n i • T i x) := (Finset.mul_sum _ _ _).symm
    _ ≤ (c • q) x := mul_le_mul_of_nonneg_left (hbound n x) c.coe_nonneg

end SchurProduct
end Papers.arxiv_2605_25684
