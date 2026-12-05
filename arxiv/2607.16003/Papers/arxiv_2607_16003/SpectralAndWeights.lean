module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Tondji, Abakar A. Mahamat, and
   Idriss Tondji, "Accelerated Exact Recovery from Noisy Data via Averaging and Noise-Aware
   Adaptive Bregman-Kaczmarz", arXiv:2607.16003 (v1), https://arxiv.org/abs/2607.16003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.EffectiveRank
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Spectral Matrix, Monotone Batch Acceleration, and Optimal Noise-Aware Weighting

Formalization of the spectral theory, coupling condition, monotone batch-size acceleration,
and Lagrange-optimal noise-aware weighting for the Adaptive Averaged Bregman-Kaczmarz (AABK)
method from Lionel Tondji, Abakar A. Mahamat, and Idriss Tondji, *Accelerated Exact Recovery from
Noisy Data via Averaging and Noise-Aware Adaptive Bregman-Kaczmarz* (`arXiv:2607.16003v1`).

## Main declarations

- **Row vectors, Frobenius norm, spectral norm, and stable rank**:
  `Papers.arxiv_2607_16003.rowVec`, `Papers.arxiv_2607_16003.inner_rowVec_eq`,
  `Papers.arxiv_2607_16003.frobNormSq`,
  `Papers.arxiv_2607_16003.frobNormSq_eq_trace_mul_transpose`,
  `Papers.arxiv_2607_16003.frobNormSq_eq_frobenius_norm_sq`,
  `Papers.arxiv_2607_16003.frobNormSq_pos`,
  `Papers.arxiv_2607_16003.specMax`, `Papers.arxiv_2607_16003.specMax_eq_singularValues_zero`,
  `Papers.arxiv_2607_16003.specMax_eq_eigenvalues₀_zero`,
  `Papers.arxiv_2607_16003.inner_toEuclideanLin_le_specMax_mul_norm_sq`,
  `Papers.arxiv_2607_16003.specMax_sq_le_frobNormSq`, `Papers.arxiv_2607_16003.stableRank`,
  `Papers.arxiv_2607_16003.one_le_stableRank`.
- **Coupling condition and spectral matrix `T`**:
  `Papers.arxiv_2607_16003.IsCoupling`, `Papers.arxiv_2607_16003.IsCoupling.diagonal_mul_inv_eq`,
  `Papers.arxiv_2607_16003.isCoupling_uniform`, `Papers.arxiv_2607_16003.specMax_diagonal`,
  `Papers.arxiv_2607_16003.aabkMatrix`, `Papers.arxiv_2607_16003.aabkMatrix_posSemidef`,
  `Papers.arxiv_2607_16003.specMax_aabkMatrix_pos`.
- **Spectral bound lemma**:
  `Papers.arxiv_2607_16003.specMax_aabkMatrix_le`,
  `Papers.arxiv_2607_16003.specMax_aabkMatrix_uniform`.
- **Monotone acceleration in batch size**:
  `Papers.arxiv_2607_16003.specMax_aabkMatrix_uniform_antitone`,
  `Papers.arxiv_2607_16003.specMax_aabkMatrix_uniform_strictAnti_iff`,
  `Papers.arxiv_2607_16003.tendsto_specMax_aabkMatrix_uniform`,
  `Papers.arxiv_2607_16003.uniform_stableRank_gain`,
  `Papers.arxiv_2607_16003.contraction_uniform_antitone`,
  `Papers.arxiv_2607_16003.aabkSpectralUpperBound`,
  `Papers.arxiv_2607_16003.specMax_aabkMatrix_le_upperBound`,
  `Papers.arxiv_2607_16003.aabkSpectralUpperBound_antitone`,
  `Papers.arxiv_2607_16003.contraction_upperBound_antitone`,
  `Papers.arxiv_2607_16003.noiseOptProb`, `Papers.arxiv_2607_16003.noiseOptWeight`,
  `Papers.arxiv_2607_16003.isCoupling_noiseOpt`,
  `Papers.arxiv_2607_16003.alpha_le_specMax_diagonal_noiseOptWeight`,
  `Papers.arxiv_2607_16003.alpha_mul_specMax_sq_div_frob_le_specMax_diagonal_noiseOptWeight`,
  `Papers.arxiv_2607_16003.aabkSpectralUpperBound_noiseOpt_antitone`,
  `Papers.arxiv_2607_16003.contraction_noiseOpt_upperBound_antitone`.
- **Lagrange minimization and optimal noise-aware weighting**:
  `Papers.arxiv_2607_16003.lagrange_sum_div_min`,
  `Papers.arxiv_2607_16003.lagrange_sum_div_min_eq_iff`,
  `Papers.arxiv_2607_16003.noiseConst`,
  `Papers.arxiv_2607_16003.noiseConst_eq_alpha_div_frob_mul_trace`,
  `Papers.arxiv_2607_16003.noiseConst_pos`, `Papers.arxiv_2607_16003.noiseConst_uniform`,
  `Papers.arxiv_2607_16003.noiseConst_noiseOpt`,
  `Papers.arxiv_2607_16003.noiseConst_noiseOpt_le_of_isCoupling`,
  `Papers.arxiv_2607_16003.noiseConst_noiseOpt_le_uniform`,
  `Papers.arxiv_2607_16003.noiseConst_noiseOpt_eq_uniform_iff`.

## Source correspondence

Formalizes the following parts of `main.tex` (`arXiv:2607.16003v1`):
- Section 2 (`\label{eq:coupling}`, `\label{eq:Tdef}`): `Papers.arxiv_2607_16003.IsCoupling`,
  `Papers.arxiv_2607_16003.IsCoupling.diagonal_mul_inv_eq`,
  `Papers.arxiv_2607_16003.isCoupling_uniform`,
  `Papers.arxiv_2607_16003.aabkMatrix`, `Papers.arxiv_2607_16003.aabkMatrix_posSemidef`.
- Section 2.3 (`\label{prop:taumono}`), Section 4.3 (`\label{lem:Tbound}`, `\label{sec:spectral}`),
  Appendix A (`\label{app:optmono}`), and Appendix C (`\label{app:spectral}`):
  `Papers.arxiv_2607_16003.specMax_aabkMatrix_le`,
  `Papers.arxiv_2607_16003.specMax_aabkMatrix_uniform`,
  `Papers.arxiv_2607_16003.specMax_aabkMatrix_uniform_antitone`,
  `Papers.arxiv_2607_16003.specMax_aabkMatrix_uniform_strictAnti_iff`,
  `Papers.arxiv_2607_16003.tendsto_specMax_aabkMatrix_uniform`,
  `Papers.arxiv_2607_16003.uniform_stableRank_gain`,
  `Papers.arxiv_2607_16003.contraction_uniform_antitone`,
  `Papers.arxiv_2607_16003.aabkSpectralUpperBound`,
  `Papers.arxiv_2607_16003.specMax_aabkMatrix_le_upperBound`,
  `Papers.arxiv_2607_16003.aabkSpectralUpperBound_antitone`,
  `Papers.arxiv_2607_16003.contraction_upperBound_antitone`,
  `Papers.arxiv_2607_16003.isCoupling_noiseOpt`,
  `Papers.arxiv_2607_16003.alpha_le_specMax_diagonal_noiseOptWeight`,
  `Papers.arxiv_2607_16003.alpha_mul_specMax_sq_div_frob_le_specMax_diagonal_noiseOptWeight`,
  `Papers.arxiv_2607_16003.aabkSpectralUpperBound_noiseOpt_antitone`,
  `Papers.arxiv_2607_16003.contraction_noiseOpt_upperBound_antitone`.
- Section 2.4 (`\label{cor:optimal}`), Section 4.5 (`\label{sec:optproof}`), and
  Appendix F (`\label{prop:lag}`):
  `Papers.arxiv_2607_16003.lagrange_sum_div_min`,
  `Papers.arxiv_2607_16003.lagrange_sum_div_min_eq_iff`,
  `Papers.arxiv_2607_16003.noiseConst`, `Papers.arxiv_2607_16003.noiseConst_uniform`,
  `Papers.arxiv_2607_16003.noiseConst_noiseOpt`,
  `Papers.arxiv_2607_16003.noiseConst_noiseOpt_le_of_isCoupling`,
  `Papers.arxiv_2607_16003.noiseConst_noiseOpt_le_uniform`,
  `Papers.arxiv_2607_16003.noiseConst_noiseOpt_eq_uniform_iff`.

## Formalization notes

Two statement discrepancies in `arXiv:2607.16003v1`:
1. In `\label{prop:taumono}`(1) (Section 2.3), strict decrease of `\sigma_{\max}(\mathbf{T})` in
   `\tau` for uniform weights `\mathbf{W} = \alpha \mathbf{I}` requires
   `\sigma_{\max}^2(\mathbf{A}) < \|\mathbf{A}\|_F^2`
   (equivalently `\mathrm{rank}(\mathbf{A}) \ge 2`).
   For rank-1 matrices with all rows nonzero (witnessed by
   `Papers.arxiv_2607_16003.specMax_aabkMatrix_uniform_const_rank_one_fin_two`),
   `\sigma_{\max}(\mathbf{T})` is constant in `\tau`; the sharp equivalence is
   `Papers.arxiv_2607_16003.specMax_aabkMatrix_uniform_strictAnti_iff`.
2. In `\label{cor:optimal}`(2) (Section 2.4) and Section 4.5 (`\label{sec:optproof}`), equality
   `C_{\mathrm{noise}}^{\mathrm{opt}} = C_{\mathrm{noise}}^{\mathrm{uni}}` holds for `\sigma \ge 0`
   if and only if `\exists c \ge 0, \forall i, \sigma_i = c \|a_i\|`
   (`Papers.arxiv_2607_16003.noiseConst_noiseOpt_eq_uniform_iff`). The alternative clause
   "or all rows are corrupted equally" fails whenever the rows have unequal norms and positive
   equal noise (witnessed by
   `Papers.arxiv_2607_16003.noiseConst_noiseOpt_lt_uniform_equal_noise_fin_two`).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2607_16003

/-! ### 1. Row Vectors, Frobenius Norm, Spectral Norm, and Stable Rank -/

section MatrixNorms

/-- The `i`-th row of `A : Matrix (Fin m) (Fin n) ℝ` viewed in `EuclideanSpace ℝ (Fin n)`. -/
def rowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A i)

/-- Definitional formula for `Papers.arxiv_2607_16003.rowVec`. -/
theorem rowVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec A i = WithLp.toLp 2 (A i) :=
  rfl

/-- Entry evaluation of `Papers.arxiv_2607_16003.rowVec`. -/
@[simp, grind =]
theorem rowVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    rowVec A i j = A i j :=
  rfl

/-- Squared Euclidean norm of the `i`-th row vector of `A`. -/
theorem norm_rowVec_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖rowVec A i‖ ^ 2 = ∑ j : Fin n, (A i j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Inner product with the `i`-th row vector equals the `i`-th entry of `A.toEuclideanLin x`. -/
theorem inner_rowVec_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪rowVec A i, x⟫_ℝ = (A.toEuclideanLin x) i := by
  simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    mul_comm]

/-- Inner product of two row vectors of `A` equals the corresponding entry of `A * Aᵀ`. -/
theorem inner_rowVec_rowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin m) :
    ⟪rowVec A i, rowVec A j⟫_ℝ = (A * Aᵀ) i j := by
  simp [PiLp.inner_apply, Matrix.mul_apply, mul_comm]

/-- Squared Frobenius norm of `A`, defined as `∑ i, ‖rowVec A i‖ ^ 2`. -/
noncomputable def frobNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ‖rowVec A i‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2607_16003.frobNormSq`. -/
theorem frobNormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq A = ∑ i : Fin m, ‖rowVec A i‖ ^ 2 :=
  rfl

/-- `Papers.arxiv_2607_16003.frobNormSq` is always nonnegative. -/
theorem frobNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Entrywise sum-of-squares expansion of `Papers.arxiv_2607_16003.frobNormSq`. -/
theorem frobNormSq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq A = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  simp only [frobNormSq_def, norm_rowVec_sq]

/-- Trace characterization `frobNormSq A = (A * Aᵀ).trace`. -/
theorem frobNormSq_eq_trace_mul_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq A = (A * Aᵀ).trace := by
  rw [frobNormSq_eq_sum_sq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag_apply, Matrix.mul_apply, sq]

open scoped Matrix.Norms.Frobenius in
/-- `Papers.arxiv_2607_16003.frobNormSq` agrees with the squared Mathlib Frobenius norm. -/
theorem frobNormSq_eq_frobenius_norm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq A = ‖A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, frobNormSq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq]

/-- `frobNormSq A = 0` if and only if `A = 0`. -/
@[simp, grind =]
theorem frobNormSq_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [frobNormSq_eq_sum_sq] at h
    have hi : ∀ i : Fin m, ∑ j : Fin n, A i j ^ 2 = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h
        i (Finset.mem_univ i)
    ext i j
    have hij : A i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (hi i) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp [frobNormSq_eq_sum_sq]

/-- `0 < frobNormSq A` if and only if `A ≠ 0`. -/
theorem frobNormSq_pos_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 < frobNormSq A ↔ A ≠ 0 := by
  constructor
  · intro h h0
    rw [h0, (frobNormSq_eq_zero_iff 0).mpr rfl] at h
    exact lt_irrefl 0 h
  · intro hA
    exact (frobNormSq_nonneg A).lt_of_ne' (mt (frobNormSq_eq_zero_iff A).mp hA)

/-- Any nonzero matrix has strictly positive squared Frobenius norm. -/
theorem frobNormSq_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    0 < frobNormSq A :=
  (frobNormSq_pos_iff A).mpr hA

/-- Any matrix with nonempty row index set and all nonzero rows is nonzero. -/
theorem ne_zero_of_forall_rowVec_ne_zero {m n : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin n) ℝ} (hrow : ∀ i, rowVec A i ≠ 0) :
    A ≠ 0 := by
  intro hA
  apply hrow 0
  ext j
  simp [hA]

/-- Any matrix with nonempty row index set and all nonzero rows has `0 < frobNormSq A`. -/
theorem frobNormSq_pos_of_forall_rowVec_ne_zero {m n : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin n) ℝ} (hrow : ∀ i, rowVec A i ≠ 0) :
    0 < frobNormSq A :=
  frobNormSq_pos (ne_zero_of_forall_rowVec_ne_zero hrow)

private lemma neZero_rows_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    NeZero m := by
  refine ⟨fun hm ↦ hA ?_⟩
  subst hm
  exact Subsingleton.elim _ _

/-- Largest singular value (Euclidean `L2Operator` norm) `σ_max(A)` of a real matrix `A`. -/
noncomputable def specMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖A‖

open scoped Matrix.Norms.L2Operator in
/-- Definitional formula for `Papers.arxiv_2607_16003.specMax`. -/
theorem specMax_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    specMax A = ‖A‖ :=
  rfl

/-- `Papers.arxiv_2607_16003.specMax` is always nonnegative. -/
theorem specMax_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ specMax A := by
  open scoped Matrix.Norms.L2Operator in
  rw [specMax_def]
  exact norm_nonneg A

/-- Spectral norm of the zero matrix is `0`. -/
@[simp, grind =]
theorem specMax_zero {m n : ℕ} :
    specMax (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  open scoped Matrix.Norms.L2Operator in
  rw [specMax_def, norm_zero]

/-- `specMax A = 0` if and only if `A = 0`. -/
@[simp, grind =]
theorem specMax_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    specMax A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.L2Operator in
  rw [specMax_def, norm_eq_zero]

/-- Any nonzero matrix has strictly positive spectral norm. -/
theorem specMax_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    0 < specMax A := by
  open scoped Matrix.Norms.L2Operator in
  rw [specMax_def]
  exact norm_pos_iff.mpr hA

/-- Transposing a real matrix preserves `specMax`. -/
theorem specMax_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    specMax Aᵀ = specMax A := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [specMax_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose A

/-- The spectral norm of `A * Aᵀ` equals `specMax A ^ 2`. -/
theorem specMax_mul_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    specMax (A * Aᵀ) = specMax A ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Aᵀ
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h
  rw [specMax_def, h, ← sq, ← specMax_def, specMax_transpose]

/-- `specMax A` equals the leading singular value `(A.toEuclideanLin).singularValues 0`. -/
theorem specMax_eq_singularValues_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    specMax A = A.toEuclideanLin.singularValues 0 := by
  open scoped Matrix.Norms.L2Operator in
  rw [specMax_def, Matrix.l2_opNorm_def]
  exact A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero

/-- For a real symmetric positive-semidefinite matrix on a nonempty index set, `specMax M` equals
its largest sorted eigenvalue `eigenvalues₀ 0`. -/
theorem specMax_eq_eigenvalues₀_zero {m : ℕ} [NeZero m] {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) :
    specMax M = hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  hM.l2_opNorm_eq_eigenvalues₀_zero

/-- Rayleigh quotient upper bound: `⟪r, M.toEuclideanLin r⟫_ℝ ≤ specMax M * ‖r‖ ^ 2`. -/
theorem inner_toEuclideanLin_le_specMax_mul_norm_sq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) :
    ⟪r, M.toEuclideanLin r⟫_ℝ ≤ specMax M * ‖r‖ ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  have hcs : ⟪r, M.toEuclideanLin r⟫_ℝ ≤ ‖r‖ * ‖M.toEuclideanLin r‖ :=
    real_inner_le_norm r (M.toEuclideanLin r)
  have hop : ‖M.toEuclideanLin r‖ ≤ specMax M * ‖r‖ := by
    simpa [specMax_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using M.l2_opNorm_mulVec r
  calc
    ⟪r, M.toEuclideanLin r⟫_ℝ ≤ ‖r‖ * ‖M.toEuclideanLin r‖ := hcs
    _ ≤ ‖r‖ * (specMax M * ‖r‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg r)
    _ = specMax M * ‖r‖ ^ 2 := by ring

/-- Spectral norm squared is bounded above by squared Frobenius norm:
`specMax A ^ 2 ≤ frobNormSq A`. -/
theorem specMax_sq_le_frobNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    specMax A ^ 2 ≤ frobNormSq A := by
  rw [← specMax_mul_transpose, frobNormSq_eq_trace_mul_transpose]
  have hpsd : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self Aᵀ
  exact hpsd.l2_opNorm_le_trace

/-- Stable rank `‖A‖_F^2 / σ_max(A)^2` of a real matrix `A`. -/
noncomputable def stableRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  frobNormSq A / specMax A ^ 2

/-- Definitional formula for `Papers.arxiv_2607_16003.stableRank`. -/
theorem stableRank_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    stableRank A = frobNormSq A / specMax A ^ 2 :=
  rfl

/-- `Papers.arxiv_2607_16003.stableRank` is always nonnegative. -/
theorem stableRank_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ stableRank A :=
  div_nonneg (frobNormSq_nonneg A) (sq_nonneg _)

/-- For any nonzero matrix `A`, `1 ≤ stableRank A`. -/
theorem one_le_stableRank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    1 ≤ stableRank A := by
  rw [stableRank_def, one_le_div (sq_pos_of_pos (specMax_pos hA))]
  exact specMax_sq_le_frobNormSq A

end MatrixNorms

/-! ### 2. Coupling Condition and Spectral Matrix `T` -/

section CouplingAndSpectralMatrix

/-- The AABK coupling condition relating sampling probabilities `p`, row weights `w`, relaxation
parameter `α > 0`, and matrix `A`: `p_i w_i / ‖a_i‖^2 = α / ‖A‖_F^2` for every row `i`. -/
def IsCoupling {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p w : Fin m → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ (∀ i, 0 ≤ p i) ∧ (∑ i : Fin m, p i = 1) ∧ (∀ i, 0 ≤ w i) ∧
    ∀ i, p i * w i / ‖rowVec A i‖ ^ 2 = α / frobNormSq A

/-- Definitional equivalence for `Papers.arxiv_2607_16003.IsCoupling`. -/
theorem isCoupling_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p w : Fin m → ℝ) (α : ℝ) :
    IsCoupling A p w α ↔
      0 < α ∧ (∀ i, 0 ≤ p i) ∧ (∑ i : Fin m, p i = 1) ∧ (∀ i, 0 ≤ w i) ∧
        ∀ i, p i * w i / ‖rowVec A i‖ ^ 2 = α / frobNormSq A :=
  Iff.rfl

/-- Unfolding `simp` lemma for `Papers.arxiv_2607_16003.IsCoupling`. -/
@[simp, grind =]
theorem isCoupling_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p w : Fin m → ℝ) (α : ℝ) :
    IsCoupling A p w α ↔
      0 < α ∧ (∀ i, 0 ≤ p i) ∧ (∑ i : Fin m, p i = 1) ∧ (∀ i, 0 ≤ w i) ∧
        ∀ i, p i * w i / ‖rowVec A i‖ ^ 2 = α / frobNormSq A :=
  Iff.rfl

/-- Positivity of `α` from `IsCoupling`. -/
theorem IsCoupling.alpha_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p w : Fin m → ℝ} {α : ℝ}
    (h : IsCoupling A p w α) : 0 < α :=
  h.1

/-- Nonnegativity of sampling probabilities from `IsCoupling`. -/
theorem IsCoupling.prob_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p w : Fin m → ℝ} {α : ℝ}
    (h : IsCoupling A p w α) (i : Fin m) : 0 ≤ p i :=
  h.2.1 i

/-- Normalization of sampling probabilities from `IsCoupling`. -/
theorem IsCoupling.sum_prob {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p w : Fin m → ℝ} {α : ℝ}
    (h : IsCoupling A p w α) : ∑ i : Fin m, p i = 1 :=
  h.2.2.1

/-- Nonnegativity of row weights from `IsCoupling`. -/
theorem IsCoupling.weight_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p w : Fin m → ℝ}
    {α : ℝ} (h : IsCoupling A p w α) (i : Fin m) : 0 ≤ w i :=
  h.2.2.2.1 i

/-- Pointwise coupling identity from `IsCoupling`. -/
theorem IsCoupling.coupling_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p w : Fin m → ℝ} {α : ℝ}
    (h : IsCoupling A p w α) (i : Fin m) :
    p i * w i / ‖rowVec A i‖ ^ 2 = α / frobNormSq A :=
  h.2.2.2.2 i

/-- Any matrix and weight/probability pair satisfying `IsCoupling` has `m ≠ 0`. -/
theorem IsCoupling.neZero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p w : Fin m → ℝ} {α : ℝ}
    (h : IsCoupling A p w α) : NeZero m := by
  refine ⟨fun hm ↦ ?_⟩
  have hs := h.sum_prob
  subst hm
  simp at hs

private lemma IsCoupling.prob_mul_weight_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {p w : Fin m → ℝ} {α : ℝ} (h : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0)
    (i : Fin m) : 0 < p i * w i := by
  have : NeZero m := h.neZero
  have hfrob : 0 < frobNormSq A := frobNormSq_pos_of_forall_rowVec_ne_zero hrow
  have hrow_pos : 0 < ‖rowVec A i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hrow i))
  have hquot : 0 < p i * w i / ‖rowVec A i‖ ^ 2 := by
    rw [h.coupling_eq i]
    exact div_pos h.alpha_pos hfrob
  exact (div_pos_iff_of_pos_right hrow_pos).mp hquot

/-- Under `IsCoupling` with all rows nonzero, every sampling probability `p i` is strictly
positive. -/
theorem IsCoupling.prob_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p w : Fin m → ℝ} {α : ℝ}
    (h : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0) (i : Fin m) : 0 < p i := by
  have hmul : 0 < p i * w i := h.prob_mul_weight_pos hrow i
  exact (h.prob_nonneg i).lt_of_ne' fun hp0 ↦ by simp [hp0] at hmul

/-- Under `IsCoupling` with all rows nonzero, every row weight `w i` is strictly positive. -/
theorem IsCoupling.weight_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p w : Fin m → ℝ} {α : ℝ}
    (h : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0) (i : Fin m) : 0 < w i := by
  have hmul : 0 < p i * w i := h.prob_mul_weight_pos hrow i
  exact (h.weight_nonneg i).lt_of_ne' fun hw0 ↦ by simp [hw0] at hmul

/-- Diagonal-matrix equivalence for the coupling equation when all row norms are nonzero:
`P W D^{-2} = (α / ‖A‖_F^2) I` iff `p_i w_i / ‖a_i‖^2 = α / ‖A‖_F^2` for every `i`. -/
theorem diagonal_mul_diagonal_mul_inv_eq_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ i, rowVec A i ≠ 0) (p w : Fin m → ℝ) (α : ℝ) :
    Matrix.diagonal p * Matrix.diagonal w *
        (Matrix.diagonal (fun i ↦ ‖rowVec A i‖ ^ 2))⁻¹ =
      (α / frobNormSq A) • (1 : Matrix (Fin m) (Fin m) ℝ) ↔
      ∀ i, p i * w i / ‖rowVec A i‖ ^ 2 = α / frobNormSq A := by
  have hinv : (Matrix.diagonal (fun i : Fin m ↦ ‖rowVec A i‖ ^ 2))⁻¹ =
      Matrix.diagonal (fun i : Fin m ↦ (‖rowVec A i‖ ^ 2)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · have hne : ‖rowVec A i‖ ≠ 0 := norm_ne_zero_iff.mpr (hrow i)
      simp [mul_inv_cancel₀ (pow_ne_zero 2 hne)]
    · simp [hij]
  rw [hinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  constructor
  · intro heq i
    have hi := congrFun (congrFun heq i) i
    simpa [div_eq_mul_inv] using hi
  · intro h
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simpa [div_eq_mul_inv] using h i
    · simp [hij]

/-- Under `IsCoupling` with all rows nonzero, `P W D^{-2} = (α / ‖A‖_F^2) I`. -/
theorem IsCoupling.diagonal_mul_inv_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {p w : Fin m → ℝ} {α : ℝ} (h : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0) :
    Matrix.diagonal p * Matrix.diagonal w *
        (Matrix.diagonal (fun i ↦ ‖rowVec A i‖ ^ 2))⁻¹ =
      (α / frobNormSq A) • (1 : Matrix (Fin m) (Fin m) ℝ) :=
  (diagonal_mul_diagonal_mul_inv_eq_iff hrow p w α).mpr h.coupling_eq

/-- Uniform weights `w_i = α` with row-norm squared probabilities `p_i = ‖a_i‖^2 / ‖A‖_F^2`
satisfy `IsCoupling` whenever `[NeZero m]`, all rows are nonzero, and `0 < α`. -/
theorem isCoupling_uniform {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ i, rowVec A i ≠ 0) {α : ℝ} (hα : 0 < α) :
    IsCoupling A (fun i ↦ ‖rowVec A i‖ ^ 2 / frobNormSq A) (fun _ ↦ α) α := by
  have hfrob : 0 < frobNormSq A := frobNormSq_pos_of_forall_rowVec_ne_zero hrow
  refine ⟨hα, fun i ↦ div_nonneg (sq_nonneg _) hfrob.le, ?_, fun _ ↦ hα.le, fun i ↦ ?_⟩
  · rw [← Finset.sum_div, ← frobNormSq_def, div_self hfrob.ne']
  · have hrow_ne : ‖rowVec A i‖ ≠ 0 := norm_ne_zero_iff.mpr (hrow i)
    field_simp

/-- The spectral norm of a real diagonal matrix on a nonempty `Fin m` is the maximum of `|w i|`. -/
theorem specMax_diagonal {m : ℕ} [NeZero m] (w : Fin m → ℝ) :
    specMax (Matrix.diagonal w) = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |w i|) := by
  open scoped Matrix.Norms.L2Operator in
  rw [specMax_def, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |w i|) :=
      le_trans (abs_nonneg (w 0)) (Finset.le_sup' (fun i ↦ |w i|) (Finset.mem_univ 0))
    refine (pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun j ↦ |w j|) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm w i

/-- The AABK spectral matrix
`T = (1 / (2 τ)) W + (α / (2 ‖A‖_F^2)) (1 - 1 / τ) A Aᵀ`. -/
noncomputable def aabkMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) (α : ℝ) (τ : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / (2 * (τ : ℝ))) • Matrix.diagonal w +
    (α / (2 * frobNormSq A) * (1 - 1 / (τ : ℝ))) • (A * Aᵀ)

/-- Definitional formula for `Papers.arxiv_2607_16003.aabkMatrix`. -/
theorem aabkMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) (α : ℝ) (τ : ℕ) :
    aabkMatrix A w α τ =
      (1 / (2 * (τ : ℝ))) • Matrix.diagonal w +
        (α / (2 * frobNormSq A) * (1 - 1 / (τ : ℝ))) • (A * Aᵀ) :=
  rfl

/-- At `τ = 1`, `aabkMatrix A w α 1 = (1 / 2) • Matrix.diagonal w`. -/
@[simp, grind =]
theorem aabkMatrix_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) (α : ℝ) :
    aabkMatrix A w α 1 = (1 / 2 : ℝ) • Matrix.diagonal w := by
  simp [aabkMatrix_def]

/-- `aabkMatrix A w α τ` is symmetric (`IsHermitian`) for all `A`, `w`, `α`, `τ`. -/
theorem aabkMatrix_isHermitian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) (α : ℝ) (τ : ℕ) :
    (aabkMatrix A w α τ).IsHermitian := by
  have hdiag : (Matrix.diagonal w).IsHermitian := Matrix.isHermitian_diagonal w
  have hgram : (A * Aᵀ).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.isHermitian_conjTranspose_mul_self Aᵀ
  exact (hdiag.smul (IsSelfAdjoint.all _)).add (hgram.smul (IsSelfAdjoint.all _))

/-- For `0 < τ`, `0 ≤ α`, and `∀ i, 0 ≤ w i`, `aabkMatrix A w α τ` is positive semidefinite. -/
theorem aabkMatrix_posSemidef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    {α : ℝ} {τ : ℕ} (hτ : 0 < τ) (hα : 0 ≤ α) (hw : ∀ i, 0 ≤ w i) :
    (aabkMatrix A w α τ).PosSemidef := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hc₁ : 0 ≤ (1 / (2 * (τ : ℝ))) := by positivity
  have hτ_ge : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hsub : 0 ≤ 1 - 1 / (τ : ℝ) := sub_nonneg.mpr ((div_le_one hτ_pos).mpr hτ_ge)
  have hc₂ : 0 ≤ α / (2 * frobNormSq A) * (1 - 1 / (τ : ℝ)) :=
    mul_nonneg (div_nonneg hα (mul_nonneg zero_le_two (frobNormSq_nonneg A))) hsub
  have hdiag : (Matrix.diagonal w).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hw
  have hgram : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self Aᵀ
  exact (hdiag.smul hc₁).add (hgram.smul hc₂)

/-- For `[NeZero m]`, `0 < τ`, `0 ≤ α`, and `∀ i, 0 < w i`, `0 < specMax (aabkMatrix A w α τ)`. -/
theorem specMax_aabkMatrix_pos {m n : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    {w : Fin m → ℝ} {α : ℝ} {τ : ℕ} (hτ : 0 < τ) (hα : 0 ≤ α) (hw : ∀ i, 0 < w i) :
    0 < specMax (aabkMatrix A w α τ) := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hτ_ge : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hc₂ : 0 ≤ α / (2 * frobNormSq A) * (1 - 1 / (τ : ℝ)) :=
    mul_nonneg (div_nonneg hα (mul_nonneg zero_le_two (frobNormSq_nonneg A)))
      (sub_nonneg.mpr ((div_le_one hτ_pos).mpr hτ_ge))
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hentry : ⟪e₀, (aabkMatrix A w α τ).toEuclideanLin e₀⟫_ℝ =
      (1 / (2 * (τ : ℝ))) * w 0 +
        (α / (2 * frobNormSq A) * (1 - 1 / (τ : ℝ))) * ‖rowVec A 0‖ ^ 2 := by
    have hM : (aabkMatrix A w α τ).toEuclideanLin e₀ =
        WithLp.toLp 2 ((aabkMatrix A w α τ).col 0) := by
      change WithLp.toLp 2 ((aabkMatrix A w α τ) *ᵥ Pi.single 0 1) = _
      rw [Matrix.mulVec_single_one]
    rw [hM, PiLp.inner_apply]
    simp only [e₀, EuclideanSpace.single, PiLp.ofLp_single, RCLike.inner_apply, conj_trivial,
      Matrix.col_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    simp only [aabkMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, norm_rowVec_sq, ← sq]
  have hpos : 0 < ⟪e₀, (aabkMatrix A w α τ).toEuclideanLin e₀⟫_ℝ := by
    rw [hentry]
    have h1 : 0 < (1 / (2 * (τ : ℝ))) * w 0 := mul_pos (by positivity) (hw 0)
    have h2 : 0 ≤ (α / (2 * frobNormSq A) * (1 - 1 / (τ : ℝ))) * ‖rowVec A 0‖ ^ 2 :=
      mul_nonneg hc₂ (sq_nonneg _)
    linarith
  have hbound := inner_toEuclideanLin_le_specMax_mul_norm_sq (aabkMatrix A w α τ) e₀
  rw [he₀, one_pow, mul_one] at hbound
  exact hpos.trans_le hbound

end CouplingAndSpectralMatrix

/-! ### 3. Spectral Bound Lemma -/

section SpectralBound

/-- Spectral norm upper bound for `aabkMatrix`:
`σ_max(T) ≤ (1 / (2 τ)) σ_max(W) + (α / (2 ‖A‖_F^2)) (1 - 1 / τ) σ_max(A)^2`. -/
theorem specMax_aabkMatrix_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    {α : ℝ} {τ : ℕ} (hτ : 0 < τ) (hα : 0 ≤ α) :
    specMax (aabkMatrix A w α τ) ≤
      (1 / (2 * (τ : ℝ))) * specMax (Matrix.diagonal w) +
        (α / (2 * frobNormSq A)) * (1 - 1 / (τ : ℝ)) * specMax A ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hτ_ge : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hc₁ : 0 ≤ 1 / (2 * (τ : ℝ)) := by positivity
  have hc₂ : 0 ≤ α / (2 * frobNormSq A) * (1 - 1 / (τ : ℝ)) :=
    mul_nonneg (div_nonneg hα (mul_nonneg zero_le_two (frobNormSq_nonneg A)))
      (sub_nonneg.mpr ((div_le_one hτ_pos).mpr hτ_ge))
  rw [aabkMatrix_def, specMax_def]
  calc
    ‖(1 / (2 * (τ : ℝ))) • Matrix.diagonal w +
        (α / (2 * frobNormSq A) * (1 - 1 / (τ : ℝ))) • (A * Aᵀ)‖
      ≤ ‖(1 / (2 * (τ : ℝ))) • Matrix.diagonal w‖ +
          ‖(α / (2 * frobNormSq A) * (1 - 1 / (τ : ℝ))) • (A * Aᵀ)‖ := norm_add_le _ _
    _ = (1 / (2 * (τ : ℝ))) * specMax (Matrix.diagonal w) +
          (α / (2 * frobNormSq A) * (1 - 1 / (τ : ℝ))) * specMax (A * Aᵀ) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂,
          specMax_def, specMax_def]
    _ = (1 / (2 * (τ : ℝ))) * specMax (Matrix.diagonal w) +
          (α / (2 * frobNormSq A)) * (1 - 1 / (τ : ℝ)) * specMax A ^ 2 := by
        rw [specMax_mul_transpose]

/-- Exact spectral norm of `aabkMatrix` for uniform weights `w = fun _ ↦ α`:
`σ_max(T) = (α / (2 τ)) (1 + (τ - 1) σ_max(A)^2 / ‖A‖_F^2)`. -/
theorem specMax_aabkMatrix_uniform {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    {α : ℝ} {τ : ℕ} (hτ : 0 < τ) (hα : 0 ≤ α) (hA : A ≠ 0) :
    specMax (aabkMatrix A (fun _ ↦ α) α τ) =
      (α / (2 * (τ : ℝ))) * (1 + ((τ : ℝ) - 1) * specMax A ^ 2 / frobNormSq A) := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hτ_ne : (τ : ℝ) ≠ 0 := hτ_pos.ne'
  have hfrob : frobNormSq A ≠ 0 := (frobNormSq_pos hA).ne'
  have hdiag_norm : specMax (Matrix.diagonal (fun _ : Fin m ↦ α)) = α := by
    rw [specMax_diagonal]
    simp [abs_of_nonneg hα]
  have hrhs_eq :
      (1 / (2 * (τ : ℝ))) * specMax (Matrix.diagonal (fun _ : Fin m ↦ α)) +
        (α / (2 * frobNormSq A)) * (1 - 1 / (τ : ℝ)) * specMax A ^ 2 =
      (α / (2 * (τ : ℝ))) * (1 + ((τ : ℝ) - 1) * specMax A ^ 2 / frobNormSq A) := by
    rw [hdiag_norm]
    field_simp
  have hle : specMax (aabkMatrix A (fun _ ↦ α) α τ) ≤
      (α / (2 * (τ : ℝ))) * (1 + ((τ : ℝ) - 1) * specMax A ^ 2 / frobNormSq A) := by
    rw [← hrhs_eq]
    exact specMax_aabkMatrix_le A (fun _ ↦ α) hτ hα
  obtain ⟨v, hv_norm, hv_eig, _⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self Aᵀ
  have hAAt : (A * Aᵀ).toEuclideanLin v = specMax A ^ 2 • v := by
    open scoped Matrix.Norms.L2Operator in
    have hmul : Aᵀᴴ * Aᵀ = A * Aᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    have hnorm : ‖Aᵀ‖ = specMax A := by
      rw [← specMax_def, specMax_transpose]
    rw [hmul, hnorm] at hv_eig
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hv_eig
  have hdiag_v : (Matrix.diagonal (fun _ : Fin m ↦ α)).toEuclideanLin v = α • v := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hTv : (aabkMatrix A (fun _ ↦ α) α τ).toEuclideanLin v =
      ((1 / (2 * (τ : ℝ))) * α +
        (α / (2 * frobNormSq A) * (1 - 1 / (τ : ℝ))) * specMax A ^ 2) • v := by
    rw [aabkMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, hdiag_v, hAAt, smul_smul, smul_smul, add_smul]
  have hge : (α / (2 * (τ : ℝ))) * (1 + ((τ : ℝ) - 1) * specMax A ^ 2 / frobNormSq A) ≤
      specMax (aabkMatrix A (fun _ ↦ α) α τ) := by
    have hray := inner_toEuclideanLin_le_specMax_mul_norm_sq (aabkMatrix A (fun _ ↦ α) α τ) v
    rw [hTv, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
      mul_one] at hray
    have hcomb :
        (1 / (2 * (τ : ℝ))) * α +
          (α / (2 * frobNormSq A) * (1 - 1 / (τ : ℝ))) * specMax A ^ 2 =
        (α / (2 * (τ : ℝ))) * (1 + ((τ : ℝ) - 1) * specMax A ^ 2 / frobNormSq A) := by
      field_simp
    linarith
  exact le_antisymm hle hge

end SpectralBound

/-! ### 4. Monotone Acceleration in Batch Size -/

section MonotoneAcceleration

private lemma specMax_aabkMatrix_uniform_split {m n : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin n) ℝ} {α : ℝ} {τ : ℕ} (hτ : 0 < τ) (hα : 0 ≤ α) (hA : A ≠ 0) :
    specMax (aabkMatrix A (fun _ ↦ α) α τ) =
      (α / 2) * (specMax A ^ 2 / frobNormSq A +
        (1 - specMax A ^ 2 / frobNormSq A) / (τ : ℝ)) := by
  have hτ_ne : (τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hτ).ne'
  have hfrob : frobNormSq A ≠ 0 := (frobNormSq_pos hA).ne'
  rw [specMax_aabkMatrix_uniform hτ hα hA]
  field_simp
  ring

/-- For uniform weights `w = fun _ ↦ α`, `σ_max(T)` is antitone in the batch size `τ ≥ 1`. -/
theorem specMax_aabkMatrix_uniform_antitone {m n : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin n) ℝ} {α : ℝ} (hα : 0 ≤ α) (hA : A ≠ 0)
    {τ₁ τ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    specMax (aabkMatrix A (fun _ ↦ α) α τ₂) ≤ specMax (aabkMatrix A (fun _ ↦ α) α τ₁) := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  rw [specMax_aabkMatrix_uniform_split hτ₂ hα hA, specMax_aabkMatrix_uniform_split hτ₁ hα hA]
  have hfrob : 0 < frobNormSq A := frobNormSq_pos hA
  have hr : 0 ≤ 1 - specMax A ^ 2 / frobNormSq A :=
    sub_nonneg.mpr ((div_le_one hfrob).mpr (specMax_sq_le_frobNormSq A))
  have hinv : (τ₂ : ℝ)⁻¹ ≤ (τ₁ : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr hτ₁) (by exact_mod_cast hτ)
  have hdiv : (1 - specMax A ^ 2 / frobNormSq A) / (τ₂ : ℝ) ≤
      (1 - specMax A ^ 2 / frobNormSq A) / (τ₁ : ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv hr
  exact mul_le_mul_of_nonneg_left (add_le_add_right hdiv _) (div_nonneg hα zero_le_two)

/-- Sharp strict-monotonicity characterization for uniform weights: for `1 ≤ τ₁ < τ₂` and
`0 < α`, `A ≠ 0`, `σ_max(T(τ₂)) < σ_max(T(τ₁))` holds if and only if `σ_max(A)^2 < ‖A‖_F^2`. -/
theorem specMax_aabkMatrix_uniform_strictAnti_iff {m n : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin n) ℝ} {α : ℝ} (hα : 0 < α) (hA : A ≠ 0)
    {τ₁ τ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ < τ₂) :
    specMax (aabkMatrix A (fun _ ↦ α) α τ₂) < specMax (aabkMatrix A (fun _ ↦ α) α τ₁) ↔
      specMax A ^ 2 < frobNormSq A := by
  have hτ₂ : 0 < τ₂ := lt_trans hτ₁ hτ
  rw [specMax_aabkMatrix_uniform_split hτ₂ hα.le hA, specMax_aabkMatrix_uniform_split hτ₁ hα.le hA]
  have hfrob : 0 < frobNormSq A := frobNormSq_pos hA
  have hinv : (τ₂ : ℝ)⁻¹ < (τ₁ : ℝ)⁻¹ :=
    inv_strictAnti₀ (Nat.cast_pos.mpr hτ₁) (by exact_mod_cast hτ)
  have hdiff : 0 < (τ₁ : ℝ)⁻¹ - (τ₂ : ℝ)⁻¹ := sub_pos.mpr hinv
  have hα2 : 0 < α / 2 := div_pos hα zero_lt_two
  constructor
  · intro hlt
    have hlt1 : (1 - specMax A ^ 2 / frobNormSq A) * (τ₂ : ℝ)⁻¹ <
        (1 - specMax A ^ 2 / frobNormSq A) * (τ₁ : ℝ)⁻¹ := by
      have h1 := lt_of_mul_lt_mul_left hlt hα2.le
      simpa only [div_eq_mul_inv] using
        add_lt_add_iff_left (specMax A ^ 2 / frobNormSq A) |>.mp h1
    have hpos : 0 < (1 - specMax A ^ 2 / frobNormSq A) * ((τ₁ : ℝ)⁻¹ - (τ₂ : ℝ)⁻¹) := by
      linarith
    have hr : 0 < 1 - specMax A ^ 2 / frobNormSq A :=
      (mul_pos_iff_of_pos_right hdiff).mp hpos
    exact (div_lt_one hfrob).mp (sub_pos.mp hr)
  · intro hlt
    have hr : 0 < 1 - specMax A ^ 2 / frobNormSq A :=
      sub_pos.mpr ((div_lt_one hfrob).mpr hlt)
    have hdiv : (1 - specMax A ^ 2 / frobNormSq A) / (τ₂ : ℝ) <
        (1 - specMax A ^ 2 / frobNormSq A) / (τ₁ : ℝ) := by
      simpa only [div_eq_mul_inv] using mul_lt_mul_of_pos_left hinv hr
    exact mul_lt_mul_of_pos_left (add_lt_add_right hdiv _) hα2

/-- Asymptotic limit as `τ → ∞` of `σ_max(T)` for uniform weights:
`lim_{τ → ∞} σ_max(T) = α σ_max(A)^2 / (2 ‖A‖_F^2)`. -/
theorem tendsto_specMax_aabkMatrix_uniform {m n : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℝ) {α : ℝ} (hα : 0 ≤ α) (hA : A ≠ 0) :
    Tendsto (fun τ : ℕ ↦ specMax (aabkMatrix A (fun _ ↦ α) α τ)) atTop
      (𝓝 (α * specMax A ^ 2 / (2 * frobNormSq A))) := by
  have hev : (fun τ : ℕ ↦ specMax (aabkMatrix A (fun _ ↦ α) α τ)) =ᶠ[atTop]
      fun τ : ℕ ↦ (α / 2) * (specMax A ^ 2 / frobNormSq A +
        (1 - specMax A ^ 2 / frobNormSq A) / (τ : ℝ)) := by
    refine eventually_atTop.mpr ⟨1, fun τ hτ ↦ specMax_aabkMatrix_uniform_split hτ hα hA⟩
  refine Tendsto.congr' hev.symm ?_
  have hdiv : Tendsto (fun τ : ℕ ↦ (1 - specMax A ^ 2 / frobNormSq A) / (τ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun τ : ℕ ↦ (α / 2) * (specMax A ^ 2 / frobNormSq A +
      (1 - specMax A ^ 2 / frobNormSq A) / (τ : ℝ))) atTop
      (𝓝 ((α / 2) * (specMax A ^ 2 / frobNormSq A + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add hdiv)
  simpa only [add_zero, show (α / 2) * (specMax A ^ 2 / frobNormSq A) =
    α * specMax A ^ 2 / (2 * frobNormSq A) by ring] using hlim

/-- Ratio of the `τ = 1` value of `σ_max(T)` to its `τ → ∞` limit under uniform weights equals
`stableRank A = ‖A‖_F^2 / σ_max(A)^2`. -/
theorem uniform_stableRank_gain {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    {α : ℝ} (hα : 0 < α) (hA : A ≠ 0) :
    specMax (aabkMatrix A (fun _ ↦ α) α 1) / (α * specMax A ^ 2 / (2 * frobNormSq A)) =
      stableRank A := by
  rw [specMax_aabkMatrix_uniform (by omega) hα.le hA, stableRank_def]
  have hfrob : frobNormSq A ≠ 0 := (frobNormSq_pos hA).ne'
  have hspec : specMax A ≠ 0 := (specMax_pos hA).ne'
  simp only [Nat.cast_one, sub_self, zero_mul, zero_div, add_zero, mul_one]
  field_simp

/-- Under uniform weights, the contraction factor `1 - α γ / (4 σ_max(T))` is antitone in
`τ ≥ 1`. -/
theorem contraction_uniform_antitone {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hA : A ≠ 0)
    {τ₁ τ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    1 - α * γ / (4 * specMax (aabkMatrix A (fun _ ↦ α) α τ₂)) ≤
      1 - α * γ / (4 * specMax (aabkMatrix A (fun _ ↦ α) α τ₁)) := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  have hpos₂ : 0 < specMax (aabkMatrix A (fun _ ↦ α) α τ₂) :=
    specMax_aabkMatrix_pos A hτ₂ hα.le fun _ ↦ hα
  have hle : specMax (aabkMatrix A (fun _ ↦ α) α τ₂) ≤
      specMax (aabkMatrix A (fun _ ↦ α) α τ₁) :=
    specMax_aabkMatrix_uniform_antitone hα.le hA hτ₁ hτ
  have hdiv : α * γ / (4 * specMax (aabkMatrix A (fun _ ↦ α) α τ₁)) ≤
      α * γ / (4 * specMax (aabkMatrix A (fun _ ↦ α) α τ₂)) :=
    div_le_div_of_nonneg_left (mul_pos hα hγ).le (by positivity) (by linarith)
  linarith

/-- Certified spectral upper bound
`U(τ) = (1 / (2 τ)) σ_max(W) + (α / (2 ‖A‖_F^2)) (1 - 1 / τ) σ_max(A)^2`. -/
noncomputable def aabkSpectralUpperBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) (α : ℝ) (τ : ℕ) : ℝ :=
  (1 / (2 * (τ : ℝ))) * specMax (Matrix.diagonal w) +
    (α / (2 * frobNormSq A)) * (1 - 1 / (τ : ℝ)) * specMax A ^ 2

/-- Definitional formula for `Papers.arxiv_2607_16003.aabkSpectralUpperBound`. -/
theorem aabkSpectralUpperBound_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) (α : ℝ) (τ : ℕ) :
    aabkSpectralUpperBound A w α τ =
      (1 / (2 * (τ : ℝ))) * specMax (Matrix.diagonal w) +
        (α / (2 * frobNormSq A)) * (1 - 1 / (τ : ℝ)) * specMax A ^ 2 :=
  rfl

/-- `specMax (aabkMatrix A w α τ)` is bounded above by `aabkSpectralUpperBound A w α τ`. -/
theorem specMax_aabkMatrix_le_upperBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) {α : ℝ} {τ : ℕ} (hτ : 0 < τ) (hα : 0 ≤ α) :
    specMax (aabkMatrix A w α τ) ≤ aabkSpectralUpperBound A w α τ :=
  specMax_aabkMatrix_le A w hτ hα

private lemma aabkSpectralUpperBound_split {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) (α : ℝ) {τ : ℕ} (hτ : 0 < τ) :
    aabkSpectralUpperBound A w α τ =
      (α * specMax A ^ 2 / frobNormSq A) / 2 +
        (specMax (Matrix.diagonal w) - α * specMax A ^ 2 / frobNormSq A) / (2 * (τ : ℝ)) := by
  have hτ_ne : (τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hτ).ne'
  rw [aabkSpectralUpperBound_def]
  ring

/-- The certified upper bound `U(τ)` is antitone in `τ ≥ 1` whenever
`α σ_max(A)^2 / ‖A‖_F^2 ≤ σ_max(W)`. -/
theorem aabkSpectralUpperBound_antitone {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {w : Fin m → ℝ} {α : ℝ}
    (hcond : α * specMax A ^ 2 / frobNormSq A ≤ specMax (Matrix.diagonal w))
    {τ₁ τ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    aabkSpectralUpperBound A w α τ₂ ≤ aabkSpectralUpperBound A w α τ₁ := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  rw [aabkSpectralUpperBound_split A w α hτ₂, aabkSpectralUpperBound_split A w α hτ₁]
  have hcoeff : 0 ≤ specMax (Matrix.diagonal w) - α * specMax A ^ 2 / frobNormSq A :=
    sub_nonneg.mpr hcond
  have hinv : (2 * (τ₂ : ℝ))⁻¹ ≤ (2 * (τ₁ : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) (by gcongr)
  have hdiv : (specMax (Matrix.diagonal w) - α * specMax A ^ 2 / frobNormSq A) / (2 * (τ₂ : ℝ)) ≤
      (specMax (Matrix.diagonal w) - α * specMax A ^ 2 / frobNormSq A) / (2 * (τ₁ : ℝ)) := by
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hcoeff
  linarith

/-- Under `α σ_max(A)^2 / ‖A‖_F^2 ≤ σ_max(W)`, the upper-bound contraction factor
`1 - α γ / (4 U(τ))` is antitone in `τ ≥ 1`. -/
theorem contraction_upperBound_antitone {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {w : Fin m → ℝ} {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hA : A ≠ 0)
    (hcond : α * specMax A ^ 2 / frobNormSq A ≤ specMax (Matrix.diagonal w))
    {τ₁ τ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    1 - α * γ / (4 * aabkSpectralUpperBound A w α τ₂) ≤
      1 - α * γ / (4 * aabkSpectralUpperBound A w α τ₁) := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  have hdiag_pos : 0 < specMax (Matrix.diagonal w) := by
    have hlow : 0 < α * specMax A ^ 2 / frobNormSq A :=
      div_pos (mul_pos hα (sq_pos_of_pos (specMax_pos hA))) (frobNormSq_pos hA)
    exact hlow.trans_le hcond
  have hU_pos : 0 < aabkSpectralUpperBound A w α τ₂ := by
    rw [aabkSpectralUpperBound_def]
    have h1 : 0 < (1 / (2 * (τ₂ : ℝ))) * specMax (Matrix.diagonal w) :=
      mul_pos (by positivity) hdiag_pos
    have hτ_ge : (1 : ℝ) ≤ τ₂ := by exact_mod_cast hτ₂
    have h2 : 0 ≤ (α / (2 * frobNormSq A)) * (1 - 1 / (τ₂ : ℝ)) * specMax A ^ 2 :=
      mul_nonneg (mul_nonneg (div_nonneg hα.le (mul_nonneg zero_le_two (frobNormSq_nonneg A)))
        (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hτ₂)).mpr hτ_ge))) (sq_nonneg _)
    linarith
  have hU_le : aabkSpectralUpperBound A w α τ₂ ≤ aabkSpectralUpperBound A w α τ₁ :=
    aabkSpectralUpperBound_antitone hcond hτ₁ hτ
  have hdiv : α * γ / (4 * aabkSpectralUpperBound A w α τ₁) ≤
      α * γ / (4 * aabkSpectralUpperBound A w α τ₂) :=
    div_le_div_of_nonneg_left (mul_pos hα hγ).le (by positivity) (by linarith)
  linarith

/-- Noise-aware optimal sampling probabilities `p_i^{opt} = σ_i ‖a_i‖ / ∑_j σ_j ‖a_j‖`. -/
noncomputable def noiseOptProb {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin m → ℝ) (i : Fin m) : ℝ :=
  σ i * ‖rowVec A i‖ / ∑ j : Fin m, σ j * ‖rowVec A j‖

/-- Definitional formula for `Papers.arxiv_2607_16003.noiseOptProb`. -/
theorem noiseOptProb_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin m → ℝ) (i : Fin m) :
    noiseOptProb A σ i = σ i * ‖rowVec A i‖ / ∑ j : Fin m, σ j * ‖rowVec A j‖ :=
  rfl

/-- Noise-aware optimal row weights `w_i^{opt} = (α S / ‖A‖_F^2) (‖a_i‖ / σ_i)`. -/
noncomputable def noiseOptWeight {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin m → ℝ) (α : ℝ) (i : Fin m) : ℝ :=
  (α * (∑ j : Fin m, σ j * ‖rowVec A j‖) / frobNormSq A) * (‖rowVec A i‖ / σ i)

/-- Definitional formula for `Papers.arxiv_2607_16003.noiseOptWeight`. -/
theorem noiseOptWeight_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin m → ℝ) (α : ℝ) (i : Fin m) :
    noiseOptWeight A σ α i =
      (α * (∑ j : Fin m, σ j * ‖rowVec A j‖) / frobNormSq A) * (‖rowVec A i‖ / σ i) :=
  rfl

private lemma sum_noise_mul_rowVec_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {σ : Fin m → ℝ} (hA : A ≠ 0) (hσ : ∀ i, 0 < σ i) :
    0 < ∑ j : Fin m, σ j * ‖rowVec A j‖ := by
  have hrow_exists : ∃ i₀ : Fin m, rowVec A i₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hA
    ext i j
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) (hnone i)
    simpa using hi
  obtain ⟨i₀, hi₀⟩ := hrow_exists
  have hterm : 0 < σ i₀ * ‖rowVec A i₀‖ := mul_pos (hσ i₀) (norm_pos_iff.mpr hi₀)
  refine hterm.trans_le (Finset.single_le_sum (f := fun j ↦ σ j * ‖rowVec A j‖) ?_
    (Finset.mem_univ i₀))
  intro j _
  exact mul_nonneg (hσ j).le (norm_nonneg _)

/-- Optimal noise-aware probabilities and weights satisfy `IsCoupling` when `[NeZero m]`, all rows
are nonzero, `∀ i, 0 < σ i`, and `0 < α`. -/
theorem isCoupling_noiseOpt {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    {σ : Fin m → ℝ} {α : ℝ} (hrow : ∀ i, rowVec A i ≠ 0) (hσ : ∀ i, 0 < σ i) (hα : 0 < α) :
    IsCoupling A (noiseOptProb A σ) (noiseOptWeight A σ α) α := by
  have hA : A ≠ 0 := ne_zero_of_forall_rowVec_ne_zero hrow
  have hS : 0 < ∑ j : Fin m, σ j * ‖rowVec A j‖ := sum_noise_mul_rowVec_pos hA hσ
  have hfrob : 0 < frobNormSq A := frobNormSq_pos hA
  refine ⟨hα, fun i ↦ div_nonneg (mul_nonneg (hσ i).le (norm_nonneg _)) hS.le, ?_,
    fun i ↦ mul_nonneg (div_nonneg (mul_nonneg hα.le hS.le) hfrob.le)
      (div_nonneg (norm_nonneg _) (hσ i).le), fun i ↦ ?_⟩
  · simp only [noiseOptProb_def, ← Finset.sum_div, div_self hS.ne']
  · have hrow_ne : ‖rowVec A i‖ ≠ 0 := norm_ne_zero_iff.mpr (hrow i)
    have hσ_ne : σ i ≠ 0 := (hσ i).ne'
    have hS_ne : (∑ j : Fin m, σ j * ‖rowVec A j‖) ≠ 0 := hS.ne'
    have hfrob_ne : frobNormSq A ≠ 0 := hfrob.ne'
    rw [noiseOptProb_def, noiseOptWeight_def]
    field_simp

/-- Optimal noise-aware weights automatically satisfy `α ≤ σ_max(W^{opt})`. -/
theorem alpha_le_specMax_diagonal_noiseOptWeight {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {σ : Fin m → ℝ} {α : ℝ} (hA : A ≠ 0) (hσ : ∀ i, 0 < σ i) (hα : 0 ≤ α) :
    α ≤ specMax (Matrix.diagonal (noiseOptWeight A σ α)) := by
  have : NeZero m := neZero_rows_of_ne_zero hA
  have hS : 0 < ∑ j : Fin m, σ j * ‖rowVec A j‖ := sum_noise_mul_rowVec_pos hA hσ
  have hfrob : 0 < frobNormSq A := frobNormSq_pos hA
  have hw_nn : ∀ i, 0 ≤ noiseOptWeight A σ α i := fun i ↦
    mul_nonneg (div_nonneg (mul_nonneg hα hS.le) hfrob.le) (div_nonneg (norm_nonneg _) (hσ i).le)
  have hw_le (j : Fin m) :
      noiseOptWeight A σ α j ≤ specMax (Matrix.diagonal (noiseOptWeight A σ α)) := by
    rw [specMax_diagonal]
    calc
      noiseOptWeight A σ α j = |noiseOptWeight A σ α j| := (abs_of_nonneg (hw_nn j)).symm
      _ ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ |noiseOptWeight A σ α i| :=
          Finset.le_sup' (fun i ↦ |noiseOptWeight A σ α i|) (Finset.mem_univ j)
  have hsum_le : ∑ j : Fin m, (σ j * ‖rowVec A j‖) * noiseOptWeight A σ α j ≤
      ∑ j : Fin m, (σ j * ‖rowVec A j‖) * specMax (Matrix.diagonal (noiseOptWeight A σ α)) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hw_le j)
      (mul_nonneg (hσ j).le (norm_nonneg _))
  have hlhs : ∑ j : Fin m, (σ j * ‖rowVec A j‖) * noiseOptWeight A σ α j =
      α * ∑ j : Fin m, σ j * ‖rowVec A j‖ := by
    have hterm (j : Fin m) :
        (σ j * ‖rowVec A j‖) * noiseOptWeight A σ α j =
          (α * (∑ k : Fin m, σ k * ‖rowVec A k‖) / frobNormSq A) * ‖rowVec A j‖ ^ 2 := by
      have hσ_ne : σ j ≠ 0 := (hσ j).ne'
      rw [noiseOptWeight_def]
      field_simp
    simp_rw [hterm, ← Finset.mul_sum, ← frobNormSq_def]
    have hfrob_ne : frobNormSq A ≠ 0 := hfrob.ne'
    field_simp
  have hrhs :
      ∑ j : Fin m, (σ j * ‖rowVec A j‖) * specMax (Matrix.diagonal (noiseOptWeight A σ α)) =
        (∑ j : Fin m, σ j * ‖rowVec A j‖) * specMax (Matrix.diagonal (noiseOptWeight A σ α)) := by
    rw [← Finset.sum_mul]
  rw [hlhs, hrhs, mul_comm α] at hsum_le
  exact le_of_mul_le_mul_left hsum_le hS

/-- Optimal noise-aware weights satisfy `α σ_max(A)^2 / ‖A‖_F^2 ≤ σ_max(W^{opt})`
unconditionally. -/
theorem alpha_mul_specMax_sq_div_frob_le_specMax_diagonal_noiseOptWeight {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {σ : Fin m → ℝ} {α : ℝ}
    (hA : A ≠ 0) (hσ : ∀ i, 0 < σ i) (hα : 0 ≤ α) :
    α * specMax A ^ 2 / frobNormSq A ≤ specMax (Matrix.diagonal (noiseOptWeight A σ α)) := by
  have hfrob : 0 < frobNormSq A := frobNormSq_pos hA
  have hle : α * specMax A ^ 2 / frobNormSq A ≤ α := by
    rw [div_le_iff₀ hfrob]
    exact mul_le_mul_of_nonneg_left (specMax_sq_le_frobNormSq A) hα
  exact hle.trans (alpha_le_specMax_diagonal_noiseOptWeight hA hσ hα)

/-- The certified spectral upper bound `U(τ)` for optimal noise-aware weights is unconditionally
antitone in `τ ≥ 1`. -/
theorem aabkSpectralUpperBound_noiseOpt_antitone {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {σ : Fin m → ℝ} {α : ℝ}
    (hA : A ≠ 0) (hσ : ∀ i, 0 < σ i) (hα : 0 ≤ α)
    {τ₁ τ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    aabkSpectralUpperBound A (noiseOptWeight A σ α) α τ₂ ≤
      aabkSpectralUpperBound A (noiseOptWeight A σ α) α τ₁ :=
  aabkSpectralUpperBound_antitone
    (alpha_mul_specMax_sq_div_frob_le_specMax_diagonal_noiseOptWeight hA hσ hα) hτ₁ hτ

/-- The upper-bound contraction factor `1 - α γ / (4 U(τ))` for optimal noise-aware weights is
unconditionally antitone in `τ ≥ 1`. -/
theorem contraction_noiseOpt_upperBound_antitone {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {σ : Fin m → ℝ} {α γ : ℝ}
    (hA : A ≠ 0) (hσ : ∀ i, 0 < σ i) (hα : 0 < α) (hγ : 0 < γ)
    {τ₁ τ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    1 - α * γ / (4 * aabkSpectralUpperBound A (noiseOptWeight A σ α) α τ₂) ≤
      1 - α * γ / (4 * aabkSpectralUpperBound A (noiseOptWeight A σ α) α τ₁) :=
  contraction_upperBound_antitone hα hγ hA
    (alpha_mul_specMax_sq_div_frob_le_specMax_diagonal_noiseOptWeight hA hσ hα.le) hτ₁ hτ

end MonotoneAcceleration

/-! ### 5. Lagrange Minimization and Optimal Noise-Aware Weighting -/

section OptimalWeights

private lemma lagrange_sum_div_identity {m : ℕ} {c p : Fin m → ℝ}
    (hc : ∀ i, 0 < c i) (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin m, p i = 1) :
    let S := ∑ j : Fin m, Real.sqrt (c j)
    ∑ i : Fin m, c i / p i - S ^ 2 =
      ∑ i : Fin m, (Real.sqrt (c i) - S * p i) ^ 2 / p i := by
  intro S
  have hterm (i : Fin m) :
      (Real.sqrt (c i) - S * p i) ^ 2 / p i =
        c i / p i - 2 * S * Real.sqrt (c i) + S ^ 2 * p i := by
    have hp_ne : p i ≠ 0 := (hp i).ne'
    have hsq : Real.sqrt (c i) ^ 2 = c i := Real.sq_sqrt (hc i).le
    field_simp
    linear_combination hsq
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  have hS : ∑ i : Fin m, Real.sqrt (c i) = S := rfl
  rw [hS]
  ring

/-- Lagrange-multiplier minimization of `∑ c_i / p_i` over the open simplex:
`(∑ √c_i)^2 ≤ ∑ c_i / p_i`. -/
theorem lagrange_sum_div_min {m : ℕ} {c p : Fin m → ℝ}
    (hc : ∀ i, 0 < c i) (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin m, p i = 1) :
    (∑ i : Fin m, Real.sqrt (c i)) ^ 2 ≤ ∑ i : Fin m, c i / p i := by
  have hid := lagrange_sum_div_identity hc hp hsum
  have hnn : 0 ≤ ∑ i : Fin m,
      (Real.sqrt (c i) - (∑ j : Fin m, Real.sqrt (c j)) * p i) ^ 2 / p i :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hp i).le
  linarith

/-- Equality characterization in `Papers.arxiv_2607_16003.lagrange_sum_div_min`: equality holds if
and only if `p_i = √c_i / ∑_j √c_j` for every `i`. -/
theorem lagrange_sum_div_min_eq_iff {m : ℕ} [NeZero m] {c p : Fin m → ℝ}
    (hc : ∀ i, 0 < c i) (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin m, p i = 1) :
    (∑ i : Fin m, Real.sqrt (c i)) ^ 2 = ∑ i : Fin m, c i / p i ↔
      ∀ i : Fin m, p i = Real.sqrt (c i) / ∑ j : Fin m, Real.sqrt (c j) := by
  set S : ℝ := ∑ j : Fin m, Real.sqrt (c j)
  have hS : 0 < S :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (hc 0))
      (Finset.single_le_sum (fun j _ ↦ Real.sqrt_nonneg (c j)) (Finset.mem_univ 0))
  have hid := lagrange_sum_div_identity hc hp hsum
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (Real.sqrt (c i) - S * p i) ^ 2 / p i := fun i _ ↦
    div_nonneg (sq_nonneg _) (hp i).le
  rw [eq_comm, ← sub_eq_zero, hid, Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := div_eq_zero_iff.mp (h i (Finset.mem_univ i))
    have hsub : Real.sqrt (c i) - S * p i = 0 :=
      sq_eq_zero_iff.mp (hi.resolve_right (hp i).ne')
    exact eq_div_of_mul_eq hS.ne' (by linarith)
  · have hsub : Real.sqrt (c i) - S * p i = 0 := by
      rw [h i, mul_div_cancel₀ _ hS.ne', sub_self]
    simp [hsub]

/-- Noise prefactor `C_noise = Tr(P W^2 Σ D^{-2}) = ∑ i, p_i w_i^2 σ_i^2 / ‖a_i‖^2`. -/
noncomputable def noiseConst {m n : ℕ} (p w : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, p i * (w i) ^ 2 * (σ i) ^ 2 / ‖rowVec A i‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2607_16003.noiseConst`. -/
theorem noiseConst_def {m n : ℕ} (p w : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin m → ℝ) :
    noiseConst p w A σ = ∑ i : Fin m, p i * (w i) ^ 2 * (σ i) ^ 2 / ‖rowVec A i‖ ^ 2 :=
  rfl

/-- `noiseConst p w A σ` is nonnegative when `∀ i, 0 ≤ p i`. -/
theorem noiseConst_nonneg {m n : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (w : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (σ : Fin m → ℝ) :
    0 ≤ noiseConst p w A σ :=
  Finset.sum_nonneg fun i _ ↦
    div_nonneg (mul_nonneg (mul_nonneg (hp i) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)

/-- Under `IsCoupling A p w α`, `C_noise = (α / ‖A‖_F^2) Tr(W Σ)`. -/
theorem noiseConst_eq_alpha_div_frob_mul_trace {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {p w σ : Fin m → ℝ} {α : ℝ} (h : IsCoupling A p w α) :
    noiseConst p w A σ =
      (α / frobNormSq A) * (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace := by
  rw [noiseConst_def, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := h.coupling_eq i
  calc
    p i * w i ^ 2 * σ i ^ 2 / ‖rowVec A i‖ ^ 2
      = (p i * w i / ‖rowVec A i‖ ^ 2) * (w i * σ i ^ 2) := by ring
    _ = (α / frobNormSq A) * (w i * σ i ^ 2) := by rw [hc]

/-- Under `IsCoupling` with nonzero rows and at least one nonzero noise `0 < σ i`,
`0 < noiseConst p w A σ`. -/
theorem noiseConst_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p w σ : Fin m → ℝ} {α : ℝ}
    (h : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0) (hσ : ∃ i, 0 < σ i) :
    0 < noiseConst p w A σ := by
  obtain ⟨i₀, hi₀⟩ := hσ
  have hterm : 0 < p i₀ * (w i₀) ^ 2 * (σ i₀) ^ 2 / ‖rowVec A i₀‖ ^ 2 :=
    div_pos (mul_pos (mul_pos (h.prob_pos hrow i₀) (sq_pos_of_pos (h.weight_pos hrow i₀)))
      (sq_pos_of_pos hi₀)) (sq_pos_of_pos (norm_pos_iff.mpr (hrow i₀)))
  rw [noiseConst_def]
  refine hterm.trans_le (Finset.single_le_sum
    (f := fun i ↦ p i * (w i) ^ 2 * (σ i) ^ 2 / ‖rowVec A i‖ ^ 2) ?_ (Finset.mem_univ i₀))
  intro i _
  exact div_nonneg (mul_nonneg (mul_nonneg (h.prob_nonneg i) (sq_nonneg _)) (sq_nonneg _))
    (sq_nonneg _)

/-- Closed form for `noiseConst` under uniform weights `w = fun _ ↦ α` and
`p_i = ‖a_i‖^2 / ‖A‖_F^2`: `C_noise^{uni} = (α^2 / ‖A‖_F^2) ∑ σ_i^2`. -/
theorem noiseConst_uniform {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ i, rowVec A i ≠ 0) (α : ℝ) (σ : Fin m → ℝ) :
    noiseConst (fun i ↦ ‖rowVec A i‖ ^ 2 / frobNormSq A) (fun _ ↦ α) A σ =
      (α ^ 2 / frobNormSq A) * ∑ i : Fin m, (σ i) ^ 2 := by
  rw [noiseConst_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow_ne : ‖rowVec A i‖ ≠ 0 := norm_ne_zero_iff.mpr (hrow i)
  field_simp

/-- Closed form for `noiseConst` under optimal noise-aware weights:
`C_noise^{opt} = (α^2 / ‖A‖_F^4) (∑ σ_i ‖a_i‖)^2`. -/
theorem noiseConst_noiseOpt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ i, rowVec A i ≠ 0) {σ : Fin m → ℝ} (hσ : ∀ i, 0 ≤ σ i) (α : ℝ) :
    noiseConst (noiseOptProb A σ) (noiseOptWeight A σ α) A σ =
      (α ^ 2 / (frobNormSq A) ^ 2) * (∑ i : Fin m, σ i * ‖rowVec A i‖) ^ 2 := by
  rcases eq_or_ne (∑ j : Fin m, σ j * ‖rowVec A j‖) 0 with hS0 | hSne
  · have hzero : ∀ i : Fin m, σ i * ‖rowVec A i‖ = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hσ j) (norm_nonneg _)).mp hS0
        i (Finset.mem_univ i)
    have hprob0 : ∀ i : Fin m, noiseOptProb A σ i = 0 := fun i ↦ by
      rw [noiseOptProb_def, hzero i, zero_div]
    simp [noiseConst_def, hprob0, hS0]
  · let S : ℝ := ∑ j : Fin m, σ j * ‖rowVec A j‖
    have hm_ne : m ≠ 0 := by
      rintro rfl
      exact hSne (by simp)
    have : NeZero m := ⟨hm_ne⟩
    have hfrob_ne : frobNormSq A ≠ 0 := (frobNormSq_pos_of_forall_rowVec_ne_zero hrow).ne'
    have hterm (i : Fin m) :
        noiseOptProb A σ i * (noiseOptWeight A σ α i) ^ 2 * (σ i) ^ 2 / ‖rowVec A i‖ ^ 2 =
          (α ^ 2 / (frobNormSq A) ^ 2) * S * (σ i * ‖rowVec A i‖) := by
      rcases eq_or_ne (σ i) 0 with hσ0 | hσ_ne
      · simp [noiseOptProb_def, noiseOptWeight_def, hσ0]
      · have hrow_ne : ‖rowVec A i‖ ≠ 0 := norm_ne_zero_iff.mpr (hrow i)
        rw [noiseOptProb_def, noiseOptWeight_def]
        dsimp only [S]
        field_simp
    rw [noiseConst_def]
    simp_rw [hterm, ← Finset.mul_sum]
    change (α ^ 2 / (frobNormSq A) ^ 2) * S * S = (α ^ 2 / (frobNormSq A) ^ 2) * S ^ 2
    ring

/-- Optimality of the noise-aware weights over all admissible couplings:
`C_noise^{opt} ≤ C_noise(p, w)`. -/
theorem noiseConst_noiseOpt_le_of_isCoupling {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {p w σ : Fin m → ℝ} {α : ℝ} (h : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0)
    (hσ : ∀ i, 0 < σ i) :
    noiseConst (noiseOptProb A σ) (noiseOptWeight A σ α) A σ ≤ noiseConst p w A σ := by
  have : NeZero m := h.neZero
  have hfrob : 0 < frobNormSq A := frobNormSq_pos_of_forall_rowVec_ne_zero hrow
  have hfrob_ne : frobNormSq A ≠ 0 := hfrob.ne'
  rw [noiseConst_noiseOpt hrow (fun i ↦ (hσ i).le) α, noiseConst_def]
  have hrewrite :
      ∑ i : Fin m, p i * (w i) ^ 2 * (σ i) ^ 2 / ‖rowVec A i‖ ^ 2 =
        (α ^ 2 / (frobNormSq A) ^ 2) *
          ∑ i : Fin m, (σ i * ‖rowVec A i‖) ^ 2 / p i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp_ne : p i ≠ 0 := (h.prob_pos hrow i).ne'
    have hrow_ne : ‖rowVec A i‖ ≠ 0 := norm_ne_zero_iff.mpr (hrow i)
    have hw_eq : w i = α * ‖rowVec A i‖ ^ 2 / (p i * frobNormSq A) := by
      have hc := h.coupling_eq i
      field_simp at hc ⊢
      linarith
    rw [hw_eq]
    field_simp
  rw [hrewrite]
  have hc_pos : ∀ i : Fin m, 0 < (σ i * ‖rowVec A i‖) ^ 2 := fun i ↦
    sq_pos_of_pos (mul_pos (hσ i) (norm_pos_iff.mpr (hrow i)))
  have hlag := lagrange_sum_div_min hc_pos (h.prob_pos hrow) h.sum_prob
  have hsqrt : ∀ i : Fin m, Real.sqrt ((σ i * ‖rowVec A i‖) ^ 2) = σ i * ‖rowVec A i‖ := fun i ↦
    Real.sqrt_sq (mul_nonneg (hσ i).le (norm_nonneg _))
  simp_rw [hsqrt] at hlag
  exact mul_le_mul_of_nonneg_left hlag (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Noise-aware optimal weighting never exceeds uniform weighting:
`C_noise^{opt} ≤ C_noise^{uni}`. -/
theorem noiseConst_noiseOpt_le_uniform {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ i, rowVec A i ≠ 0) {σ : Fin m → ℝ} (hσ : ∀ i, 0 ≤ σ i) (α : ℝ) :
    noiseConst (noiseOptProb A σ) (noiseOptWeight A σ α) A σ ≤
      noiseConst (fun i ↦ ‖rowVec A i‖ ^ 2 / frobNormSq A) (fun _ ↦ α) A σ := by
  rw [noiseConst_noiseOpt hrow hσ α, noiseConst_uniform hrow α σ]
  rcases eq_or_ne m 0 with rfl | hm_ne
  · simp
  · have : NeZero m := ⟨hm_ne⟩
    have hfrob : 0 < frobNormSq A := frobNormSq_pos_of_forall_rowVec_ne_zero hrow
    have hcs : (∑ i : Fin m, σ i * ‖rowVec A i‖) ^ 2 ≤
        (∑ i : Fin m, (σ i) ^ 2) * frobNormSq A := by
      simpa only [frobNormSq_def] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) σ (fun i ↦ ‖rowVec A i‖)
    calc
      (α ^ 2 / (frobNormSq A) ^ 2) * (∑ i : Fin m, σ i * ‖rowVec A i‖) ^ 2
        ≤ (α ^ 2 / (frobNormSq A) ^ 2) * ((∑ i : Fin m, (σ i) ^ 2) * frobNormSq A) :=
          mul_le_mul_of_nonneg_left hcs (div_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (α ^ 2 / frobNormSq A) * ∑ i : Fin m, (σ i) ^ 2 := by
          have hfrob_ne : frobNormSq A ≠ 0 := hfrob.ne'
          field_simp

/-- Sharp equality condition comparing noise-aware and uniform weighting: for `σ ≥ 0`,
nonzero rows, `0 < α`, and `[NeZero m]`, `C_noise^{opt} = C_noise^{uni}` if and only if
`∃ c ≥ 0, ∀ i, σ i = c * ‖rowVec A i‖`. -/
theorem noiseConst_noiseOpt_eq_uniform_iff {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ i, rowVec A i ≠ 0) {σ : Fin m → ℝ} (hσ : ∀ i, 0 ≤ σ i) {α : ℝ} (hα : 0 < α) :
    noiseConst (noiseOptProb A σ) (noiseOptWeight A σ α) A σ =
        noiseConst (fun i ↦ ‖rowVec A i‖ ^ 2 / frobNormSq A) (fun _ ↦ α) A σ ↔
      ∃ c ≥ 0, ∀ i : Fin m, σ i = c * ‖rowVec A i‖ := by
  have hfrob : 0 < frobNormSq A := frobNormSq_pos_of_forall_rowVec_ne_zero hrow
  have hfrob_ne : frobNormSq A ≠ 0 := hfrob.ne'
  rw [noiseConst_noiseOpt hrow hσ α, noiseConst_uniform hrow α σ]
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 σ
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ ‖rowVec A i‖)
  have huv : ⟪u, v⟫_ℝ = ∑ i : Fin m, σ i * ‖rowVec A i‖ := by
    simp [u, v, PiLp.inner_apply, mul_comm]
  have hu_sq : ‖u‖ ^ 2 = ∑ i : Fin m, (σ i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u, Real.norm_eq_abs, sq_abs]
  have hv_sq : ‖v‖ ^ 2 = frobNormSq A := by
    rw [EuclideanSpace.norm_sq_eq, frobNormSq_def]
    simp [v]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ by
    rw [hv0, norm_zero, zero_pow two_ne_zero] at hv_sq
    linarith
  have huv_nn : 0 ≤ ⟪u, v⟫_ℝ := by
    rw [huv]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hσ i) (norm_nonneg _)
  have heq_cs :
      (α ^ 2 / (frobNormSq A) ^ 2) * (∑ i : Fin m, σ i * ‖rowVec A i‖) ^ 2 =
          (α ^ 2 / frobNormSq A) * ∑ i : Fin m, (σ i) ^ 2 ↔
        ⟪u, v⟫_ℝ = ‖u‖ * ‖v‖ := by
    have hcoeff : 0 < α ^ 2 / (frobNormSq A) ^ 2 := div_pos (sq_pos_of_pos hα) (sq_pos_of_pos hfrob)
    have hrhs_eq : (α ^ 2 / frobNormSq A) * ∑ i : Fin m, (σ i) ^ 2 =
        (α ^ 2 / (frobNormSq A) ^ 2) * (‖u‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, hu_sq, hv_sq]
      field_simp
    rw [← huv, hrhs_eq, mul_right_inj' hcoeff.ne', sq_eq_sq₀ huv_nn (mul_nonneg (norm_nonneg _)
      (norm_nonneg _))]
  rw [heq_cs, inner_eq_norm_mul_iff_real]
  constructor
  · intro hvec
    refine ⟨‖u‖ / ‖v‖, div_nonneg (norm_nonneg _) hv_pos.le, fun i ↦ ?_⟩
    have hi := congrFun (congrArg WithLp.ofLp hvec) i
    have hi' : ‖v‖ * σ i = ‖u‖ * ‖rowVec A i‖ := by
      simpa only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, u, v] using hi
    rw [div_mul_eq_mul_div, eq_div_iff hv_pos.ne']
    linarith
  · rintro ⟨c, hc_nn, hc_eq⟩
    have hu_eq : u = c • v := by
      ext i
      simpa [u, v, smul_eq_mul] using hc_eq i
    rw [hu_eq, norm_smul, Real.norm_of_nonneg hc_nn, mul_smul]
    exact smul_comm ‖v‖ c v

end OptimalWeights

/-! ### 6. Statement-Discrepancy Counterexamples on `Fin 2` -/

section ErrataWitnesses

/-- Counterexample to unconditional strict monotonicity in `\label{prop:taumono}`(1): for the
rank-1 `2 × 2` matrix with nonzero rows `![![1, 0], ![1, 0]]`, `σ_max(T)` is constant equal to
`α / 2` for every `τ ≥ 1`, so `¬ (σ_max(T(2)) < σ_max(T(1)))`. -/
theorem specMax_aabkMatrix_uniform_const_rank_one_fin_two {α : ℝ} (hα : 0 < α) {τ : ℕ}
    (hτ : 1 ≤ τ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j : Fin 2 ↦ if j = 0 then 1 else 0
    (∀ i, rowVec A i ≠ 0) ∧
      specMax (aabkMatrix A (fun _ ↦ α) α τ) = α / 2 ∧
      ¬ specMax (aabkMatrix A (fun _ ↦ α) α 2) < specMax (aabkMatrix A (fun _ ↦ α) α 1) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j : Fin 2 ↦ if j = 0 then 1 else 0
  have hrow : ∀ i : Fin 2, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [A] at h00
  have hfrob : frobNormSq A = 2 := by
    rw [frobNormSq_eq_sum_sq]
    simp [A]
  have hspec_le : specMax A ^ 2 ≤ 2 := by
    rw [← hfrob]
    exact specMax_sq_le_frobNormSq A
  have hspec_ge : 2 ≤ specMax A ^ 2 := by
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hx : ‖x‖ = 1 := by simp [x]
    have hAx : A.toEuclideanLin x = WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      ext i
      simp [A, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hnormAx : ‖A.toEuclideanLin x‖ ^ 2 = 2 := by
      rw [hAx, EuclideanSpace.norm_sq_eq]
      simp
    have hle := inner_toEuclideanLin_le_specMax_mul_norm_sq (Aᵀ * A) x
    have hquad : ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ = ‖A.toEuclideanLin x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have h := A.inner_toEuclideanLin_toEuclideanLin 1 x
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using h.symm
    have hAtA : specMax (Aᵀ * A) = specMax A ^ 2 := by
      have h := specMax_mul_transpose Aᵀ
      rwa [Matrix.transpose_transpose, specMax_transpose] at h
    rw [hquad, hnormAx, hAtA, hx, one_pow, mul_one] at hle
    exact hle
  have hspec_sq : specMax A ^ 2 = 2 := le_antisymm hspec_le hspec_ge
  have hA : A ≠ 0 := ne_zero_of_forall_rowVec_ne_zero hrow
  have hval (k : ℕ) (hk : 1 ≤ k) : specMax (aabkMatrix A (fun _ ↦ α) α k) = α / 2 := by
    rw [specMax_aabkMatrix_uniform hk hα.le hA, hspec_sq, hfrob]
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    field_simp
    ring
  refine ⟨hrow, hval τ hτ, ?_⟩
  rw [hval 2 (by omega), hval 1 (by omega)]
  exact lt_irrefl _

/-- Counterexample to the equal-corruption equality clause in `\label{cor:optimal}`(2) and
Section 4.5 (`\label{sec:optproof}`): for `A` with row norms `1` and `2` and equal positive noise
`σ = ![1, 1]`, `C_noise^{opt} < C_noise^{uni}` strictly (`9 α^2 / 25 < 2 α^2 / 5`). -/
theorem noiseConst_noiseOpt_lt_uniform_equal_noise_fin_two {α : ℝ} (hα : 0 < α) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if j = 0 then (if i = 0 then 1 else 2) else 0
    let σ : Fin 2 → ℝ := fun _ ↦ 1
    (∀ i, rowVec A i ≠ 0) ∧ (∀ i, 0 < σ i) ∧ (∀ i j, σ i = σ j) ∧
      noiseConst (noiseOptProb A σ) (noiseOptWeight A σ α) A σ <
        noiseConst (fun i ↦ ‖rowVec A i‖ ^ 2 / frobNormSq A) (fun _ ↦ α) A σ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if j = 0 then (if i = 0 then 1 else 2) else 0
  let σ : Fin 2 → ℝ := fun _ ↦ 1
  have hrow : ∀ i : Fin 2, rowVec A i ≠ 0 := fun i h0 ↦ by
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    fin_cases i <;> simp [A] at hi
  have hnr0 : ‖rowVec A 0‖ = 1 := by
    have hsq : ‖rowVec A 0‖ ^ 2 = 1 ^ 2 := by
      rw [norm_rowVec_sq]
      simp [A]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hnr1 : ‖rowVec A 1‖ = 2 := by
    have hsq : ‖rowVec A 1‖ ^ 2 = 2 ^ 2 := by
      rw [norm_rowVec_sq]
      simp [A]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hfrob : frobNormSq A = 5 := by
    rw [frobNormSq_def, Fin.sum_univ_two, hnr0, hnr1]
    norm_num
  have hopt : noiseConst (noiseOptProb A σ) (noiseOptWeight A σ α) A σ = 9 * α ^ 2 / 25 := by
    rw [noiseConst_noiseOpt hrow (fun _ ↦ zero_le_one) α, hfrob, Fin.sum_univ_two, hnr0, hnr1]
    norm_num [σ]
    ring
  have huni : noiseConst (fun i ↦ ‖rowVec A i‖ ^ 2 / frobNormSq A) (fun _ ↦ α) A σ =
      2 * α ^ 2 / 5 := by
    rw [noiseConst_uniform hrow α σ, hfrob, Fin.sum_univ_two]
    norm_num [σ]
    ring
  refine ⟨hrow, fun _ ↦ zero_lt_one, fun _ _ ↦ rfl, ?_⟩
  rw [hopt, huni]
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  linarith

end ErrataWitnesses

end Papers.arxiv_2607_16003
