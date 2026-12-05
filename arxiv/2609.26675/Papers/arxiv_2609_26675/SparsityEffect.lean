module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Lei-Hong Zhang,
   Zhaojun Bai, "NEPv Approach for Optimization on Stiefel Manifold with the $(2,1)$-norm
   Regularization", arXiv:2609.26675, https://arxiv.org/abs/2609.26675. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.SparsityNorm

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Row-Norm Trace Reformulation, Smoothed `(2,1)`-Regularizer, and Asymptotic Row Sparsity

Formalization of the trace reformulation and $\varepsilon_0$-smoothing of the matrix $(2,1)$-norm
on the real Stiefel manifold together with the row-sparsity and large-penalty ($\alpha \to \infty$)
asymptotic theory from `arXiv:2609.26675v1`.

## Main declarations

* **Row-norm trace reformulation and Stiefel row bounds**:
  `rowRankOne`, `isSymm_rowRankOne`, `posSemidef_rowRankOne`,
  `rowL2Norm_sq_eq_trace_rowRankOne`, `rowL2L1Norm_eq_sum_sqrt_trace_rowRankOne`,
  `sum_rowL2Norm_sq_of_mem_stiefelMatrixSet`, `rowL2Norm_le_one_of_mem_stiefelMatrixSet`,
  `div_le_sup_rowL2Norm_sq_of_mem_stiefelMatrixSet`.
* **Smoothed $(2,1)$-regularizer and Fréchet derivative**:
  `smoothedRowL2L1`, `smoothedRowL2L1_eq_sum_sqrt_trace`, `smoothedRowL2L1_mul_orthogonal`,
  `continuous_smoothedRowL2L1`, `rowL2L1Norm_le_smoothedRowL2L1`,
  `smoothedRowL2L1_le_add_card_mul_abs`, `smoothedRowL2L1Grad`, `smoothedRowL2L1FDeriv`,
  `hasFDerivAt_smoothedRowL2L1`.
* **Ordered Stiefel row-norm lower bounds and extreme Stiefel matrices**:
  `exists_perm_antitone_rowL2Norm`, `sorted_rowL2Norm_ge_sqrt_div`,
  `card_le_card_nonzeroRowFinset_of_mem_stiefelMatrixSet`,
  `card_zero_rows_le_sub_of_mem_stiefelMatrixSet`, `IsRowPermutedExtremeStiefel`,
  `IsRowPermutedExtremeStiefel.mem_stiefelMatrixSet`,
  `IsRowPermutedExtremeStiefel.card_nonzeroRowFinset_eq`,
  `IsRowPermutedExtremeStiefel.rowL2L1Norm_eq`, `exists_isRowPermutedExtremeStiefel`.
* **Unit-interval $\ell_2$-constrained extremal inequalities (exact and smoothed)**:
  `sum_bounds_of_unit_interval_sum_sq_eq`, `sum_eq_sqrt_mul_iff_forall_eq`,
  `sum_eq_card_iff_exists_perm_indicator`, `sum_sqrt_sq_add_bounds_of_unit_interval_sum_sq_eq`,
  `sum_sqrt_sq_add_eq_sqrt_mul_iff_forall_eq`,
  `sum_sqrt_sq_add_eq_lower_iff_exists_perm_indicator`, `strict_lt_sqrt_mul_of_lt`.
* **Minimum $(2,1)$-norm characterization and $\alpha \to \infty$ accumulation points**:
  `card_le_rowL2L1Norm_of_mem_stiefelMatrixSet`,
  `rowL2L1Norm_eq_card_iff_isRowPermutedExtremeStiefel`,
  `mem_stiefel_and_extreme_of_mapClusterPt_max_regObj`,
  `mem_stiefel_and_extreme_of_mapClusterPt_max_regObj_continuousOn`,
  `smoothedRowL2L1_ge_of_mem_stiefelMatrixSet`,
  `smoothedRowL2L1_eq_iff_isRowPermutedExtremeStiefel`,
  `smoothedRowL2L1_eq_iff_rowL2L1Norm_eq_card`,
  `mem_stiefel_and_extreme_of_mapClusterPt_max_smoothedObj`,
  `mem_stiefel_and_extreme_of_mapClusterPt_max_smoothedObj_continuousOn`.

## Source correspondence

Source: `arXiv:2609.26675v1` (`NEPvL21rep.tex`).

* `\eqref{eq:(2,1)-norm:defn}`, `\eqref{eq:OptSTM+L21:-obj}`, `\eqref{eq:OptSTM+L21:-obj-1}`:
  `rowRankOne`, `isSymm_rowRankOne`, `posSemidef_rowRankOne`,
  `rowL2Norm_sq_eq_trace_rowRankOne`, `rowL2L1Norm_eq_sum_sqrt_trace_rowRankOne`.
* Section `\label{sec:NEPv+L21}` row-norm identities and `\eqref{eq:OptSTM+L21:eps}`,
  `\eqref{eq:partD+L21:work-eps}`:
  `sum_rowL2Norm_sq_of_mem_stiefelMatrixSet`, `rowL2Norm_le_one_of_mem_stiefelMatrixSet`,
  `div_le_sup_rowL2Norm_sq_of_mem_stiefelMatrixSet`, `smoothedRowL2L1`,
  `smoothedRowL2L1_eq_sum_sqrt_trace`, `smoothedRowL2L1_mul_orthogonal`,
  `continuous_smoothedRowL2L1`, `rowL2L1Norm_le_smoothedRowL2L1`,
  `smoothedRowL2L1_le_add_card_mul_abs`, `smoothedRowL2L1Grad`, `smoothedRowL2L1FDeriv`,
  `hasFDerivAt_smoothedRowL2L1`.
* Section `\label{sec:EffL21}`, `\label{thm:not-small}` and `\eqref{eq:extreme-STM-pt}`:
  `exists_perm_antitone_rowL2Norm`, `sorted_rowL2Norm_ge_sqrt_div`,
  `card_le_card_nonzeroRowFinset_of_mem_stiefelMatrixSet`,
  `card_zero_rows_le_sub_of_mem_stiefelMatrixSet`, `IsRowPermutedExtremeStiefel`,
  `IsRowPermutedExtremeStiefel.mem_stiefelMatrixSet`,
  `IsRowPermutedExtremeStiefel.card_nonzeroRowFinset_eq`,
  `IsRowPermutedExtremeStiefel.rowL2L1Norm_eq`, `exists_isRowPermutedExtremeStiefel`.
* `\label{lm:basic-1}`, `\eqref{eq:min||z||1a}`, `\eqref{eq:min||z||1b}`, `\eqref{eq:optimal-z}`:
  `sum_bounds_of_unit_interval_sum_sq_eq`, `sum_eq_sqrt_mul_iff_forall_eq`,
  `sum_eq_card_iff_exists_perm_indicator`.
* `\label{thm:extreme-STM-pt}`, `\label{thm:extreme-STM-pt:lim}`, `\label{rk:extreme-STM-pt}`:
  `card_le_rowL2L1Norm_of_mem_stiefelMatrixSet`,
  `rowL2L1Norm_eq_card_iff_isRowPermutedExtremeStiefel`,
  `mem_stiefel_and_extreme_of_mapClusterPt_max_regObj`,
  `mem_stiefel_and_extreme_of_mapClusterPt_max_regObj_continuousOn`.
* `\label{lm:basic-2}`, `\eqref{eq:min||z||1b-2}`, `\eqref{eq:min||z||1b-2'}`:
  `sum_sqrt_sq_add_bounds_of_unit_interval_sum_sq_eq`,
  `sum_sqrt_sq_add_eq_sqrt_mul_iff_forall_eq`,
  `sum_sqrt_sq_add_eq_lower_iff_exists_perm_indicator`, `strict_lt_sqrt_mul_of_lt`.
* `\label{thm:extreme-STM-pt:work-eps}`, `\eqref{eq:||z||1:work-eps}`,
  `\label{thm:extreme-STM-pt:work-eps'}`:
  `smoothedRowL2L1_ge_of_mem_stiefelMatrixSet`,
  `smoothedRowL2L1_eq_iff_isRowPermutedExtremeStiefel`,
  `smoothedRowL2L1_eq_iff_rowL2L1Norm_eq_card`,
  `mem_stiefel_and_extreme_of_mapClusterPt_max_smoothedObj`,
  `mem_stiefel_and_extreme_of_mapClusterPt_max_smoothedObj_continuousOn`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2609_26675

/-! ### 1. Row-norm trace reformulation and smoothed `(2,1)`-regularizer -/

section RowRankOne

/-- The diagonal rank-one coordinate projector $e_i e_i^\top \in \mathbb{R}^{n \times n}$ with `1`
at entry `(i, i)` and `0` elsewhere. -/
def rowRankOne {n : Type*} [DecidableEq n] (i : n) : Matrix n n ℝ :=
  Matrix.single i i 1

theorem rowRankOne_def {n : Type*} [DecidableEq n] (i : n) :
    rowRankOne i = Matrix.single i i 1 := rfl

@[simp, grind =]
theorem rowRankOne_apply {n : Type*} [DecidableEq n] (i r s : n) :
    rowRankOne i r s = if r = i ∧ s = i then 1 else 0 := by
  simp [rowRankOne_def, Matrix.single, eq_comm]

/-- The coordinate rank-one matrix $e_i e_i^\top$ is symmetric. -/
theorem isSymm_rowRankOne {n : Type*} [DecidableEq n] (i : n) :
    (rowRankOne i).IsSymm := by
  ext r s
  simp [and_comm]

/-- The coordinate rank-one matrix $e_i e_i^\top$ is positive semidefinite. -/
theorem posSemidef_rowRankOne {n : Type*} [DecidableEq n] (i : n) :
    (rowRankOne i).PosSemidef := by
  have heq : rowRankOne i = Matrix.diagonal (fun r : n ↦ if r = i then (1 : ℝ) else 0) := by
    ext r s
    by_cases hrs : r = s
    · subst hrs
      by_cases hri : r = i <;> simp [hri]
    · have hnot : ¬ (r = i ∧ s = i) := fun ⟨h1, h2⟩ ↦ hrs (h1.trans h2.symm)
      simp [hrs, hnot]
  rw [heq]
  exact Matrix.PosSemidef.diagonal fun r ↦ by split_ifs <;> norm_num

@[simp, grind =]
theorem rowRankOne_mul_apply {n k : Type*} [Fintype n] [DecidableEq n]
    (i : n) (P : Matrix n k ℝ) (r : n) (j : k) :
    (rowRankOne i * P) r j = if r = i then P i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · by_cases hri : r = i <;> simp [hri]
  · intro s _ hsi
    simp [hsi]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Squared Euclidean norm of row `i` of `P` expressed as $\mathrm{tr}(P^\top e_i e_i^\top P)$. -/
theorem rowL2Norm_sq_eq_trace_rowRankOne {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (P : Matrix n k ℝ) (i : n) :
    (P.rowL2Norm i) ^ 2 = (Pᵀ * rowRankOne i * P).trace := by
  rw [P.rowL2Norm_sq i, Matrix.mul_assoc, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [sq]
  · intro r _ hri
    simp [hri]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Trace reformulation $\|P\|_{2,1} = \sum_{i} \sqrt{\mathrm{tr}(P^\top e_i e_i^\top P)}$ of the
matrix $(2,1)$-norm. -/
theorem rowL2L1Norm_eq_sum_sqrt_trace_rowRankOne {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (P : Matrix n k ℝ) :
    P.rowL2L1Norm = ∑ i : n, Real.sqrt (Pᵀ * rowRankOne i * P).trace := by
  rw [Matrix.rowL2L1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← rowL2Norm_sq_eq_trace_rowRankOne, Real.sqrt_sq (P.rowL2Norm_nonneg i)]

end RowRankOne

section StiefelRowBounds

/-- For any Stiefel matrix $P \in \mathbb{O}^{n \times k}$, the sum of squared Euclidean row norms
equals the number of columns $|k|$. -/
theorem sum_rowL2Norm_sq_of_mem_stiefelMatrixSet {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    ∑ i : n, (P.rowL2Norm i) ^ 2 = (Fintype.card k : ℝ) := by
  have hcol := Matrix.mem_unitColNormSet_iff.mp
    (Matrix.stiefelMatrixSet_subset_unitColNormSet n k hP)
  simp_rw [Matrix.rowL2Norm_sq]
  rw [Finset.sum_comm]
  simp [hcol]

/-- Every row of a Stiefel matrix $P \in \mathbb{O}^{n \times k}$ has Euclidean norm at most `1`. -/
theorem rowL2Norm_le_one_of_mem_stiefelMatrixSet {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) (i : n) :
    P.rowL2Norm i ≤ 1 := by
  have horth : Pᵀ * P = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
  set s : ℝ := (P.rowL2Norm i) ^ 2
  have hs_def : s = ∑ j : k, P i j ^ 2 := P.rowL2Norm_sq i
  let w : n → ℝ := fun r ↦ ∑ j : k, P r j * P i j
  have hwi : w i = s := by
    rw [hs_def]
    exact Finset.sum_congr rfl fun j _ ↦ (sq (P i j)).symm
  have hle_sum : s ^ 2 ≤ ∑ r : n, w r ^ 2 := by
    rw [← hwi]
    exact Finset.single_le_sum (f := fun r : n ↦ w r ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsum_eq : ∑ r : n, w r ^ 2 = s := by
    calc ∑ r : n, w r ^ 2
        = ∑ r : n, ∑ j₁ : k, ∑ j₂ : k, P i j₁ * P i j₂ * (P r j₁ * P r j₂) :=
          Finset.sum_congr rfl fun r _ ↦ by
            simp only [w, sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
      _ = ∑ j₁ : k, ∑ j₂ : k, P i j₁ * P i j₂ * (∑ r : n, P r j₁ * P r j₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j₂ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ j₁ : k, ∑ j₂ : k, P i j₁ * P i j₂ * (1 : Matrix k k ℝ) j₁ j₂ :=
          Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by
            have h12 : ∑ r : n, P r j₁ * P r j₂ = (1 : Matrix k k ℝ) j₁ j₂ := by
              simpa [Matrix.mul_apply] using congr_fun (congr_fun horth j₁) j₂
            rw [h12]
      _ = s := by
          rw [hs_def]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.sum_eq_single j₁]
          · simp [sq]
          · intro j₂ _ hj
            simp [Ne.symm hj]
          · exact fun hj ↦ absurd (Finset.mem_univ j₁) hj
  have hs_le_one : s ≤ 1 := by nlinarith [hle_sum, hsum_eq]
  have hr_nonneg : 0 ≤ P.rowL2Norm i := P.rowL2Norm_nonneg i
  nlinarith [show (P.rowL2Norm i) ^ 2 ≤ 1 from hs_le_one]

/-- On a nonempty row index type, the maximum squared row norm of $P \in \mathbb{O}^{n \times k}$
lies between $|k| / |n|$ and `1`. -/
theorem div_le_sup_rowL2Norm_sq_of_mem_stiefelMatrixSet {n k : Type*} [Fintype n] [Nonempty n]
    [Fintype k] [DecidableEq k] {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    (Fintype.card k : ℝ) / (Fintype.card n : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (P.rowL2Norm i) ^ 2) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (P.rowL2Norm i) ^ 2) ≤ 1 := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦ (P.rowL2Norm i) ^ 2)
  refine ⟨?_, Finset.sup'_le _ _ fun i _ ↦ ?_⟩
  · have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_iff₀ hn_pos, ← sum_rowL2Norm_sq_of_mem_stiefelMatrixSet hP]
    calc ∑ i : n, (P.rowL2Norm i) ^ 2
        ≤ ∑ _i : n, M := Finset.sum_le_sum fun i _ ↦
          Finset.le_sup' (fun r : n ↦ (P.rowL2Norm r) ^ 2) (Finset.mem_univ i)
      _ = M * (Fintype.card n : ℝ) := by simp [mul_comm]
  · exact pow_le_one₀ (P.rowL2Norm_nonneg i) (rowL2Norm_le_one_of_mem_stiefelMatrixSet hP i)

end StiefelRowBounds

section SmoothedRowL2L1

/-- The $\varepsilon_0$-smoothed $(2,1)$-regularizer
$\sum_i \sqrt{\|P_{(i,:)}\|_2^2 + \varepsilon_0^2}$ on `Matrix n k ℝ`. -/
noncomputable def smoothedRowL2L1 {n k : Type*} [Fintype n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) : ℝ :=
  ∑ i : n, Real.sqrt ((P.rowL2Norm i) ^ 2 + ε₀ ^ 2)

theorem smoothedRowL2L1_def {n k : Type*} [Fintype n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedRowL2L1 ε₀ P = ∑ i : n, Real.sqrt ((P.rowL2Norm i) ^ 2 + ε₀ ^ 2) := rfl

/-- Trace representation $\sum_i \sqrt{\mathrm{tr}(P^\top e_i e_i^\top P) + \varepsilon_0^2}$ of
`smoothedRowL2L1`. -/
theorem smoothedRowL2L1_eq_sum_sqrt_trace {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedRowL2L1 ε₀ P = ∑ i : n, Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2) := by
  simp_rw [smoothedRowL2L1_def, rowL2Norm_sq_eq_trace_rowRankOne]

@[simp]
theorem smoothedRowL2L1_zero {n k : Type*} [Fintype n] [Fintype k] (P : Matrix n k ℝ) :
    smoothedRowL2L1 0 P = P.rowL2L1Norm := by
  rw [smoothedRowL2L1_def, Matrix.rowL2L1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (P.rowL2Norm_nonneg i)]

@[simp]
theorem smoothedRowL2L1_neg {n k : Type*} [Fintype n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedRowL2L1 (-ε₀) P = smoothedRowL2L1 ε₀ P := by
  simp [smoothedRowL2L1_def]

/-- Negating the matrix argument preserves `smoothedRowL2L1`. -/
@[simp]
theorem smoothedRowL2L1_neg_matrix {n k : Type*} [Fintype n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedRowL2L1 ε₀ (-P) = smoothedRowL2L1 ε₀ P := by
  simp [smoothedRowL2L1_def]

/-- Right multiplication by a square orthogonal matrix $Q$ ($Q^\top Q = I_k$) preserves
`smoothedRowL2L1`. -/
theorem smoothedRowL2L1_mul_orthogonal {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) {Q : Matrix k k ℝ} (hQ : Qᵀ * Q = 1) :
    smoothedRowL2L1 ε₀ (P * Q) = smoothedRowL2L1 ε₀ P := by
  have hQ_orth : Q ∈ Matrix.orthogonalGroup k ℝ := (Matrix.mem_orthogonalGroup_iff' k ℝ).mpr hQ
  simp [smoothedRowL2L1_def, Matrix.rowL2Norm_mul_orthogonal hQ_orth]

/-- Continuity of `smoothedRowL2L1 ε₀` on `Matrix n k ℝ`. -/
theorem continuous_smoothedRowL2L1 {n k : Type*} [Fintype n] [Fintype k] (ε₀ : ℝ) :
    Continuous (smoothedRowL2L1 ε₀ : Matrix n k ℝ → ℝ) := by
  rw [funext (smoothedRowL2L1_def ε₀)]
  have hrow : ∀ i : n, Continuous (fun P : Matrix n k ℝ ↦ P.rowL2Norm i) :=
    Matrix.continuous_rowL2Norm
  fun_prop

/-- Lower comparison bound $\|P\|_{2,1} \le \sum_i \sqrt{\|P_{(i,:)}\|_2^2 + \varepsilon_0^2}$. -/
theorem rowL2L1Norm_le_smoothedRowL2L1 {n k : Type*} [Fintype n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) :
    P.rowL2L1Norm ≤ smoothedRowL2L1 ε₀ P := by
  rw [Matrix.rowL2L1Norm_def, smoothedRowL2L1_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  conv_lhs => rw [← Real.sqrt_sq (P.rowL2Norm_nonneg i)]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε₀))

/-- Upper perturbation bound
$\sum_i \sqrt{\|P_{(i,:)}\|_2^2 + \varepsilon_0^2} \le \|P\|_{2,1} + |n|\,|\varepsilon_0|$. -/
theorem smoothedRowL2L1_le_add_card_mul_abs {n k : Type*} [Fintype n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedRowL2L1 ε₀ P ≤ P.rowL2L1Norm + (Fintype.card n : ℝ) * |ε₀| := by
  rw [smoothedRowL2L1_def]
  calc ∑ i : n, Real.sqrt ((P.rowL2Norm i) ^ 2 + ε₀ ^ 2)
      ≤ ∑ i : n, (P.rowL2Norm i + |ε₀|) := Finset.sum_le_sum fun i _ ↦ by
          have hnn : 0 ≤ P.rowL2Norm i + |ε₀| := add_nonneg (P.rowL2Norm_nonneg i) (abs_nonneg ε₀)
          rw [← Real.sqrt_sq hnn]
          refine Real.sqrt_le_sqrt ?_
          have hmul : 0 ≤ 2 * P.rowL2Norm i * |ε₀| :=
            mul_nonneg (mul_nonneg zero_le_two (P.rowL2Norm_nonneg i)) (abs_nonneg ε₀)
          nlinarith [sq_abs ε₀]
    _ = P.rowL2L1Norm + (Fintype.card n : ℝ) * |ε₀| := by
        simp [Matrix.rowL2L1Norm_def, Finset.sum_add_distrib]

/-- Euclidean gradient matrix
$\sum_i (\|P_{(i,:)}\|_2^2 + \varepsilon_0^2)^{-1/2} e_i e_i^\top P$ of `smoothedRowL2L1 ε₀`
at `P`. -/
noncomputable def smoothedRowL2L1Grad {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) : Matrix n k ℝ :=
  ∑ i : n, (Real.sqrt ((P.rowL2Norm i) ^ 2 + ε₀ ^ 2))⁻¹ • (rowRankOne i * P)

theorem smoothedRowL2L1Grad_def {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedRowL2L1Grad ε₀ P =
      ∑ i : n, (Real.sqrt ((P.rowL2Norm i) ^ 2 + ε₀ ^ 2))⁻¹ • (rowRankOne i * P) := rfl

@[simp, grind =]
theorem smoothedRowL2L1Grad_apply {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) (r : n) (j : k) :
    smoothedRowL2L1Grad ε₀ P r j = (Real.sqrt ((P.rowL2Norm r) ^ 2 + ε₀ ^ 2))⁻¹ * P r j := by
  rw [smoothedRowL2L1Grad_def, Matrix.sum_apply, Finset.sum_eq_single r]
  · simp
  · intro i _ hir
    simp [Ne.symm hir]
  · exact fun hr ↦ absurd (Finset.mem_univ r) hr

/-- Candidate Fréchet derivative of `smoothedRowL2L1 ε₀` at `P`, given by the Frobenius trace
pairing against `smoothedRowL2L1Grad ε₀ P`. -/
noncomputable def smoothedRowL2L1FDeriv {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) : Matrix n k ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun E ↦ ((smoothedRowL2L1Grad ε₀ P)ᵀ * E).trace
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.trace_smul] }
    ‖smoothedRowL2L1Grad ε₀ P‖
    (fun E ↦ by
      open scoped InnerProductSpace in
      have htr : ((smoothedRowL2L1Grad ε₀ P)ᵀ * E).trace = ⟪smoothedRowL2L1Grad ε₀ P, E⟫_ℝ := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.frobenius_inner_eq_trace_conjTranspose_mul (smoothedRowL2L1Grad ε₀ P) E).symm
      open scoped InnerProductSpace in
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, htr] using
        norm_inner_le_norm (𝕜 := ℝ) (smoothedRowL2L1Grad ε₀ P) E)

theorem smoothedRowL2L1FDeriv_def {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedRowL2L1FDeriv ε₀ P =
      LinearMap.mkContinuous
        { toFun := fun E ↦ ((smoothedRowL2L1Grad ε₀ P)ᵀ * E).trace
          map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.trace_smul] }
        ‖smoothedRowL2L1Grad ε₀ P‖
        (fun E ↦ by
          open scoped InnerProductSpace in
          have htr :
              ((smoothedRowL2L1Grad ε₀ P)ᵀ * E).trace = ⟪smoothedRowL2L1Grad ε₀ P, E⟫_ℝ := by
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
              (Matrix.frobenius_inner_eq_trace_conjTranspose_mul (smoothedRowL2L1Grad ε₀ P) E).symm
          open scoped InnerProductSpace in
          simpa only [LinearMap.coe_mk, AddHom.coe_mk, htr] using
            norm_inner_le_norm (𝕜 := ℝ) (smoothedRowL2L1Grad ε₀ P) E) := rfl

@[simp, grind =]
theorem smoothedRowL2L1FDeriv_apply {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (ε₀ : ℝ) (P E : Matrix n k ℝ) :
    smoothedRowL2L1FDeriv ε₀ P E =
      ((∑ i : n, (Real.sqrt ((P.rowL2Norm i) ^ 2 + ε₀ ^ 2))⁻¹ •
        (rowRankOne i * P))ᵀ * E).trace := by
  change ((smoothedRowL2L1Grad ε₀ P)ᵀ * E).trace = _
  rw [smoothedRowL2L1Grad_def]

private noncomputable def entryCLM {n k : Type*} [Fintype n] [Fintype k]
    (i : n) (j : k) : Matrix n k ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ X i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun X ↦ by
      change ‖X i j‖ ≤ 1 * ‖X‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm X i j)

@[simp]
private theorem entryCLM_apply {n k : Type*} [Fintype n] [Fintype k]
    (i : n) (j : k) (X : Matrix n k ℝ) :
    entryCLM i j X = X i j := rfl

private theorem clm_sum_apply {ι n k : Type*}
    (s : Finset ι) (f : ι → Matrix n k ℝ →L[ℝ] ℝ) (E : Matrix n k ℝ) :
    (∑ a ∈ s, f a) E = ∑ a ∈ s, f a E := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- When $\varepsilon_0 \ne 0$, `smoothedRowL2L1 ε₀` is Fréchet differentiable at every matrix `P`
with derivative
$E \mapsto \mathrm{tr}\!\left(\left(\sum_i (\|P_{(i,:)}\|_2^2 + \varepsilon_0^2)^{-1/2}
e_i e_i^\top P\right)^\top E\right)$. -/
theorem hasFDerivAt_smoothedRowL2L1 {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    {ε₀ : ℝ} (hε : ε₀ ≠ 0) (P : Matrix n k ℝ) :
    HasFDerivAt (smoothedRowL2L1 ε₀) (smoothedRowL2L1FDeriv ε₀ P) P := by
  have hterm : ∀ i : n,
      HasFDerivAt (fun X : Matrix n k ℝ ↦ Real.sqrt ((X.rowL2Norm i) ^ 2 + ε₀ ^ 2))
        ((1 / (2 * Real.sqrt ((P.rowL2Norm i) ^ 2 + ε₀ ^ 2))) •
          ∑ j : k, (2 * P i j) • entryCLM i j) P := by
    intro i
    have hij : ∀ j : k, HasFDerivAt (fun X : Matrix n k ℝ ↦ X i j ^ 2)
        ((2 * P i j) • entryCLM i j) P := fun j ↦ by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * P i j) (P i j) := by
        simpa using hasDerivAt_pow 2 (P i j)
      exact hp.comp_hasFDerivAt P (entryCLM i j).hasFDerivAt
    have hsum_j := HasFDerivAt.sum (u := (Finset.univ : Finset k)) fun j _ ↦ hij j
    have hsq0 : HasFDerivAt (fun X : Matrix n k ℝ ↦ (X.rowL2Norm i) ^ 2)
        (∑ j : k, (2 * P i j) • entryCLM i j) P :=
      hsum_j.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X : Matrix n k ℝ ↦ by
        dsimp only
        rw [X.rowL2Norm_sq i, Finset.sum_apply])
    have hsq : HasFDerivAt (fun X : Matrix n k ℝ ↦ (X.rowL2Norm i) ^ 2 + ε₀ ^ 2)
        (∑ j : k, (2 * P i j) • entryCLM i j) P :=
      hsq0.add_const (ε₀ ^ 2)
    have hpos : 0 < (P.rowL2Norm i) ^ 2 + ε₀ ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)
    exact (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt P hsq
  have hsum_i := HasFDerivAt.sum (u := (Finset.univ : Finset n)) fun i _ ↦ hterm i
  refine (hsum_i.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X ↦ ?_)).congr_fderiv ?_
  · simp [smoothedRowL2L1_def]
  · ext E
    refine (clm_sum_apply (Finset.univ : Finset n) _ E).trans
      (Eq.trans ?_ (smoothedRowL2L1FDeriv_apply ε₀ P E).symm)
    rw [← smoothedRowL2L1Grad_def, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smoothedRowL2L1Grad_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (congrArg ((1 / (2 * Real.sqrt ((P.rowL2Norm i) ^ 2 + ε₀ ^ 2))) * ·)
      (clm_sum_apply (Finset.univ : Finset k) _ E)).trans ?_
    have hpos : 0 < (P.rowL2Norm i) ^ 2 + ε₀ ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)
    have hrt_ne : Real.sqrt ((P.rowL2Norm i) ^ 2 + ε₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (1 / (2 * Real.sqrt ((P.rowL2Norm i) ^ 2 + ε₀ ^ 2))) * ((2 * P i j) * E i j) = _
    field_simp [hrt_ne]

end SmoothedRowL2L1

/-! ### 2. Ordered Stiefel row-norm lower bounds and extreme Stiefel points -/

section OrderedRowNorms

/-- For any real $n \times k$ matrix `P`, there exists a row permutation `σ` arranging the
Euclidean row norms in nonincreasing (`Antitone`) order. -/
theorem exists_perm_antitone_rowL2Norm {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (fun r : Fin n ↦ P.rowL2Norm (σ r)) :=
  ⟨Tuple.sortDesc (fun i : Fin n ↦ P.rowL2Norm i),
    Tuple.antitone_sortDesc (fun i : Fin n ↦ P.rowL2Norm i)⟩

/-- If $P \in \mathbb{O}^{n \times k}$ and `σ` orders the Euclidean row norms of `P`
nonincreasingly, then for every $j \in \{0, \dots, k - 1\}$, the $j$-th largest row norm satisfies
$\|P_{(\sigma(j),:)}\|_2 \ge \sqrt{(k - j) / (n - j)} \ge 1 / \sqrt{n - k + 1}$. -/
theorem sorted_rowL2Norm_ge_sqrt_div {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    {σ : Equiv.Perm (Fin n)} (hσ : Antitone (fun r : Fin n ↦ P.rowL2Norm (σ r)))
    (j : Fin k) :
    Real.sqrt (((k - j.1 : ℕ) : ℝ) / ((n - j.1 : ℕ) : ℝ)) ≤
        P.rowL2Norm (σ ⟨j.1, lt_of_lt_of_le j.2 (by
          simpa using (Matrix.mem_stiefelMatrixSet_iff.mp hP).card_le)⟩) ∧
      1 / Real.sqrt ((n - k + 1 : ℕ) : ℝ) ≤
        Real.sqrt (((k - j.1 : ℕ) : ℝ) / ((n - j.1 : ℕ) : ℝ)) := by
  have hkn : k ≤ n := by simpa using (Matrix.mem_stiefelMatrixSet_iff.mp hP).card_le
  let j' : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hkn⟩
  set c : ℝ := (P.rowL2Norm (σ j')) ^ 2
  refine ⟨?_, ?_⟩
  · have hsum_sq : (k : ℝ) = ∑ r : Fin n, (P.rowL2Norm (σ r)) ^ 2 := by
      have h1 := sum_rowL2Norm_sq_of_mem_stiefelMatrixSet hP
      rw [Fintype.card_fin] at h1
      rw [← h1, ← Equiv.sum_comp σ (fun i : Fin n ↦ (P.rowL2Norm i) ^ 2)]
    let S₁ : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r.1 < j.1)
    let S₂ : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ ¬ r.1 < j.1)
    have hsplit : ∑ r : Fin n, (P.rowL2Norm (σ r)) ^ 2 =
        (∑ r ∈ S₁, (P.rowL2Norm (σ r)) ^ 2) + ∑ r ∈ S₂, (P.rowL2Norm (σ r)) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n ↦ r.1 < j.1)]
    have hcard₁ : S₁.card = j.1 := by
      have himg : S₁ = Finset.univ.map ⟨fun r : Fin j.1 ↦ ⟨r.1, lt_trans r.2 j'.2⟩,
          fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩ := by
        ext r
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
      rw [himg, Finset.card_map, Finset.card_fin]
    have hcard₂ : S₂.card = n - j.1 := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun r : Fin n ↦ r.1 < j.1)
      change S₁.card + S₂.card = (Finset.univ : Finset (Fin n)).card at hadd
      rw [hcard₁, Finset.card_fin] at hadd
      omega
    have hle₁ : ∑ r ∈ S₁, (P.rowL2Norm (σ r)) ^ 2 ≤ (j.1 : ℝ) := by
      calc ∑ r ∈ S₁, (P.rowL2Norm (σ r)) ^ 2
          ≤ ∑ _r ∈ S₁, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦
              pow_le_one₀ (P.rowL2Norm_nonneg _) (rowL2Norm_le_one_of_mem_stiefelMatrixSet hP _)
        _ = (j.1 : ℝ) := by simp [hcard₁]
    have hle₂ : ∑ r ∈ S₂, (P.rowL2Norm (σ r)) ^ 2 ≤ ((n - j.1 : ℕ) : ℝ) * c := by
      calc ∑ r ∈ S₂, (P.rowL2Norm (σ r)) ^ 2
          ≤ ∑ _r ∈ S₂, c := Finset.sum_le_sum fun r hr ↦ by
              have hjr : j' ≤ r := Fin.le_def.mpr (not_lt.mp (Finset.mem_filter.mp hr).2)
              exact sq_le_sq₀ (P.rowL2Norm_nonneg _) (P.rowL2Norm_nonneg _) |>.mpr (hσ hjr)
        _ = ((n - j.1 : ℕ) : ℝ) * c := by simp [hcard₂]
    have hnj_pos : (0 : ℝ) < ((n - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((k - j.1 : ℕ) : ℝ) = (k : ℝ) - (j.1 : ℝ) := Nat.cast_sub j.2.le
    have hdiv : ((k - j.1 : ℕ) : ℝ) / ((n - j.1 : ℕ) : ℝ) ≤ c := by
      rw [div_le_iff₀ hnj_pos, hsub]
      linarith [hsum_sq, hsplit, hle₁, hle₂]
    rw [← Real.sqrt_sq (P.rowL2Norm_nonneg (σ j'))]
    exact Real.sqrt_le_sqrt hdiv
  · have hden1 : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden2 : (0 : ℝ) < ((n - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ hden1 hden2, one_mul]
    have hj1 : (j.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.2
    have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    rw [Nat.cast_sub (lt_of_lt_of_le j.2 hkn).le, Nat.cast_sub j.2.le, Nat.cast_add,
      Nat.cast_sub hkn, Nat.cast_one]
    nlinarith

/-- Every Stiefel matrix $P \in \mathbb{O}^{n \times k}$ has at least `k` nonzero rows. -/
theorem card_le_card_nonzeroRowFinset_of_mem_stiefelMatrixSet {n k : ℕ}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    k ≤ P.nonzeroRowFinset.card := by
  have hkn : k ≤ n := by simpa using (Matrix.mem_stiefelMatrixSet_iff.mp hP).card_le
  obtain ⟨σ, hσ⟩ := exists_perm_antitone_rowL2Norm P
  let emb : Fin k ↪ Fin n := (Fin.castLEEmb hkn).trans σ.toEmbedding
  have hsub : Finset.univ.map emb ⊆ P.nonzeroRowFinset := by
    intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hr
    have hbd := sorted_rowL2Norm_ge_sqrt_div hP hσ j
    have hpos : 0 < 1 / Real.sqrt ((n - k + 1 : ℕ) : ℝ) :=
      div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    have hne : P.rowL2Norm (emb j) ≠ 0 := (lt_of_lt_of_le hpos (hbd.2.trans hbd.1)).ne'
    rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero]
    exact (Matrix.rowL2Norm_eq_zero_iff P (emb j)).not.mp hne
  simpa using Finset.card_le_card hsub

/-- Every Stiefel matrix $P \in \mathbb{O}^{n \times k}$ has at most `n - k` zero rows. -/
theorem card_zero_rows_le_sub_of_mem_stiefelMatrixSet {n k : ℕ}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    (Finset.univ.filter (fun i : Fin n ↦ P.row i = 0)).card ≤ n - k := by
  have hpart : (Finset.univ.filter (fun i : Fin n ↦ P.row i = 0)).card +
      P.nonzeroRowFinset.card = n := by
    have hfilter : P.nonzeroRowFinset = Finset.univ.filter (fun i : Fin n ↦ ¬ P.row i = 0) := by
      ext i
      rw [Finset.mem_filter, Matrix.mem_nonzeroRowFinset_iff_row_ne_zero]
      simp
    rw [hfilter, Finset.card_filter_add_card_filter_not, Finset.card_fin]
  have hle := card_le_card_nonzeroRowFinset_of_mem_stiefelMatrixSet hP
  omega

end OrderedRowNorms

section ExtremeStiefel

/-- A matrix $P \in \mathbb{R}^{n \times k}$ is a row-permuted extreme Stiefel matrix if $k \le n$
and, after some row permutation $\sigma$, its top $k \times k$ block is orthogonal and its bottom
$(n - k) \times k$ block is zero. -/
def IsRowPermutedExtremeStiefel {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  k ≤ n ∧ ∃ (σ : Equiv.Perm (Fin n)) (Q : Matrix (Fin k) (Fin k) ℝ),
    Q ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k) ∧
      ∀ (i : Fin n) (j : Fin k), P (σ i) j = if h : i.1 < k then Q ⟨i.1, h⟩ j else 0

theorem isRowPermutedExtremeStiefel_def {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) :
    IsRowPermutedExtremeStiefel P =
      (k ≤ n ∧ ∃ (σ : Equiv.Perm (Fin n)) (Q : Matrix (Fin k) (Fin k) ℝ),
        Q ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k) ∧
          ∀ (i : Fin n) (j : Fin k), P (σ i) j = if h : i.1 < k then Q ⟨i.1, h⟩ j else 0) := rfl

@[simp, grind =]
theorem isRowPermutedExtremeStiefel_iff {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ} :
    IsRowPermutedExtremeStiefel P ↔
      k ≤ n ∧ ∃ (σ : Equiv.Perm (Fin n)) (Q : Matrix (Fin k) (Fin k) ℝ),
        Q ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k) ∧
          ∀ (i : Fin n) (j : Fin k), P (σ i) j = if h : i.1 < k then Q ⟨i.1, h⟩ j else 0 :=
  Iff.rfl

private lemma sum_fin_ite_lt_eq {n k : ℕ} (hkn : k ≤ n) (f : Fin k → ℝ) :
    (∑ i : Fin n, if h : i.1 < k then f ⟨i.1, h⟩ else 0) = ∑ r : Fin k, f r := by
  let emb : Fin k ↪ Fin n := Fin.castLEEmb hkn
  have hsub : (∑ i : Fin n, if h : i.1 < k then f ⟨i.1, h⟩ else 0) =
      ∑ i ∈ Finset.univ.map emb, if h : i.1 < k then f ⟨i.1, h⟩ else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hnot : ¬ i.1 < k := fun hlt ↦ hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [hnot]
  rw [hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [emb]

/-- Every row-permuted extreme Stiefel matrix belongs to `Matrix.stiefelMatrixSet`. -/
theorem IsRowPermutedExtremeStiefel.mem_stiefelMatrixSet {n k : ℕ}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : IsRowPermutedExtremeStiefel P) :
    P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) := by
  obtain ⟨hkn, σ, Q, hQ, hPQ⟩ := hP
  have hQ_orth : Qᵀ * Q = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hQ)
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext j₁ j₂
  rw [Matrix.mul_apply, ← Equiv.sum_comp σ (fun r : Fin n ↦ Pᵀ j₁ r * P r j₂)]
  have hterm : (∑ i : Fin n, Pᵀ j₁ (σ i) * P (σ i) j₂) =
      ∑ i : Fin n, if h : i.1 < k then Q ⟨i.1, h⟩ j₁ * Q ⟨i.1, h⟩ j₂ else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, hPQ i j₁, hPQ i j₂]
    by_cases hi : i.1 < k <;> simp [hi]
  rw [hterm, sum_fin_ite_lt_eq hkn (fun r ↦ Q r j₁ * Q r j₂)]
  simpa [Matrix.mul_apply] using congr_fun (congr_fun hQ_orth j₁) j₂

/-- Every row-permuted extreme Stiefel matrix has exactly `k` nonzero rows. -/
theorem IsRowPermutedExtremeStiefel.card_nonzeroRowFinset_eq {n k : ℕ}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : IsRowPermutedExtremeStiefel P) :
    P.nonzeroRowFinset.card = k := by
  have hge := card_le_card_nonzeroRowFinset_of_mem_stiefelMatrixSet hP.mem_stiefelMatrixSet
  obtain ⟨hkn, σ, Q, _, hPQ⟩ := hP
  let emb : Fin k ↪ Fin n := (Fin.castLEEmb hkn).trans σ.toEmbedding
  have hsub : P.nonzeroRowFinset ⊆ Finset.univ.map emb := by
    intro r hr
    obtain ⟨j, hj⟩ := Matrix.mem_nonzeroRowFinset_iff P r |>.mp hr
    let i := σ.symm r
    have hi : i.1 < k := by
      by_contra hnot
      have h0 := hPQ i j
      simp only [i, Equiv.apply_symm_apply, hnot, ↓reduceDIte] at h0
      exact hj h0
    exact Finset.mem_map.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, by simp [emb, i]⟩
  have hle : P.nonzeroRowFinset.card ≤ k := by simpa using Finset.card_le_card hsub
  exact le_antisymm hle hge

/-- Every row-permuted extreme Stiefel matrix has $(2,1)$-norm equal to `k`. -/
theorem IsRowPermutedExtremeStiefel.rowL2L1Norm_eq {n k : ℕ}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : IsRowPermutedExtremeStiefel P) :
    P.rowL2L1Norm = (k : ℝ) := by
  obtain ⟨hkn, σ, Q, hQ, hPQ⟩ := hP
  have hQtQ : Qᵀ * Q = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hQ)
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hQ_row : ∀ r : Fin k, Q.rowL2Norm r = 1 := fun r ↦ by
    have hdiag : ∑ j : Fin k, Q r j ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using congr_fun (congr_fun hQQt r) r
    rw [Q.rowL2Norm_def r, hdiag, Real.sqrt_one]
  rw [Matrix.rowL2L1Norm_def, ← Equiv.sum_comp σ (fun r : Fin n ↦ P.rowL2Norm r)]
  have hterm : (∑ i : Fin n, P.rowL2Norm (σ i)) =
      ∑ i : Fin n, if h : i.1 < k then Q.rowL2Norm ⟨i.1, h⟩ else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceDIte]
      rw [P.rowL2Norm_def (σ i), Q.rowL2Norm_def ⟨i.1, hi⟩]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hPQ i j]
      simp [hi]
    · simp only [hi, ↓reduceDIte]
      rw [P.rowL2Norm_def (σ i)]
      simp [hPQ i, hi]
  rw [hterm, sum_fin_ite_lt_eq hkn (fun r ↦ Q.rowL2Norm r)]
  simp [hQ_row]

/-- Whenever $k \le n$, there exists a row-permuted extreme Stiefel matrix in
$\mathbb{R}^{n \times k}$. -/
theorem exists_isRowPermutedExtremeStiefel {n k : ℕ} (hkn : k ≤ n) :
    ∃ P : Matrix (Fin n) (Fin k) ℝ, IsRowPermutedExtremeStiefel P :=
  ⟨Matrix.of fun (i : Fin n) (j : Fin k) ↦
      if h : i.1 < k then (1 : Matrix (Fin k) (Fin k) ℝ) ⟨i.1, h⟩ j else 0,
    hkn, Equiv.refl (Fin n), 1, Matrix.isOrthonormalCols_one, fun _ _ ↦ rfl⟩

end ExtremeStiefel

/-! ### 3. Extremal inequalities on `[0, 1]^n` with fixed squared `ℓ₂` norm (exact and smoothed) -/

section UnitIntervalSumBounds

private lemma card_le_of_unit_interval_sum_sq_eq {n k : ℕ} {z : Fin n → ℝ}
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hz_sq : ∑ i, z i ^ 2 = (k : ℝ)) :
    k ≤ n := by
  have hle : (k : ℝ) ≤ (n : ℝ) := by
    rw [← hz_sq]
    calc ∑ i : Fin n, z i ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ pow_le_one₀ (hz0 i) (hz1 i)
      _ = (n : ℝ) := by simp
  exact_mod_cast hle

private lemma zero_or_one_iff_exists_perm_indicator {n k : ℕ} {z : Fin n → ℝ}
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hz_sq : ∑ i, z i ^ 2 = (k : ℝ)) :
    (∀ i : Fin n, z i = 0 ∨ z i = 1) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, z (σ i) = if i.1 < k then 1 else 0 := by
  have hkn : k ≤ n := card_le_of_unit_interval_sum_sq_eq hz0 hz1 hz_sq
  refine ⟨fun h01 ↦ ?_, fun ⟨σ, hσ⟩ i ↦ ?_⟩
  · let σ : Equiv.Perm (Fin n) := Tuple.sortDesc z
    have hanti : Antitone (z ∘ σ) := Tuple.antitone_sortDesc z
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ z (σ i) = 1)
    let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < k)
    have hS_card : S.card = k := by
      have hsum : (∑ i : Fin n, z (σ i) ^ 2) = (S.card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases h01 (σ i) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [Equiv.sum_comp σ (fun i : Fin n ↦ z i ^ 2), hz_sq] at hsum
      exact_mod_cast hsum.symm
    have hT_card : T.card = k := by
      have himg : T = Finset.univ.map (Fin.castLEEmb hkn) := by
        ext i
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
      rw [himg, Finset.card_map, Finset.card_fin]
    have hsub : S ⊆ T := by
      intro i hi
      by_contra hiT
      have hki : k ≤ i.1 := not_lt.mp (by simpa [T] using hiT)
      have hTS : T ⊆ S := by
        intro r hr
        have hri : r ≤ i := Fin.le_def.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hki).le
        have hge : 1 ≤ z (σ r) := (Finset.mem_filter.mp hi).2 ▸ hanti hri
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_antisymm (hz1 (σ r)) hge⟩
      have hlt : T.card < S.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr
        ⟨hTS, fun hEq ↦ hiT (hEq ▸ hi)⟩)
      omega
    have hST : S = T := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨σ, fun i ↦ ?_⟩
    by_cases hi : i.1 < k
    · have hiS : i ∈ S := hST ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      simpa [hi] using (Finset.mem_filter.mp hiS).2
    · have hiS : i ∉ S := by rw [hST]; simp [T, hi]
      have hne1 : z (σ i) ≠ 1 := fun h1 ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
      rcases h01 (σ i) with h0 | h1
      · simp [hi, h0]
      · exact absurd h1 hne1
  · have h := hσ (σ.symm i)
    simp only [Equiv.apply_symm_apply] at h
    by_cases hi : (σ.symm i).1 < k
    · simp only [hi, ↓reduceIte] at h
      exact Or.inr h
    · simp only [hi, ↓reduceIte] at h
      exact Or.inl h

/-- If $z \in [0, 1]^n$ satisfies $\sum_i z_i^2 = k$, then $k \le \sum_i z_i \le \sqrt{k n}$. -/
theorem sum_bounds_of_unit_interval_sum_sq_eq {n k : ℕ} {z : Fin n → ℝ}
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hz_sq : ∑ i, z i ^ 2 = (k : ℝ)) :
    (k : ℝ) ≤ ∑ i, z i ∧ ∑ i, z i ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [← hz_sq]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hz0 i, hz1 i]
  · have hsum_nn : 0 ≤ ∑ i : Fin n, z i := Finset.sum_nonneg fun i _ ↦ hz0 i
    rw [← Real.sqrt_sq hsum_nn]
    refine Real.sqrt_le_sqrt ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ)) z
    simpa [hz_sq, mul_comm] using hcs

/-- For $z \in \mathbb{R}^n$ with $\sum_i z_i^2 = k$, the upper Cauchy–Schwarz bound
$\sum_i z_i = \sqrt{k n}$ holds if and only if $z_i = \sqrt{k / n}$ for every `i`. -/
theorem sum_eq_sqrt_mul_iff_forall_eq {n k : ℕ} {z : Fin n → ℝ}
    (hz_sq : ∑ i, z i ^ 2 = (k : ℝ)) :
    ∑ i, z i = Real.sqrt ((k : ℝ) * (n : ℝ)) ↔ ∀ i, z i = Real.sqrt ((k : ℝ) / (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hz_sq ⊢
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set c : ℝ := Real.sqrt ((k : ℝ) / (n : ℝ))
    have hc_sq : c ^ 2 = (k : ℝ) / (n : ℝ) :=
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg k) hn_pos.le)
    have hnc : (n : ℝ) * c = Real.sqrt ((k : ℝ) * (n : ℝ)) := by
      calc (n : ℝ) * c = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt ((k : ℝ) / (n : ℝ)) := by
              rw [Real.sqrt_sq hn_pos.le]
        _ = Real.sqrt ((n : ℝ) ^ 2 * ((k : ℝ) / (n : ℝ))) :=
              (Real.sqrt_mul (sq_nonneg (n : ℝ)) _).symm
        _ = Real.sqrt ((k : ℝ) * (n : ℝ)) :=
              congrArg Real.sqrt (by field_simp [hn_pos.ne'])
    have hid : ∑ i : Fin n, (z i - c) ^ 2 = 2 * (k : ℝ) - 2 * c * ∑ i : Fin n, z i := by
      have hexp : ∑ i : Fin n, (z i - c) ^ 2 =
          (∑ i : Fin n, z i ^ 2) - 2 * c * (∑ i : Fin n, z i) + ∑ _i : Fin n, c ^ 2 := by
        simp_rw [show ∀ i : Fin n, (z i - c) ^ 2 = z i ^ 2 - 2 * c * z i + c ^ 2 from
          fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, hz_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc_sq]
      field_simp [hn_pos.ne']
      ring
    refine ⟨fun hsum i ↦ ?_, fun hall ↦ ?_⟩
    · have hzero : ∑ j : Fin n, (z j - c) ^ 2 = 0 := by
        have hck : c * Real.sqrt ((k : ℝ) * (n : ℝ)) = (k : ℝ) := by
          rw [← hnc]
          calc c * ((n : ℝ) * c) = (n : ℝ) * c ^ 2 := by ring
            _ = (k : ℝ) := by rw [hc_sq]; field_simp [hn_pos.ne']
        rw [hid, hsum]
        linarith
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (z j - c))).mp hzero i
        (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)
    · simp_rw [hall]
      simpa using hnc

/-- For $z \in [0, 1]^n$ with $\sum_i z_i^2 = k$, the lower bound $\sum_i z_i = k$ holds if and
only if `z` is a permutation of `(1, ..., 1, 0, ..., 0)` with `k` ones and `n - k` zeros. -/
theorem sum_eq_card_iff_exists_perm_indicator {n k : ℕ} {z : Fin n → ℝ}
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hz_sq : ∑ i, z i ^ 2 = (k : ℝ)) :
    ∑ i, z i = (k : ℝ) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, z (σ i) = if i.1 < k then 1 else 0 := by
  rw [← zero_or_one_iff_exists_perm_indicator hz0 hz1 hz_sq]
  have hdiff : (∑ i : Fin n, z i) - (k : ℝ) = ∑ i : Fin n, z i * (1 - z i) := by
    rw [← hz_sq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨fun hsum i ↦ ?_, fun h01 ↦ ?_⟩
  · have hzero : ∑ j : Fin n, z j * (1 - z j) = 0 := by linarith [hdiff, hsum]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hz0 j) (sub_nonneg.mpr (hz1 j)))).mp hzero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi0 with hz | h1
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp h1).symm
  · have hzero : ∑ i : Fin n, z i * (1 - z i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rcases h01 i with h0 | h1
        · simp [h0]
        · simp [h1]
    linarith [hdiff, hzero]

end UnitIntervalSumBounds

/-! ### 4. Minimum `(2,1)`-norm on the Stiefel manifold and large-penalty accumulation points -/

section ExactStiefelSparsity

/-- Every Stiefel matrix $P \in \mathbb{O}^{n \times k}$ satisfies $\|P\|_{2,1} \ge k$. -/
theorem card_le_rowL2L1Norm_of_mem_stiefelMatrixSet {n k : ℕ}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    (k : ℝ) ≤ P.rowL2L1Norm := by
  have hz_sq : ∑ i : Fin n, (P.rowL2Norm i) ^ 2 = (k : ℝ) := by
    simpa using sum_rowL2Norm_sq_of_mem_stiefelMatrixSet hP
  rw [Matrix.rowL2L1Norm_def]
  exact (sum_bounds_of_unit_interval_sum_sq_eq (fun i ↦ P.rowL2Norm_nonneg i)
    (fun i ↦ rowL2Norm_le_one_of_mem_stiefelMatrixSet hP i) hz_sq).1

/-- For $P \in \mathbb{O}^{n \times k}$, the minimum $(2,1)$-norm $\|P\|_{2,1} = k$ is attained if
and only if `P` is a row-permuted extreme Stiefel matrix. -/
theorem rowL2L1Norm_eq_card_iff_isRowPermutedExtremeStiefel {n k : ℕ}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    P.rowL2L1Norm = (k : ℝ) ↔ IsRowPermutedExtremeStiefel P := by
  refine ⟨fun heq ↦ ?_, fun hExt ↦ hExt.rowL2L1Norm_eq⟩
  have hkn : k ≤ n := by simpa using (Matrix.mem_stiefelMatrixSet_iff.mp hP).card_le
  have hz_sq : ∑ i : Fin n, (P.rowL2Norm i) ^ 2 = (k : ℝ) := by
    simpa using sum_rowL2Norm_sq_of_mem_stiefelMatrixSet hP
  rw [Matrix.rowL2L1Norm_def] at heq
  obtain ⟨σ, hσ⟩ := (sum_eq_card_iff_exists_perm_indicator (fun i ↦ P.rowL2Norm_nonneg i)
    (fun i ↦ rowL2Norm_le_one_of_mem_stiefelMatrixSet hP i) hz_sq).mp heq
  let Q : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun (r : Fin k) (j : Fin k) ↦ P (σ ⟨r.1, lt_of_lt_of_le r.2 hkn⟩) j
  have hPQ : ∀ (i : Fin n) (j : Fin k), P (σ i) j = if h : i.1 < k then Q ⟨i.1, h⟩ j else 0 := by
    intro i j
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceDIte, Q, Matrix.of_apply]
    · have hnorm0 : P.rowL2Norm (σ i) = 0 := by simpa [hi] using hσ i
      have hrow0 : P (σ i) = 0 := (P.rowL2Norm_eq_zero_iff (σ i)).mp hnorm0
      simp [hi, hrow0]
  have hQ : Q ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k) := by
    have horth : Pᵀ * P = 1 :=
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext j₁ j₂
    have hj := congr_fun (congr_fun horth j₁) j₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp σ (fun r : Fin n ↦ Pᵀ j₁ r * P r j₂)] at hj
    have hterm : (∑ i : Fin n, Pᵀ j₁ (σ i) * P (σ i) j₂) =
        ∑ i : Fin n, if h : i.1 < k then Q ⟨i.1, h⟩ j₁ * Q ⟨i.1, h⟩ j₂ else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.transpose_apply, hPQ i j₁, hPQ i j₂]
      by_cases hi : i.1 < k <;> simp [hi]
    rw [hterm, sum_fin_ite_lt_eq hkn (fun r ↦ Q r j₁ * Q r j₂)] at hj
    simpa [Matrix.mul_apply] using hj
  exact ⟨hkn, σ, Q, hQ, hPQ⟩

private lemma mem_and_isMinOn_of_mapClusterPt_max_penalized {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsClosed S) {φ : X → ℝ} (hφ : Continuous φ) {g : X → ℝ}
    (hg : ∃ Γ : ℝ, ∀ Q ∈ S, |g Q| ≤ Γ) {P_fam : ℝ → X}
    (hFam : ∀ α > 0, P_fam α ∈ S ∧ IsMaxOn (fun Q ↦ g Q - α * φ Q) S (P_fam α))
    {P_star : X} (hClust : MapClusterPt P_star Filter.atTop P_fam) :
    P_star ∈ S ∧ IsMinOn φ S P_star := by
  have hmem : P_star ∈ S := by
    refine hS.mem_of_mapClusterPt hClust ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα using (hFam α hα).1
  refine ⟨hmem, isMinOn_iff.mpr fun Q hQ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  set δ : ℝ := φ P_star - φ Q
  have hδ : 0 < δ := sub_pos.mpr hlt
  obtain ⟨Γ, hΓ⟩ := hg
  set M : ℝ := max Γ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ Z ∈ S, |g Z| ≤ M := fun Z hZ ↦
    (hΓ Z hZ).trans ((le_max_left Γ 0).trans (by linarith))
  have hnhds : ∀ᶠ Z in 𝓝 P_star, φ P_star - δ / 2 < φ Z :=
    hφ.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  have hfreq := hClust.frequently hnhds
  have hatTop : ∀ᶠ α : ℝ in Filter.atTop, max 1 (4 * M / δ + 1) ≤ α :=
    Filter.eventually_ge_atTop _
  obtain ⟨α, hφ_gt, hα_ge⟩ := (hfreq.and_eventually hatTop).exists
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hα_ge)
  have hα_large : 4 * M / δ < α :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hα_ge)
  obtain ⟨hPα, hmax⟩ := hFam α hα_pos
  have hopt : g Q - α * φ Q ≤ g (P_fam α) - α * φ (P_fam α) := isMaxOn_iff.mp hmax Q hQ
  have hdiff_g : g (P_fam α) - g Q ≤ 2 * M := by
    have h1 := le_abs_self (g (P_fam α))
    have h2 := neg_le_abs (g Q)
    linarith [hM_bound (P_fam α) hPα, hM_bound Q hQ]
  have hgap_φ : δ / 2 < φ (P_fam α) - φ Q := by linarith [hφ_gt]
  have hmul_gt : 2 * M < α * (φ (P_fam α) - φ Q) := by
    have h1 : (4 * M / δ) * (δ / 2) < α * (δ / 2) :=
      mul_lt_mul_of_pos_right hα_large (half_pos hδ)
    have h2 : α * (δ / 2) < α * (φ (P_fam α) - φ Q) :=
      mul_lt_mul_of_pos_left hgap_φ hα_pos
    have hsimp : (4 * M / δ) * (δ / 2) = 2 * M := by field_simp [hδ.ne']; ring
    linarith
  linarith

/-- If `g` is bounded on $\mathbb{O}^{n \times k}$, $P_\alpha \in \mathbb{O}^{n \times k}$
maximizes $Q \mapsto g(Q) - \alpha \|Q\|_{2,1}$ over $\mathbb{O}^{n \times k}$ for every
$\alpha > 0$, and $P_*$ is an accumulation point of $P_\alpha$ as $\alpha \to \infty$, then
$P_* \in \mathbb{O}^{n \times k}$, $\|P_*\|_{2,1} = k$, and $P_*$ is a row-permuted extreme
Stiefel matrix. -/
theorem mem_stiefel_and_extreme_of_mapClusterPt_max_regObj {n k : ℕ}
    {g : Matrix (Fin n) (Fin k) ℝ → ℝ}
    (hg : ∃ Γ : ℝ, ∀ Q ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k), |g Q| ≤ Γ)
    {P_fam : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hFam : ∀ α > 0, P_fam α ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
      IsMaxOn (fun Q ↦ g Q - α * Q.rowL2L1Norm) (Matrix.stiefelMatrixSet (Fin n) (Fin k))
        (P_fam α))
    {P_star : Matrix (Fin n) (Fin k) ℝ}
    (hClust : MapClusterPt P_star Filter.atTop P_fam) :
    P_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
      P_star.rowL2L1Norm = (k : ℝ) ∧ IsRowPermutedExtremeStiefel P_star := by
  obtain ⟨hmem, hmin⟩ := mem_and_isMinOn_of_mapClusterPt_max_penalized
    (Matrix.isClosed_stiefelMatrixSet (Fin n) (Fin k)) Matrix.continuous_rowL2L1Norm hg hFam hClust
  have hkn : k ≤ n := by simpa using (Matrix.mem_stiefelMatrixSet_iff.mp hmem).card_le
  obtain ⟨Q₀, hQ₀⟩ := exists_isRowPermutedExtremeStiefel (n := n) (k := k) hkn
  have hle : P_star.rowL2L1Norm ≤ (k : ℝ) :=
    hQ₀.rowL2L1Norm_eq ▸ isMinOn_iff.mp hmin Q₀ hQ₀.mem_stiefelMatrixSet
  have heq : P_star.rowL2L1Norm = (k : ℝ) :=
    le_antisymm hle (card_le_rowL2L1Norm_of_mem_stiefelMatrixSet hmem)
  exact ⟨hmem, heq, (rowL2L1Norm_eq_card_iff_isRowPermutedExtremeStiefel hmem).mp heq⟩

/-- Continuous-objective specialization of `mem_stiefel_and_extreme_of_mapClusterPt_max_regObj`:
any function `g` continuous on the compact Stiefel manifold $\mathbb{O}^{n \times k}$ is bounded
there, so every accumulation point of $(2,1)$-regularized maximizers as $\alpha \to \infty$ is a
row-permuted extreme Stiefel matrix. -/
theorem mem_stiefel_and_extreme_of_mapClusterPt_max_regObj_continuousOn {n k : ℕ}
    {g : Matrix (Fin n) (Fin k) ℝ → ℝ}
    (hg : ContinuousOn g (Matrix.stiefelMatrixSet (Fin n) (Fin k)))
    {P_fam : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hFam : ∀ α > 0, P_fam α ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
      IsMaxOn (fun Q ↦ g Q - α * Q.rowL2L1Norm) (Matrix.stiefelMatrixSet (Fin n) (Fin k))
        (P_fam α))
    {P_star : Matrix (Fin n) (Fin k) ℝ}
    (hClust : MapClusterPt P_star Filter.atTop P_fam) :
    P_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
      P_star.rowL2L1Norm = (k : ℝ) ∧ IsRowPermutedExtremeStiefel P_star := by
  obtain ⟨Γ, hΓ⟩ :=
    (Matrix.isCompact_stiefelMatrixSet (Fin n) (Fin k)).exists_bound_of_continuousOn hg
  exact mem_stiefel_and_extreme_of_mapClusterPt_max_regObj
    ⟨Γ, fun Q hQ ↦ by simpa [Real.norm_eq_abs] using hΓ Q hQ⟩ hFam hClust

end ExactStiefelSparsity

/-! ### 5. Smoothed `(2,1)`-regularizer extremal bounds and large-penalty accumulation points -/

section SmoothedSparsity

private lemma jensen_sqrt_sq_add_sub_sq {t ε₀ : ℝ} :
    (t + ε₀ ^ 2) - (t * Real.sqrt (1 + ε₀ ^ 2) + (1 - t) * ε₀) ^ 2 =
      t * (1 - t) * (Real.sqrt (1 + ε₀ ^ 2) - ε₀) ^ 2 := by
  set s : ℝ := Real.sqrt (1 + ε₀ ^ 2)
  have hs : s ^ 2 = 1 + ε₀ ^ 2 := Real.sq_sqrt (by positivity)
  have ht : t + ε₀ ^ 2 = t * s ^ 2 + (1 - t) * ε₀ ^ 2 := by rw [hs]; ring
  rw [ht]
  ring

private lemma linear_le_sqrt_sq_add {t ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * Real.sqrt (1 + ε₀ ^ 2) + (1 - t) * ε₀ ≤ Real.sqrt (t + ε₀ ^ 2) := by
  have hlin_nn : 0 ≤ t * Real.sqrt (1 + ε₀ ^ 2) + (1 - t) * ε₀ :=
    add_nonneg (mul_nonneg ht0 (Real.sqrt_nonneg _)) (mul_nonneg (sub_nonneg.mpr ht1) hε₀)
  rw [← Real.sqrt_sq hlin_nn]
  refine Real.sqrt_le_sqrt (sub_nonneg.mp ?_)
  rw [jensen_sqrt_sq_add_sub_sq]
  exact mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)

/-- For $\varepsilon_0 \ge 0$ and $z \in [0, 1]^n$ with $\sum_i z_i^2 = k$, the smoothed sum
$\sum_i \sqrt{z_i^2 + \varepsilon_0^2}$ is bounded below by
$k \sqrt{1 + \varepsilon_0^2} + (n - k) \varepsilon_0$ and above by
$\sqrt{n (k + n \varepsilon_0^2)}$. -/
theorem sum_sqrt_sq_add_bounds_of_unit_interval_sum_sq_eq {n k : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {z : Fin n → ℝ} (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1)
    (hz_sq : ∑ i, z i ^ 2 = (k : ℝ)) :
    (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ ≤
        ∑ i, Real.sqrt (z i ^ 2 + ε₀ ^ 2) ∧
      ∑ i, Real.sqrt (z i ^ 2 + ε₀ ^ 2) ≤
        Real.sqrt ((n : ℝ) * ((k : ℝ) + (n : ℝ) * ε₀ ^ 2)) := by
  have hkn : k ≤ n := card_le_of_unit_interval_sum_sq_eq hz0 hz1 hz_sq
  refine ⟨?_, ?_⟩
  · have hsum_lin : ∑ i : Fin n,
        (z i ^ 2 * Real.sqrt (1 + ε₀ ^ 2) + (1 - z i ^ 2) * ε₀) =
        (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hz_sq]
      simp [Nat.cast_sub hkn]
    rw [← hsum_lin]
    exact Finset.sum_le_sum fun i _ ↦
      linear_le_sqrt_sq_add hε₀ (sq_nonneg (z i)) (pow_le_one₀ (hz0 i) (hz1 i))
  · have hsum_nn : 0 ≤ ∑ i : Fin n, Real.sqrt (z i ^ 2 + ε₀ ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    rw [← Real.sqrt_sq hsum_nn]
    refine Real.sqrt_le_sqrt ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (z i ^ 2 + ε₀ ^ 2))
    have hsq : ∑ i : Fin n, (Real.sqrt (z i ^ 2 + ε₀ ^ 2)) ^ 2 = (k : ℝ) + (n : ℝ) * ε₀ ^ 2 := by
      simp_rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), Finset.sum_add_distrib, hz_sq]
      simp
    simpa [hsq] using hcs

/-- For $z \in \mathbb{R}_+^n$ with $\sum_i z_i^2 = k$, the upper smoothed bound
$\sum_i \sqrt{z_i^2 + \varepsilon_0^2} = \sqrt{n (k + n \varepsilon_0^2)}$ holds if and only if
$z_i = \sqrt{k / n}$ for every `i`. -/
theorem sum_sqrt_sq_add_eq_sqrt_mul_iff_forall_eq {n k : ℕ} {ε₀ : ℝ} {z : Fin n → ℝ}
    (hz0 : ∀ i, 0 ≤ z i) (hz_sq : ∑ i, z i ^ 2 = (k : ℝ)) :
    ∑ i, Real.sqrt (z i ^ 2 + ε₀ ^ 2) =
        Real.sqrt ((n : ℝ) * ((k : ℝ) + (n : ℝ) * ε₀ ^ 2)) ↔
      ∀ i, z i = Real.sqrt ((k : ℝ) / (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hz_sq ⊢
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let u : Fin n → ℝ := fun i ↦ Real.sqrt (z i ^ 2 + ε₀ ^ 2)
    set c : ℝ := Real.sqrt ((k : ℝ) / (n : ℝ) + ε₀ ^ 2)
    have hc_nn : 0 ≤ (k : ℝ) / (n : ℝ) + ε₀ ^ 2 :=
      add_nonneg (div_nonneg (Nat.cast_nonneg k) hn_pos.le) (sq_nonneg ε₀)
    have hc_sq : c ^ 2 = (k : ℝ) / (n : ℝ) + ε₀ ^ 2 := Real.sq_sqrt hc_nn
    have hu_sq : ∑ i : Fin n, u i ^ 2 = (k : ℝ) + (n : ℝ) * ε₀ ^ 2 := by
      simp_rw [u, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), Finset.sum_add_distrib,
        hz_sq]
      simp
    have hnc : (n : ℝ) * c = Real.sqrt ((n : ℝ) * ((k : ℝ) + (n : ℝ) * ε₀ ^ 2)) := by
      calc (n : ℝ) * c = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt ((k : ℝ) / (n : ℝ) + ε₀ ^ 2) := by
              rw [Real.sqrt_sq hn_pos.le]
        _ = Real.sqrt ((n : ℝ) ^ 2 * ((k : ℝ) / (n : ℝ) + ε₀ ^ 2)) :=
              (Real.sqrt_mul (sq_nonneg (n : ℝ)) _).symm
        _ = Real.sqrt ((n : ℝ) * ((k : ℝ) + (n : ℝ) * ε₀ ^ 2)) :=
              congrArg Real.sqrt (by field_simp [hn_pos.ne'])
    have hid : ∑ i : Fin n, (u i - c) ^ 2 =
        2 * ((k : ℝ) + (n : ℝ) * ε₀ ^ 2) - 2 * c * ∑ i : Fin n, u i := by
      have hexp : ∑ i : Fin n, (u i - c) ^ 2 =
          (∑ i : Fin n, u i ^ 2) - 2 * c * (∑ i : Fin n, u i) + ∑ _i : Fin n, c ^ 2 := by
        simp_rw [show ∀ i : Fin n, (u i - c) ^ 2 = u i ^ 2 - 2 * c * u i + c ^ 2 from
          fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, hu_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc_sq]
      field_simp [hn_pos.ne']
      ring
    refine ⟨fun hsum i ↦ ?_, fun hall ↦ ?_⟩
    · have hzero : ∑ j : Fin n, (u j - c) ^ 2 = 0 := by
        have hprod : c * ((n : ℝ) * c) = (k : ℝ) + (n : ℝ) * ε₀ ^ 2 := by
          calc c * ((n : ℝ) * c) = (n : ℝ) * c ^ 2 := by ring
            _ = (k : ℝ) + (n : ℝ) * ε₀ ^ 2 := by rw [hc_sq]; field_simp [hn_pos.ne']
        change ∑ j : Fin n, u j = Real.sqrt ((n : ℝ) * ((k : ℝ) + (n : ℝ) * ε₀ ^ 2)) at hsum
        rw [hid, hsum, ← hnc]
        linarith
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (u j - c))).mp hzero i
        (Finset.mem_univ i)
      have hui : u i = c := sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)
      have hsq_eq : u i ^ 2 = c ^ 2 := congrArg (· ^ 2) hui
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), hc_sq] at hsq_eq
      have hzi_sq : z i ^ 2 = (k : ℝ) / (n : ℝ) := by linarith
      rw [← Real.sqrt_sq (hz0 i), hzi_sq]
    · change ∑ i : Fin n, u i = Real.sqrt ((n : ℝ) * ((k : ℝ) + (n : ℝ) * ε₀ ^ 2))
      have hu_eq : ∀ i : Fin n, u i = c := fun i ↦ by
        simp only [u, c, hall i,
          Real.sq_sqrt (div_nonneg (Nat.cast_nonneg k) hn_pos.le)]
      simp_rw [hu_eq]
      simpa using hnc

/-- For $\varepsilon_0 \ge 0$ and $z \in [0, 1]^n$ with $\sum_i z_i^2 = k$, the lower smoothed
bound $\sum_i \sqrt{z_i^2 + \varepsilon_0^2} = k \sqrt{1 + \varepsilon_0^2} + (n - k) \varepsilon_0$
holds if and only if `z` is a permutation of `(1, ..., 1, 0, ..., 0)` with `k` ones and `n - k`
zeros. -/
theorem sum_sqrt_sq_add_eq_lower_iff_exists_perm_indicator {n k : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {z : Fin n → ℝ} (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1)
    (hz_sq : ∑ i, z i ^ 2 = (k : ℝ)) :
    ∑ i, Real.sqrt (z i ^ 2 + ε₀ ^ 2) =
        (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, z (σ i) = if i.1 < k then 1 else 0 := by
  have hkn : k ≤ n := card_le_of_unit_interval_sum_sq_eq hz0 hz1 hz_sq
  rw [← zero_or_one_iff_exists_perm_indicator hz0 hz1 hz_sq]
  let a : Fin n → ℝ := fun i ↦ z i ^ 2 * Real.sqrt (1 + ε₀ ^ 2) + (1 - z i ^ 2) * ε₀
  let b : Fin n → ℝ := fun i ↦ Real.sqrt (z i ^ 2 + ε₀ ^ 2)
  have hsum_a : ∑ i : Fin n, a i =
      (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ := by
    simp_rw [a, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hz_sq]
    simp [Nat.cast_sub hkn]
  have hab : ∀ i : Fin n, a i ≤ b i := fun i ↦
    linear_le_sqrt_sq_add hε₀ (sq_nonneg (z i)) (pow_le_one₀ (hz0 i) (hz1 i))
  have hs_gt : ε₀ < Real.sqrt (1 + ε₀ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hε₀]
    exact Real.sqrt_lt_sqrt (sq_nonneg ε₀) (by linarith)
  refine ⟨fun heq i ↦ ?_, fun h01 ↦ ?_⟩
  · have hba : ∑ j : Fin n, b j = ∑ j : Fin n, a j := heq.trans hsum_a.symm
    have hpt : b i = a i :=
      ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hab j).mp hba.symm i (Finset.mem_univ i)).symm
    have hsq_eq : b i ^ 2 = a i ^ 2 := congrArg (· ^ 2) hpt
    have hb_sq : b i ^ 2 = z i ^ 2 + ε₀ ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hjensen := jensen_sqrt_sq_add_sub_sq (t := z i ^ 2) (ε₀ := ε₀)
    have hprod0 : z i ^ 2 * (1 - z i ^ 2) * (Real.sqrt (1 + ε₀ ^ 2) - ε₀) ^ 2 = 0 := by
      linarith [hsq_eq, hb_sq, hjensen]
    have hgap_ne : (Real.sqrt (1 + ε₀ ^ 2) - ε₀) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (sub_ne_zero.mpr hs_gt.ne')
    rcases mul_eq_zero.mp (mul_eq_zero.mp hprod0 |>.resolve_right hgap_ne) with hz2 | h1z2
    · exact Or.inl (sq_eq_zero_iff.mp hz2)
    · have hz2_eq : z i ^ 2 = 1 := (sub_eq_zero.mp h1z2).symm
      exact Or.inr (by nlinarith [hz0 i, hz2_eq])
  · rw [← hsum_a]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases h01 i with h0 | h1
    · simp [a, h0, Real.sqrt_sq hε₀]
    · simp [a, h1]

/-- Whenever $\varepsilon_0 \ge 0$ and $1 \le k < n$, the smoothed lower bound is strictly smaller
than the smoothed upper bound:
$k \sqrt{1 + \varepsilon_0^2} + (n - k) \varepsilon_0 < \sqrt{n (k + n \varepsilon_0^2)}$. -/
theorem strict_lt_sqrt_mul_of_lt {n k : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ <
      Real.sqrt ((n : ℝ) * ((k : ℝ) + (n : ℝ) * ε₀ ^ 2)) := by
  let z : Fin n → ℝ := fun i ↦ if i.1 < k then 1 else 0
  have hz0 : ∀ i, 0 ≤ z i := fun i ↦ by simp only [z]; split_ifs <;> norm_num
  have hz1 : ∀ i, z i ≤ 1 := fun i ↦ by simp only [z]; split_ifs <;> norm_num
  have hz_sq : ∑ i : Fin n, z i ^ 2 = (k : ℝ) := by
    have h1 : (∑ i : Fin n, z i ^ 2) = ∑ i : Fin n, if h : i.1 < k then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i.1 < k <;> simp [z, hi]
    rw [h1, sum_fin_ite_lt_eq hkn.le (fun _ ↦ (1 : ℝ))]
    simp
  have hlow : ∑ i : Fin n, Real.sqrt (z i ^ 2 + ε₀ ^ 2) =
      (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ :=
    (sum_sqrt_sq_add_eq_lower_iff_exists_perm_indicator hε₀ hz0 hz1 hz_sq).mpr
      ⟨Equiv.refl (Fin n), fun i ↦ rfl⟩
  have hle : (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ ≤
      Real.sqrt ((n : ℝ) * ((k : ℝ) + (n : ℝ) * ε₀ ^ 2)) :=
    hlow ▸ (sum_sqrt_sq_add_bounds_of_unit_interval_sum_sq_eq hε₀ hz0 hz1 hz_sq).2
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hall := (sum_sqrt_sq_add_eq_sqrt_mul_iff_forall_eq hz0 hz_sq).mp (hlow.trans heq)
  let i₀ : Fin n := ⟨0, lt_trans (by omega : 0 < k) hkn⟩
  let i₁ : Fin n := ⟨k, hkn⟩
  have h0 : z i₀ = 1 := by simp [z, i₀, show 0 < k by omega]
  have h1 : z i₁ = 0 := by simp [z, i₁]
  linarith [hall i₀, hall i₁]

/-- For $P \in \mathbb{O}^{n \times k}$ and $\varepsilon_0 \ge 0$, `smoothedRowL2L1 ε₀ P` is at
least $k \sqrt{1 + \varepsilon_0^2} + (n - k) \varepsilon_0$. -/
theorem smoothedRowL2L1_ge_of_mem_stiefelMatrixSet {n k : ℕ}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ ≤ smoothedRowL2L1 ε₀ P := by
  have hz_sq : ∑ i : Fin n, (P.rowL2Norm i) ^ 2 = (k : ℝ) := by
    simpa using sum_rowL2Norm_sq_of_mem_stiefelMatrixSet hP
  rw [smoothedRowL2L1_def]
  exact (sum_sqrt_sq_add_bounds_of_unit_interval_sum_sq_eq hε₀
    (fun i ↦ P.rowL2Norm_nonneg i)
    (fun i ↦ rowL2Norm_le_one_of_mem_stiefelMatrixSet hP i) hz_sq).1

/-- For $P \in \mathbb{O}^{n \times k}$ and $\varepsilon_0 \ge 0$, `smoothedRowL2L1 ε₀ P` attains
$k \sqrt{1 + \varepsilon_0^2} + (n - k) \varepsilon_0$ if and only if `P` is a row-permuted extreme
Stiefel matrix. -/
theorem smoothedRowL2L1_eq_iff_isRowPermutedExtremeStiefel {n k : ℕ}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    smoothedRowL2L1 ε₀ P = (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ ↔
      IsRowPermutedExtremeStiefel P := by
  have hz_sq : ∑ i : Fin n, (P.rowL2Norm i) ^ 2 = (k : ℝ) := by
    simpa using sum_rowL2Norm_sq_of_mem_stiefelMatrixSet hP
  rw [smoothedRowL2L1_def,
    sum_sqrt_sq_add_eq_lower_iff_exists_perm_indicator hε₀
      (fun i ↦ P.rowL2Norm_nonneg i)
      (fun i ↦ rowL2Norm_le_one_of_mem_stiefelMatrixSet hP i) hz_sq,
    ← sum_eq_card_iff_exists_perm_indicator
      (fun i ↦ P.rowL2Norm_nonneg i)
      (fun i ↦ rowL2Norm_le_one_of_mem_stiefelMatrixSet hP i) hz_sq,
    ← Matrix.rowL2L1Norm_def,
    rowL2L1Norm_eq_card_iff_isRowPermutedExtremeStiefel hP]

/-- For $P \in \mathbb{O}^{n \times k}$ and $\varepsilon_0 \ge 0$, attaining the minimum of
`smoothedRowL2L1 ε₀` over $\mathbb{O}^{n \times k}$ is equivalent to $\|P\|_{2,1} = k$. -/
theorem smoothedRowL2L1_eq_iff_rowL2L1Norm_eq_card {n k : ℕ}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    smoothedRowL2L1 ε₀ P = (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ ↔
      P.rowL2L1Norm = (k : ℝ) :=
  (smoothedRowL2L1_eq_iff_isRowPermutedExtremeStiefel hP hε₀).trans
    (rowL2L1Norm_eq_card_iff_isRowPermutedExtremeStiefel hP).symm

/-- If $\varepsilon_0 \ge 0$, `g` is bounded on $\mathbb{O}^{n \times k}$,
$P_\alpha \in \mathbb{O}^{n \times k}$ maximizes
$Q \mapsto g(Q) - \alpha\,\mathrm{smoothedRowL2L1}(\varepsilon_0, Q)$ over
$\mathbb{O}^{n \times k}$ for every $\alpha > 0$, and $P_*$ is an accumulation point of $P_\alpha$
as $\alpha \to \infty$, then $P_* \in \mathbb{O}^{n \times k}$, `smoothedRowL2L1 ε₀ P_*` equals
$k \sqrt{1 + \varepsilon_0^2} + (n - k) \varepsilon_0$, and $P_*$ is a row-permuted extreme
Stiefel matrix. -/
theorem mem_stiefel_and_extreme_of_mapClusterPt_max_smoothedObj {n k : ℕ}
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {g : Matrix (Fin n) (Fin k) ℝ → ℝ}
    (hg : ∃ Γ : ℝ, ∀ Q ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k), |g Q| ≤ Γ)
    {P_fam : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hFam : ∀ α > 0, P_fam α ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
      IsMaxOn (fun Q ↦ g Q - α * smoothedRowL2L1 ε₀ Q)
        (Matrix.stiefelMatrixSet (Fin n) (Fin k)) (P_fam α))
    {P_star : Matrix (Fin n) (Fin k) ℝ}
    (hClust : MapClusterPt P_star Filter.atTop P_fam) :
    P_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
      smoothedRowL2L1 ε₀ P_star =
        (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ ∧
      IsRowPermutedExtremeStiefel P_star := by
  obtain ⟨hmem, hmin⟩ := mem_and_isMinOn_of_mapClusterPt_max_penalized
    (Matrix.isClosed_stiefelMatrixSet (Fin n) (Fin k)) (continuous_smoothedRowL2L1 ε₀)
    hg hFam hClust
  have hkn : k ≤ n := by simpa using (Matrix.mem_stiefelMatrixSet_iff.mp hmem).card_le
  obtain ⟨Q₀, hQ₀⟩ := exists_isRowPermutedExtremeStiefel (n := n) (k := k) hkn
  have hQ₀_val : smoothedRowL2L1 ε₀ Q₀ =
      (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ :=
    (smoothedRowL2L1_eq_iff_isRowPermutedExtremeStiefel hQ₀.mem_stiefelMatrixSet hε₀).mpr hQ₀
  have hle : smoothedRowL2L1 ε₀ P_star ≤
      (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ :=
    hQ₀_val ▸ isMinOn_iff.mp hmin Q₀ hQ₀.mem_stiefelMatrixSet
  have heq : smoothedRowL2L1 ε₀ P_star =
      (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ :=
    le_antisymm hle (smoothedRowL2L1_ge_of_mem_stiefelMatrixSet hmem hε₀)
  exact ⟨hmem, heq, (smoothedRowL2L1_eq_iff_isRowPermutedExtremeStiefel hmem hε₀).mp heq⟩

/-- Continuous-objective specialization of
`mem_stiefel_and_extreme_of_mapClusterPt_max_smoothedObj`: if $\varepsilon_0 \ge 0$ and `g` is
continuous on $\mathbb{O}^{n \times k}$, every accumulation point of maximizers of the smoothed
objective as $\alpha \to \infty$ is a row-permuted extreme Stiefel matrix. -/
theorem mem_stiefel_and_extreme_of_mapClusterPt_max_smoothedObj_continuousOn {n k : ℕ}
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {g : Matrix (Fin n) (Fin k) ℝ → ℝ}
    (hg : ContinuousOn g (Matrix.stiefelMatrixSet (Fin n) (Fin k)))
    {P_fam : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hFam : ∀ α > 0, P_fam α ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
      IsMaxOn (fun Q ↦ g Q - α * smoothedRowL2L1 ε₀ Q)
        (Matrix.stiefelMatrixSet (Fin n) (Fin k)) (P_fam α))
    {P_star : Matrix (Fin n) (Fin k) ℝ}
    (hClust : MapClusterPt P_star Filter.atTop P_fam) :
    P_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
      smoothedRowL2L1 ε₀ P_star =
        (k : ℝ) * Real.sqrt (1 + ε₀ ^ 2) + ((n - k : ℕ) : ℝ) * ε₀ ∧
      IsRowPermutedExtremeStiefel P_star := by
  obtain ⟨Γ, hΓ⟩ :=
    (Matrix.isCompact_stiefelMatrixSet (Fin n) (Fin k)).exists_bound_of_continuousOn hg
  exact mem_stiefel_and_extreme_of_mapClusterPt_max_smoothedObj hε₀
    ⟨Γ, fun Q hQ ↦ by simpa [Real.norm_eq_abs] using hΓ Q hQ⟩ hFam hClust

end SmoothedSparsity

end Papers.arxiv_2609_26675
