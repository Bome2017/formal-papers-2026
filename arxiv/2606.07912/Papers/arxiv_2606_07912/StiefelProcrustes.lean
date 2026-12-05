module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedang M. Deshpande, Raktim Bhattacharya,
   "On Improved Statistical Accuracy of Low-Order Polynomial Chaos Approximations",
   arXiv:2606.07912 (v1), https://arxiv.org/abs/2606.07912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.MetricProjection

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Rectangular Stiefel Orthogonal Procrustes Theory

Establishes the rectangular Stiefel orthogonal Procrustes theory over row-orthonormal matrices
`U : Matrix (Fin n) (Fin N) ℝ` satisfying `U * Uᵀ = 1`, bridging to `PaperLib`'s canonical
Stiefel constraint set `Matrix.stiefelMatrixSet` and Frobenius metric projection
`NormedSpace.metricProjSet`, proving the dimension necessity `n ≤ N`, global trace maximization
and weighted Frobenius optimality, and uniqueness of the Stiefel SVD factor for full-row-rank
targets.

## Main declarations

* `stiefelTruncMatrix`, `stiefelTruncMatrix_mul_transpose`, `transpose_mem_stiefelMatrixSet_iff`,
  `le_of_mul_transpose_eq_one`: leading-identity truncation `[I_n, 0_{n × (N - n)}]`, bridge to
  `Matrix.stiefelMatrixSet`, and necessity of `n ≤ N` for row orthonormality `U * Uᵀ = 1`.
* `procrustesMaxTrace`, `procrustesMaxTrace_mul_transpose`, `trace_mul_transpose_le_of_isFullSVD`,
  `trace_mul_transpose_le_procrustesMaxTrace`, `procrustesMaxTrace_transpose_mem_metricProjSet`:
  canonical full-SVD Stiefel projection, global trace maximization, and membership in
  `NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin N) (Fin n)) Cᵀ`.
* `frobenius_norm_sq_eq_trace_mul_transpose`, `trace_mul_sub_mul_transpose_eq`,
  `frobenius_norm_sq_mul_sub_eq`, `frobenius_norm_sq_mul_sub_le_procrustesMaxTrace`: weighted
  Stiefel Frobenius objective expansion and global optimality of `procrustesMaxTrace (Lᵀ * B)`.
* `fullSVD_stiefel_eq_of_pos`, `procrustesMaxTrace_eq_of_isFullSVD_pos`: uniqueness of the
  Stiefel factor `D.U * [I_n, 0] * D.Vᵀ` across all full SVDs of a full-row-rank matrix.

## Source correspondence

Corresponds to `acc2026_v2.tex` (`arXiv:2606.07912v1`), Section 2
(`lines 195, 232, 242–246, 260–274`) and Section 3 (`lines 405–408, 444–452`).

## Formalization notes

None for the general Procrustes and Stiefel results in this module; see
`Papers/arxiv_2606_07912/README.md` (`## Formalization Notes`) for how weighted (`Lᵀ`) vs.
unweighted (`L⁻¹`) Procrustes projection applies to Theorems 2 and 3.
-/

public section

namespace Papers.arxiv_2606_07912

open Finset
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Truncation Matrix and Canonical Stiefel Constraint Bridge -/

section StiefelConstraint

/-- The `n × N` leading-identity truncation matrix `[I_n, 0_{n × (N - n)}]` having `1` on the
main diagonal `i.1 = j.1` and `0` elsewhere. -/
def stiefelTruncMatrix (n N : ℕ) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Definitional formula for `stiefelTruncMatrix`. -/
theorem stiefelTruncMatrix_def (n N : ℕ) :
    stiefelTruncMatrix n N = Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0 := by rfl

@[simp, grind =]
theorem stiefelTruncMatrix_apply (n N : ℕ) (i : Fin n) (j : Fin N) :
    stiefelTruncMatrix n N i j = if i.1 = j.1 then 1 else 0 := by rfl

/-- When `n ≤ N`, `stiefelTruncMatrix n N` has orthonormal rows: `T * Tᵀ = 1`. -/
theorem stiefelTruncMatrix_mul_transpose {n N : ℕ} (hnN : n ≤ N) :
    stiefelTruncMatrix n N * (stiefelTruncMatrix n N)ᵀ = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hiN : i.1 < N := lt_of_lt_of_le i.2 hnN
  rw [Finset.sum_eq_single ⟨i.1, hiN⟩]
  · simp only [stiefelTruncMatrix_apply, Matrix.transpose_apply, ↓reduceIte]
    by_cases hik : i = k
    · subst hik; simp
    · have hne : k.1 ≠ i.1 := fun h ↦ hik (Fin.ext h.symm)
      simp [hik, hne]
  · intro j _ hj
    have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
    simp [stiefelTruncMatrix_apply, hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Bridge between row-orthonormal Stiefel matrices `U * Uᵀ = 1` and `PaperLib`'s canonical
column-orthonormal Stiefel set `Matrix.stiefelMatrixSet (Fin N) (Fin n)`. -/
theorem transpose_mem_stiefelMatrixSet_iff {n N : ℕ} {U : Matrix (Fin n) (Fin N) ℝ} :
    Uᵀ ∈ Matrix.stiefelMatrixSet (Fin N) (Fin n) ↔ U * Uᵀ = 1 := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]

/-- Dimension necessity for row-orthonormal Stiefel matrices: if `U : Matrix (Fin n) (Fin N) ℝ`
satisfies `U * Uᵀ = 1`, then `n ≤ N`. -/
theorem le_of_mul_transpose_eq_one {n N : ℕ} {U : Matrix (Fin n) (Fin N) ℝ} (hU : U * Uᵀ = 1) :
    n ≤ N := by
  have hne : (Matrix.stiefelMatrixSet (Fin N) (Fin n)).Nonempty :=
    ⟨Uᵀ, transpose_mem_stiefelMatrixSet_iff.mpr hU⟩
  simpa using (Matrix.stiefelMatrixSet_nonempty_iff (Fin N) (Fin n)).mp hne

end StiefelConstraint

/-! ### 2. Rectangular Stiefel Orthogonal Procrustes Optimality -/

section RectangularProcrustes

/-- Given an `n × N` matrix `C`, `procrustesMaxTrace C` is `D.U * [I_n, 0] * D.Vᵀ` from the
canonical full SVD `C = D.U * Σ * D.Vᵀ`. -/
noncomputable def procrustesMaxTrace {n N : ℕ} (C : Matrix (Fin n) (Fin N) ℝ) :
    Matrix (Fin n) (Fin N) ℝ :=
  let D := Matrix.canonicalFullSVD C
  D.U * stiefelTruncMatrix n N * D.Vᵀ

/-- Definitional formula for `procrustesMaxTrace`. -/
theorem procrustesMaxTrace_def {n N : ℕ} (C : Matrix (Fin n) (Fin N) ℝ) :
    procrustesMaxTrace C =
      (Matrix.canonicalFullSVD C).U * stiefelTruncMatrix n N *
        (Matrix.canonicalFullSVD C).Vᵀ := by rfl

private lemma mul_transpose_eq_one_of_fullSVD {n N : ℕ} (hnN : n ≤ N)
    {C : Matrix (Fin n) (Fin N) ℝ} {D : Matrix.FullSVD n N} (hD : D.IsFullSVD C) :
    (D.U * stiefelTruncMatrix n N * D.Vᵀ) * (D.U * stiefelTruncMatrix n N * D.Vᵀ)ᵀ = 1 := by
  rcases (Matrix.FullSVD.isFullSVD_iff D C).mp hD with ⟨hU, hV, -, -, -⟩
  have hU_mul : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  have hV_mul : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hV
  calc
    (D.U * stiefelTruncMatrix n N * D.Vᵀ) * (D.U * stiefelTruncMatrix n N * D.Vᵀ)ᵀ
        = D.U * stiefelTruncMatrix n N * (D.Vᵀ * D.V) *
            (stiefelTruncMatrix n N)ᵀ * D.Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = D.U * (stiefelTruncMatrix n N * (stiefelTruncMatrix n N)ᵀ) * D.Uᵀ := by
          rw [hV_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.U * D.Uᵀ := by rw [stiefelTruncMatrix_mul_transpose hnN, Matrix.mul_one]
    _ = 1 := hU_mul

/-- When `n ≤ N`, `procrustesMaxTrace C` has orthonormal rows (`U * Uᵀ = 1`). -/
theorem procrustesMaxTrace_mul_transpose {n N : ℕ} (hnN : n ≤ N)
    (C : Matrix (Fin n) (Fin N) ℝ) :
    procrustesMaxTrace C * (procrustesMaxTrace C)ᵀ = 1 :=
  mul_transpose_eq_one_of_fullSVD hnN (Matrix.isFullSVD_canonicalFullSVD C)

private lemma trace_sigmaMatrix_mul_transpose {n N : ℕ} (hnN : n ≤ N)
    (D : Matrix.FullSVD n N) (P : Matrix (Fin n) (Fin N) ℝ) :
    (D.sigmaMatrix * Pᵀ).trace =
      ∑ i : Fin n, D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, lt_of_lt_of_le i.2 hnN⟩⟩ *
        P i ⟨i.1, lt_of_lt_of_le i.2 hnN⟩ := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  have hiN : i.1 < N := lt_of_lt_of_le i.2 hnN
  rw [Finset.sum_eq_single ⟨i.1, hiN⟩]
  · simp [Matrix.FullSVD.sigmaMatrix_apply]
  · intro j _ hj
    have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
    simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma trace_mul_transpose_eq_sum_of_isFullSVD {n N : ℕ} (hnN : n ≤ N)
    {C : Matrix (Fin n) (Fin N) ℝ} {D₀ : Matrix.FullSVD n N} (hD₀ : D₀.IsFullSVD C)
    (W : Matrix (Fin n) (Fin N) ℝ) :
    (C * Wᵀ).trace =
      ∑ i : Fin n, D₀.s ⟨i.1, Nat.lt_min.2 ⟨i.2, lt_of_lt_of_le i.2 hnN⟩⟩ *
        (D₀.Uᵀ * W * D₀.V) i ⟨i.1, lt_of_lt_of_le i.2 hnN⟩ := by
  rcases (Matrix.FullSVD.isFullSVD_iff D₀ C).mp hD₀ with ⟨-, -, -, -, hC₀⟩
  have h1 : (C * Wᵀ).trace = (D₀.sigmaMatrix * (D₀.Uᵀ * W * D₀.V)ᵀ).trace := by
    calc (C * Wᵀ).trace = (D₀.U * (D₀.sigmaMatrix * (D₀.Vᵀ * Wᵀ))).trace := by
          rw [hC₀, Matrix.FullSVD.eval_def]; simp only [Matrix.mul_assoc]
      _ = ((D₀.sigmaMatrix * (D₀.Vᵀ * Wᵀ)) * D₀.U).trace := Matrix.trace_mul_comm _ _
      _ = (D₀.sigmaMatrix * (D₀.Uᵀ * W * D₀.V)ᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [h1, trace_sigmaMatrix_mul_transpose hnN D₀ (D₀.Uᵀ * W * D₀.V)]

/-- For any full SVD `D` of `C : Matrix (Fin n) (Fin N) ℝ` with `n ≤ N`,
`U* = D.U * [I_n, 0] * D.Vᵀ` maximizes `(C * Uᵀ).trace` over all `U` with `U * Uᵀ = 1`. -/
theorem trace_mul_transpose_le_of_isFullSVD {n N : ℕ} (hnN : n ≤ N)
    {C : Matrix (Fin n) (Fin N) ℝ} {D : Matrix.FullSVD n N} (hD : D.IsFullSVD C)
    {U : Matrix (Fin n) (Fin N) ℝ} (hU : U * Uᵀ = 1) :
    (C * Uᵀ).trace ≤ (C * (D.U * stiefelTruncMatrix n N * D.Vᵀ)ᵀ).trace := by
  rcases (Matrix.FullSVD.isFullSVD_iff D C).mp hD with ⟨hDU, hDV, hs, -, -⟩
  have hDU_mul : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hDU
  have hDV_mul : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp hDV
  have hDV_mul' : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hDV
  let P : Matrix (Fin n) (Fin N) ℝ := D.Uᵀ * U * D.V
  have hPPt : P * Pᵀ = 1 := by
    calc
      P * Pᵀ = D.Uᵀ * U * (D.V * D.Vᵀ) * Uᵀ * D.U := by
        simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = D.Uᵀ * (U * Uᵀ) * D.U := by
        rw [hDV_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.Uᵀ * D.U := by rw [hU, Matrix.mul_one]
      _ = 1 := hDU_mul
  have hP_diag_le (i : Fin n) : P i ⟨i.1, lt_of_lt_of_le i.2 hnN⟩ ≤ 1 := by
    have hiN : i.1 < N := lt_of_lt_of_le i.2 hnN
    let j₀ : Fin N := ⟨i.1, hiN⟩
    have hdiag : (P * Pᵀ) i i = 1 := by rw [hPPt, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hdiag
    have hsq_le : P i j₀ ^ 2 ≤ 1 := by
      rw [← hdiag, sq]
      have hterm : P i j₀ * P i j₀ = P i j₀ * Pᵀ j₀ i := rfl
      rw [hterm]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (P i j)) (Finset.mem_univ j₀)
    nlinarith
  let U_opt := D.U * stiefelTruncMatrix n N * D.Vᵀ
  have hP_opt : D.Uᵀ * U_opt * D.V = stiefelTruncMatrix n N := by
    calc
      D.Uᵀ * (D.U * stiefelTruncMatrix n N * D.Vᵀ) * D.V
          = (D.Uᵀ * D.U) * stiefelTruncMatrix n N * (D.Vᵀ * D.V) := by
            simp only [Matrix.mul_assoc]
      _ = stiefelTruncMatrix n N := by rw [hDU_mul, hDV_mul', Matrix.one_mul, Matrix.mul_one]
  rw [trace_mul_transpose_eq_sum_of_isFullSVD hnN hD U,
    trace_mul_transpose_eq_sum_of_isFullSVD hnN hD U_opt, hP_opt]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hiN : i.1 < N := lt_of_lt_of_le i.2 hnN
  simp only [stiefelTruncMatrix_apply, ↓reduceIte, mul_one]
  exact mul_le_of_le_one_right (hs ⟨i.1, Nat.lt_min.2 ⟨i.2, hiN⟩⟩) (hP_diag_le i)

/-- `procrustesMaxTrace C` maximizes `(C * Uᵀ).trace` over all `U : Matrix (Fin n) (Fin N) ℝ`
with `U * Uᵀ = 1` whenever `n ≤ N`. -/
theorem trace_mul_transpose_le_procrustesMaxTrace {n N : ℕ} (hnN : n ≤ N)
    (C : Matrix (Fin n) (Fin N) ℝ) {U : Matrix (Fin n) (Fin N) ℝ} (hU : U * Uᵀ = 1) :
    (C * Uᵀ).trace ≤ (C * (procrustesMaxTrace C)ᵀ).trace :=
  trace_mul_transpose_le_of_isFullSVD hnN (Matrix.isFullSVD_canonicalFullSVD C) hU

/-- Squared Frobenius norm of a real matrix equals `(A * Aᵀ).trace`. -/
theorem frobenius_norm_sq_eq_trace_mul_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]

/-- Trace of the Gram product `(L * U - B) * (L * U - B)ᵀ` for `U * Uᵀ = 1`. -/
theorem trace_mul_sub_mul_transpose_eq {m n N : ℕ} (L : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin N) ℝ) {U : Matrix (Fin n) (Fin N) ℝ} (hU : U * Uᵀ = 1) :
    ((L * U - B) * (L * U - B)ᵀ).trace =
      (L * Lᵀ).trace + (B * Bᵀ).trace - 2 * ((Lᵀ * B) * Uᵀ).trace := by
  have hcross₁ : (B * Uᵀ * Lᵀ).trace = ((Lᵀ * B) * Uᵀ).trace := by
    rw [Matrix.trace_mul_comm (B * Uᵀ) Lᵀ, Matrix.mul_assoc]
  have hcross₂ : (L * U * Bᵀ).trace = ((Lᵀ * B) * Uᵀ).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc]
    exact hcross₁
  have hexp : (L * U - B) * (L * U - B)ᵀ =
      L * Lᵀ - B * Uᵀ * Lᵀ - L * U * Bᵀ + B * Bᵀ := by
    calc
      (L * U - B) * (L * U - B)ᵀ
          = (L * U - B) * (Uᵀ * Lᵀ - Bᵀ) := by
            rw [Matrix.transpose_sub, Matrix.transpose_mul]
      _ = L * (U * Uᵀ) * Lᵀ - B * Uᵀ * Lᵀ - L * U * Bᵀ + B * Bᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
            abel
      _ = L * Lᵀ - B * Uᵀ * Lᵀ - L * U * Bᵀ + B * Bᵀ := by
            rw [hU, Matrix.mul_one]
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hcross₁, hcross₂]
  ring

/-- Quadratic Frobenius norm identity for rectangular Stiefel matrices `U * Uᵀ = 1`:
`‖L * U - B‖_F ^ 2 = ‖L‖_F ^ 2 + ‖B‖_F ^ 2 - 2 * ((Lᵀ * B) * Uᵀ).trace`. -/
theorem frobenius_norm_sq_mul_sub_eq {m n N : ℕ} (L : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin N) ℝ) {U : Matrix (Fin n) (Fin N) ℝ} (hU : U * Uᵀ = 1) :
    ‖L * U - B‖ ^ 2 = ‖L‖ ^ 2 + ‖B‖ ^ 2 - 2 * ((Lᵀ * B) * Uᵀ).trace := by
  rw [frobenius_norm_sq_eq_trace_mul_transpose (L * U - B),
    frobenius_norm_sq_eq_trace_mul_transpose L,
    frobenius_norm_sq_eq_trace_mul_transpose B,
    trace_mul_sub_mul_transpose_eq L B hU]

/-- Global Frobenius optimality of `procrustesMaxTrace (Lᵀ * B)` over all row-orthonormal
matrices `U` (`U * Uᵀ = 1`) for `n ≤ N`. -/
theorem frobenius_norm_sq_mul_sub_le_procrustesMaxTrace {m n N : ℕ} (hnN : n ≤ N)
    (L : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin N) ℝ)
    {U : Matrix (Fin n) (Fin N) ℝ} (hU : U * Uᵀ = 1) :
    ‖L * procrustesMaxTrace (Lᵀ * B) - B‖ ^ 2 ≤ ‖L * U - B‖ ^ 2 := by
  rw [frobenius_norm_sq_mul_sub_eq L B (procrustesMaxTrace_mul_transpose hnN (Lᵀ * B)),
    frobenius_norm_sq_mul_sub_eq L B hU]
  have htr := trace_mul_transpose_le_procrustesMaxTrace hnN (Lᵀ * B) hU
  linarith

/-- `(procrustesMaxTrace C)ᵀ` belongs to the Frobenius metric projection of `Cᵀ` onto the
canonical Stiefel constraint set `Matrix.stiefelMatrixSet (Fin N) (Fin n)`. -/
theorem procrustesMaxTrace_transpose_mem_metricProjSet {n N : ℕ} (hnN : n ≤ N)
    (C : Matrix (Fin n) (Fin N) ℝ) :
    (procrustesMaxTrace C)ᵀ ∈
      NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin N) (Fin n)) Cᵀ := by
  have hmem : (procrustesMaxTrace C)ᵀ ∈ Matrix.stiefelMatrixSet (Fin N) (Fin n) :=
    transpose_mem_stiefelMatrixSet_iff.mpr (procrustesMaxTrace_mul_transpose hnN C)
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨_, hmem⟩]
  refine ⟨hmem, fun Q hQ ↦ ?_⟩
  have hQt : Qᵀ * (Qᵀ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hQ)
  have htr : (Qᵀ * Cᵀ).trace ≤ ((procrustesMaxTrace C) * Cᵀ).trace := by
    have h1 := trace_mul_transpose_le_procrustesMaxTrace hnN C hQt
    rw [← Matrix.trace_transpose (C * (Qᵀ)ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
      at h1
    rw [← Matrix.trace_transpose (C * (procrustesMaxTrace C)ᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose] at h1
    exact h1
  have hdist_sq :
      ‖Cᵀ - (procrustesMaxTrace C)ᵀ‖ ^ 2 ≤ ‖Cᵀ - Q‖ ^ 2 := by
    rw [Matrix.frobenius_dist_sq_eq_of_stiefelMatrixSet Cᵀ hmem,
      Matrix.frobenius_dist_sq_eq_of_stiefelMatrixSet Cᵀ hQ, Matrix.transpose_transpose]
    linarith
  nlinarith [norm_nonneg (Cᵀ - (procrustesMaxTrace C)ᵀ), norm_nonneg (Cᵀ - Q)]

end RectangularProcrustes

/-! ### 3. Stiefel Factor Uniqueness Across Full SVDs -/

section StiefelUniqueness

/-- When `C : Matrix (Fin n) (Fin N) ℝ` (`n ≤ N`) admits a full SVD `D₀` whose `n` singular
values are all strictly positive, every full SVD `D` of `C` induces the same Stiefel factor
`D.U * stiefelTruncMatrix n N * D.Vᵀ = D₀.U * stiefelTruncMatrix n N * D₀.Vᵀ`. -/
theorem fullSVD_stiefel_eq_of_pos {n N : ℕ} (hnN : n ≤ N)
    {C : Matrix (Fin n) (Fin N) ℝ} {D₀ D : Matrix.FullSVD n N}
    (hD₀ : D₀.IsFullSVD C) (hD : D.IsFullSVD C)
    (hpos : ∀ i : Fin n, 0 < D₀.s ⟨i.1, Nat.lt_min.2 ⟨i.2, lt_of_lt_of_le i.2 hnN⟩⟩) :
    D.U * stiefelTruncMatrix n N * D.Vᵀ = D₀.U * stiefelTruncMatrix n N * D₀.Vᵀ := by
  let U := D.U * stiefelTruncMatrix n N * D.Vᵀ
  let U₀ := D₀.U * stiefelTruncMatrix n N * D₀.Vᵀ
  rcases (Matrix.FullSVD.isFullSVD_iff D₀ C).mp hD₀ with ⟨hU₀_mem, hV₀_mem, -, -, -⟩
  have hDU₀_mul : D₀.U * D₀.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU₀_mem
  have hDU₀_mul' : D₀.Uᵀ * D₀.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU₀_mem
  have hDV₀_mul : D₀.V * D₀.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp hV₀_mem
  have hDV₀_mul' : D₀.Vᵀ * D₀.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hV₀_mem
  have hU_orth := mul_transpose_eq_one_of_fullSVD hnN hD
  have htr_eq : (C * Uᵀ).trace = (C * U₀ᵀ).trace :=
    le_antisymm (trace_mul_transpose_le_of_isFullSVD hnN hD₀ hU_orth)
      (trace_mul_transpose_le_of_isFullSVD hnN hD (mul_transpose_eq_one_of_fullSVD hnN hD₀))
  let P : Matrix (Fin n) (Fin N) ℝ := D₀.Uᵀ * U * D₀.V
  have hPPt : P * Pᵀ = 1 := by
    calc P * Pᵀ = D₀.Uᵀ * U * (D₀.V * D₀.Vᵀ) * Uᵀ * D₀.U := by
          simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = D₀.Uᵀ * (U * Uᵀ) * D₀.U := by
          rw [hDV₀_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_orth, Matrix.mul_one, hDU₀_mul']
  have hrow_sum (i : Fin n) : ∑ j : Fin N, P i j ^ 2 = 1 := by
    have hdiag : (P * Pᵀ) i i = 1 := by rw [hPPt, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hdiag; simpa only [Matrix.transpose_apply, sq] using hdiag
  have hP_le (i : Fin n) : P i ⟨i.1, lt_of_lt_of_le i.2 hnN⟩ ≤ 1 := by
    have hsq : P i ⟨i.1, lt_of_lt_of_le i.2 hnN⟩ ^ 2 ≤ 1 := by
      rw [← hrow_sum i]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (P i j)) (Finset.mem_univ _)
    nlinarith
  have hP₀ : D₀.Uᵀ * U₀ * D₀.V = stiefelTruncMatrix n N := by
    calc D₀.Uᵀ * (D₀.U * stiefelTruncMatrix n N * D₀.Vᵀ) * D₀.V
        = (D₀.Uᵀ * D₀.U) * stiefelTruncMatrix n N * (D₀.Vᵀ * D₀.V) := by
          simp only [Matrix.mul_assoc]
      _ = stiefelTruncMatrix n N := by rw [hDU₀_mul', hDV₀_mul', Matrix.one_mul, Matrix.mul_one]
  have hdiff_zero :
      ∑ i : Fin n, D₀.s ⟨i.1, Nat.lt_min.2 ⟨i.2, lt_of_lt_of_le i.2 hnN⟩⟩ *
        (1 - P i ⟨i.1, lt_of_lt_of_le i.2 hnN⟩) = 0 := by
    have hsub : (∑ i : Fin n, D₀.s ⟨i.1, Nat.lt_min.2 ⟨i.2, lt_of_lt_of_le i.2 hnN⟩⟩ *
        (1 - P i ⟨i.1, lt_of_lt_of_le i.2 hnN⟩)) = (C * U₀ᵀ).trace - (C * Uᵀ).trace := by
      rw [trace_mul_transpose_eq_sum_of_isFullSVD hnN hD₀ U₀,
        trace_mul_transpose_eq_sum_of_isFullSVD hnN hD₀ U, hP₀, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [P, stiefelTruncMatrix_apply]; ring
    rw [hsub, htr_eq, sub_self]
  have hP_diag (i : Fin n) : P i ⟨i.1, lt_of_lt_of_le i.2 hnN⟩ = 1 := by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hpos k).le (sub_nonneg.mpr (hP_le k))).mp hdiff_zero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm with hs0 | hp1
    · exact absurd hs0 (hpos i).ne'
    · linarith
  have hP_eq : P = stiefelTruncMatrix n N := by
    ext i j
    let j₀ : Fin N := ⟨i.1, lt_of_lt_of_le i.2 hnN⟩
    by_cases hij : i.1 = j.1
    · have hj : j = j₀ := Fin.ext hij.symm
      rw [hj, show j₀ = ⟨i.1, lt_of_lt_of_le i.2 hnN⟩ from rfl, hP_diag i]
      simp [stiefelTruncMatrix_apply]
    · have hj_ne : j ≠ j₀ := fun h ↦ hij (congrArg Fin.val h).symm
      have herase := Finset.add_sum_erase Finset.univ (fun k : Fin N ↦ P i k ^ 2)
        (Finset.mem_univ j₀)
      rw [hrow_sum i, hP_diag i, one_pow] at herase
      have hsq0 : P i j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (P i k)).mp (by linarith) j
          (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)
      simp [sq_eq_zero_iff.mp hsq0, stiefelTruncMatrix_apply, hij]
  calc U = (D₀.U * D₀.Uᵀ) * U * (D₀.V * D₀.Vᵀ) := by
        rw [hDU₀_mul, hDV₀_mul, Matrix.one_mul, Matrix.mul_one]
    _ = D₀.U * P * D₀.Vᵀ := by simp only [P, Matrix.mul_assoc]
    _ = U₀ := by rw [hP_eq]

/-- Explicit evaluation of `procrustesMaxTrace C` from any witness full SVD `D₀` with strictly
positive singular values. -/
theorem procrustesMaxTrace_eq_of_isFullSVD_pos {n N : ℕ} (hnN : n ≤ N)
    {C : Matrix (Fin n) (Fin N) ℝ} {D₀ : Matrix.FullSVD n N} (hD₀ : D₀.IsFullSVD C)
    (hpos : ∀ i : Fin n, 0 < D₀.s ⟨i.1, Nat.lt_min.2 ⟨i.2, lt_of_lt_of_le i.2 hnN⟩⟩) :
    procrustesMaxTrace C = D₀.U * stiefelTruncMatrix n N * D₀.Vᵀ := by
  rw [procrustesMaxTrace_def]
  exact fullSVD_stiefel_eq_of_pos hnN hD₀ (Matrix.isFullSVD_canonicalFullSVD C) hpos

end StiefelUniqueness

end Papers.arxiv_2606_07912
