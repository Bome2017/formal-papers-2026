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

public import Papers.arxiv_2609_26675.ThetaTraceRatio

import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Concrete Learning Objectives: MAXBET, Modified LDA, OCCA, and Joint Non-Vacuity

Formalization of regularized MAXBET (Subsection 6.1), modified LDA (Subsection 6.3), regularized
OCCA (Subsection 6.4), the general stopping-criterion normalization factor $\xi > 0$ (Section 3,
line 912), source discrepancy counterexamples, and a concrete `3 × 2` joint non-vacuity witness
under
standard Lean axioms (`arXiv:2609.26675v1`).

## Main declarations

* **Regularized MAXBET (Section 6.1)**: `maxbetObj`, `maxbetTraceMap`, `maxbetOuterFn`,
  `maxbet_typo_outerFn_counterexample`, `maxbetNEPvMatrixFam`, `isAtomicNEPvFamily_maxbetTraceMap`,
  `maxbetSmoothedGrad`, `maxbetSmoothedNEPvMatrix`, `euclideanGrad_smoothedRegObj_maxbetObj`,
  `isStiefelKKT_maxbet_iff`, `maxbetXi`, `maxbetXi_pos`, `locg_maxbetSmoothedNEPvMatrix`,
  `locg_mul_reuse_identities`, `nepvAnsatz_maxbet`, `mem_stiefelPosSelectorSet_of_isMaxOn_maxbet`,
  `isMaxOn_maxbet_imp_isNEPvSolution_and_eigenvalues₀_eq`.
* **General Section 3 normalization positivity**: `generalXiNorm`, `generalXiNorm_pos`.
* **Modified LDA and OCCA (Sections 6.3--6.4) & non-vacuity**: `modifiedLDAObj`,
  `nepvAnsatz_modifiedLDA`, `isMaxOn_modifiedLDA_imp_isNEPvSolution_and_eigenvalues₀_eq`,
  `occaObj`, `nepvAnsatz_occa`, `isMaxOn_occa_imp_mem_or_neg_mem_and_nepv`,
  `occa_maximizer_not_mem_stiefelPosSelectorSet_counterexample`,
  `learningObjectives_nonvacuity_witness_fin3_fin2`.

## Source correspondence

`arXiv:2609.26675v1` (`NEPvL21rep.tex`):
* Section 3 comment (1) (line 912): general normalization `generalXiNorm` and positivity.
* Section 6.1 (`\eqref{eq:OptSTM-MAXBET}`--`\eqref{eq:NEPv-LOCG:MAXBET}`): MAXBET objective,
  repaired outer function, gradient, NEPv matrix, KKT equivalence, normalization factor `maxbetXi`,
  LOCG reduction, and unconditional maximizer optimality.
* Sections 6.3--6.4 (`\eqref{eq:obj-LDA-modified}`, `\eqref{eq:obj-OCCA}`): modified LDA and
  regularized OCCA specializations.

## Formalization notes

1. `\eqref{eq:obj-MAXBET}` (`NEPvL21rep.tex`, line 1551) prints $\psi(x) = -x_1 + 2 x_2$ instead
   of $x_1 + 2 x_2$ (`maxbet_typo_outerFn_counterexample`).
2. Section 6 intro (lines 1526--1527) states $P_* \in \mathbb{O}_{D+}^{n \times k}$ for every
   maximizer of every concrete Section 6 objective; for OCCA (and `Θ`TR with $A_2 P_* = 0$),
   $-P_* \in \mathbb{O}_{D+}^{n \times k}$ also occurs
   (`occa_maximizer_not_mem_stiefelPosSelectorSet_counterexample`), while NEPv and top-eigenvalue
   optimality still hold unconditionally.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2609_26675

private lemma trace_quad_mul_orthogonal' {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (P : Matrix n k ℝ) {Q : Matrix k k ℝ} (hQ : Qᵀ * Q = 1) :
    ((P * Q)ᵀ * A * (P * Q)).trace = (Pᵀ * A * P).trace := by
  have hQr : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  calc ((P * Q)ᵀ * A * (P * Q)).trace
      = ((Qᵀ * (Pᵀ * A * P)) * Q).trace := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Q * (Qᵀ * (Pᵀ * A * P))).trace := Matrix.trace_mul_comm _ Q
    _ = ((Q * Qᵀ) * (Pᵀ * A * P)).trace := by rw [← Matrix.mul_assoc]
    _ = (Pᵀ * A * P).trace := by rw [hQr, Matrix.one_mul]

private lemma isSymm_selector_add' {n k : Type*} [Fintype k] (D P : Matrix n k ℝ) :
    (D * Pᵀ + P * Dᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]

private lemma trace_selector_diag' {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (D : Matrix n k ℝ) {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    (Pᵀ * (D * Pᵀ + P * Dᵀ) * P).trace = 2 * (Pᵀ * D).trace := by
  have horth : Pᵀ * P = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
  have hexp : Pᵀ * (D * Pᵀ + P * Dᵀ) * P = Pᵀ * D + Dᵀ * P := by
    calc Pᵀ * (D * Pᵀ + P * Dᵀ) * P
        = Pᵀ * D * (Pᵀ * P) + (Pᵀ * P) * (Dᵀ * P) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Pᵀ * D + Dᵀ * P := by rw [horth, Matrix.mul_one, Matrix.one_mul]
  have htr2 : (Dᵀ * P).trace = (Pᵀ * D).trace := by
    rw [← Matrix.trace_transpose (Dᵀ * P), Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hexp, Matrix.trace_add, htr2, two_mul]

private lemma trace_selector_cross_le' {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (D : Matrix n k ℝ) {P_hat P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k)
    {Q : Matrix k k ℝ} (hQ : Qᵀ * Q = 1) (hPQ : P_hat * Q ∈ stiefelPosSelectorSet D) :
    (P_hatᵀ * (D * Pᵀ + P * Dᵀ) * P_hat).trace ≤ 2 * ((P_hat * Q)ᵀ * D).trace := by
  set P_tilde : Matrix n k ℝ := P_hat * Q
  have hQr : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hPtP : Pᵀ * P = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
  have hPtPt : P_tildeᵀ * P_tilde = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hPQ.1)
  have hPh_eq : P_hat = P_tilde * Qᵀ := by
    simp only [P_tilde, Matrix.mul_assoc, hQr, Matrix.mul_one]
  set X : Matrix k k ℝ := P_tildeᵀ * D
  have hX : X.PosSemidef := hPQ.2
  have htr_eq : (P_hatᵀ * (D * Pᵀ + P * Dᵀ) * P_hat).trace = 2 * (X * (Pᵀ * P_tilde)).trace := by
    have h1 : (P_hatᵀ * (D * Pᵀ + P * Dᵀ) * P_hat).trace =
        2 * (P_hatᵀ * D * Pᵀ * P_hat).trace := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      have hsym : (P_hatᵀ * (P * Dᵀ) * P_hat).trace = (P_hatᵀ * (D * Pᵀ) * P_hat).trace := by
        rw [← Matrix.trace_transpose (P_hatᵀ * (P * Dᵀ) * P_hat)]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [hsym, two_mul]; simp only [Matrix.mul_assoc]
    have h2 : (P_hatᵀ * D * Pᵀ * P_hat).trace = (X * (Pᵀ * P_tilde)).trace := by
      calc (P_hatᵀ * D * Pᵀ * P_hat).trace
          = (Q * (X * (Pᵀ * P_tilde) * Qᵀ)).trace := by
              conv_lhs => rw [hPh_eq]
              simp only [X, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = ((X * (Pᵀ * P_tilde) * Qᵀ) * Q).trace := Matrix.trace_mul_comm Q _
        _ = (X * (Pᵀ * P_tilde)).trace := by rw [Matrix.mul_assoc, hQ, Matrix.mul_one]
    rw [h1, h2]
  rw [htr_eq]
  have hbound : (X * (Pᵀ * P_tilde)).trace ≤ X.trace := by
    set U : Matrix k k ℝ := hX.1.eigenvectorUnitary.1
    have hUtU : Uᵀ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hX.1.eigenvectorUnitary
    have hspec : X = U * Matrix.diagonal hX.1.eigenvalues * Uᵀ := by
      simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
        Function.id_comp] using hX.1.spectral_theorem
    have htr_lhs : (X * (Pᵀ * P_tilde)).trace =
        ∑ i : k, hX.1.eigenvalues i * ((P * U)ᵀ * (P_tilde * U)) i i := by
      calc (X * (Pᵀ * P_tilde)).trace
          = (U * (Matrix.diagonal hX.1.eigenvalues * (Uᵀ * (Pᵀ * P_tilde)))).trace := by
              conv_lhs => rw [hspec]
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal hX.1.eigenvalues * ((P * U)ᵀ * (P_tilde * U))).trace := by
              rw [Matrix.trace_mul_comm U]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ∑ i : k, hX.1.eigenvalues i * ((P * U)ᵀ * (P_tilde * U)) i i := by
              simp [Matrix.trace, Matrix.diagonal_mul]
    have htr_rhs : X.trace = ∑ i : k, hX.1.eigenvalues i := by
      calc X.trace = (U * (Matrix.diagonal hX.1.eigenvalues * Uᵀ)).trace := by
              conv_lhs => rw [hspec]; rw [Matrix.mul_assoc]
        _ = (Matrix.diagonal hX.1.eigenvalues * (Uᵀ * U)).trace := by
              rw [Matrix.trace_mul_comm U, Matrix.mul_assoc]
        _ = ∑ i : k, hX.1.eigenvalues i := by rw [hUtU, Matrix.mul_one, Matrix.trace_diagonal]
    rw [htr_lhs, htr_rhs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcol_sq : ∀ M : Matrix n k ℝ, Mᵀ * M = 1 → ∑ r : n, (M * U) r i ^ 2 = 1 := by
      intro M hM
      have horth : (M * U)ᵀ * (M * U) = 1 := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M, hM,
          Matrix.one_mul, hUtU]
      have h1 : ((M * U)ᵀ * (M * U)) i i = 1 := by rw [horth, Matrix.one_apply_eq]
      rw [Matrix.mul_apply] at h1
      simpa only [Matrix.transpose_apply, sq] using h1
    have hdiag_le : ((P * U)ᵀ * (P_tilde * U)) i i ≤ 1 := by
      have hcs : ∑ r : n, (P * U) r i * (P_tilde * U) r i ≤
          ∑ r : n, ((P * U) r i ^ 2 + (P_tilde * U) r i ^ 2) / 2 :=
        Finset.sum_le_sum fun r _ ↦ by nlinarith [sq_nonneg ((P * U) r i - (P_tilde * U) r i)]
      have hrhs : ∑ r : n, ((P * U) r i ^ 2 + (P_tilde * U) r i ^ 2) / 2 = 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hcol_sq P hPtP, hcol_sq P_tilde hPtPt]
        norm_num
      rw [Matrix.mul_apply]
      simpa only [Matrix.transpose_apply] using hcs.trans_eq hrhs
    exact mul_le_of_le_one_right (hX.eigenvalues_nonneg i) hdiag_le
  linarith

private lemma smoothed_reg_term_mul_eq_grad' {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) :
    (∑ i : n, (Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2))⁻¹ • rowRankOne i) * P =
      smoothedRowL2L1Grad ε₀ P := by
  rw [smoothedRowL2L1Grad_def, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.smul_mul, rowL2Norm_sq_eq_trace_rowRankOne]

/-! ### 1. General stopping-criterion normalization factor (Section 3, line 912) -/

section GeneralNormalization

/-- General KKT normalization factor
$\xi = \sum_i |\psi_i(T_0(P))| \, \|\nabla g_i(P)\|_{\mathrm{F}} + n \alpha$ from Section 3
(`NEPvL21rep.tex`, line 912). -/
noncomputable def generalXiNorm {ι n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] [Fintype k] [DecidableEq k] (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    (P : Matrix n k ℝ) (α : ℝ) : ℝ :=
  (∑ i : ι, |partialDeriv ψ i (T₀ P)| * ‖euclideanGrad (fun Q ↦ T₀ Q i) P‖) +
    (Fintype.card n : ℝ) * α

theorem generalXiNorm_def {ι n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] [Fintype k] [DecidableEq k] (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    (P : Matrix n k ℝ) (α : ℝ) :
    generalXiNorm ψ T₀ P α =
      (∑ i : ι, |partialDeriv ψ i (T₀ P)| * ‖euclideanGrad (fun Q ↦ T₀ Q i) P‖) +
        (Fintype.card n : ℝ) * α := by rfl

/-- Positivity of the general stopping normalization factor `generalXiNorm` whenever `0 < n` and
`0 < α`. -/
theorem generalXiNorm_pos {ι n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [Nonempty n]
    [DecidableEq n] [Fintype k] [DecidableEq k] (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    (P : Matrix n k ℝ) {α : ℝ} (hα : 0 < α) :
    0 < generalXiNorm ψ T₀ P α := by
  rw [generalXiNorm_def]
  have hsum : 0 ≤ ∑ i : ι, |partialDeriv ψ i (T₀ P)| * ‖euclideanGrad (fun Q ↦ T₀ Q i) P‖ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hna : 0 < (Fintype.card n : ℝ) * α := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hα
  linarith

end GeneralNormalization

/-! ### 2. Subsection 6.1: Regularized MAXBET and Errata Item 2 -/

section RegularizedMAXBET

/-- The MAXBET objective $g(P) = \mathrm{tr}(P^\top A P) + 2\,\mathrm{tr}(P^\top D)$
(`\eqref{eq:OptSTM-MAXBET}`). -/
def maxbetObj {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D P : Matrix n k ℝ) : ℝ :=
  (Pᵀ * A * P).trace + 2 * (Pᵀ * D).trace

theorem maxbetObj_def {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    maxbetObj A D P = (Pᵀ * A * P).trace + 2 * (Pᵀ * D).trace := by rfl

@[simp, grind =]
theorem maxbetObj_apply {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    maxbetObj A D P = (Pᵀ * A * P).trace + 2 * (Pᵀ * D).trace := by rfl

/-- Atomic trace map $T_0(P) = [\mathrm{tr}(P^\top A P),\, \mathrm{tr}(P^\top D)]^\top$ for MAXBET
(`\eqref{eq:obj-MAXBET}`). -/
def maxbetTraceMap {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D P : Matrix n k ℝ) : Fin 2 → ℝ :=
  ![(Pᵀ * A * P).trace, (Pᵀ * D).trace]

theorem maxbetTraceMap_def {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    maxbetTraceMap A D P = ![(Pᵀ * A * P).trace, (Pᵀ * D).trace] := by rfl

@[simp, grind =]
theorem maxbetTraceMap_zero {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    maxbetTraceMap A D P 0 = (Pᵀ * A * P).trace := by rfl

@[simp, grind =]
theorem maxbetTraceMap_one {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    maxbetTraceMap A D P 1 = (Pᵀ * D).trace := by rfl

/-- Repaired outer linear function $\psi(x) = x_1 + 2 x_2$ for MAXBET (`\eqref{eq:obj-MAXBET}`). -/
def maxbetOuterFn (x : Fin 2 → ℝ) : ℝ := x 0 + 2 * x 1

theorem maxbetOuterFn_def (x : Fin 2 → ℝ) : maxbetOuterFn x = x 0 + 2 * x 1 := by rfl

@[simp, grind =]
theorem maxbetOuterFn_apply (x : Fin 2 → ℝ) : maxbetOuterFn x = x 0 + 2 * x 1 := by rfl

/-- Composition identity `maxbetOuterFn ∘ maxbetTraceMap A D = maxbetObj A D`. -/
theorem maxbetOuterFn_comp_traceMap {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D : Matrix n k ℝ) :
    maxbetOuterFn ∘ maxbetTraceMap A D = maxbetObj A D := by ext P; rfl

/-- Counterexample showing that the printed outer function $x \mapsto -x_1 + 2 x_2$ in
`\eqref{eq:obj-MAXBET}` does not equal `maxbetObj` on `Matrix.stiefelMatrixSet (Fin 2) (Fin 1)`.
-/
theorem maxbet_typo_outerFn_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (D P : Matrix (Fin 2) (Fin 1) ℝ),
      A.IsSymm ∧ P ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
        (fun x : Fin 2 → ℝ ↦ -x 0 + 2 * x 1) (maxbetTraceMap A D P) ≠ maxbetObj A D P := by
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  refine ⟨1, 0, P, Matrix.isSymm_one, ?_, ?_⟩
  · rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [P, Matrix.mul_apply]
  · norm_num [P, Matrix.trace, Matrix.mul_apply]

/-- Atomic NEPv matrix family $[2 A,\; D P^\top + P D^\top]$ for MAXBET. -/
def maxbetNEPvMatrixFam {n k : Type*} [Fintype k]
    (A : Matrix n n ℝ) (D : Matrix n k ℝ) : Fin 2 → Matrix n k ℝ → Matrix n n ℝ :=
  ![fun _ ↦ (2 : ℝ) • A, fun P ↦ D * Pᵀ + P * Dᵀ]

theorem maxbetNEPvMatrixFam_def {n k : Type*} [Fintype k]
    (A : Matrix n n ℝ) (D : Matrix n k ℝ) :
    maxbetNEPvMatrixFam A D = ![fun _ ↦ (2 : ℝ) • A, fun P ↦ D * Pᵀ + P * Dᵀ] := by rfl

@[simp, grind =]
theorem maxbetNEPvMatrixFam_zero {n k : Type*} [Fintype k]
    (A : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    maxbetNEPvMatrixFam A D 0 P = (2 : ℝ) • A := by rfl

@[simp, grind =]
theorem maxbetNEPvMatrixFam_one {n k : Type*} [Fintype k]
    (A : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    maxbetNEPvMatrixFam A D 1 P = D * Pᵀ + P * Dᵀ := by rfl

/-- The MAXBET trace map forms a consistent atomic NEPv family on `stiefelPosSelectorSet D` with
$\underline{\alpha} = 2$, $\underline{\beta} = [0, 0]$, and index `0` of equality type. -/
theorem isAtomicNEPvFamily_maxbetTraceMap {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (D : Matrix n k ℝ) :
    IsAtomicNEPvFamily (maxbetTraceMap A D) (maxbetNEPvMatrixFam A D)
      (stiefelPosSelectorSet D) 2 ![0, 0] (· = 0) := by
  rw [isAtomicNEPvFamily_def]
  refine ⟨stiefelPosSelectorSet_subset_stiefelMatrixSet D, by norm_num,
    fun i ↦ by fin_cases i <;> simp, fun i P _ ↦ ?_, fun i P hP ↦ ?_, fun P_hat hPh P hP ↦ ?_⟩
  · fin_cases i
    · change ((2 : ℝ) • A).IsSymm; exact hA.smul (2 : ℝ)
    · exact isSymm_selector_add' D P
  · fin_cases i
    · simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
    · simpa using trace_selector_diag' D hP.1
  · obtain ⟨Q, hQ, hPQ⟩ := exists_orthogonal_mul_mem_stiefelPosSelectorSet D hPh
    have hqA := trace_quad_mul_orthogonal' A P_hat hQ
    refine ⟨Q, hQ, hPQ, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i
      · change (P_hatᵀ * ((2 : ℝ) • A) * P_hat).trace ≤
          2 * ((P_hat * Q)ᵀ * A * (P_hat * Q)).trace + 0 * (Pᵀ * A * P).trace
        rw [hqA, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, zero_mul,
          add_zero]
      · simpa using trace_selector_cross_le' D hP.1 hQ hPQ
    · subst hi
      change (P_hatᵀ * ((2 : ℝ) • A) * P_hat).trace =
        2 * ((P_hat * Q)ᵀ * A * (P_hat * Q)).trace + 0 * (Pᵀ * A * P).trace
      rw [hqA, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, zero_mul, add_zero]

private lemma hasFDerivAt_maxbetOuterFn (x : Fin 2 → ℝ) :
    HasFDerivAt maxbetOuterFn
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have h1 := ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  exact (h0.add h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma partialDeriv_maxbetOuterFn (x : Fin 2 → ℝ) :
    partialDeriv maxbetOuterFn 0 x = 1 ∧ partialDeriv maxbetOuterFn 1 x = 2 := by
  have hf := (hasFDerivAt_maxbetOuterFn x).fderiv
  constructor <;> simp [partialDeriv_apply, hf]

private lemma convexOn_maxbetOuterFn : ConvexOn ℝ Set.univ maxbetOuterFn := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [maxbetOuterFn_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

/-- Closed-form Euclidean gradient $\mathscr{H}_{\varepsilon_0}(P)$ of the $\varepsilon_0$-smoothed
regularized MAXBET objective (`\eqref{eq:partD-MAXBET+L21:scrH-eps}`). -/
noncomputable def maxbetSmoothedGrad {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) : Matrix n k ℝ :=
  (2 : ℝ) • (A * P) + (2 : ℝ) • D - α • smoothedRowL2L1Grad ε₀ P

theorem maxbetSmoothedGrad_def {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    maxbetSmoothedGrad A D α ε₀ P =
      (2 : ℝ) • (A * P) + (2 : ℝ) • D - α • smoothedRowL2L1Grad ε₀ P := by rfl

/-- Closed-form symmetric NEPv matrix $H_{\varepsilon_0}(P)$ for the $\varepsilon_0$-smoothed
regularized MAXBET objective (`\eqref{eq:opt-MAXBET+L21:H(P)-eps}`). -/
noncomputable def maxbetSmoothedNEPvMatrix {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) : Matrix n n ℝ :=
  (2 : ℝ) • A + (2 : ℝ) • (D * Pᵀ + P * Dᵀ) -
    α • ∑ i : n, (Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2))⁻¹ • rowRankOne i

theorem maxbetSmoothedNEPvMatrix_def {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    maxbetSmoothedNEPvMatrix A D α ε₀ P =
      (2 : ℝ) • A + (2 : ℝ) • (D * Pᵀ + P * Dᵀ) -
        α • ∑ i : n, (Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2))⁻¹ • rowRankOne i := by
  rfl

/-- MAXBET stopping normalization factor $\xi = 2\|A\|_{\mathrm{F}} + 2\|D\|_{\mathrm{F}} +
n \alpha$ (`NEPvL21rep.tex`, line 1582). -/
noncomputable def maxbetXi {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D : Matrix n k ℝ) (α : ℝ) : ℝ :=
  2 * ‖A‖ + 2 * ‖D‖ + (Fintype.card n : ℝ) * α

theorem maxbetXi_def {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D : Matrix n k ℝ) (α : ℝ) :
    maxbetXi A D α = 2 * ‖A‖ + 2 * ‖D‖ + (Fintype.card n : ℝ) * α := by rfl

/-- Positivity of `maxbetXi` whenever `0 < n` and `0 < α`. -/
theorem maxbetXi_pos {n k : Type*} [Fintype n] [Nonempty n] [Fintype k]
    (A : Matrix n n ℝ) (D : Matrix n k ℝ) {α : ℝ} (hα : 0 < α) :
    0 < maxbetXi A D α := by
  rw [maxbetXi_def]
  have h1 : 0 ≤ 2 * ‖A‖ := by positivity
  have h2 : 0 ≤ 2 * ‖D‖ := by positivity
  have h3 : 0 < (Fintype.card n : ℝ) * α := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hα
  linarith

/-- Symmetry of `maxbetSmoothedNEPvMatrix` whenever `A` is symmetric. -/
theorem isSymm_maxbetSmoothedNEPvMatrix {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (D : Matrix n k ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    (maxbetSmoothedNEPvMatrix A D α ε₀ P).IsSymm := by
  rw [maxbetSmoothedNEPvMatrix_def]
  refine ((hA.smul (2 : ℝ)).add ((isSymm_selector_add' D P).smul (2 : ℝ))).sub ?_
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (isSymm_rowRankOne i).eq]

/-- Exact identification of `smoothedNEPvMatrix` for MAXBET with `maxbetSmoothedNEPvMatrix`. -/
theorem smoothedNEPvMatrix_maxbet_eq {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedNEPvMatrix maxbetOuterFn (maxbetTraceMap A D) (maxbetNEPvMatrixFam A D) α ε₀ P =
      maxbetSmoothedNEPvMatrix A D α ε₀ P := by
  have ⟨h0, h1⟩ := partialDeriv_maxbetOuterFn (maxbetTraceMap A D P)
  rw [smoothedNEPvMatrix_def, compositeNEPvMatrix_def, Fin.sum_univ_two, h0, h1,
    maxbetNEPvMatrixFam_zero, maxbetNEPvMatrixFam_one, one_smul, maxbetSmoothedNEPvMatrix_def]

/-- Differentiability and closed-form Euclidean gradient of the $\varepsilon_0$-smoothed
regularized MAXBET objective (`\eqref{eq:partD-MAXBET+L21:scrH-eps}`). -/
theorem euclideanGrad_smoothedRegObj_maxbetObj {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : Matrix n n ℝ} (hA : A.IsSymm) (D : Matrix n k ℝ)
    (α : ℝ) {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) (P : Matrix n k ℝ) :
    DifferentiableAt ℝ (smoothedRegObj (maxbetObj A D) α ε₀) P ∧
      euclideanGrad (smoothedRegObj (maxbetObj A D) α ε₀) P =
        maxbetSmoothedGrad A D α ε₀ P := by
  have hfun : smoothedRegObj (maxbetObj A D) α ε₀ =
      fun Q ↦ maxbetObj A D Q - α * smoothedRowL2L1 ε₀ Q := funext (smoothedRegObj_def _ _ _)
  have hq := (hasFDerivAt_trace_quad hA P).differentiableAt
  have hd := (hasFDerivAt_trace_transpose_mul D P).differentiableAt
  have hsm := (hasFDerivAt_smoothedRowL2L1 hε₀ P).differentiableAt
  have hobj_diff : DifferentiableAt ℝ (maxbetObj A D) P := hq.fun_add (hd.const_mul (2 : ℝ))
  have hreg_grad : euclideanGrad (smoothedRowL2L1 ε₀) P = smoothedRowL2L1Grad ε₀ P :=
    (euclideanGrad_eq_of_hasFDerivAt (hasFDerivAt_smoothedRowL2L1 hε₀ P) fun E ↦ by
      rw [smoothedRowL2L1FDeriv_apply, ← smoothedRowL2L1Grad_def]).2
  rw [hfun]
  refine ⟨hobj_diff.fun_sub (hsm.const_mul α), ?_⟩
  rw [euclideanGrad_sub hobj_diff (hsm.const_mul α),
    show maxbetObj A D = fun Q ↦ (Qᵀ * A * Q).trace + 2 * (Qᵀ * D).trace from rfl,
    euclideanGrad_add hq (hd.const_mul (2 : ℝ)), euclideanGrad_trace_quad hA P,
    euclideanGrad_smul 2, euclideanGrad_trace_transpose_mul D P,
    euclideanGrad_smul α, hreg_grad, maxbetSmoothedGrad_def]

/-- Structural identity $H_{\varepsilon_0}(P) P - \mathscr{H}_{\varepsilon_0}(P) = P (2 D^\top P)$
for $P \in \mathbb{O}^{n \times k}$ in regularized MAXBET. -/
theorem maxbetSmoothedNEPvMatrix_mul_sub_grad {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (A : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ)
    {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    maxbetSmoothedNEPvMatrix A D α ε₀ P * P - maxbetSmoothedGrad A D α ε₀ P =
      P * ((2 : ℝ) • (Dᵀ * P)) := by
  have horth : Pᵀ * P = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
  rw [maxbetSmoothedNEPvMatrix_def, maxbetSmoothedGrad_def, Matrix.sub_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, smoothed_reg_term_mul_eq_grad',
    Matrix.add_mul, Matrix.mul_assoc D Pᵀ P, horth, Matrix.mul_one, Matrix.mul_assoc P Dᵀ P,
    smul_add, Matrix.mul_smul]
  abel

/-- KKT-to-NEPv equivalence for regularized MAXBET (Section 6.1): $P \in \mathbb{O}^{n \times k}$
satisfies the Stiefel KKT condition if and only if it solves NEPv with `maxbetSmoothedNEPvMatrix`
and $D^\top P$ is symmetric. -/
theorem isStiefelKKT_maxbet_iff {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] {A : Matrix n n ℝ} (hA : A.IsSymm) (D : Matrix n k ℝ)
    (α : ℝ) {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) {P : Matrix n k ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    IsStiefelKKT (smoothedRegObj (maxbetObj A D) α ε₀) P ↔
      IsNEPvSolution (maxbetSmoothedNEPvMatrix A D α ε₀) P ∧ (Dᵀ * P).IsSymm := by
  have hrel : maxbetSmoothedNEPvMatrix A D α ε₀ P * P -
      euclideanGrad (smoothedRegObj (maxbetObj A D) α ε₀) P =
      P * (fun Q ↦ (2 : ℝ) • (Dᵀ * Q)) P := by
    rw [(euclideanGrad_smoothedRegObj_maxbetObj hA D α hε₀ P).2]
    exact maxbetSmoothedNEPvMatrix_mul_sub_grad A D α ε₀ hP
  rw [isStiefelKKT_iff_isNEPvSolution_and_isSymm (ℳ := fun Q ↦ (2 : ℝ) • (Dᵀ * Q)) hP
    (isSymm_maxbetSmoothedNEPvMatrix hA D α ε₀ P) hrel]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.smul (2 : ℝ)⟩
  simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul] using h.smul ((2 : ℝ)⁻¹)

/-- LOCG reduced NEPv matrix formula for regularized MAXBET (`\eqref{eq:NEPv-LOCG:MAXBET}`),
assuming $W \in \mathbb{O}^{n \times m}$ ($W^\top W = I_m$). -/
theorem locg_maxbetSmoothedNEPvMatrix {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [Fintype k] (A : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ)
    {W : Matrix n m ℝ} (hW : W ∈ Matrix.stiefelMatrixSet n m) (Z : Matrix m k ℝ) :
    Wᵀ * maxbetSmoothedNEPvMatrix A D α ε₀ (W * Z) * W =
      (2 : ℝ) • (Wᵀ * A * W) + (2 : ℝ) • ((Wᵀ * D) * Zᵀ + Z * (Wᵀ * D)ᵀ) -
        α • ∑ i : n, (Real.sqrt ((Zᵀ * (Wᵀ * rowRankOne i * W) * Z).trace + ε₀ ^ 2))⁻¹ •
          (Wᵀ * rowRankOne i * W) := by
  have hWtW : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hW)
  have hsel : Wᵀ * (D * (W * Z)ᵀ + W * Z * Dᵀ) * W = (Wᵀ * D) * Zᵀ + Z * (Wᵀ * D)ᵀ := by
    calc Wᵀ * (D * (W * Z)ᵀ + W * Z * Dᵀ) * W
        = Wᵀ * D * Zᵀ * (Wᵀ * W) + (Wᵀ * W) * (Z * (Dᵀ * W)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Wᵀ * D) * Zᵀ + Z * (Wᵀ * D)ᵀ := by
            rw [hWtW, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_mul,
              Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [maxbetSmoothedNEPvMatrix_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  have hsel' : Wᵀ * (D * (Zᵀ * (Wᵀ * W))) + Wᵀ * (W * (Z * (Dᵀ * W))) =
      Wᵀ * (D * Zᵀ) + Z * (Dᵀ * W) := by
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc] using hsel
  simp only [Matrix.transpose_transpose, ← hsel']

/-- Product-reuse identities $A (W Z) = (A W) Z$ and $(W Z)^\top A (W Z) = Z^\top (W^\top A W) Z$
for LOCG acceleration. -/
theorem locg_mul_reuse_identities {n m k : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (W : Matrix n m ℝ) (Z : Matrix m k ℝ) :
    A * (W * Z) = (A * W) * Z ∧ (W * Z)ᵀ * A * (W * Z) = Zᵀ * (Wᵀ * A * W) * Z :=
  ⟨(Matrix.mul_assoc A W Z).symm, by simp only [Matrix.transpose_mul, Matrix.mul_assoc]⟩

/-- Regularized MAXBET satisfies `NEPvAnsatz` on `stiefelPosSelectorSet D` with constant `1 / 2`.
-/
theorem nepvAnsatz_maxbet {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (D : Matrix n k ℝ)
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) :
    NEPvAnsatz (smoothedRegObj (maxbetObj A D) α ε₀) (maxbetSmoothedNEPvMatrix A D α ε₀)
      (stiefelPosSelectorSet D) (1 / 2) := by
  have hans := smoothedRegObj_nepvAnsatz (isAtomicNEPvFamily_maxbetTraceMap hA D)
    (fun _ _ ↦ Set.mem_univ _) convexOn_maxbetOuterFn
    (fun _ _ ↦ (hasFDerivAt_maxbetOuterFn _).differentiableAt)
    (fun P _ i hi ↦ by
      fin_cases i
      · exact absurd rfl hi
      · change 0 ≤ partialDeriv maxbetOuterFn 1 (maxbetTraceMap A D P)
        rw [(partialDeriv_maxbetOuterFn _).2]; norm_num)
    hα hε₀
  rw [maxbetOuterFn_comp_traceMap,
    show smoothedNEPvMatrix maxbetOuterFn (maxbetTraceMap A D) (maxbetNEPvMatrixFam A D) α ε₀ =
      maxbetSmoothedNEPvMatrix A D α ε₀ from funext (smoothedNEPvMatrix_maxbet_eq A D α ε₀)]
    at hans
  exact hans

/-- Any global maximizer $P_*$ of regularized MAXBET over `Matrix.stiefelMatrixSet n k`
automatically satisfies $P_* \in \mathbb{O}_{D+}^{n \times k}$. -/
theorem mem_stiefelPosSelectorSet_of_isMaxOn_maxbet {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] (A : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ) {P_star : Matrix n k ℝ}
    (hP_star : P_star ∈ Matrix.stiefelMatrixSet n k)
    (hmax : IsMaxOn (smoothedRegObj (maxbetObj A D) α ε₀) (Matrix.stiefelMatrixSet n k) P_star) :
    P_star ∈ stiefelPosSelectorSet D := by
  obtain ⟨Q, hQ, hPQ⟩ := exists_orthogonal_mul_mem_stiefelPosSelectorSet D hP_star
  have hle_max := isMaxOn_iff.mp hmax (P_star * Q) hPQ.1
  rw [smoothedRegObj_apply, smoothedRegObj_apply, maxbetObj_apply, maxbetObj_apply,
    trace_quad_mul_orthogonal' A P_star hQ, smoothedRowL2L1_mul_orthogonal ε₀ P_star hQ] at hle_max
  have hle_pol := trace_transpose_mul_le_of_mem_stiefelPosSelectorSet hQ hPQ
  exact (trace_transpose_mul_eq_iff_mem_stiefelPosSelectorSet hQ hPQ).mp (by linarith)

/-- Strengthened unconditional maximizer optimality for regularized MAXBET (without assuming
$P_* \in \mathbb{O}_{D+}^{n \times k}$). -/
theorem isMaxOn_maxbet_imp_isNEPvSolution_and_eigenvalues₀_eq {n k : Type*} [Fintype n]
    [DecidableEq n] [Fintype k] [DecidableEq k] {A : Matrix n n ℝ} (hA : A.IsSymm)
    (D : Matrix n k ℝ) {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) {P_star : Matrix n k ℝ}
    (hP_star : P_star ∈ Matrix.stiefelMatrixSet n k)
    (hmax : IsMaxOn (smoothedRegObj (maxbetObj A D) α ε₀) (Matrix.stiefelMatrixSet n k) P_star) :
    P_star ∈ stiefelPosSelectorSet D ∧
      IsNEPvSolution (maxbetSmoothedNEPvMatrix A D α ε₀) P_star ∧
      ∀ (hH : (maxbetSmoothedNEPvMatrix A D α ε₀ P_star).IsHermitian)
        (hΩ : (P_starᵀ * maxbetSmoothedNEPvMatrix A D α ε₀ P_star * P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  have hmem := mem_stiefelPosSelectorSet_of_isMaxOn_maxbet A D α ε₀ hP_star hmax
  have hres := isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq (nepvAnsatz_maxbet hA D hα hε₀) hmem
    (isMaxOn_iff.mpr fun Q hQ ↦ isMaxOn_iff.mp hmax Q hQ.1)
  exact ⟨hmem, hres.1, hres.2⟩

end RegularizedMAXBET

/-! ### 3. Subsections 6.3--6.4: Modified LDA, Regularized OCCA, and Errata Item 3 -/

section ModifiedLDAAndOCCA

/-- Modified LDA objective $g(P) = (\mathrm{tr}(P^\top A_2 P))^2 / \mathrm{tr}(P^\top A_1^2 P)$
(`\eqref{eq:obj-LDA-modified}`). -/
noncomputable def modifiedLDAObj {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) (P : Matrix n k ℝ) : ℝ :=
  ((Pᵀ * A₂ * P).trace) ^ 2 / (Pᵀ * A₁ ^ 2 * P).trace

theorem modifiedLDAObj_def {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) (P : Matrix n k ℝ) :
    modifiedLDAObj A₁ A₂ P = ((Pᵀ * A₂ * P).trace) ^ 2 / (Pᵀ * A₁ ^ 2 * P).trace := by rfl

@[simp, grind =]
theorem modifiedLDAObj_apply {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) (P : Matrix n k ℝ) :
    modifiedLDAObj A₁ A₂ P = ((Pᵀ * A₂ * P).trace) ^ 2 / (Pᵀ * A₁ ^ 2 * P).trace := by rfl

/-- Specialization identity `modifiedLDAObj A₁ A₂ = thetaTRObj (1 / 2) (A₁ ^ 2) A₂ 0`. -/
theorem modifiedLDAObj_eq_thetaTRObj {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) :
    modifiedLDAObj A₁ A₂ = thetaTRObj (1 / 2) (A₁ ^ 2) A₂ (0 : Matrix n k ℝ) := by
  ext P
  rw [modifiedLDAObj_apply, thetaTRObj_apply, Matrix.mul_zero, Matrix.trace_zero, add_zero,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- Regularized modified LDA satisfies `NEPvAnsatz` on `Matrix.stiefelMatrixSet n k`. -/
theorem nepvAnsatz_modifiedLDA {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm)
    (hrank : Fintype.card n - Fintype.card k < A₁.rank) (hA₂ : A₂.PosSemidef)
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) :
    NEPvAnsatz (smoothedRegObj (modifiedLDAObj A₁ A₂) α ε₀)
      (thetaTRSmoothedNEPvMatrix (1 / 2) (A₁ ^ 2) A₂ 0 α ε₀)
      (Matrix.stiefelMatrixSet n k) (1 / 2) := by
  obtain ⟨hpsd, hr2⟩ := posSemidef_and_rank_sq_of_isSymm hA₁
  rw [modifiedLDAObj_eq_thetaTRObj, ← stiefelPosSelectorSet_zero n k]
  exact nepvAnsatz_thetaTR (θ := (1 / 2 : ℝ)) (by norm_num) le_rfl hpsd (hr2.symm ▸ hrank)
    hA₂ 0 hα hε₀

/-- Unconditional maximizer NEPv and top-eigenvalue optimality for regularized modified LDA. -/
theorem isMaxOn_modifiedLDA_imp_isNEPvSolution_and_eigenvalues₀_eq {n k : Type*} [Fintype n]
    [DecidableEq n] [Fintype k] [DecidableEq k] {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm)
    (hrank : Fintype.card n - Fintype.card k < A₁.rank) (hA₂ : A₂.PosSemidef)
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) {P_star : Matrix n k ℝ}
    (hP_star : P_star ∈ Matrix.stiefelMatrixSet n k)
    (hmax : IsMaxOn (smoothedRegObj (modifiedLDAObj A₁ A₂) α ε₀)
      (Matrix.stiefelMatrixSet n k) P_star) :
    IsNEPvSolution (thetaTRSmoothedNEPvMatrix (1 / 2) (A₁ ^ 2) A₂ 0 α ε₀) P_star ∧
      ∀ (hH : (thetaTRSmoothedNEPvMatrix (1 / 2) (A₁ ^ 2) A₂ 0 α ε₀ P_star).IsHermitian)
        (hΩ : (P_starᵀ * thetaTRSmoothedNEPvMatrix (1 / 2) (A₁ ^ 2) A₂ 0 α ε₀ P_star *
          P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) :=
  isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq
    (nepvAnsatz_modifiedLDA hA₁ hrank hA₂ hα hε₀) hP_star hmax

/-- Squared OCCA objective $g(P) = (\mathrm{tr}(P^\top D))^2 / \mathrm{tr}(P^\top A P)$
(`\eqref{eq:obj-OCCA}`). -/
noncomputable def occaObj {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D P : Matrix n k ℝ) : ℝ :=
  ((Pᵀ * D).trace) ^ 2 / (Pᵀ * A * P).trace

theorem occaObj_def {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    occaObj A D P = ((Pᵀ * D).trace) ^ 2 / (Pᵀ * A * P).trace := by rfl

@[simp, grind =]
theorem occaObj_apply {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    occaObj A D P = ((Pᵀ * D).trace) ^ 2 / (Pᵀ * A * P).trace := by rfl

/-- Specialization identity `occaObj A D = thetaTRObj (1 / 2) A 0 D`. -/
theorem occaObj_eq_thetaTRObj {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (D : Matrix n k ℝ) :
    occaObj A D = thetaTRObj (1 / 2) A 0 D := by
  ext P
  rw [occaObj_apply, thetaTRObj_apply, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero,
    zero_add, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- Regularized OCCA satisfies `NEPvAnsatz` on `stiefelPosSelectorSet D`. -/
theorem nepvAnsatz_occa {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (hrank : Fintype.card n - Fintype.card k < A.rank)
    (D : Matrix n k ℝ) {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) :
    NEPvAnsatz (smoothedRegObj (occaObj A D) α ε₀)
      (thetaTRSmoothedNEPvMatrix (1 / 2) A 0 D α ε₀) (stiefelPosSelectorSet D) (1 / 2) := by
  rw [occaObj_eq_thetaTRObj]
  exact nepvAnsatz_thetaTR (θ := (1 / 2 : ℝ)) (by norm_num) le_rfl hA hrank
    Matrix.PosSemidef.zero D hα hε₀

/-- Strengthened unconditional maximizer optimality for regularized OCCA. -/
theorem isMaxOn_occa_imp_mem_or_neg_mem_and_nepv {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (hrank : Fintype.card n - Fintype.card k < A.rank) (D : Matrix n k ℝ)
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) {P_star : Matrix n k ℝ}
    (hP_star : P_star ∈ Matrix.stiefelMatrixSet n k)
    (hmax : IsMaxOn (smoothedRegObj (occaObj A D) α ε₀) (Matrix.stiefelMatrixSet n k) P_star) :
    (P_star ∈ stiefelPosSelectorSet D ∨ -P_star ∈ stiefelPosSelectorSet D) ∧
      IsNEPvSolution (thetaTRSmoothedNEPvMatrix (1 / 2) A 0 D α ε₀) P_star ∧
      ∀ (hH : (thetaTRSmoothedNEPvMatrix (1 / 2) A 0 D α ε₀ P_star).IsHermitian)
        (hΩ : (P_starᵀ * thetaTRSmoothedNEPvMatrix (1 / 2) A 0 D α ε₀ P_star * P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  rw [occaObj_eq_thetaTRObj] at hmax
  obtain ⟨hdich, hnepv, heig⟩ := isMaxOn_thetaTR_dichotomy_and_nepv (θ := (1 / 2 : ℝ))
    (by norm_num) le_rfl hA hrank Matrix.PosSemidef.zero D hα hε₀ hP_star hmax
  exact ⟨hdich.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1), hnepv, heig⟩

/-- Counterexample showing that a global maximizer $P_*$ of regularized OCCA on
`Matrix.stiefelMatrixSet (Fin 2) (Fin 1)` need not belong to `stiefelPosSelectorSet D`. -/
theorem occa_maximizer_not_mem_stiefelPosSelectorSet_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (D P_star : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosSemidef ∧ Fintype.card (Fin 2) - Fintype.card (Fin 1) < A.rank ∧
        P_star ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
        IsMaxOn (smoothedRegObj (occaObj A D) 1 1) (Matrix.stiefelMatrixSet (Fin 2) (Fin 1))
          P_star ∧
        P_star ∉ stiefelPosSelectorSet D := by
  let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  let P_star : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (-1 : ℝ) else 0
  have hP_star : P_star ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [P_star, Matrix.mul_apply, Function.swap]
  refine ⟨1, D, P_star, Matrix.PosSemidef.one, by simp [Matrix.rank_one], hP_star, ?_, ?_⟩
  · refine isMaxOn_iff.mpr fun P hP ↦ ?_
    have hnorm : P 0 0 ^ 2 + P 1 0 ^ 2 = 1 := by
      have h1 := congr_fun (congr_fun
        (Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)) 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h1
    have hocca_P : occaObj (1 : Matrix (Fin 2) (Fin 2) ℝ) D P = P 0 0 ^ 2 := by
      have htrA : (Pᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * P).trace = 1 := by
        rw [Matrix.mul_one]
        simpa [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, sq] using hnorm
      have htrD : (Pᵀ * D).trace = P 0 0 := by simp [D, Matrix.trace, Matrix.mul_apply]
      rw [occaObj_apply, htrA, htrD, div_one]
    have hocca_star : occaObj (1 : Matrix (Fin 2) (Fin 2) ℝ) D P_star = 1 := by
      simp [P_star, D, occaObj_apply, Matrix.trace, Matrix.mul_apply]
    have hreg_star : smoothedRowL2L1 1 P_star = Real.sqrt 2 + 1 := by
      simp only [smoothedRowL2L1_def, Fin.sum_univ_two, Matrix.rowL2Norm_sq, Fin.sum_univ_one]
      norm_num [P_star]
    have hreg_P : smoothedRowL2L1 1 P =
        Real.sqrt (P 0 0 ^ 2 + 1) + Real.sqrt (P 1 0 ^ 2 + 1) := by
      simp only [smoothedRowL2L1_def, Fin.sum_univ_two, Matrix.rowL2Norm_sq, Fin.sum_univ_one,
        one_pow]
    have hreg_le : Real.sqrt 2 + 1 ≤ Real.sqrt (P 0 0 ^ 2 + 1) + Real.sqrt (P 1 0 ^ 2 + 1) := by
      have hsq_le : (Real.sqrt 2 + 1) ^ 2 ≤
          (Real.sqrt (P 0 0 ^ 2 + 1) + Real.sqrt (P 1 0 ^ 2 + 1)) ^ 2 := by
        have h1 : 0 ≤ P 0 0 ^ 2 + 1 := by positivity
        have h2 : 0 ≤ P 1 0 ^ 2 + 1 := by positivity
        have hprod : Real.sqrt 2 ≤ Real.sqrt ((P 0 0 ^ 2 + 1) * (P 1 0 ^ 2 + 1)) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (P 0 0), sq_nonneg (P 1 0)])
        rw [Real.sqrt_mul h1] at hprod
        have hs1 := Real.sq_sqrt h1; have hs2 := Real.sq_sqrt h2
        have hs3 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (P 0 0 ^ 2 + 1),
        Real.sqrt_nonneg (P 1 0 ^ 2 + 1)]
    rw [smoothedRegObj_apply, smoothedRegObj_apply, hocca_P, hocca_star, hreg_P, hreg_star]
    nlinarith [sq_nonneg (P 1 0)]
  · intro hmem
    have h00 := hmem.2.diag_nonneg (i := (0 : Fin 1))
    have hval : (P_starᵀ * D) 0 0 = -1 := by simp [P_star, D, Matrix.mul_apply]
    linarith

end ModifiedLDAAndOCCA

/-! ### 4. Concrete `3 × 2` Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint non-vacuity witness on `Matrix (Fin 3) (Fin 2) ℝ` (`0 < k < n`) simultaneously
inhabiting MAXBET, `Θ`-trace ratio ($0 \le \theta \le 1/2$ and $1/2 < \theta \le 1$), modified
LDA, OCCA, and SCF sequence generation starting at $P_0 \in \mathbb{O}_{D+}^{3 \times 2}$. -/
theorem learningObjectives_nonvacuity_witness_fin3_fin2 :
    ∃ (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ) (D P₀ : Matrix (Fin 3) (Fin 2) ℝ),
      A₁.PosSemidef ∧ Fintype.card (Fin 3) - Fintype.card (Fin 2) < A₁.rank ∧
        A₂.PosSemidef ∧ P₀ ∈ stiefelPosSelectorSet D ∧
        thetaTRTraceMap A₁ A₂ D P₀ ∈ thetaTRDomain ∧
        NEPvAnsatz (smoothedRegObj (maxbetObj A₁ D) 1 1)
          (maxbetSmoothedNEPvMatrix A₁ D 1 1) (stiefelPosSelectorSet D) (1 / 2) ∧
        NEPvAnsatz (smoothedRegObj (thetaTRObj (1 / 4) A₁ A₂ D) 1 1)
          (thetaTRSmoothedNEPvMatrix (1 / 4) A₁ A₂ D 1 1) (stiefelPosSelectorSet D) (1 / 2) ∧
        NEPvAnsatz (smoothedRegObj (modifiedThetaTRObj (3 / 4) A₁ A₂ D) 1 1)
          (modifiedThetaTRSmoothedNEPvMatrix (3 / 4) A₁ A₂ D 1 1)
          (stiefelPosSelectorSet D) (1 / 2) ∧
        NEPvAnsatz (smoothedRegObj (modifiedLDAObj A₁ A₂) 1 1)
          (thetaTRSmoothedNEPvMatrix (1 / 2) (A₁ ^ 2) A₂ 0 1 1)
          (Matrix.stiefelMatrixSet (Fin 3) (Fin 2)) (1 / 2) ∧
        NEPvAnsatz (smoothedRegObj (occaObj A₁ D) 1 1)
          (thetaTRSmoothedNEPvMatrix (1 / 2) A₁ 0 D 1 1) (stiefelPosSelectorSet D) (1 / 2) ∧
        (∃ P_seq : ℕ → Matrix (Fin 3) (Fin 2) ℝ, P_seq 0 = P₀ ∧
          IsSCFSequence (smoothedRegObj (thetaTRObj (1 / 4) A₁ A₂ D) 1 1)
            (thetaTRSmoothedNEPvMatrix (1 / 4) A₁ A₂ D 1 1) (stiefelPosSelectorSet D)
            (1 / 2) P_seq) := by
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 3, 4]
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 0]
  let D : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0
  have hA₁_psd : A₁.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA₁_symm : A₁.IsSymm := Matrix.isSymm_diagonal _
  have hA₂_psd : A₂.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA₁_rank : Fintype.card (Fin 3) - Fintype.card (Fin 2) < A₁.rank := by
    have hr : A₁.rank = 3 := by
      rw [Matrix.rank_diagonal]
      have hcard : Fintype.card {i : Fin 3 // (![(2 : ℝ), 3, 4] i) ≠ 0} = 3 := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ (![(2 : ℝ), 3, 4] i) ≠ 0) =
            Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          fin_cases i <;> norm_num
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
      exact hcard
    simp [hr]
  have hDtD : Dᵀ * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_three]
  have hP₀_st : D ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) :=
    Matrix.mem_stiefelMatrixSet_iff.mpr (Matrix.isOrthonormalCols_iff.mpr hDtD)
  have hP₀_sel : D ∈ stiefelPosSelectorSet D := ⟨hP₀_st, hDtD.symm ▸ Matrix.PosSemidef.one⟩
  have hmemD : thetaTRTraceMap A₁ A₂ D D ∈ thetaTRDomain := by
    rw [mem_thetaTRDomain_iff, thetaTRTraceMap_zero, thetaTRTraceMap_one, thetaTRTraceMap_two]
    refine ⟨pos_trace_quad_of_posSemidef_of_sub_lt_rank hA₁_psd hA₁_rank hP₀_st, ?_⟩
    have h2 : 0 ≤ (Dᵀ * A₂ * D).trace := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hA₂_psd.conjTranspose_mul_mul_same D).trace_nonneg
    exact add_nonneg h2 hP₀_sel.2.trace_nonneg
  have hans_ttr := nepvAnsatz_thetaTR (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    hA₁_psd hA₁_rank hA₂_psd D zero_le_one one_ne_zero
  exact ⟨A₁, A₂, D, D, hA₁_psd, hA₁_rank, hA₂_psd, hP₀_sel, hmemD,
    nepvAnsatz_maxbet hA₁_symm D zero_le_one one_ne_zero, hans_ttr,
    nepvAnsatz_modifiedThetaTR (θ := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
      hA₁_symm hA₁_rank hA₂_psd D zero_le_one one_ne_zero,
    nepvAnsatz_modifiedLDA hA₁_symm hA₁_rank hA₂_psd zero_le_one one_ne_zero,
    nepvAnsatz_occa hA₁_psd hA₁_rank D zero_le_one one_ne_zero,
    exists_isSCFSequence hans_ttr hP₀_sel⟩

end NonVacuityWitness

end Papers.arxiv_2609_26675
