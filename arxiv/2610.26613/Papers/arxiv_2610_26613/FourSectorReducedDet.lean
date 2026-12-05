module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "The two-step spectral
   locus of the octonionic structure operator", arXiv:2610.26613,
   https://arxiv.org/abs/2610.26613v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26613.FourSectorPolys

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-!
# Reduced Slice ($a_2 = 0$) Study Determinant of the $W_{\mathbf{4}}$ Pencil

This module evaluates the Study determinant of the $7 \times 7$ quaternionic pencil
$M_h - \hat{q} I_7$ on the codimension-$1$ slice $a_2 = 0$, proving
\[
  \mathrm{Sdet}\bigl(M_h - (a_0 + a_1 \mathbf{i} + a_3 \mathbf{k}) I_7\bigr)
    = (a_0^2 + a_1^2 + a_3^2)\,Q_{12}(a_0, a_1^2, a_3^2).
\]
The proof applies Aitken's $4 + 3$ quaternionic Schur complement, integer quaternionic conjugation
by $P \in M_3(\mathbb{H})$ (clearing all $\mathbf{j}$-components), a $6 \times 6$ Hadamard
complex similarity, a $2 + 4$ complex Schur complement, a $4 \times 4$ quaternionic-block Laplace
identity, and a continuity limit at $a_3 = 0$.

All theorems in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_26613.studyDet_MhPencil_a2_zero`: exact Study determinant evaluation on the
  slice $a_2 = 0$.

## Source correspondence

* `sections/04-determinant-and-locus.tex`:
  - `thm:four-block-determinant`: `studyDet_MhPencil_a2_zero` (reduced $a_2 = 0$ slice).

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2610_26613

/-! ### Exact Study determinant evaluation at $a_2 = 0$ -/

section StudyDetA2Zero

private theorem two_q_eq : (2 : ℍ[ℝ]) = ⟨2, 0, 0, 0⟩ := by
  rw [show (2 : ℍ[ℝ]) = 1 + 1 by norm_num]; ext <;> simp; norm_num

/-- Constant integer quaternionic matrix $P \in M_3(\mathbb{H})$ satisfying
$P^* P = \mathrm{diag}(3, 2, 6)$ and clearing all $\mathbf{j}$-components from the $3 \times 3$
Schur complement at $a_2 = 0$. -/
private def PMat : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  !![qj, 1, qj; -qi, -qk, -qi; -1, 0, ⟨2, 0, 0, 0⟩]

private theorem PMat_conjTranspose_mul_self :
    PMatᴴ * PMat = Matrix.diagonal ![⟨3, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨6, 0, 0, 0⟩] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [PMat, qi_def, qj_def, qk_def, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply] <;> norm_num

private theorem studyDet_PMat_sq : PMat.studyDet ^ 2 = 1296 := by
  have h := congrArg Matrix.studyDet PMat_conjTranspose_mul_self
  rw [Matrix.studyDet_mul, Matrix.studyDet_conjTranspose, ← sq, Matrix.studyDet_diagonal,
    Fin.prod_univ_three] at h
  simp only [Quaternion.normSq_def'] at h
  norm_num at h
  exact h

private def MhPM_mul_PMat_explicit : Matrix (Fin 4) (Fin 3) ℍ[ℝ] :=
  !![⟨3, 0, 0, 0⟩, 0, 0;
     qi, ⟨0, 0, 0, 2⟩, ⟨0, -2, 0, 0⟩;
     qj, ⟨2, 0, 0, 0⟩, ⟨0, 0, -2, 0⟩;
     qk, 0, ⟨0, 0, 0, 4⟩]

private theorem MhPM_mul_PMat : MhPM * PMat = MhPM_mul_PMat_explicit := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [MhPM_def, PMat, MhPM_mul_PMat_explicit, qi_def, qj_def, qk_def, Matrix.mul_apply,
      Fin.sum_univ_three] <;> norm_num

private theorem PMat_conjTranspose_mul_MhMP :
    PMatᴴ * MhMP = MhPM_mul_PMat_explicitᴴ := by
  rw [MhMP_def, ← Matrix.conjTranspose_mul, MhPM_mul_PMat]

private theorem PMat_conjTranspose_mul_MhMM_mul_PMat :
    PMatᴴ * MhMM * PMat =
      Matrix.diagonal ![⟨3, 0, 0, 0⟩, ⟨-4, 0, 0, 0⟩, ⟨-12, 0, 0, 0⟩] := by
  have h1 : MhMM * PMat =
      !![qj, ⟨-2, 0, 0, 0⟩, ⟨0, 0, -2, 0⟩;
         -qi, ⟨0, 0, 0, 2⟩, ⟨0, 2, 0, 0⟩;
         -1, 0, ⟨-4, 0, 0, 0⟩] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> ext <;>
      simp [MhMM_def, PMat, qi_def, qj_def, qk_def, Matrix.mul_apply,
        Fin.sum_univ_three] <;> norm_num
  rw [Matrix.mul_assoc, h1]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [PMat, qi_def, qj_def, qk_def, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply] <;> norm_num

private theorem PMat_conj_diag_q (a₀ a₁ a₃ : ℝ) :
    PMatᴴ * Matrix.diagonal (fun _ ↦ (⟨a₀, a₁, 0, a₃⟩ : ℍ[ℝ])) * PMat =
      !![⟨3 * a₀, a₁, 0, -a₃⟩, ⟨0, 0, 0, 2 * a₁⟩, ⟨0, -2 * a₁, 0, -4 * a₃⟩;
         ⟨0, 0, 0, 2 * a₁⟩, ⟨2 * a₀, 0, 0, 2 * a₃⟩, ⟨0, 0, 0, 2 * a₁⟩;
         ⟨0, -2 * a₁, 0, -4 * a₃⟩, ⟨0, 0, 0, 2 * a₁⟩, ⟨6 * a₀, 4 * a₁, 0, 2 * a₃⟩] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [PMat, qi_def, qj_def, qk_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_three] <;> ring

private theorem MhPM_PMat_conj_diag (u₀ u₁ u₃ w₀ w₁ w₃ : ℝ) :
    let u : ℍ[ℝ] := ⟨u₀, u₁, 0, u₃⟩
    let w : ℍ[ℝ] := ⟨w₀, w₁, 0, w₃⟩
    MhPM_mul_PMat_explicitᴴ * Matrix.diagonal ![u, w, w, w] * MhPM_mul_PMat_explicit =
      !![⟨9 * u₀ + 3 * w₀, 9 * u₁ - w₁, 0, 9 * u₃ - w₃⟩,
         ⟨0, 0, 0, 4 * w₁⟩, ⟨0, -4 * w₁, 0, 8 * w₃⟩;
         ⟨0, 0, 0, 4 * w₁⟩, ⟨8 * w₀, 0, 0, 8 * w₃⟩, ⟨0, 0, 0, -8 * w₁⟩;
         ⟨0, -4 * w₁, 0, 8 * w₃⟩, ⟨0, 0, 0, -8 * w₁⟩,
         ⟨24 * w₀, -16 * w₁, 0, 8 * w₃⟩] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [MhPM_mul_PMat_explicit, qi_def, qj_def, qk_def, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_four] <;> ring

/-- Real part matrix $R$ of the polynomial $3 \times 3$ reduced Schur complement `T3Mat`. -/
private def T3R (a₀ a₁ a₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := a₀ ^ 2 + a₁ ^ 2 + a₃ ^ 2 + 4 * a₀
  let Nm := d - 8 * a₀ + 4
  let Np := d + 4
  !![Nm * Np * (3 - 3 * a₀) - 9 * Np * (2 - a₀) - 3 * Nm * (-2 - a₀), 0, 0;
     0, (a₀ + 2) * d, 0;
     0, 0, 3 * (a₀ + 2) * d]

/-- $\mathbf{i}$-component matrix $U$ of `T3Mat`. -/
private def T3U (a₀ a₁ a₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := a₀ ^ 2 + a₁ ^ 2 + a₃ ^ 2 + 4 * a₀
  let Nm := d - 8 * a₀ + 4
  let Np := d + 4
  !![a₁ * (-Nm * Np - 9 * Np + Nm), 0, 2 * Nm * a₁ * (d + 6);
     0, 0, 0;
     -a₁ * (d + 6), 0, 2 * a₁ * d]

/-- $\mathbf{k}$-component matrix $Z$ of `T3Mat`. -/
private def T3Z (a₀ a₁ a₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := a₀ ^ 2 + a₁ ^ 2 + a₃ ^ 2 + 4 * a₀
  let Nm := d - 8 * a₀ + 4
  let Np := d + 4
  !![a₃ * (Nm * Np - 9 * Np + Nm), -2 * Nm * a₁ * (d + 6), 4 * Nm * a₃ * (d + 2);
     a₁ * (d + 6), a₃ * (d + 8), a₁ * d;
     -2 * a₃ * (d + 2), a₁ * d, a₃ * (d + 8)]

/-- The denominator-cleared $3 \times 3$ quaternionic matrix `T3'` with zero $\mathbf{j}$-part. -/
private def T3Mat (a₀ a₁ a₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  Matrix.of fun i j ↦ ⟨T3R a₀ a₁ a₃ i j, T3U a₀ a₁ a₃ i j, 0, T3Z a₀ a₁ a₃ i j⟩

/-- Relating `T3Mat.studyDet` directly to `(MhPencil q).studyDet` for $a_3 \ne 0$. -/
private theorem studyDet_T3Mat_eq (a₀ a₁ a₃ : ℝ) (ha₃ : a₃ ≠ 0) :
    (T3Mat a₀ a₁ a₃).studyDet =
      81 * ((a₀ - 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2) * ((a₀ + 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2) ^ 3 *
        (MhPencil ⟨a₀, a₁, 0, a₃⟩).studyDet := by
  let q : ℍ[ℝ] := ⟨a₀, a₁, 0, a₃⟩
  let Nm : ℝ := (a₀ - 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2
  let Np : ℝ := (a₀ + 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2
  have hNm_ne : Nm ≠ 0 := by positivity
  have hNp_ne : Np ≠ 0 := by positivity
  let A : Matrix (Fin 4) (Fin 4) ℍ[ℝ] := MhPP - Matrix.diagonal (fun _ ↦ q)
  let D : Matrix (Fin 3) (Fin 3) ℍ[ℝ] := MhMM - Matrix.diagonal (fun _ ↦ q)
  let qm : ℍ[ℝ] := ⟨2 - a₀, -a₁, 0, -a₃⟩
  let qp : ℍ[ℝ] := ⟨-2 - a₀, -a₁, 0, -a₃⟩
  let qmInv : ℍ[ℝ] := ⟨Nm⁻¹ * (2 - a₀), Nm⁻¹ * a₁, 0, Nm⁻¹ * a₃⟩
  let qpInv : ℍ[ℝ] := ⟨Np⁻¹ * (-2 - a₀), Np⁻¹ * a₁, 0, Np⁻¹ * a₃⟩
  let Ainv : Matrix (Fin 4) (Fin 4) ℍ[ℝ] := Matrix.diagonal ![qmInv, qpInv, qpInv, qpInv]
  have hA_diag : A = Matrix.diagonal ![qm, qp, qp, qp] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> ext <;> simp [A, MhPP_def, q, qm, qp, two_q_eq]
  have hqm_l : qmInv * qm = 1 := by
    ext <;> simp [qmInv, qm] <;> field_simp [hNm_ne] <;> simp only [Nm] <;> ring
  have hqm_r : qm * qmInv = 1 := by
    ext <;> simp [qmInv, qm] <;> field_simp [hNm_ne] <;> simp only [Nm] <;> ring
  have hqp_l : qpInv * qp = 1 := by
    ext <;> simp [qpInv, qp] <;> field_simp [hNp_ne] <;> simp only [Np] <;> ring
  have hqp_r : qp * qpInv = 1 := by
    ext <;> simp [qpInv, qp] <;> field_simp [hNp_ne] <;> simp only [Np] <;> ring
  have hAinv_mul : Ainv * A = 1 := by
    rw [hA_diag, Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [hqm_l, hqp_l]
  have hA_mul_inv : A * Ainv = 1 := by
    rw [hA_diag, Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [hqm_r, hqp_r]
  let invA : Invertible A := ⟨Ainv, hAinv_mul, hA_mul_inv⟩
  have hA_det : A.studyDet = Nm * Np ^ 3 := by
    rw [hA_diag, Matrix.studyDet_diagonal, Fin.prod_univ_four]
    change Quaternion.normSq qm * Quaternion.normSq qp *
      Quaternion.normSq qp * Quaternion.normSq qp = Nm * Np ^ 3
    simp only [Quaternion.normSq_def', qm, qp, Nm, Np]
    ring
  let S3 : Matrix (Fin 3) (Fin 3) ℍ[ℝ] := D - MhMP * Ainv * MhPM
  have hSchur : (MhPencil q).studyDet = Nm * Np ^ 3 * S3.studyDet := by
    rw [← Matrix.studyDet_submatrix_equiv (finSumFinEquiv (m := 4) (n := 3)) (MhPencil q),
      MhPencil_submatrix_finSumFinEquiv]
    change (Matrix.fromBlocks A MhPM MhMP D).studyDet = Nm * Np ^ 3 * S3.studyDet
    rw [Matrix.studyDet_fromBlocks_of_invertible₁₁ A MhPM MhMP D, hA_det]
    rfl
  let lVec : Fin 3 → ℍ[ℝ] := ![⟨Nm, 0, 0, 0⟩, ⟨-1 / 2, 0, 0, 0⟩, ⟨-1 / 2, 0, 0, 0⟩]
  let rVec : Fin 3 → ℍ[ℝ] := ![⟨Np, 0, 0, 0⟩, ⟨Np, 0, 0, 0⟩, ⟨Np, 0, 0, 0⟩]
  let LMat : Matrix (Fin 3) (Fin 3) ℍ[ℝ] := Matrix.diagonal lVec
  let RMat : Matrix (Fin 3) (Fin 3) ℍ[ℝ] := Matrix.diagonal rVec
  have hL_det : LMat.studyDet = Nm ^ 2 / 16 := by
    rw [Matrix.studyDet_diagonal, Fin.prod_univ_three]
    change Quaternion.normSq ⟨Nm, 0, 0, 0⟩ * Quaternion.normSq ⟨-1 / 2, 0, 0, 0⟩ *
      Quaternion.normSq ⟨-1 / 2, 0, 0, 0⟩ = _
    simp only [Quaternion.normSq_def']; ring
  have hR_det : RMat.studyDet = Np ^ 6 := by
    rw [Matrix.studyDet_diagonal, Fin.prod_univ_three]
    change Quaternion.normSq ⟨Np, 0, 0, 0⟩ * Quaternion.normSq ⟨Np, 0, 0, 0⟩ *
      Quaternion.normSq ⟨Np, 0, 0, 0⟩ = _
    simp only [Quaternion.normSq_def']; ring
  have hT3_eq : LMat * (PMatᴴ * S3 * PMat) * RMat = T3Mat a₀ a₁ a₃ := by
    have hPS :
        PMatᴴ * S3 * PMat =
          Matrix.diagonal ![⟨3, 0, 0, 0⟩, ⟨-4, 0, 0, 0⟩, ⟨-12, 0, 0, 0⟩] -
            PMatᴴ * Matrix.diagonal (fun _ ↦ q) * PMat -
            MhPM_mul_PMat_explicitᴴ * Ainv * MhPM_mul_PMat_explicit := by
      have h1 :
          PMatᴴ * (D - MhMP * Ainv * MhPM) * PMat =
            PMatᴴ * MhMM * PMat - PMatᴴ * Matrix.diagonal (fun _ ↦ q) * PMat -
              (PMatᴴ * MhMP) * Ainv * (MhPM * PMat) := by
        simp only [D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [h1, PMat_conjTranspose_mul_MhMM_mul_PMat, PMat_conjTranspose_mul_MhMP, MhPM_mul_PMat]
    rw [hPS, PMat_conj_diag_q, MhPM_PMat_conj_diag]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;>
      · change lVec _ * _ * rVec _ = ⟨T3R a₀ a₁ a₃ _ _, T3U a₀ a₁ a₃ _ _, 0, T3Z a₀ a₁ a₃ _ _⟩
        ext <;> simp [lVec, rVec, T3R, T3U, T3Z] <;> field_simp [hNm_ne, hNp_ne] <;>
          simp only [Nm, Np] <;> ring
  have hT3_det := congrArg Matrix.studyDet hT3_eq
  rw [Matrix.studyDet_mul, Matrix.studyDet_mul, Matrix.studyDet_mul, Matrix.studyDet_mul,
    Matrix.studyDet_conjTranspose, hL_det, hR_det] at hT3_det
  have hP2 : PMat.studyDet * S3.studyDet * PMat.studyDet = 1296 * S3.studyDet := by
    calc
      PMat.studyDet * S3.studyDet * PMat.studyDet = PMat.studyDet ^ 2 * S3.studyDet := by ring
      _ = 1296 * S3.studyDet := by rw [studyDet_PMat_sq]
  rw [hP2] at hT3_det
  rw [← hT3_det, hSchur]; ring

/-- The $6 \times 6$ complex matrix $K = \begin{pmatrix} R + i Z & i U \\ i U & R - i Z
\end{pmatrix}$ conjugate to `(T3Mat a₀ a₁ a₃).quatToComplex`. -/
private def KMat (a₀ a₁ a₃ : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks
    (Matrix.of fun i j ↦ ⟨T3R a₀ a₁ a₃ i j, T3Z a₀ a₁ a₃ i j⟩)
    (Matrix.of fun i j ↦ ⟨0, T3U a₀ a₁ a₃ i j⟩)
    (Matrix.of fun i j ↦ ⟨0, T3U a₀ a₁ a₃ i j⟩)
    (Matrix.of fun i j ↦ ⟨T3R a₀ a₁ a₃ i j, -T3Z a₀ a₁ a₃ i j⟩)

private theorem det_KMat_eq_studyDet_T3Mat (a₀ a₁ a₃ : ℝ) :
    (KMat a₀ a₁ a₃).det = ((T3Mat a₀ a₁ a₃).studyDet : ℂ) := by
  let H : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := Matrix.fromBlocks 1 1 1 (-1)
  let Hinv : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := ((1 / 2 : ℂ)) • H
  have hHH : Hinv * H = 1 := by
    rw [Matrix.smul_mul]
    simp only [H, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_neg, neg_neg,
      add_neg_cancel]
    refine Matrix.ext fun r s ↦ ?_
    rcases r with i | i <;> rcases s with j | j <;>
      by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> norm_num
  have hK_eq : Hinv * (T3Mat a₀ a₁ a₃).quatToComplex * H = KMat a₀ a₁ a₃ := by
    have hT : (T3Mat a₀ a₁ a₃).quatToComplex =
        Matrix.fromBlocks
          (Matrix.of fun i j ↦ ⟨T3R a₀ a₁ a₃ i j, T3U a₀ a₁ a₃ i j⟩)
          (Matrix.of fun i j ↦ ⟨0, T3Z a₀ a₁ a₃ i j⟩)
          (Matrix.of fun i j ↦ ⟨0, T3Z a₀ a₁ a₃ i j⟩)
          (Matrix.of fun i j ↦ ⟨T3R a₀ a₁ a₃ i j, -T3U a₀ a₁ a₃ i j⟩) := by
      refine Matrix.ext fun r s ↦ ?_
      rcases r with i | i <;> rcases s with j | j <;> apply Complex.ext <;> simp [T3Mat]
    rw [hT, Matrix.smul_mul, Matrix.smul_mul]
    simp only [H, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_neg]
    refine Matrix.ext fun r s ↦ ?_
    rcases r with i | i <;> rcases s with j | j <;> apply Complex.ext <;> simp [KMat] <;> ring
  rw [← hK_eq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hHH,
    Matrix.det_one, one_mul, Matrix.det_quatToComplex_eq_studyDet]

/-- Reindexing `Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 3 ⊕ Fin 3` putting pivots `Sum.inl 1` and
`Sum.inr 1` first. -/
private def pivotEquiv6 : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 3 ⊕ Fin 3 where
  toFun
    | Sum.inl 0 => Sum.inl 1 | Sum.inl 1 => Sum.inr 1
    | Sum.inr (Sum.inl 0) => Sum.inl 0 | Sum.inr (Sum.inl 1) => Sum.inl 2
    | Sum.inr (Sum.inr 0) => Sum.inr 0 | Sum.inr (Sum.inr 1) => Sum.inr 2
  invFun
    | Sum.inl 0 => Sum.inr (Sum.inl 0) | Sum.inl 1 => Sum.inl 0
    | Sum.inl 2 => Sum.inr (Sum.inl 1) | Sum.inr 0 => Sum.inr (Sum.inr 0)
    | Sum.inr 1 => Sum.inl 1 | Sum.inr 2 => Sum.inr (Sum.inr 1)
  left_inv x := by rcases x with i | (i | i) <;> fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

private def M4A (a₀ a₁ a₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let R := T3R a₀ a₁ a₃; let Z := T3Z a₀ a₁ a₃; let p : ℂ := ⟨R 1 1, Z 1 1⟩
  !![p * ⟨R 0 0, Z 0 0⟩ + ((Z 0 1 * Z 1 0 : ℝ) : ℂ),
     p * ⟨0, Z 0 2⟩ + ((Z 0 1 * Z 1 2 : ℝ) : ℂ);
     p * ⟨0, Z 2 0⟩ + ((Z 2 1 * Z 1 0 : ℝ) : ℂ),
     p * ⟨R 2 2, Z 2 2⟩ + ((Z 2 1 * Z 1 2 : ℝ) : ℂ)]

private def M4B (a₀ a₁ a₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let R := T3R a₀ a₁ a₃; let U := T3U a₀ a₁ a₃; let Z := T3Z a₀ a₁ a₃
  let p : ℂ := ⟨R 1 1, Z 1 1⟩
  !![p * ⟨0, U 0 0⟩, p * ⟨0, U 0 2⟩; p * ⟨0, U 2 0⟩, p * ⟨0, U 2 2⟩]

private def M4Mat (a₀ a₁ a₃ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (M4A a₀ a₁ a₃) (M4B a₀ a₁ a₃)
    (-((M4B a₀ a₁ a₃).map star)) ((M4A a₀ a₁ a₃).map star)

private theorem T3Z_11_eq (a₀ a₁ a₃ : ℝ) :
    T3Z a₀ a₁ a₃ 1 1 = a₃ * ((a₀ + 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2 + 4) := by
  change a₃ * (a₀ ^ 2 + a₁ ^ 2 + a₃ ^ 2 + 4 * a₀ + 8) = _; ring

private theorem det_M4Mat_re_eq (a₀ a₁ a₃ : ℝ) (ha₃ : a₃ ≠ 0) :
    ((M4Mat a₀ a₁ a₃).det).re =
      ((T3R a₀ a₁ a₃ 1 1) ^ 2 + (T3Z a₀ a₁ a₃ 1 1) ^ 2) * (T3Mat a₀ a₁ a₃).studyDet := by
  let R := T3R a₀ a₁ a₃; let U := T3U a₀ a₁ a₃; let Z := T3Z a₀ a₁ a₃
  let p : ℂ := ⟨R 1 1, Z 1 1⟩
  let p2 : ℝ := (R 1 1) ^ 2 + (Z 1 1) ^ 2
  have hZ11_ne : Z 1 1 ≠ 0 := by
    rw [show Z 1 1 = a₃ * ((a₀ + 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2 + 4) from T3Z_11_eq a₀ a₁ a₃]
    have hfac : 0 < (a₀ + 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2 + 4 := by positivity
    exact mul_ne_zero ha₃ hfac.ne'
  have hp_ne : p ≠ 0 := fun h0 ↦ hZ11_ne (congrArg Complex.im h0)
  have hps_ne : star p ≠ 0 := star_ne_zero.mpr hp_ne
  have hpp : p * star p = (p2 : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, p, p2]; ring
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im, p]; ring
  let Ksub := (KMat a₀ a₁ a₃).submatrix pivotEquiv6 pivotEquiv6
  let K11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![p, star p]
  let K11inv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![p⁻¹, (star p)⁻¹]
  have hK11_l : K11inv * K11 = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simp [inv_mul_cancel₀ hp_ne]
    · simp
    · simp
    · change (star p)⁻¹ * star p = 1; exact inv_mul_cancel₀ hps_ne
  have hK11_r : K11 * K11inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simp [mul_inv_cancel₀ hp_ne]
    · simp
    · simp
    · change star p * (star p)⁻¹ = 1; exact mul_inv_cancel₀ hps_ne
  let invK11 : Invertible K11 := ⟨K11inv, hK11_l, hK11_r⟩
  have hKsub_eq :
      Ksub = Matrix.fromBlocks K11 Ksub.toBlocks₁₂ Ksub.toBlocks₂₁ Ksub.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Ksub]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · rfl
    · apply Complex.ext <;> rfl
    · apply Complex.ext <;> rfl
    · change (⟨T3R a₀ a₁ a₃ 1 1, -T3Z a₀ a₁ a₃ 1 1⟩ : ℂ) = star p
      apply Complex.ext <;> rfl
  have hK11_det : K11.det = (p2 : ℂ) := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; simpa [K11] using hpp
  let DScale : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    Matrix.fromBlocks (p • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
      ((star p) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hDScale_det : DScale.det = (p2 : ℂ) ^ 2 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul, Matrix.det_one, mul_one,
      mul_one, Fintype.card_fin]
    calc p ^ 2 * star p ^ 2 = (p * star p) ^ 2 := by ring
      _ = (p2 : ℂ) ^ 2 := by rw [hpp]
  have hM4_eq :
      DScale * (Ksub.toBlocks₂₂ - Ksub.toBlocks₂₁ * K11inv * Ksub.toBlocks₁₂) = M4Mat a₀ a₁ a₃ := by
    have hmul_p : ∀ r s : ℝ, p * (⟨0, r⟩ * p⁻¹ * ⟨0, s⟩) = -((r * s : ℝ) : ℂ) := fun r s ↦ by
      calc p * (⟨0, r⟩ * p⁻¹ * ⟨0, s⟩) = (p * p⁻¹) * (⟨0, r⟩ * ⟨0, s⟩) := by ring
        _ = ⟨0, r⟩ * ⟨0, s⟩ := by rw [mul_inv_cancel₀ hp_ne, one_mul]
        _ = -((r * s : ℝ) : ℂ) := by apply Complex.ext <;> simp
    have hmul_ps : ∀ r s : ℝ,
        star p * (⟨0, -r⟩ * (star p)⁻¹ * ⟨0, -s⟩) = -((r * s : ℝ) : ℂ) := fun r s ↦ by
      calc star p * (⟨0, -r⟩ * (star p)⁻¹ * ⟨0, -s⟩) =
            (star p * (star p)⁻¹) * (⟨0, -r⟩ * ⟨0, -s⟩) := by ring
        _ = ⟨0, -r⟩ * ⟨0, -s⟩ := by rw [mul_inv_cancel₀ hps_ne, one_mul]
        _ = -((r * s : ℝ) : ℂ) := by apply Complex.ext <;> simp
    have h1 : ∀ (a b r s : ℝ),
        p * (⟨a, b⟩ - ⟨0, r⟩ * p⁻¹ * ⟨0, s⟩) = p * ⟨a, b⟩ + ((r * s : ℝ) : ℂ) := fun a b r s ↦ by
      rw [mul_sub, hmul_p, sub_neg_eq_add]
    have h2 : ∀ (a b r s : ℝ),
        star p * (⟨a, -b⟩ - ⟨0, -r⟩ * (star p)⁻¹ * ⟨0, -s⟩) =
          star (p * ⟨a, b⟩ + ((r * s : ℝ) : ℂ)) := fun a b r s ↦ by
      rw [mul_sub, hmul_ps, sub_neg_eq_add]
      apply Complex.ext <;> simp
    have h3 : ∀ (u : ℝ), star p * ⟨0, u⟩ = -star (p * ⟨0, u⟩) := fun u ↦ by
      apply Complex.ext <;> simp
    have h0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    have hR01 : T3R a₀ a₁ a₃ 0 1 = 0 := rfl; have hR02 : T3R a₀ a₁ a₃ 0 2 = 0 := rfl
    have hR10 : T3R a₀ a₁ a₃ 1 0 = 0 := rfl; have hR12 : T3R a₀ a₁ a₃ 1 2 = 0 := rfl
    have hR20 : T3R a₀ a₁ a₃ 2 0 = 0 := rfl; have hR21 : T3R a₀ a₁ a₃ 2 1 = 0 := rfl
    have hU01 : T3U a₀ a₁ a₃ 0 1 = 0 := rfl; have hU10 : T3U a₀ a₁ a₃ 1 0 = 0 := rfl
    have hU12 : T3U a₀ a₁ a₃ 1 2 = 0 := rfl; have hU21 : T3U a₀ a₁ a₃ 2 1 = 0 := rfl
    refine Matrix.ext fun r s ↦ ?_
    rcases r with i | i <;> rcases s with j | j <;> fin_cases i <;> fin_cases j <;>
      · simp only [DScale, Ksub, K11inv, M4Mat, M4A, M4B, KMat, pivotEquiv6, Equiv.coe_fn_mk,
          Matrix.mul_apply, Matrix.sub_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.submatrix_apply,
          Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.zero_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.neg_apply,
          Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hR01, hR02,
          hR10, hR12, hR20, hR21, hU01, hU10, hU12, hU21, h0, mul_zero, zero_mul, add_zero,
          zero_add, sub_zero, mul_one, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
        first | rfl | exact h1 _ _ _ _ | exact h2 _ _ _ _ | exact h3 _
  have hdetC : (M4Mat a₀ a₁ a₃).det = (p2 : ℂ) * ((T3Mat a₀ a₁ a₃).studyDet : ℂ) := by
    have hS : (KMat a₀ a₁ a₃).det =
        (p2 : ℂ) * (Ksub.toBlocks₂₂ - Ksub.toBlocks₂₁ * K11inv * Ksub.toBlocks₁₂).det := by
      rw [← Matrix.det_submatrix_equiv_self pivotEquiv6 (KMat a₀ a₁ a₃)]
      change Ksub.det = _
      rw [hKsub_eq, Matrix.det_fromBlocks₁₁ K11 Ksub.toBlocks₁₂ Ksub.toBlocks₂₁ Ksub.toBlocks₂₂,
        hK11_det]
      rfl
    rw [← hM4_eq, Matrix.det_mul, hDScale_det, sq, mul_assoc, ← hS, det_KMat_eq_studyDet_T3Mat]
  have hre := congrArg Complex.re hdetC
  rw [← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact hre

private def fin4EquivSum2 : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1
  invFun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

private theorem det_fin_four (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

/-- Laplace expansion identity for the real part of the determinant of a $4 \times 4$ complex
matrix of quaternionic block shape $\begin{pmatrix} A & B \\ -\overline{B} & \overline{A}
\end{pmatrix}$. -/
private theorem det_fromBlocks_quat2_re (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Matrix.fromBlocks A B (-(B.map star)) (A.map star)).det).re =
      Complex.normSq (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
      Complex.normSq (B 0 0 * B 1 1 - B 0 1 * B 1 0) +
      Complex.normSq (A 0 0 * B 1 1 - B 0 1 * A 1 0) +
      Complex.normSq (A 0 1 * B 1 0 - B 0 0 * A 1 1) -
      2 * ((A 0 0 * B 1 0 - B 0 0 * A 1 0) * star (A 0 1 * B 1 1 - B 0 1 * A 1 1)).re := by
  let M := (Matrix.fromBlocks A B (-(B.map star)) (A.map star)).submatrix
    fin4EquivSum2 fin4EquivSum2
  have hdet : (Matrix.fromBlocks A B (-(B.map star)) (A.map star)).det = M.det :=
    (Matrix.det_submatrix_equiv_self fin4EquivSum2 _).symm
  rw [hdet, det_fin_four]
  dsimp only [M, fin4EquivSum2, Equiv.coe_fn_mk, Matrix.submatrix_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.map_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.add_im, Complex.sub_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  ring

private theorem re_mul_star_mul (p x y : ℂ) :
    ((p * x) * star (p * y)).re = Complex.normSq p * (x * star y).re := by
  simp only [star_mul', Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  ring

/-! #### Factored $2 \times 2$ minor polynomials in $(a_0, d, y)$ -/

private def P12r (a₀ d y : ℝ) : ℝ :=
  -a₀ * d ^ 4 - d ^ 4 - 2 * d ^ 3 * y + 10 * a₀ ^ 2 * d ^ 3 + 4 * a₀ * d ^ 3 - 12 * d ^ 3 +
  24 * a₀ * d ^ 2 * y - 8 * a₀ ^ 3 * d ^ 2 + 56 * a₀ ^ 2 * d ^ 2 + 88 * a₀ * d ^ 2 -
  48 * d ^ 2 - 48 * a₀ ^ 2 * d * y + 88 * a₀ * d * y + 48 * d * y - 48 * a₀ ^ 4 * d -
  264 * a₀ ^ 3 * d - 240 * a₀ ^ 2 * d + 192 * a₀ * d - 128 * a₀ ^ 2 * y + 256 * a₀ * y

private def P12i (a₀ d y : ℝ) : ℝ :=
  -d ^ 4 + 12 * a₀ * d ^ 3 - 8 * d ^ 3 - 32 * a₀ ^ 2 * d ^ 2 + 56 * a₀ * d ^ 2 - 24 * d ^ 2 +
  16 * a₀ * d * y + 8 * d * y + 16 * a₀ ^ 3 * d - 152 * a₀ ^ 2 * d + 32 * a₀ * d - 64 * d +
  64 * y - 128 * a₀ ^ 3 - 448 * a₀ ^ 2 + 256 * a₀

private def P13r (a₀ d : ℝ) : ℝ :=
  3 * d ^ 3 - 28 * a₀ * d ^ 2 + 34 * d ^ 2 + 80 * a₀ ^ 2 * d - 216 * a₀ * d + 64 * d +
  288 * a₀ ^ 2 - 576 * a₀

private def P13i (a₀ d y : ℝ) : ℝ :=
  d ^ 4 - 11 * a₀ * d ^ 3 + 16 * d ^ 3 + 12 * a₀ ^ 2 * d ^ 2 - 138 * a₀ * d ^ 2 + 84 * d ^ 2 -
  8 * d * y + 48 * a₀ ^ 3 * d + 240 * a₀ ^ 2 * d - 528 * a₀ * d + 144 * d + 64 * a₀ * y -
  80 * y + 288 * a₀ ^ 3 + 1008 * a₀ ^ 2 - 576 * a₀

private def P14r (a₀ d : ℝ) : ℝ :=
  -3 * d ^ 3 + 28 * a₀ * d ^ 2 - 16 * d ^ 2 - 32 * a₀ ^ 2 * d + 120 * a₀ * d - 16 * d

private def P14i (a₀ d y : ℝ) : ℝ :=
  -d ^ 4 + 11 * a₀ * d ^ 3 - 10 * d ^ 3 - 12 * a₀ ^ 2 * d ^ 2 + 96 * a₀ * d ^ 2 - 36 * d ^ 2 +
  24 * a₀ * d * y - 4 * d * y - 72 * a₀ ^ 3 * d - 252 * a₀ ^ 2 * d + 144 * a₀ * d +
  128 * a₀ * y - 64 * y

private def P23r (a₀ d : ℝ) : ℝ :=
  -a₀ * d ^ 2 - 2 * d ^ 2 + 2 * a₀ ^ 2 * d - 3 * a₀ * d - 14 * d

private def P23i (a₀ d y : ℝ) : ℝ :=
  d ^ 4 - 8 * a₀ * d ^ 3 + 16 * d ^ 3 - 72 * a₀ * d ^ 2 + 72 * d ^ 2 - 48 * a₀ * d * y -
  8 * d * y + 48 * a₀ ^ 3 * d + 168 * a₀ ^ 2 * d - 96 * a₀ * d - 128 * a₀ * y - 128 * y

private def P24r (a₀ d : ℝ) : ℝ :=
  a₀ * d ^ 2 + 2 * d ^ 2 - 8 * a₀ ^ 2 * d - 12 * a₀ * d + 8 * d

private def P24i (a₀ d y : ℝ) : ℝ :=
  -d ^ 4 + 8 * a₀ * d ^ 3 - 10 * d ^ 3 + 48 * a₀ * d ^ 2 - 24 * d ^ 2 + 32 * d * y -
  256 * a₀ * y + 128 * y

/-- Core degree-$10$ polynomial identity in $(a_0, d, y)$ completing the $4 \times 4$ determinant
evaluation. -/
private theorem poly_identity_core (a₀ d y : ℝ) :
    let N := d - 4 * a₀
    let x := N - a₀ ^ 2 - y
    9 * (P12r a₀ d y ^ 2 + y * P12i a₀ d y ^ 2) +
        576 * x ^ 2 * (2 * a₀ - 1) ^ 2 * (((a₀ + 2) * d) ^ 2 + y * (d + 8) ^ 2) +
        4 * x * (y * P14r a₀ d ^ 2 + P14i a₀ d y ^ 2) +
        x * (256 * y * P23r a₀ d ^ 2 + P23i a₀ d y ^ 2) -
        4 * x * (16 * y * P13r a₀ d * P24r a₀ d + P13i a₀ d y * P24i a₀ d y) =
      9 * (d - 8 * a₀ + 4) * (d + 4) * N * Q12Poly a₀ x y := by
  simp only [P12r, P12i, P13r, P13i, P14r, P14i, P23r, P23i, P24r, P24i,
    Q12Poly_def, Q12F0_def, Q12F1_def]
  ring

private theorem det_M4Mat_re_formula (a₀ a₁ a₃ : ℝ) :
    ((M4Mat a₀ a₁ a₃).det).re =
      ((T3R a₀ a₁ a₃ 1 1) ^ 2 + (T3Z a₀ a₁ a₃ 1 1) ^ 2) *
        (81 * ((a₀ - 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2) * ((a₀ + 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2) ^ 3 *
          ((a₀ ^ 2 + a₁ ^ 2 + a₃ ^ 2) * Q12Poly a₀ (a₁ ^ 2) (a₃ ^ 2))) := by
  let R := T3R a₀ a₁ a₃; let U := T3U a₀ a₁ a₃; let Z := T3Z a₀ a₁ a₃
  let p : ℂ := ⟨R 1 1, Z 1 1⟩
  let A := M4A a₀ a₁ a₃; let B := M4B a₀ a₁ a₃
  have hA00 : A 0 0 = p * ⟨R 0 0, Z 0 0⟩ + ((Z 0 1 * Z 1 0 : ℝ) : ℂ) := rfl
  have hA01 : A 0 1 = p * ⟨0, Z 0 2⟩ + ((Z 0 1 * Z 1 2 : ℝ) : ℂ) := rfl
  have hA10 : A 1 0 = p * ⟨0, Z 2 0⟩ + ((Z 2 1 * Z 1 0 : ℝ) : ℂ) := rfl
  have hA11 : A 1 1 = p * ⟨R 2 2, Z 2 2⟩ + ((Z 2 1 * Z 1 2 : ℝ) : ℂ) := rfl
  have hB00 : B 0 0 = p * ⟨0, U 0 0⟩ := rfl
  have hB01 : B 0 1 = p * ⟨0, U 0 2⟩ := rfl
  have hB10 : B 1 0 = p * ⟨0, U 2 0⟩ := rfl
  have hB11 : B 1 1 = p * ⟨0, U 2 2⟩ := rfl
  let n12 : ℂ :=
    p * (⟨R 0 0, Z 0 0⟩ * ⟨R 2 2, Z 2 2⟩ - ⟨0, Z 0 2⟩ * ⟨0, Z 2 0⟩) +
      ⟨R 0 0, Z 0 0⟩ * ((Z 2 1 * Z 1 2 : ℝ) : ℂ) +
      ((Z 0 1 * Z 1 0 : ℝ) : ℂ) * ⟨R 2 2, Z 2 2⟩ -
      ⟨0, Z 0 2⟩ * ((Z 2 1 * Z 1 0 : ℝ) : ℂ) -
      ((Z 0 1 * Z 1 2 : ℝ) : ℂ) * ⟨0, Z 2 0⟩
  let n34 : ℝ := -(U 0 0 * U 2 2 - U 0 2 * U 2 0)
  let n13 : ℂ := A 0 0 * ⟨0, U 2 0⟩ - ⟨0, U 0 0⟩ * A 1 0
  let n14 : ℂ := A 0 0 * ⟨0, U 2 2⟩ - ⟨0, U 0 2⟩ * A 1 0
  let n23 : ℂ := A 0 1 * ⟨0, U 2 0⟩ - ⟨0, U 0 0⟩ * A 1 1
  let n24 : ℂ := A 0 1 * ⟨0, U 2 2⟩ - ⟨0, U 0 2⟩ * A 1 1
  have hm12 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = p * n12 := by
    rw [hA00, hA01, hA10, hA11]; simp only [n12, Complex.ofReal_mul]; ring
  have hm34 : B 0 0 * B 1 1 - B 0 1 * B 1 0 = p ^ 2 * (n34 : ℂ) := by
    rw [hB00, hB01, hB10, hB11]
    have hi : (⟨0, U 0 0⟩ : ℂ) * ⟨0, U 2 2⟩ - ⟨0, U 0 2⟩ * ⟨0, U 2 0⟩ = (n34 : ℂ) := by
      apply Complex.ext
      · simp [n34]; ring
      · simp
    calc p * ⟨0, U 0 0⟩ * (p * ⟨0, U 2 2⟩) - p * ⟨0, U 0 2⟩ * (p * ⟨0, U 2 0⟩) =
          p ^ 2 * (⟨0, U 0 0⟩ * ⟨0, U 2 2⟩ - ⟨0, U 0 2⟩ * ⟨0, U 2 0⟩) := by ring
      _ = p ^ 2 * (n34 : ℂ) := by rw [hi]
  have hm13 : A 0 0 * B 1 0 - B 0 0 * A 1 0 = p * n13 := by rw [hB00, hB10]; simp only [n13]; ring
  have hm14 : A 0 0 * B 1 1 - B 0 1 * A 1 0 = p * n14 := by rw [hB01, hB11]; simp only [n14]; ring
  have hm23 : A 0 1 * B 1 0 - B 0 0 * A 1 1 = p * n23 := by rw [hB00, hB10]; simp only [n23]; ring
  have hm24 : A 0 1 * B 1 1 - B 0 1 * A 1 1 = p * n24 := by rw [hB01, hB11]; simp only [n24]; ring
  have hM4_exp :
      ((M4Mat a₀ a₁ a₃).det).re =
        Complex.normSq p *
          (Complex.normSq n12 + Complex.normSq p * n34 ^ 2 +
            Complex.normSq n14 + Complex.normSq n23 - 2 * (n13 * star n24).re) := by
    rw [M4Mat, det_fromBlocks_quat2_re A B, hm12, hm34, hm13, hm14, hm23, hm24, re_mul_star_mul]
    simp only [Complex.normSq_mul, map_pow, Complex.normSq_ofReal]
    ring
  rw [hM4_exp, show Complex.normSq p = (R 1 1) ^ 2 + (Z 1 1) ^ 2 by
    simp only [Complex.normSq_apply, p]; ring]
  congr 1
  let d : ℝ := a₀ ^ 2 + a₁ ^ 2 + a₃ ^ 2 + 4 * a₀
  let y : ℝ := a₃ ^ 2
  let Np : ℝ := d + 4
  let Nm : ℝ := d - 8 * a₀ + 4
  have hR00 : R 0 0 = Nm * Np * (3 - 3 * a₀) - 9 * Np * (2 - a₀) - 3 * Nm * (-2 - a₀) := rfl
  have hR11 : R 1 1 = (a₀ + 2) * d := rfl
  have hR22 : R 2 2 = 3 * (a₀ + 2) * d := rfl
  have hU00 : U 0 0 = a₁ * (-Nm * Np - 9 * Np + Nm) := rfl
  have hU02 : U 0 2 = 2 * Nm * a₁ * (d + 6) := rfl
  have hU20 : U 2 0 = -a₁ * (d + 6) := rfl
  have hU22 : U 2 2 = 2 * a₁ * d := rfl
  have hZ00 : Z 0 0 = a₃ * (Nm * Np - 9 * Np + Nm) := rfl
  have hZ01 : Z 0 1 = -2 * Nm * a₁ * (d + 6) := rfl
  have hZ02 : Z 0 2 = 4 * Nm * a₃ * (d + 2) := rfl
  have hZ10 : Z 1 0 = a₁ * (d + 6) := rfl
  have hZ11 : Z 1 1 = a₃ * (d + 8) := rfl
  have hZ12 : Z 1 2 = a₁ * d := rfl
  have hZ20 : Z 2 0 = -2 * a₃ * (d + 2) := rfl
  have hZ21 : Z 2 1 = a₁ * d := rfl
  have hZ22 : Z 2 2 = a₃ * (d + 8) := rfl
  have hn12_re : n12.re = 9 * Np * P12r a₀ d y := by
    simp only [n12, p, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hR00, hR11, hR22, hZ00, hZ01, hZ02,
      hZ10, hZ11, hZ12, hZ20, hZ21, hZ22, P12r, Nm, Np, y]
    simp only [d]; ring
  have hn12_im : n12.im = 9 * Np * a₃ * P12i a₀ d y := by
    simp only [n12, p, Complex.add_im, Complex.sub_im, Complex.sub_re, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hR00, hR11, hR22, hZ00, hZ01, hZ02,
      hZ10, hZ11, hZ12, hZ20, hZ21, hZ22, P12i, Nm, Np, y]
    simp only [d]; ring
  have hn34 : n34 = 72 * a₁ ^ 2 * Np * (2 * a₀ - 1) := by
    simp only [n34, hU00, hU02, hU20, hU22, Nm, Np]; ring
  have hn13_re : n13.re = 3 * Np * a₁ * a₃ * P13r a₀ d := by
    simp only [n13, hA00, hA10, p, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, hR00, hR11, hU00, hU20, hZ00, hZ01,
      hZ10, hZ11, hZ20, hZ21, P13r, Nm, Np]; ring
  have hn13_im : n13.im = 3 * Np * a₁ * P13i a₀ d y := by
    simp only [n13, hA00, hA10, p, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, hR00, hR11, hU00, hU20, hZ00, hZ01,
      hZ10, hZ11, hZ20, hZ21, P13i, Nm, Np, y]; simp only [d]; ring
  have hn14_re : n14.re = 6 * Np * a₁ * a₃ * P14r a₀ d := by
    simp only [n14, hA00, hA10, p, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, hR00, hR11, hU02, hU22, hZ00, hZ01,
      hZ10, hZ11, hZ20, hZ21, P14r, Nm, Np]; ring
  have hn14_im : n14.im = 6 * Np * a₁ * P14i a₀ d y := by
    simp only [n14, hA00, hA10, p, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, hR00, hR11, hU02, hU22, hZ00, hZ01,
      hZ10, hZ11, hZ20, hZ21, P14i, Nm, Np, y]; simp only [d]; ring
  have hn23_re : n23.re = 48 * Np * a₁ * a₃ * P23r a₀ d := by
    simp only [n23, hA01, hA11, p, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, hR11, hR22, hU00, hU20, hZ01, hZ02,
      hZ12, hZ11, hZ21, hZ22, P23r, Nm, Np]; ring
  have hn23_im : n23.im = 3 * Np * a₁ * P23i a₀ d y := by
    simp only [n23, hA01, hA11, p, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, hR11, hR22, hU00, hU20, hZ01, hZ02,
      hZ12, hZ11, hZ21, hZ22, P23i, Nm, Np, y]; simp only [d]; ring
  have hn24_re : n24.re = 96 * Np * a₁ * a₃ * P24r a₀ d := by
    simp only [n24, hA01, hA11, p, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, hR11, hR22, hU02, hU22, hZ01, hZ02,
      hZ12, hZ11, hZ21, hZ22, P24r, Nm, Np]; ring
  have hn24_im : n24.im = 6 * Np * a₁ * P24i a₀ d y := by
    simp only [n24, hA01, hA11, p, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, hR11, hR22, hU02, hU22, hZ01, hZ02,
      hZ12, hZ11, hZ21, hZ22, P24i, Nm, Np, y]; simp only [d]; ring
  have ha1_sq : a₁ ^ 2 = d - 4 * a₀ - a₀ ^ 2 - y := by simp only [d, y]; ring
  have hN_eq : d - 4 * a₀ = a₀ ^ 2 + a₁ ^ 2 + a₃ ^ 2 := by simp only [d]; ring
  have hNm_eq : Nm = (a₀ - 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2 := by simp only [Nm, d]; ring
  have hNp_eq : Np = (a₀ + 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2 := by simp only [Np, d]; ring
  have hstep :
      Complex.normSq n12 + ((R 1 1) ^ 2 + (Z 1 1) ^ 2) * n34 ^ 2 +
          Complex.normSq n14 + Complex.normSq n23 - 2 * (n13 * star n24).re =
        9 * Np ^ 2 *
          (9 * (P12r a₀ d y ^ 2 + y * P12i a₀ d y ^ 2) +
            576 * (a₁ ^ 2) ^ 2 * (2 * a₀ - 1) ^ 2 * (((a₀ + 2) * d) ^ 2 + y * (d + 8) ^ 2) +
            4 * a₁ ^ 2 * (y * P14r a₀ d ^ 2 + P14i a₀ d y ^ 2) +
            a₁ ^ 2 * (256 * y * P23r a₀ d ^ 2 + P23i a₀ d y ^ 2) -
            4 * a₁ ^ 2 * (16 * y * P13r a₀ d * P24r a₀ d + P13i a₀ d y * P24i a₀ d y)) := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, hn12_re, hn12_im, hn34, hn13_re, hn13_im, hn14_re, hn14_im, hn23_re,
      hn23_im, hn24_re, hn24_im, hR11, hZ11, y]
    ring
  rw [hstep, ha1_sq]
  change 9 * Np ^ 2 * _ = _
  rw [poly_identity_core a₀ d y, ← ha1_sq, hN_eq, ← hNm_eq, ← hNp_eq]
  ring

private theorem studyDet_MhPencil_a2_zero_of_ne_zero (a₀ a₁ a₃ : ℝ) (ha₃ : a₃ ≠ 0) :
    (MhPencil ⟨a₀, a₁, 0, a₃⟩).studyDet =
      (a₀ ^ 2 + a₁ ^ 2 + a₃ ^ 2) * Q12Poly a₀ (a₁ ^ 2) (a₃ ^ 2) := by
  have h1 := det_M4Mat_re_eq a₀ a₁ a₃ ha₃
  rw [studyDet_T3Mat_eq a₀ a₁ a₃ ha₃] at h1
  have h2 := det_M4Mat_re_formula a₀ a₁ a₃
  have heq :
      ((T3R a₀ a₁ a₃ 1 1) ^ 2 + (T3Z a₀ a₁ a₃ 1 1) ^ 2) *
          (81 * ((a₀ - 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2) * ((a₀ + 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2) ^ 3) *
          (MhPencil ⟨a₀, a₁, 0, a₃⟩).studyDet =
        ((T3R a₀ a₁ a₃ 1 1) ^ 2 + (T3Z a₀ a₁ a₃ 1 1) ^ 2) *
          (81 * ((a₀ - 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2) * ((a₀ + 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2) ^ 3) *
          ((a₀ ^ 2 + a₁ ^ 2 + a₃ ^ 2) * Q12Poly a₀ (a₁ ^ 2) (a₃ ^ 2)) := by
    linarith
  have hZ11_ne : T3Z a₀ a₁ a₃ 1 1 ≠ 0 := by
    rw [T3Z_11_eq]
    have hfac : 0 < (a₀ + 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2 + 4 := by positivity
    exact mul_ne_zero ha₃ hfac.ne'
  have hp2_pos : 0 < (T3R a₀ a₁ a₃ 1 1) ^ 2 + (T3Z a₀ a₁ a₃ 1 1) ^ 2 := by
    linarith [sq_pos_of_ne_zero hZ11_ne, sq_nonneg (T3R a₀ a₁ a₃ 1 1)]
  have hNm_pos : 0 < (a₀ - 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2 := by positivity
  have hNp_pos : 0 < (a₀ + 2) ^ 2 + a₁ ^ 2 + a₃ ^ 2 := by positivity
  exact mul_left_cancel₀ (by positivity) heq

/-- Exact Study determinant identity on the slice $a_2 = 0$: for all $a_0, a_1, a_3 \in \mathbb{R}$,
$\mathrm{Sdet}(M_h - (a_0 + a_1 \mathbf{i} + a_3 \mathbf{k}) I_7) =
(a_0^2 + a_1^2 + a_3^2)\,Q_{12}(a_0, a_1^2, a_3^2)$. -/
theorem studyDet_MhPencil_a2_zero (a₀ a₁ a₃ : ℝ) :
    (MhPencil ⟨a₀, a₁, 0, a₃⟩).studyDet =
      (a₀ ^ 2 + a₁ ^ 2 + a₃ ^ 2) * Q12Poly a₀ (a₁ ^ 2) (a₃ ^ 2) := by
  by_cases ha₃ : a₃ = 0
  · subst ha₃
    let f : ℝ → ℝ := fun t ↦ (MhPencil ⟨a₀, a₁, 0, t⟩).studyDet
    let g : ℝ → ℝ := fun t ↦ (a₀ ^ 2 + a₁ ^ 2 + t ^ 2) * Q12Poly a₀ (a₁ ^ 2) (t ^ 2)
    have hf : Continuous f := by
      have hmat : Continuous fun t : ℝ ↦ (MhPencil ⟨a₀, a₁, 0, t⟩).quatToComplex := by
        have hlin : (fun t : ℝ ↦ (MhPencil ⟨a₀, a₁, 0, t⟩).quatToComplex) =
            fun t : ℝ ↦ (MhPencil ⟨a₀, a₁, 0, 0⟩).quatToComplex -
              (t : ℂ) • (Matrix.diagonal (fun _ : Fin 7 ↦ qk)).quatToComplex := by
          funext t
          refine Matrix.ext fun r s ↦ ?_
          rcases r with i | i <;> rcases s with j | j <;> by_cases hij : i = j <;>
            apply Complex.ext <;> simp [MhPencil_def, qk_def, hij, add_comm]
        rw [hlin]
        refine continuous_const.sub ?_
        exact (Complex.continuous_ofReal.smul continuous_const)
      have hfeq : f = Complex.re ∘ (fun t : ℝ ↦ (MhPencil ⟨a₀, a₁, 0, t⟩).quatToComplex.det) := by
        funext t; exact Matrix.studyDet_def _
      rw [hfeq]
      exact Complex.continuous_re.comp hmat.matrix_det
    have hg : Continuous g := by
      have hg_eq : g = fun t ↦
          (a₀ ^ 2 + a₁ ^ 2 + t ^ 2) *
            (Q12F0 a₀ (a₀ ^ 2 + a₁ ^ 2 + t ^ 2) +
              Q12F1 a₀ (a₀ ^ 2 + a₁ ^ 2 + t ^ 2) * (a₁ ^ 2 - t ^ 2) +
              64 * (a₀ ^ 2 + a₁ ^ 2 + t ^ 2) * (a₁ ^ 2 - t ^ 2) ^ 2) := by
        funext t; simp only [g, Q12Poly_def]
      rw [hg_eq]
      simp only [Q12F0_def, Q12F1_def]
      fun_prop
    let u : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hfg : ∀ n : ℕ, f (u n) = g (u n) := fun n ↦
      studyDet_MhPencil_a2_zero_of_ne_zero a₀ a₁ (u n) (by positivity)
    exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hu_lim)
      ((hg.continuousAt.tendsto.comp hu_lim).congr fun n ↦ (hfg n).symm)
  · exact studyDet_MhPencil_a2_zero_of_ne_zero a₀ a₁ a₃ ha₃

end StudyDetA2Zero

end Papers.arxiv_2610_26613
